import UnitaryStoredRowInput

/-! Compute successive powers once and factor the integer trace pairing before each row sum. -/

namespace K124.UnitaryNeighbors

open QuadraticNeighborRowCertificate UnitaryPolynomial
open scoped BigOperators

private def successivePowers {b : ℤ} (x : Coeff b) : ℕ → Coeff b × Array (Coeff b)
  | 0 => (1, #[])
  | k + 1 =>
    let (last, table) := successivePowers x k
    (last * x, table.push last)

private theorem successivePowers_current {b : ℤ} (x : Coeff b) (n : ℕ) :
    (successivePowers x n).1 = x ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [successivePowers, ih, pow_succ]

private theorem successivePowers_size {b : ℤ} (x : Coeff b) (n : ℕ) :
    (successivePowers x n).2.size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [successivePowers, Array.size_push, ih]

private theorem successivePowers_read {b : ℤ} (x : Coeff b) {n k : ℕ} (hk : k < n) :
    readZero (successivePowers x n).2 k = x ^ k := by
  induction n with
  | zero => omega
  | succ n ih =>
    change ((successivePowers x n).2.push (successivePowers x n).1)[k]?.getD 0 = _
    rw [Array.getElem?_push, successivePowers_size]
    by_cases hn : k = n
    · subst k
      simp [successivePowers_current]
    · rw [if_neg hn]
      exact ih (by omega)

@[inline] private def readPower {b : ℤ} (x : Coeff b) (table : Array (Coeff b)) (k : ℕ) : Coeff b :=
  if k < table.size then readZero table k else x ^ k

private theorem readPower_eq {b : ℤ} (x : Coeff b) (n k : ℕ) :
    readPower x (successivePowers x n).2 k = x ^ k := by
  by_cases hk : k < n
  · simpa only [readPower, successivePowers_size, if_pos hk] using successivePowers_read x hk
  · simp only [readPower, successivePowers_size, if_neg hk]

private def successiveMonomials {b : ℤ} (bound : ℕ)
    (dict : Array QuadraticOrbitTraceRows.Exponent) (v : Array (Coeff b)) : Array (Coeff b) :=
  let x := readZero v 0
  let y := readZero v 1
  let z := readZero v 2
  let px := (successivePowers x bound).2
  let py := (successivePowers y bound).2
  let pz := (successivePowers z bound).2
  dict.map fun a => readPower x px (a 0) * readPower y py (a 1) * readPower z pz (a 2)

private theorem successiveMonomials_eq {b : ℤ} (bound : ℕ)
    (dict : Array QuadraticOrbitTraceRows.Exponent) (v : Array (Coeff b)) :
    successiveMonomials bound dict v = buildCache dict v := by
  simp only [successiveMonomials, readPower_eq, buildCache,
    QuadraticOrbitTraceRows.monomial_coordinates] <;> rfl

private def prepareSuccessiveOrbit {b : ℤ} (bound : ℕ) (dict : Array QuadraticOrbitTraceRows.Exponent)
    (x y : IntPoint) (r : OrbitRecord b) : PreparedOrbit b :=
  ⟨r.weight, successiveMonomials bound dict (Array.ofFn (act r.matrix x)),
    successiveMonomials bound dict (Array.ofFn (act (barMatrix r.matrix) y))⟩

private theorem prepareSuccessiveOrbit_eq {b : ℤ} (bound : ℕ) (dict : Array QuadraticOrbitTraceRows.Exponent)
    (x y : IntPoint) (r : OrbitRecord b) : prepareSuccessiveOrbit bound dict x y r = prepareOrbit dict x y r := by
  simp only [prepareSuccessiveOrbit, prepareOrbit, successiveMonomials_eq]

private def traceFactors {b : ℤ} (a : Coeff b) : ℤ × ℤ :=
  (2 * a.re + b * a.im, b * a.re + (b * b - 2) * a.im)

@[inline] private def traceDot {b : ℤ} (a : ℤ × ℤ) (z : Coeff b) : ℤ :=
  a.1 * z.re + a.2 * z.im

private theorem traceDot_factor {b : ℤ} (a z : Coeff b) :
    traceDot (traceFactors a) z = QuadraticOrbitTraceRows.traceProduct a z := by
  simp only [traceDot, traceFactors, QuadraticOrbitTraceRows.traceProduct]
  ring

private theorem read_traceFactors {b : ℤ} (a : Array (Coeff b)) (k : ℕ) :
    readZero (a.map traceFactors) k = traceFactors (readZero a k) := by
  cases h : a[k]? <;> simp [readZero, Array.getElem?_map, h, traceFactors] <;> rfl

private structure TracePreparedOrbit (b : ℤ) where
  weight : ℤ
  cacheX : Array (ℤ × ℤ)
  cacheY : Array (Coeff b)

private def factorOrbit {b : ℤ} (r : PreparedOrbit b) : TracePreparedOrbit b :=
  ⟨r.weight, r.cacheX.map traceFactors, r.cacheY⟩

@[inline] private def traceSix (f : Fin 6 → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

private theorem traceSix_eq (f : Fin 6 → ℤ) : traceSix f = ∑ i : Fin 6, f i := by
  simp only [traceSix, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change f 0 + f 1 + f 2 + f 3 + f 4 + f 5 =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5))))
  ac_rfl

private def factoredTraceColumn {b : ℤ} (r : TracePreparedOrbit b) (idx : SixPairs) : ℤ :=
  traceSix fun j =>
    let i := idx j
    traceDot (readZero r.cacheX i.1) (readZero r.cacheY i.2) -
      traceDot (readZero r.cacheX i.2) (readZero r.cacheY i.1)

private theorem factoredTraceColumn_eq {b : ℤ} (r : PreparedOrbit b) (i : SixPairs) :
    factoredTraceColumn (factorOrbit r) i = traceColumn r i := by
  simp only [factoredTraceColumn, traceSix_eq, factorOrbit, read_traceFactors,
    traceDot_factor, traceColumn]

private def evaluateFactored {b : ℤ} (prepared : Array (PreparedOrbit b))
    (cols : Array SixPairs) : Array ℤ :=
  let orbits := prepared.map factorOrbit
  cols.map fun i => orbits.foldl (fun acc r => acc + r.weight * factoredTraceColumn r i) 0

private theorem evaluateFactored_eq {b : ℤ} (prepared : Array (PreparedOrbit b)) (cols : Array SixPairs) :
    evaluateFactored prepared cols = evaluatePrepared prepared cols := by
  simp only [evaluateFactored, evaluatePrepared, Array.foldl_map]
  apply congrArg (fun f : SixPairs → ℤ => cols.map f)
  funext i
  change prepared.foldl (fun acc r => acc + (r.weight : ℤ) * factoredTraceColumn (factorOrbit r) i) 0 =
    prepared.foldl (fun acc r => acc + (r.weight : ℤ) * traceColumn r i) 0
  simp only [factoredTraceColumn_eq]

/-- Check the same row with successive powers and precomputed left trace factors. -/
def storedQuadraticRowFast {b : ℤ} {n m d : ℕ} (bound : ℕ) (s : OrbitEvaluationSetup d)
    (T : NeighborTable b n m) (i : Fin d) : Array ℤ :=
  let p := s.points i
  let prepared := (rowRecords T).map (prepareSuccessiveOrbit bound s.monomials p.x p.y)
  evaluateFactored prepared (rowColumns s)

theorem storedQuadraticRowFast_eq {b : ℤ} {n m d : ℕ} (bound : ℕ) (s : OrbitEvaluationSetup d)
    (T : NeighborTable b n m) (i : Fin d) :
    storedQuadraticRowFast bound s T i = storedQuadraticRow s T i := by
  have hp : prepareSuccessiveOrbit (b := b) bound s.monomials (s.points i).x (s.points i).y =
      prepareOrbit s.monomials (s.points i).x (s.points i).y :=
    funext (prepareSuccessiveOrbit_eq bound s.monomials (s.points i).x (s.points i).y)
  simp only [storedQuadraticRowFast, hp, evaluateFactored_eq, storedQuadraticRow, computeRow, prepareAll]

#print axioms storedQuadraticRowFast_eq

end K124.UnitaryNeighbors
