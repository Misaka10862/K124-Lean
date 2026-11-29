import UnitaryStoredRowInput

/-! Reuse coordinate powers across the dictionary in each translated row. -/

namespace K124.UnitaryNeighbors

open QuadraticNeighborRowCertificate

private def powers {b : ℤ} (bound : ℕ) (x : Coeff b) : ℕ → Coeff b :=
  let table := Array.ofFn (fun i : Fin bound => x ^ i.val)
  fun k => if k < bound then readZero table k else x ^ k

private theorem powers_apply {b : ℤ} (bound : ℕ) (x : Coeff b) (k : ℕ) :
    powers bound x k = x ^ k := by
  by_cases hk : k < bound
  · simp only [powers, if_pos hk]
    exact readZero_ofFn (fun i : Fin bound => x ^ i.val) ⟨k, hk⟩
  · simp only [powers, if_neg hk]

private def powerCachedMonomials {b : ℤ} (bound : ℕ)
    (dict : Array QuadraticOrbitTraceRows.Exponent) (v : Array (Coeff b)) :
    Array (Coeff b) :=
  let p0 := powers bound (readZero v 0)
  let p1 := powers bound (readZero v 1)
  let p2 := powers bound (readZero v 2)
  dict.map fun a => p0 (a 0) * p1 (a 1) * p2 (a 2)

private theorem powerCachedMonomials_eq {b : ℤ} (bound : ℕ)
    (dict : Array QuadraticOrbitTraceRows.Exponent) (v : Array (Coeff b)) :
    powerCachedMonomials bound dict v = buildCache dict v := by
  simp only [powerCachedMonomials, buildCache, powers_apply,
    QuadraticOrbitTraceRows.monomial_coordinates] <;> rfl

private def powerCachedOrbit {b : ℤ} (bound : ℕ)
    (dict : Array QuadraticOrbitTraceRows.Exponent) (x y : IntPoint) (r : OrbitRecord b) :
    PreparedOrbit b :=
  { weight := r.weight
    cacheX := powerCachedMonomials bound dict (Array.ofFn (act r.matrix x))
    cacheY := powerCachedMonomials bound dict (Array.ofFn (act (barMatrix r.matrix) y)) }

private theorem powerCachedOrbit_eq {b : ℤ} (bound : ℕ)
    (dict : Array QuadraticOrbitTraceRows.Exponent) (x y : IntPoint) (r : OrbitRecord b) :
    powerCachedOrbit bound dict x y r = prepareOrbit dict x y r := by
  simp only [powerCachedOrbit, prepareOrbit, powerCachedMonomials_eq]

/-- Compute the same row with a shared table of powers for each coordinate. -/
def storedQuadraticRowWithPowers {b : ℤ} {n m d : ℕ} (bound : ℕ)
    (s : UnitaryPolynomial.OrbitEvaluationSetup d) (T : NeighborTable b n m)
    (i : Fin d) : Array ℤ :=
  let p := s.points i
  let prepared := (rowRecords T).map (powerCachedOrbit bound s.monomials p.x p.y)
  evaluatePrepared prepared (rowColumns s)

theorem storedQuadraticRowWithPowers_eq {b : ℤ} {n m d : ℕ} (bound : ℕ)
    (s : UnitaryPolynomial.OrbitEvaluationSetup d) (T : NeighborTable b n m)
    (i : Fin d) :
    storedQuadraticRowWithPowers bound s T i = storedQuadraticRow s T i := by
  have hprep :
      powerCachedOrbit (b := b) bound s.monomials (s.points i).x (s.points i).y =
        prepareOrbit s.monomials (s.points i).x (s.points i).y :=
    funext (powerCachedOrbit_eq bound s.monomials (s.points i).x (s.points i).y)
  simp only [storedQuadraticRowWithPowers, storedQuadraticRow, computeRow, prepareAll, hprep]

#print axioms storedQuadraticRowWithPowers_eq

end K124.UnitaryNeighbors
