import QuadraticNeighborRowCertificate
import UnitaryEvaluationSetup
import UnitaryNeighborCertificate

/-! Read the existing stored point, dictionary, seed and neighbor data in the row checker. -/

namespace K124.UnitaryNeighbors

open UnitaryPolynomial QuadraticNeighborRowCertificate
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

private theorem setupPermutation_eq_sixPerm (t : Fin 6) :
    setupPermutation t = QuadraticOrbitTraceRows.sixPerm t := by
  fin_cases t <;> decide

def rowColumns {n : ℕ} (s : OrbitEvaluationSetup n) : Array SixPairs :=
  Array.ofFn s.termIndices

@[simp] theorem rowColumns_size {n : ℕ} (s : OrbitEvaluationSetup n) :
    (rowColumns s).size = n := by
  simp [rowColumns]

private def rowColumnIndex {n : ℕ} (s : OrbitEvaluationSetup n)
    (c : Fin (rowColumns s).size) : Fin n :=
  Fin.cast (rowColumns_size s) c

private theorem rowColumns_at {n : ℕ} (s : OrbitEvaluationSetup n)
    (c : Fin (rowColumns s).size) :
    (rowColumns s)[c] = s.termIndices (rowColumnIndex s c) := by
  change (Array.ofFn s.termIndices)[c.val] = _
  simp [rowColumns, rowColumnIndex] <;> rfl

theorem rowIndicesCorrect {n : ℕ} (s : OrbitEvaluationSetup n) (h : s.termsMatch) :
    IndicesCorrect s.monomials (rowColumns s)
      (fun c => (s.seeds (rowColumnIndex s c)).a)
      (fun c => (s.seeds (rowColumnIndex s c)).b) := by
  intro c t
  rw [rowColumns_at]
  let i := rowColumnIndex s c
  let v := s.termIndices i t
  obtain ⟨hl, hr, hval⟩ := h i t
  change s.monomials[v.1]? = some (QuadraticOrbitTraceRows.permuteExponent t (s.seeds i).a) ∧
    s.monomials[v.2]? = some (QuadraticOrbitTraceRows.permuteExponent t (s.seeds i).b)
  constructor
  · rw [Array.getElem?_eq_getElem hl]
    apply congrArg some
    funext k
    simpa only [Array.getElem?_eq_getElem hl, Option.getD_some,
      QuadraticOrbitTraceRows.permuteExponent, setupPermutation_eq_sixPerm] using (hval k).1
  · rw [Array.getElem?_eq_getElem hr]
    apply congrArg some
    funext k
    simpa only [Array.getElem?_eq_getElem hr, Option.getD_some,
      QuadraticOrbitTraceRows.permuteExponent, setupPermutation_eq_sixPerm] using (hval k).2

def rowRecords {b : ℤ} {n m : ℕ} (T : NeighborTable b n m) : Array (OrbitRecord b) :=
  Array.ofFn fun j : Fin m => ⟨T.numerator (T.pairs j).first, (T.pairs j).weight⟩

@[simp] theorem rowRecords_size {b : ℤ} {n m : ℕ} (T : NeighborTable b n m) :
    (rowRecords T).size = m := by
  simp [rowRecords]

private theorem rowRecords_at {b : ℤ} {n m : ℕ} (T : NeighborTable b n m)
    (j : Fin (rowRecords T).size) :
    (rowRecords T)[j] =
      ⟨T.numerator (T.pairs (Fin.cast (rowRecords_size T) j)).first,
        (T.pairs (Fin.cast (rowRecords_size T) j)).weight⟩ := by
  change (Array.ofFn fun k : Fin m =>
    (⟨T.numerator (T.pairs k).first, (T.pairs k).weight⟩ : OrbitRecord b))[j.val] = _
  simp [rowRecords] <;> constructor <;> rfl

/-- Cache each translated point's monomial values in the stored dictionary. -/
def storedQuadraticRow {b : ℤ} {n m d : ℕ} (s : OrbitEvaluationSetup d)
    (T : NeighborTable b n m) (i : Fin d) : Array ℤ :=
  computeRow s.monomials (rowColumns s) (rowRecords T) (s.points i).x (s.points i).y

theorem storedQuadraticRow_entry {b : ℤ} {n m d : ℕ}
    (s : OrbitEvaluationSetup d) (T : NeighborTable b n m) (ht : s.termsMatch)
    (i c : Fin d) :
    readZero (storedQuadraticRow s T i) c.val =
      ∑ j : Fin m, ((T.pairs j).weight : ℤ) *
        QuadraticOrbitTraceRows.Tr (neighborValue (T.numerator (T.pairs j).first)
          (s.points i).x (s.points i).y (s.seeds c).a (s.seeds c).b) := by
  let slot := Fin.cast (rowColumns_size s).symm c
  have hc : rowColumnIndex s slot = c := Fin.ext rfl
  have h := computeRow_eq_weighted_trace s.monomials (rowColumns s) (rowRecords T)
    (fun j => (s.seeds (rowColumnIndex s j)).a) (fun j => (s.seeds (rowColumnIndex s j)).b)
    (rowIndicesCorrect s ht) (s.points i).x (s.points i).y slot
  rw [hc] at h
  calc
    _ = ∑ j : Fin (rowRecords T).size, ((rowRecords T)[j].weight : ℤ) *
        QuadraticOrbitTraceRows.Tr (neighborValue (rowRecords T)[j].matrix
          (s.points i).x (s.points i).y (s.seeds c).a (s.seeds c).b) := h
    _ = _ := by
      simp only [rowRecords_at]
      exact Equiv.sum_comp (finCongr (rowRecords_size T)) (fun j : Fin m =>
        ((T.pairs j).weight : ℤ) *
          QuadraticOrbitTraceRows.Tr (neighborValue (T.numerator (T.pairs j).first)
            (s.points i).x (s.points i).y (s.seeds c).a (s.seeds c).b))

#print axioms rowIndicesCorrect
#print axioms storedQuadraticRow_entry

end K124.UnitaryNeighbors
