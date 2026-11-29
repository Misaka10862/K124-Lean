import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic

/-! Exact integer evaluation of the stored lists of orbit monomials. -/

namespace K124.UnitaryPolynomial

open scoped BigOperators

/-- The two exponent triples of a single monomial seed. -/
structure OrbitSeedData where
  a : Fin 3 → ℕ
  b : Fin 3 → ℕ
  deriving Inhabited

abbrev OrbitSeedData.allowed (s : OrbitSeedData) (r degree : ℕ) : Prop :=
  (∑ i, s.a i) = degree ∧ (∑ i, s.b i) = degree ∧ ∀ i, s.a i % r = s.b i % r

/-- The two integer vectors at which the stored matrices are evaluated. -/
structure OrbitPointData where
  x : Fin 3 → ℤ
  y : Fin 3 → ℤ
  deriving Inhabited

abbrev OrbitPointData.null (z : OrbitPointData) : Prop := (∑ i, z.x i * z.y i) = 0

/-- The six coordinate permutations in the order used by `setup.txt`. -/
def setupPermutation : Fin 6 → Equiv.Perm (Fin 3) :=
  ![1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 0 2]

/-- Every coordinate permutation occurs in the stored list exactly once. -/
noncomputable def setupPermutationEquiv : Fin 6 ≃ Equiv.Perm (Fin 3) :=
  Equiv.ofBijective setupPermutation <| (Fintype.bijective_iff_injective_and_card _).2 ⟨by
    change ∀ a b : Fin 6, setupPermutation a = setupPermutation b → a = b
    decide, by rw [Fintype.card_perm] <;> decide⟩

/-- The shared monomial dictionary and the two indices for each ordered term. -/
structure OrbitEvaluationSetup (n : ℕ) where
  points : Fin n → OrbitPointData
  seeds : Fin n → OrbitSeedData
  monomials : Array (Fin 3 → ℕ)
  termIndices : Fin n → Fin 6 → ℕ × ℕ

namespace OrbitEvaluationSetup

variable {n : ℕ} (s : OrbitEvaluationSetup n)

abbrev pointsNull : Prop := ∀ i, (s.points i).null

abbrev seedsAllowed (r degree : ℕ) : Prop := ∀ j, (s.seeds j).allowed r degree

/-- The stored pair indices point to the two permuted seed exponents. -/
abbrev termsMatch : Prop := ∀ j k,
  let ij := s.termIndices j k
  ij.1 < s.monomials.size ∧ ij.2 < s.monomials.size ∧
    ∀ i : Fin 3, (s.monomials[ij.1]?.getD 0) i = (s.seeds j).a (setupPermutation k i) ∧
      (s.monomials[ij.2]?.getD 0) i = (s.seeds j).b (setupPermutation k i)

def monomialValue {R : Type*} [Monoid R] (x : Fin 3 → R) (a : Fin 3 → ℕ) : R :=
  x 0 ^ a 0 * x 1 ^ a 1 * x 2 ^ a 2

theorem monomialValue_eq_prod {R : Type*} [CommMonoid R] (x : Fin 3 → R) (a : Fin 3 → ℕ) :
    monomialValue x a = ∏ i, x i ^ a i := by
  simp only [monomialValue, Fin.prod_univ_three, mul_assoc]

/-- Direct integer evaluation using the seed exponents and the six permutations. -/
def exactSeedEntry (z : OrbitPointData) (a : OrbitSeedData) : ℤ :=
  ∑ k : Fin 6,
    (monomialValue z.x (a.a ∘ setupPermutation k) * monomialValue z.y (a.b ∘ setupPermutation k) -
      monomialValue z.x (a.b ∘ setupPermutation k) * monomialValue z.y (a.a ∘ setupPermutation k))

/-- Evaluate all columns of a row after computing each monomial value once. -/
def evaluationRow (i : Fin n) : Array ℤ :=
  let p := s.points i
  let x := s.monomials.map (monomialValue p.x)
  let y := s.monomials.map (monomialValue p.y)
  Array.ofFn fun j : Fin n => ∑ k : Fin 6,
    let v := s.termIndices j k
    x[v.1]?.getD 0 * y[v.2]?.getD 0 - x[v.2]?.getD 0 * y[v.1]?.getD 0

private theorem evaluatedMonomial (x : Fin 3 → ℤ) (i : ℕ) (h : i < s.monomials.size) :
    (s.monomials.map (monomialValue x))[i]?.getD 0 = monomialValue x (s.monomials[i]?.getD 0) := by
  simp [h]

theorem evaluationRow_entry (h : s.termsMatch) (i j : Fin n) :
    (s.evaluationRow i)[j.val]?.getD 0 = exactSeedEntry (s.points i) (s.seeds j) := by
  simp only [evaluationRow, Array.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.getD_some,
    exactSeedEntry]
  apply Finset.sum_congr rfl
  intro k _
  let p := s.termIndices j k
  obtain ⟨ha, hb, hab⟩ := h j k
  have h₁ : s.monomials[p.1]?.getD 0 = (s.seeds j).a ∘ setupPermutation k := funext fun i => (hab i).1
  have h₂ : s.monomials[p.2]?.getD 0 = (s.seeds j).b ∘ setupPermutation k := funext fun i => (hab i).2
  change (s.monomials.map (monomialValue (s.points i).x))[p.1]?.getD 0 *
      (s.monomials.map (monomialValue (s.points i).y))[p.2]?.getD 0 -
      (s.monomials.map (monomialValue (s.points i).x))[p.2]?.getD 0 *
      (s.monomials.map (monomialValue (s.points i).y))[p.1]?.getD 0 = _
  rw [evaluatedMonomial s _ _ ha, evaluatedMonomial s _ _ hb,
    evaluatedMonomial s _ _ hb, evaluatedMonomial s _ _ ha, h₁, h₂]

/-- Compare the reconstructed rows with an existing exact integer matrix. -/
abbrev rowsMatch (A : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i, s.evaluationRow i = Array.ofFn (A i)

theorem storedMatrix_entry (A : Matrix (Fin n) (Fin n) ℤ)
    (h₁ : s.termsMatch) (h₂ : s.rowsMatch A) (i j : Fin n) :
    A i j = exactSeedEntry (s.points i) (s.seeds j) := by
  have h := s.evaluationRow_entry h₁ i j
  rw [h₂ i] at h
  simpa [j.isLt] using h

end OrbitEvaluationSetup

#print axioms setupPermutationEquiv
#print axioms OrbitEvaluationSetup.evaluationRow_entry
#print axioms OrbitEvaluationSetup.storedMatrix_entry

end K124.UnitaryPolynomial
