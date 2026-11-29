import CuspFormAtDivisibleLevel
import ClassicalNewformEigenvector
import ClassicalProbeCharacters

namespace K124

open UpperHalfPlane UpperTheory.V.Af CongruenceSubgroup
open scoped ModularForm

/-- The recorded columns span the required finite coefficients of the
actual cusp space at this character. -/
def CuspSpaceFourierSpanAt {N k d : ℕ} (χ : DirichletCharacter ℂ N)
    (precision : ℕ) (basis : ℕ → Fin d → ℤ) : Prop :=
  ∀ f : CuspForm (Gamma1 N) (k : ℤ), HasChar k χ f →
    ∃ v : Fin d → ℂ, ∀ n ≤ precision, (qExpansion 1 f).coeff n = evaluateFourier basis v n

/-- A newform of a dividing level has unchanged Fourier coefficients in
the cusp space with its induced character. -/
theorem newformFourierSpanOfDivisibleLevel {N k d precision : ℕ} [NeZero N]
    (f : Newform k) (hM : f.M ∣ N) {χ : DirichletCharacter ℂ N}
    {basis : ℕ → Fin d → ℤ} (hχ : DirichletCharacter.changeLevel hM f.χ = χ)
    (hTable : CuspSpaceFourierSpanAt (k := k) χ precision basis) :
    ∃ v : Fin d → ℂ, ∀ n ≤ precision, f.a n = evaluateFourier basis v n := by
  letI : NeZero f.M := ⟨Nat.ne_zero_of_lt f.pos⟩
  let g := cuspFormAtDivisibleLevel hM f.f
  have hChar : HasChar k χ g := by
    change HasChar k χ (g : ℍ → ℂ)
    rw [show (g : ℍ → ℂ) = (f.f : ℍ → ℂ) from rfl, ← hχ]
    exact hasCharOfDivisibleLevel hM f.char
  obtain ⟨v, hv⟩ := hTable g hChar
  refine ⟨v, fun n hn => ?_⟩
  change (qExpansion 1 f.f).coeff n = _
  exact hv n hn

/-- A change of level leaves a character value at a relatively prime
integer unchanged. -/
theorem newformCharValueOfDivisibleLevel {N k : ℕ} (f : Newform k) (hM : f.M ∣ N)
    (a : ℤ) (ha : IsCoprime a (N : ℤ)) :
    f.χ (a : ZMod f.M) = (DirichletCharacter.changeLevel hM f.χ) (a : ZMod N) :=
  (DirichletCharacter.changeLevel_eq_cast_of_dvd' f.χ hM ha).symm

theorem oddNewformCharacterAtDivisibleLevel {N k : ℕ} (f : Newform k) (hM : f.M ∣ N)
    (hk : Odd k) : (DirichletCharacter.changeLevel hM f.χ).Odd := by
  change (DirichletCharacter.changeLevel hM f.χ) (-1) = -1
  have h := newformCharValueOfDivisibleLevel f hM (-1) ⟨-1, 0, by simp⟩
  push_cast at h
  rw [← h]
  exact oddNewformNebentypus f hk

#print axioms newformFourierSpanOfDivisibleLevel
#print axioms newformCharValueOfDivisibleLevel
#print axioms oddNewformCharacterAtDivisibleLevel

end K124
