import Development.AutomorphicArithmetic.AutomorphicVarieties.CyclotomicInertiaSpan.IneSpan
import Development.AutomorphicArithmetic.AutomorphicVarieties.CyclotomicInertiaSpan.CycCompat
import Development.AutomorphicArithmetic.AutomorphicVarieties.AutomorphicForms.BlochKatoSelmerVanishes

namespace K124

open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
  UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Kum
  UpperTheory.V.LDataCardLeFinrank UpperTheory.V.B1 UpperTheory.V.B3

/-- The kernel of a finite cyclotomic character is open, because it contains
the subgroup fixing the indicated roots of unity. -/
theorem cyclotomicCharacterKernelIsOpen
    {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] [Group C]
    (χ : G ℚ Ω →* C) {M : ℕ} (hM : M ≠ 0) (hχ : KillsMu M χ) :
    IsOpen (χ.ker : Set (G ℚ Ω)) := by
  let : NeZero M := ⟨hM⟩
  refine Subgroup.isOpen_mono (H₁ := (cycN ℚ Ω M).ker) ?_ (cycCompat ℚ Ω M).1
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply hχ g
  intro z hz
  by_cases hOne : M = 1
  · subst M
    have he : z = 1 := by simpa only [pow_one] using hz
    rw [he, map_one]
  · have hg' : cycN ℚ Ω M g = 1 := MonoidHom.mem_ker.mp hg
    rw [cycN_eq_iff] at hg'
    have h := hg' z hz
    have hlt : 1 < M := by omega
    rw [Units.val_one, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hlt, pow_one] at h
    exact h

/-- A finite rational cyclotomic character trivial on one inertia group
over each prime is trivial, by the formalized Minkowski theorem. -/
theorem cyclotomicCharacterTrivialOfAllFiniteInertia
    {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] [Group C]
    (χ : G ℚ Ω →* C) {M : ℕ} (hM : M ≠ 0) (hχ : KillsMu M χ)
    (hI : ∀ p : ℕ, p.Prime → ∃ A : ValuationSubring Ω, A.valuation (p : Ω) < 1 ∧
      ∀ s ∈ Ine (F := ℚ) A, χ s = 1) : ∀ s, χ s = 1 := by
  have hN : χ.ker.Normal := inferInstance
  have hIne (B : ValuationSubring Ω) : Ine (F := ℚ) B ≤ χ.ker := by
    rcases (UpperTheory.V.B3.placesQ Ω).2.1 B with he | ⟨p, hp, hB⟩
    · rw [he]
      exact bot_le
    · obtain ⟨A, hA, hi⟩ := hI p hp
      obtain ⟨g, hg⟩ := (UpperTheory.V.B3.placesQ Ω).2.2 p A B hp hA hB
      intro s hs
      have h : g⁻¹ * s * g ∈ χ.ker := MonoidHom.mem_ker.mpr (hi _ (hg _ hs))
      have h' := hN.conj_mem _ h g
      simpa [mul_assoc] using h'
  have hTop := UpperTheory.V.B3.minkowski Ω χ.ker hN (cyclotomicCharacterKernelIsOpen χ hM hχ) hIne
  intro s
  apply MonoidHom.mem_ker.mp
  rw [hTop]
  exact Subgroup.mem_top s

#print axioms cyclotomicCharacterKernelIsOpen
#print axioms cyclotomicCharacterTrivialOfAllFiniteInertia

end K124
