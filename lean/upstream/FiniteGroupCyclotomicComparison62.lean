import FiniteAbelianPrimeQuotient
import ThreeProbeCyclotomicClassVanishing

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual GlobalTheory.GalOfCusp
  UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base UpperTheory.V.SmallClassNumbers
open scoped Pointwise

noncomputable section

/-- The common weight-`(-62)` eigenspace for the cyclotomic action. -/
def cyclotomicWeightSpace62 {ℓ : ℕ} [Fact ℓ.Prime] {C : Type} [Field C] [NumberField C]
    (ρ : (ZMod ℓ)ˣ →* ClassGroupModPrime ℓ C ≃ₗ[ZMod ℓ] ClassGroupModPrime ℓ C) :
    Submodule (ZMod ℓ) (ClassGroupModPrime ℓ C) where
  carrier := {v | ∀ a : (ZMod ℓ)ˣ, ρ a v = (((a ^ (-(62 : ℤ))) : (ZMod ℓ)ˣ) : ZMod ℓ) • v}
  zero_mem' := by
    intro a
    rw [map_zero, smul_zero]
  add_mem' {x y} hx hy := by
    intro a
    rw [map_add, hx a, hy a, smul_add]
  smul_mem' k x hx := by
    intro a
    rw [map_smul, hx a, smul_comm]

/-- The mod-prime comparison is enough to exclude a divisor of the order
of a finite abelian group. In the application the comparison is the
odd-primary Quillen–Lichtenbaum and Kummer comparison. -/
theorem primeNotDvdOrderOfCyclotomicComparison62
    (A : Type) [AddCommGroup A] [Finite A]
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure ℚ Ω]
    [Algebra (Kstar 3) Ω] [IsScalarTower ℚ (Kstar 3) Ω] [IsAlgClosure (Kstar 3) Ω]
    [Algebra GaussianField Ω] [IsScalarTower ℚ GaussianField Ω] [IsAlgClosure GaussianField Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hLarge : 2 ^ 31 < ℓ)
    (c : Coef ℓ) (hc : c.O = ⊥) (ι : Qbar ℓ ≃+* ℂ)
    (hDet2 : EisensteinUnitaryCRT2.shifted.det = EisensteinUnitaryCRT2.expected)
    (hDet5 : EisensteinUnitaryCRT5.shifted.det = EisensteinUnitaryCRT5.expected)
    (spectra : ProbeSpectra62 Ω ι)
    (C : IntermediateField ℚ Ω) [NumberField C] [IsCyclotomicExtension {ℓ} ℚ C] [Normal ℚ C]
    (ρ : (ZMod ℓ)ˣ →* ClassGroupModPrime ℓ C ≃ₗ[ZMod ℓ] ClassGroupModPrime ℓ C)
    (hAction : ∀ (g : Ω ≃ₐ[ℚ] Ω) (v : HeightOneSpectrum (𝓞 C)),
      classGroupResidue ℓ C (Additive.ofMul (finitePlaceClass ((g.restrictNormal C) • v))) =
        ρ (rationalCyclotomicResidue Ω ℓ g) (classGroupResidue ℓ C (Additive.ofMul (finitePlaceClass v))))
    (comparison : (A ⧸ (ℓ • AddMonoidHom.id A).range) ≃+ cyclotomicWeightSpace62 ρ) :
    ¬ ℓ ∣ Nat.card A := by
  intro hd
  obtain ⟨y, hy⟩ := nonzeroModPrimeOfCardDvd A ℓ hd
  have h0 : ((comparison y : cyclotomicWeightSpace62 ρ) : ClassGroupModPrime ℓ C) = 0 :=
    cyclotomicClassEigenvectorEqZero62 Ω hLarge c hc ι hDet2 hDet5 spectra C ρ hAction
      (comparison y).val (comparison y).property
  exact hy (comparison.injective ((Subtype.ext h0).trans (map_zero comparison).symm))

#print axioms primeNotDvdOrderOfCyclotomicComparison62

end

end K124
