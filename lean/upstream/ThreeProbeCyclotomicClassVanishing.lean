import KTheoryOrder62
import SelmerFromClassEigenvector
import Development.AutomorphicArithmetic.AutomorphicVarieties.SmallClassNumbers.CorGKOf

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual GlobalTheory.GalOfCusp
  UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base UpperTheory.V.Z.J
  UpperTheory.V.SmallClassNumbers
open scoped Pointwise

/-- Use the recompiled pointwise bound and the three probes to exclude
the weight-`(-62)` component in the mod-prime cyclotomic class group. -/
theorem cyclotomicClassEigenvectorEqZero62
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
    (v : ClassGroupModPrime ℓ C)
    (hWeight : ∀ a : (ZMod ℓ)ˣ, ρ a v = (((a ^ (-(62 : ℤ))) : (ZMod ℓ)ˣ) : ZMod ℓ) • v) :
    v = 0 := by
  by_contra hv
  exact notVanishOfClassEigenvector62 ℓ Ω C hLarge c hc ρ hAction v hv hWeight
    (strictSelmerVanishing62OfProbeSpectra UpperTheory.V.SmallClassNumbers.pointwise Ω
      hLarge c hc ι hDet2 hDet5 spectra)

#print axioms cyclotomicClassEigenvectorEqZero62

end K124
