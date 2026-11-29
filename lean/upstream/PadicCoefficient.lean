import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.SimpleModule.Basic

namespace K124

/-- The coefficient ring itself has ramification length one. -/
theorem padicReductionLengthOne {ℓ : ℕ} [Fact ℓ.Prime] {O : Type*} [CommRing O]
    (e : ℤ_[ℓ] ≃+* O) : Module.length O (O ⧸ Ideal.span {(ℓ : O)}) = 1 := by
  have hp : (IsLocalRing.maximalIdeal ℤ_[ℓ]).IsMaximal := inferInstance
  have hm : (Ideal.span {(ℓ : O)}).IsMaximal := by
    simpa only [PadicInt.maximalIdeal_eq_span_p, Ideal.map_span, Set.image_singleton, map_natCast]
      using hp.map_bijective e e.bijective
  exact Module.length_eq_one_iff.mpr
    (isSimpleModule_iff_quot_maximal.mpr ⟨_, hm, ⟨LinearEquiv.refl _ _⟩⟩)

#print axioms padicReductionLengthOne

end K124
