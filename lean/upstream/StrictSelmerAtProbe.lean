import NoSmallTrace
import PadicCoefficient
import LenEqZeroIff

set_option maxHeartbeats 4000000

namespace K124

open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base
  UpperTheory.V.U3 UpperTheory.V.Z.J UpperTheory.V.SmallClassNumbers

/-- The bottom coefficient subalgebra is the canonical copy of ℤ_ℓ. -/
theorem baseCoefficientLengthOne {ℓ : ℕ} [Fact ℓ.Prime] (c : Coef ℓ) (hc : c.O = ⊥) :
    eO ℓ c.O = 1 := by
  have hinj : Function.Injective (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) := by
    rw [IsScalarTower.algebraMap_eq ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)]
    exact (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective.comp
      (IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ])
  have he : ℤ_[ℓ] ≃+* c.O := by
    rw [hc]
    exact (Algebra.botEquivOfInjective hinj).symm.toRingEquiv
  exact padicReductionLengthOne he

/-- A continuous strict Selmer class for the actual upstream twist gives a
representation with a trace difference of norm less than one at this probe. -/
theorem smallTraceWitnessOfStrictSelmerClass
    (pointwise : OneCharU_s)
    (Ω K : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Field K] [NumberField K] [IsCMField K] [Algebra K Ω] [IsAlgClosure K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (c : Coef ℓ) (hc : c.O = ⊥) (e : ℕ)
    (hGD : GD Ω K ℓ e (1 : DirichletCharacter c.O 2))
    (ι : Qbar ℓ ≃+* ℂ) (σ : G K Ω) (hnonzero : ¬ Vanish Ω ℓ c e) :
    ∃ ρ : G K Ω →* GL (Fin 3) (Qbar ℓ),
      (Adm3U_s ι e 2 ρ ∨ UpperTheory.V.Z.Win.Dn.Adm2A ι e (2 * (discr K).natAbs) ρ) ∧
      ‖(ρ σ).val.trace - targetTrace Ω K c e (1 : DirichletCharacter c.O 2) σ‖ < 1 := by
  apply smallTraceWitnessOfNonzeroVlen
    (pointwise := pointwise) (hGD := hGD) (hunramified := baseCoefficientLengthOne c hc)
  intro hzero
  rw [vlen_one] at hzero
  exact hnonzero ((len_eq_zero_iff Ω ℓ c e).mp hzero)

#print axioms baseCoefficientLengthOne
#print axioms smallTraceWitnessOfStrictSelmerClass

end K124
