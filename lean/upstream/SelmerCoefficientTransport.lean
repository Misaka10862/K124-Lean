import LenEqZeroIff
import PadicResidueTorsion
import ProcyclicCoboundary

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K124

open Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.HV UpperTheory.V.Base
  UpperTheory.V.SmallClassNumbers TensorProduct

/-- At the bottom coefficient algebra the upstream tensor-product
Selmer coefficients are the p-adic fraction quotient. -/
theorem padicQuotientEquivBaseSelmerCoefficients {ℓ : ℕ} [Fact ℓ.Prime]
    (c : Coef ℓ) (hc : c.O = ⊥) :
    Nonempty (PadicIntegerQuotient ℓ ≃ₗ[ℤ_[ℓ]] QO ℓ c.O) := by
  have hCopy : ZlSub ℓ = (Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ]).range := by
    rw [ZlSub_eq]
    exact Submodule.one_eq_range
  let a : PadicIntegerQuotient ℓ ≃ₗ[ℤ_[ℓ]] QZ ℓ :=
    Submodule.quotEquivOfEq _ _ hCopy.symm
  have hInj : Function.Injective (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) := by
    rw [IsScalarTower.algebraMap_eq ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)]
    exact (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective.comp (IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ])
  let b : ℤ_[ℓ] ≃ₐ[ℤ_[ℓ]] c.O := by
    rw [hc]
    exact (Algebra.botEquivOfInjective hInj).symm
  let t : (ℤ_[ℓ] ⊗[ℤ_[ℓ]] QZ ℓ) ≃ₗ[ℤ_[ℓ]] QO ℓ c.O :=
    TensorProduct.congr b.toLinearEquiv (LinearEquiv.refl _ _)
  exact ⟨a.trans ((TensorProduct.lid _ _).symm.trans t)⟩

/-- Identify the residual coefficients used by the class group comparison
with the torsion subgroup of the actual Selmer coefficient module. -/
theorem residualEmbedsInBaseSelmerCoefficients {ℓ : ℕ} [Fact ℓ.Prime]
    (c : Coef ℓ) (hc : c.O = ⊥) :
    ∃ i : ZMod ℓ →+ QO ℓ c.O,
      Function.Injective i ∧
      (∀ m : QO ℓ c.O, ℓ • m = 0 ↔ ∃ a, i a = m) ∧
      ∀ (u : ℤ_[ℓ]) (a : ZMod ℓ), u • i a = i (PadicInt.toZMod u * a) := by
  obtain ⟨e⟩ := padicQuotientEquivBaseSelmerCoefficients c hc
  obtain ⟨j, hj, hTorsion, hAction⟩ := padicResidueTorsionEmbedding ℓ
  let i : ZMod ℓ →+ QO ℓ c.O := e.toAddMonoidHom.comp j
  refine ⟨i, e.injective.comp hj, ?_, ?_⟩
  · intro m
    constructor
    · intro h
      have hn : ℓ • e.symm m = 0 := by rw [← map_nsmul, h, map_zero]
      obtain ⟨a, ha⟩ := (hTorsion _).mp hn
      exact ⟨a, by change e (j a) = m; rw [ha, e.apply_symm_apply]⟩
    · rintro ⟨a, rfl⟩
      change ℓ • e (j a) = 0
      rw [← map_nsmul, (hTorsion _).mpr ⟨a, rfl⟩, map_zero]
  · intro u a
    change u • e (j a) = e (j (PadicInt.toZMod u * a))
    rw [← map_smul, hAction]

/-- The scalar action of any p-adic integer different from one differs
from the identity by a surjective map on the base Selmer coefficients. -/
theorem scalarActionDifferenceSurjective {ℓ : ℕ} [Fact ℓ.Prime]
    (c : Coef ℓ) (hc : c.O = ⊥) (u : ℤ_[ℓ]) (hu : u ≠ 1) :
    Function.Surjective fun m : QO ℓ c.O => (algebraMap ℤ_[ℓ] c.O u) • m - m := by
  obtain ⟨e⟩ := padicQuotientEquivBaseSelmerCoefficients c hc
  have hr : algebraMap ℤ_[ℓ] ℚ_[ℓ] (u - 1) ≠ 0 := fun h =>
    sub_ne_zero.mpr hu ((IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ]) (h.trans (map_zero _).symm))
  have hSurj := scalarSurjectiveOnFractionQuotient (Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ]).range (u - 1) hr
  intro m
  obtain ⟨x, hx⟩ := hSurj (e.symm m)
  refine ⟨e x, ?_⟩
  have h := congrArg e hx
  change e ((u - 1) • x) = e (e.symm m) at h
  rw [map_smul, e.apply_symm_apply, sub_smul, one_smul] at h
  change (algebraMap ℤ_[ℓ] c.O u) • e x - e x = m
  rw [IsScalarTower.algebraMap_smul]
  exact h

#print axioms padicQuotientEquivBaseSelmerCoefficients
#print axioms residualEmbedsInBaseSelmerCoefficients
#print axioms scalarActionDifferenceSurjective

end K124
