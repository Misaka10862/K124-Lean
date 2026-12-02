import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Development.AutomorphicArithmetic.AutomorphicVarieties.HeightAndVanishing.DirichletPrimeToLPartMulLPowerPart

noncomputable section

namespace K124
open NumberField Formalism.ConjugateSelfDual UpperTheory.V.HV

/-- All non-spectral auxiliary data in the odd-prime arithmetic input are
available uniformly, including the bottom integral coefficient ring. -/
theorem existsAuxiliaryDataAtPrime (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ c : Coef ℓ, c.O = ⊥ ∧ Nonempty (Qbar ℓ ≃+* ℂ) ∧
      ∃ C : IntermediateField ℚ (AlgebraicClosure ℚ),
        NumberField C ∧ IsCyclotomicExtension {ℓ} ℚ C ∧ Normal ℚ C := by
  have hinj : Function.Injective (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) := by
    rw [IsScalarTower.algebraMap_eq ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)]
    exact (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective.comp (IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ])
  let e := (Algebra.botEquivOfInjective hinj).symm
  let c : Coef ℓ := ⟨⊥, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e,
    Module.Finite.equiv e.toLinearEquiv⟩
  refine ⟨c, rfl, GlobalTheory.nonempty_padicAlgCl_ringEquiv_complex ℓ, ?_⟩
  let Ω := AlgebraicClosure ℚ
  let : Algebra.IsIntegral ℚ Ω := by
    change Algebra.IsIntegral ℚ (AlgebraicClosure ℚ)
    apply Algebra.isAlgebraic_iff_isIntegral.mp
    exact AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot (S := {ℓ}) Ω Ω
    (Set.mem_singleton ℓ) (Fact.out : ℓ.Prime).ne_zero
  let C : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ {ζ}
  let hcyc : IsCyclotomicExtension {ℓ} ℚ C := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  let hG : IsGalois ℚ C := IsCyclotomicExtension.isGalois {ℓ} ℚ C
  exact ⟨C, IsCyclotomicExtension.numberField {ℓ} ℚ C, hcyc, inferInstance⟩

#print axioms existsAuxiliaryDataAtPrime
end K124
