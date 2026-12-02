import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-! The prime-conductor cyclotomic algebra over the integers. -/

set_option linter.unnecessarySeqFocus false

namespace K124

open NumberField Polynomial

noncomputable section

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K]
variable [IsCyclotomicExtension {ℓ} ℚ K] {ζ : K}

/-- Over the integers, adjoining a root of the prime cyclotomic polynomial
gives the ring of integers of the cyclotomic field. -/
def integerCyclotomicAlgebraEquiv (hζ : IsPrimitiveRoot ζ ℓ) :
    AdjoinRoot (cyclotomic ℓ ℤ) ≃ₐ[ℤ] 𝓞 K := by
  letI : IsCyclotomicExtension {ℓ ^ (1 : ℕ)} ℚ K := by
    simpa only [pow_one] using (inferInstance : IsCyclotomicExtension {ℓ} ℚ K)
  have hζ' : IsPrimitiveRoot ζ (ℓ ^ (1 : ℕ)) := by simpa only [pow_one] using hζ
  let B := hζ'.integralPowerBasisOfPrimePow
  have hMin : minpoly ℤ B.gen = cyclotomic ℓ ℤ := by
    change minpoly ℤ hζ'.integralPowerBasisOfPrimePow.gen = _
    rw [hζ'.integralPowerBasisOfPrimePow_gen]
    have hMap := minpoly.algebraMap_eq (A := ℤ) (B := 𝓞 K) (B' := K)
      RingOfIntegers.coe_injective hζ'.toInteger
    rw [← hMap]
    change minpoly ℤ ζ = cyclotomic ℓ ℤ
    exact (cyclotomic_eq_minpoly hζ (Fact.out : ℓ.Prime).pos).symm
  refine AdjoinRoot.equiv' (cyclotomic ℓ ℤ) B ?_ ?_
  · rw [hMin, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  · rw [← hMin]
    exact minpoly.aeval ℤ B.gen

theorem integerCyclotomicAlgebraEquiv_root (hζ : IsPrimitiveRoot ζ ℓ) :
    ((integerCyclotomicAlgebraEquiv ℓ hζ (AdjoinRoot.root (cyclotomic ℓ ℤ)) : 𝓞 K) : K) = ζ := by
  simp only [integerCyclotomicAlgebraEquiv, AdjoinRoot.equiv'_apply, AdjoinRoot.liftAlgHom_root,
    IsPrimitiveRoot.integralPowerBasisOfPrimePow_gen]
  rfl

#print axioms integerCyclotomicAlgebraEquiv
#print axioms integerCyclotomicAlgebraEquiv_root

end

end K124
