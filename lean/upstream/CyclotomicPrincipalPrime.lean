import GroundTheory.GlobalFields.ClassFieldConsequences.HilbertClassField
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

namespace K124

open NumberField IsDedekindDomain GroundTheory.Global
open scoped nonZeroDivisors

section

variable (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [NumberField K]
  [IsCyclotomicExtension {ℓ} ℚ K]

/-- Every prime of the prime-conductor cyclotomic field which contains
the coefficient prime is principal. -/
theorem cyclotomicPrimeAbovePrincipal
    (P : HeightOneSpectrum (𝓞 K)) (hP : (ℓ : 𝓞 K) ∈ P.asIdeal) :
    Submodule.IsPrincipal P.asIdeal := by
  have : P.asIdeal.IsPrime := P.isPrime
  let p : Ideal ℤ := Ideal.span {((ℓ : ℕ) : ℤ)}
  have hp : p.IsMaximal := Int.ideal_span_isMaximal_of_prime ℓ
  have : P.asIdeal.LiesOver p := by
    rw [Ideal.liesOver_iff]
    apply hp.eq_of_le Ideal.IsPrime.ne_top'
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact hP
  have : IsCyclotomicExtension {ℓ ^ (0 + 1)} ℚ K := by
    simpa only [zero_add, pow_one] using (inferInstance : IsCyclotomicExtension {ℓ} ℚ K)
  rw [IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver ℓ 0 K
    (IsCyclotomicExtension.zeta_spec (ℓ ^ (0 + 1)) ℚ K) P.asIdeal]
  infer_instance

/-- The prime above the conductor has trivial Frobenius in the Hilbert
class field. This is the split local condition used in Selmer descent. -/
theorem cyclotomicPrimeHilbertFrob_eq_one
    (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (v : HeightOneSpectrum (𝓞 K)) (hv : (ℓ : 𝓞 K) ∈ v.asIdeal)
    (w : HeightOneSpectrum (𝓞 (hilbertClassField K Ω))) [w.asIdeal.LiesOver v.asIdeal] :
    arithFrobAt (𝓞 K) (hilbertClassField K Ω ≃ₐ[K] hilbertClassField K Ω) w.asIdeal = 1 := by
  rw [← hilbertClassFieldArtinEquiv_mk0 K Ω v w,
    (ClassGroup.mk0_eq_one_iff _).mpr (cyclotomicPrimeAbovePrincipal ℓ K v hv), map_one]

end

#print axioms cyclotomicPrimeAbovePrincipal
#print axioms cyclotomicPrimeHilbertFrob_eq_one

end K124
