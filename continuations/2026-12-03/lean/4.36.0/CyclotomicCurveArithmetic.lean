import OriginalCyclotomicFieldPoint
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.LocalProperties.IntegrallyClosed

open AlgebraicGeometry CategoryTheory IsDedekindDomain NumberField Polynomial
open scoped nonZeroDivisors
noncomputable section
namespace K124.NativeCurve
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

abbrev curveRing (p : ℕ) := AdjoinRoot (cyclotomic p (Localization.Away (p : ℤ)))

private theorem powersNZ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] :
    Submonoid.powers (p : 𝓞 K) ≤ (𝓞 K)⁰ := by
  have hp : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rintro _ ⟨n,rfl⟩
  exact pow_mem (mem_nonZeroDivisors_iff_ne_zero.mpr hp) n

theorem curveRing_dedekind (p : ℕ) [Fact p.Prime] : IsDedekindDomain (curveRing p) := by
  let K := CyclotomicField p ℚ
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let B := Localization.Away (p : 𝓞 K)
  let A := curveRing p
  let e : A ≃+* B := primeCyclotomicAlgebraLocalizedEquiv p (IsCyclotomicExtension.zeta_spec p ℚ K)
  let : Algebra (𝓞 K) A := (e.symm.toRingHom.comp (algebraMap (𝓞 K) B)).toAlgebra
  let t : B ≃ₐ[𝓞 K] A := { e.symm with commutes' := fun _ => rfl }
  let : IsLocalization (Submonoid.powers (p : 𝓞 K)) A := IsLocalization.isLocalization_of_algEquiv _ t
  let : IsDomain B := IsLocalization.isDomain_localization (powersNZ p K)
  let : IsDomain A := Function.Injective.isDomain e e.injective
  exact IsLocalization.isDedekindDomain (𝓞 K) (powersNZ p K) A

private theorem twoPlace (p : ℕ) [Fact p.Prime] (hp : 2 < p) (K : Type) [Field K] [NumberField K] :
    ∃ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∉ v.asIdeal ∧ (2 : 𝓞 K) ∈ v.asIdeal := by
  let P := Ideal.span ({2} : Set ℤ)
  have : P.IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  let Q := Classical.choice (Ideal.nonempty_primesOver (S := 𝓞 K) P)
  let v : HeightOneSpectrum (𝓞 K) := ⟨Q.1,Q.2.1,Ideal.ne_bot_of_mem_primesOver (by norm_num [P]) Q.2⟩
  have he := (Ideal.liesOver_iff _ _).1 Q.2.2
  refine ⟨v, ?_, ?_⟩
  · intro h
    have hm : (p : ℤ) ∈ Ideal.under ℤ Q.1 := by
      change (algebraMap ℤ (𝓞 K)) (p : ℤ) ∈ Q.1
      simpa only [map_natCast] using h
    rw [← he] at hm
    have hd : (2 : ℤ) ∣ (p : ℤ) := Ideal.mem_span_singleton.mp hm
    have hn : (2 : ℕ) ∣ p := Int.natCast_dvd_natCast.mp hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Fact.out : p.Prime)).mp hn
    omega
  · have h₂ : (2 : ℤ) ∈ Ideal.under ℤ Q.1 := he ▸ Ideal.subset_span (Set.mem_singleton _)
    change (algebraMap ℤ (𝓞 K)) 2 ∈ Q.1 at h₂
    simpa using h₂

theorem curveRing_not_field (p : ℕ) [Fact p.Prime] (hp : 2 < p) : ¬ IsField (curveRing p) := by
  let K := CyclotomicField p ℚ
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let z := IsCyclotomicExtension.zeta_spec p ℚ K
  obtain ⟨v,hv,h₂⟩ := twoPlace p hp K
  let O := v.adicCompletionIntegers K
  have hu : IsUnit (algebraMap (𝓞 K) O (p : 𝓞 K)) := (isUnit_algebraMap_iff v _).mpr hv
  let l := cyclotomicLiftToRing p z (algebraMap (𝓞 K) O) hu
  let j := cyclotomicLiftToRing p z (algebraMap (𝓞 K) K) (by
    rw [map_natCast]; exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
  have h2 : (2 : curveRing p) ≠ 0 := by
    intro h
    have t : (2 : K) = 0 := (map_ofNat j 2).symm.trans ((congrArg j h).trans (map_zero j))
    exact (by norm_num : (2 : K) ≠ 0) t
  intro hF
  have u : IsUnit (2 : curveRing p) := isUnit_iff_exists_inv.mpr (hF.mul_inv_cancel h2)
  have htwoMap : l (2 : curveRing p) = algebraMap (𝓞 K) O 2 :=
    (map_ofNat l 2).trans (map_ofNat (algebraMap (𝓞 K) O) 2).symm
  have vunit := (congrArg IsUnit htwoMap).mp (u.map l)
  exact ((isUnit_algebraMap_iff v _).mp vunit) h₂

theorem arithmeticCurve (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    IsLocallyNoetherian (integralRootCover p) ∧ topologicalKrullDim (integralRootCover p) = 1 := by
  let A := curveRing p
  let : IsDedekindDomain A := curveRing_dedekind p
  change IsLocallyNoetherian (Spec (.of A)) ∧ topologicalKrullDim (PrimeSpectrum A) = 1
  refine ⟨inferInstance, ?_⟩
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  apply eq_of_le_of_not_lt
  · rw [← Nat.cast_one, ← Ring.krullDimLE_iff]; infer_instance
  · intro h
    have hzero : ringKrullDim A ≤ 0 := Order.le_of_lt_succ h
    rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at hzero
    exact curveRing_not_field p hp Ring.KrullDimLE.isField_of_isDomain

theorem curve_stalk_normal (p : ℕ) [Fact p.Prime] (x : integralRootCover p) :
    ∃ _ : IsDomain ((integralRootCover p).presheaf.stalk x), IsIntegrallyClosed ((integralRootCover p).presheaf.stalk x) := by
  let A := curveRing p
  let : IsDedekindDomain A := curveRing_dedekind p
  let e := (Spec.stalkIso (.of A) x).commRingCatIsoToRingEquiv
  let : IsDomain ((integralRootCover p).presheaf.stalk x) := Function.Injective.isDomain e e.injective
  exact ⟨inferInstance, IsIntegrallyClosed.of_equiv e.symm⟩

#print axioms curveRing_dedekind
#print axioms curveRing_not_field
#print axioms arithmeticCurve
#print axioms curve_stalk_normal
end K124.NativeCurve
