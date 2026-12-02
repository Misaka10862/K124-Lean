import CyclotomicGenericFieldPoint
import ArithmeticGenericBrauerInjection
import K124RootCoverPlaces

open CategoryTheory AlgebraicGeometry Stacks.Kummer Stacks.EtaleCohomology NumberField IsDedekindDomain
noncomputable section
namespace K124

local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

private theorem cyclotomicCover_heightOne (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    Nonempty (HeightOneSpectrum (PrimeInvertedPlaces.coverRing p)) := by
  classical
  let K := CyclotomicField p ℚ
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  let P := Ideal.span ({2} : Set ℤ)
  have : P.IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  let Q := Classical.choice (Ideal.nonempty_primesOver (S := 𝓞 K) P)
  let v : HeightOneSpectrum (𝓞 K) := ⟨Q.1,Q.2.1,Ideal.ne_bot_of_mem_primesOver (by norm_num [P]) Q.2⟩
  have hvoff : (p : 𝓞 K) ∉ v.asIdeal := by
    intro h
    have hm : (p : ℤ) ∈ Ideal.under ℤ Q.1 := by
      change (algebraMap ℤ (𝓞 K)) (p : ℤ) ∈ Q.1
      simpa only [map_natCast] using h
    rw [← (Ideal.liesOver_iff _ _).1 Q.2.2] at hm
    have hd : (2 : ℤ) ∣ (p : ℤ) := Ideal.mem_span_singleton.mp hm
    have hn : (2 : ℕ) ∣ p := Int.natCast_dvd_natCast.mp hd
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Fact.out : p.Prime)).mp hn
    omega
  exact ⟨(PrimeInvertedPlaces.cyclotomicCoverPlaces p hζ).symm ⟨v,hvoff⟩⟩

private theorem notField_of_place {R : Type} [CommRing R] (w : HeightOneSpectrum R) : ¬ IsField R := by
  intro hfield
  apply w.ne_bot
  apply le_antisymm _ bot_le
  intro a ha
  by_cases ha0 : a = 0
  · exact ha0 ▸ (⊥ : Ideal R).zero_mem
  exfalso
  obtain ⟨u,hu⟩ := hfield.mul_inv_cancel ha0
  exact w.isPrime.ne_top (w.asIdeal.eq_top_iff_one.mpr (hu ▸ w.asIdeal.mul_mem_right u ha))

theorem cyclotomicCover_arithmeticCurve (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    IsNormal (integralRootCover p) ∧ IsLocallyNoetherian (integralRootCover p) ∧
      topologicalKrullDim (integralRootCover p) = 1 := by
  let A := PrimeInvertedPlaces.coverRing p
  let K := CyclotomicField p ℚ
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let B := Localization.Away (p : 𝓞 K)
  let e := primeCyclotomicAlgebraLocalizedEquiv p (IsCyclotomicExtension.zeta_spec p ℚ K)
  let : IsDedekindDomain B := cyclotomicLocalization_isDedekindDomain p K
  let : IsDomain A := primeIntegerCyclotomicCover_isDomain p
  let : IsNoetherianRing A := isNoetherianRing_of_surjective B A e.symm.toRingHom e.symm.surjective
  change IsNormal (Spec (.of A)) ∧ IsLocallyNoetherian (Spec (.of A)) ∧ topologicalKrullDim (PrimeSpectrum A) = 1
  refine ⟨isNormal_spec_iff.mpr (IsNormalRing.congr e.symm (IsNormalRing.of_isIntegrallyClosed B)), inferInstance, ?_⟩
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  apply eq_of_le_of_not_lt
  · rw [ringKrullDim_eq_of_ringEquiv e, ← Nat.cast_one, ← Ring.krullDimLE_iff]
    infer_instance
  · intro h
    have hzero : ringKrullDim A ≤ 0 := Order.le_of_lt_succ h
    rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at hzero
    exact notField_of_place (Classical.choice (cyclotomicCover_heightOne p hp)) Ring.KrullDimLE.isField_of_isDomain

theorem brauerPullback_eq_geometric {X Y : Scheme.{0}} (f : X ⟶ Y)
    (a : (multiplicativeSheaf.{0,0} Y).H 2) :
    etaleBrauerPullback f a =
      etaleCohomologyPullback f ((smallEtalePullbackAbIsoEtaleAbelianInverseImage f).hom.app
        (multiplicativeSheaf.{0,1} Y) ≫ multiplicativeInverseImageComparison.{0,1} f) 2 a := by
  change Sheaf.H.map (multiplicativeInverseImageComparison.{0,0} f) 2
    (etaleCohomologyRestrictionMap.{0,0,1} f _ 2 a) = _
  rw [restriction_eq_abstractPullback, Sheaf.H.map_apply, etaleCohomologyPullback_comp_mk₀]
  rfl

theorem cyclotomicCover_generic_Brauer_injective (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    Function.Injective (etaleBrauerPullback (canonicalNumberFieldPoint p)) := by
  let A := PrimeInvertedPlaces.coverRing p
  let X := Spec (.of A)
  let : IsDomain A := primeIntegerCyclotomicCover_isDomain p
  obtain ⟨hN,hL,hD⟩ := cyclotomicCover_arithmeticCurve p hp
  let : IsNormal X := hN
  let : IsLocallyNoetherian X := hL
  let K := CyclotomicField p ℚ
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  obtain ⟨e,he⟩ := numberFieldPoint_is_generic p hζ
  have hj : Function.Injective (etaleBrauerPullback (genericPointInclusion X)) := by
    intro a b hab
    apply K124.Purity.arithmeticGenericPoint_Brauer_injective X hD
    exact (brauerPullback_eq_geometric (genericPointInclusion X) a).symm.trans <|
      hab.trans (brauerPullback_eq_geometric (genericPointInclusion X) b)
  intro a b hab
  apply hj
  rw [← he, ← etaleBrauerPullback_comp, ← etaleBrauerPullback_comp]
  exact congrArg (etaleBrauerPullback (Spec.map (CommRingCat.ofHom e.toRingHom))) hab

theorem cyclotomicCover_generic_torsion_detected (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    coverBrauerGenericDetectsTorsion p := by
  intro b _ hb
  apply cyclotomicCover_generic_Brauer_injective p hp
  rw [map_zero, hb]

#print axioms cyclotomicCover_generic_Brauer_injective
#print axioms cyclotomicCover_arithmeticCurve
#print axioms cyclotomicCover_generic_torsion_detected
end K124
