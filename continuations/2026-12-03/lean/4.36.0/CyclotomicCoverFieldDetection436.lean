import UnitPullbackCompositionData
import IteratedRestrictionKernel
import OriginalCyclotomicFieldPoint

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Stacks.Kummer Stacks.EtaleCohomology
open NumberField IsDedekindDomain
noncomputable section
namespace K124
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

private theorem pull_as_normalized {X Y : Scheme.{0}} (f : X ⟶ Y)
    (z : (multiplicativeSheaf.{0,0} Y).H 2) :
    etaleBrauerPullback f z = PullbackLift.normalized (etaleAbelianInverseImage.{0,0} f)
      (Native436.pullBigInt f) (multiplicativeInverseImageComparison f) z :=
  Native436.bigCoeffPull_apply f (multiplicativeInverseImageComparison f) 2 z

/-- Vanishing after the actual two successive scheme pullbacks is equivalent to
vanishing after the composite. -/
theorem etaleBrauerPullback_comp_zero_iff {X Y Z : Scheme.{0}} (a : Y ⟶ X) (b : Z ⟶ Y)
    (x : (multiplicativeSheaf.{0,0} X).H 2) :
    etaleBrauerPullback b (etaleBrauerPullback a x) = 0 ↔ etaleBrauerPullback (b ≫ a) x = 0 := by
  let P := etaleAbelianInverseImage.{0,0} a
  let Q := etaleAbelianInverseImage.{0,0} b
  let T := etaleAbelianInverseImage.{0,0} (b ≫ a)
  let f := multiplicativeInverseImageComparison a
  let g := multiplicativeInverseImageComparison b
  let k := multiplicativeInverseImageComparison (b ≫ a)
  let e := (etaleAbelianInverseImageCompIso' b a (b ≫ a) rfl).symm
  have i₁ := PullbackLift.iterated_normalized_zero_iff P Q
    (Native436.pullBigInt a) (Native436.pullBigInt b) f g x
  have i₂ := PullbackLift.zero_iff_of_functor_iso e (Q.map f ≫ g) k
    (multiplicativeInverseImageComparison_comp a b (b ≫ a) rfl) x
  have i₃ := PullbackLift.normalized_zero_iff (Native436.pullBigInt (b ≫ a)) (x.mapExactFunctor T) k
  simp only [pull_as_normalized]
  exact i₁.trans (i₂.trans i₃.symm)

/-- The only local input needed to kill a genuine Brauer class at the generic
point of the integral root cover is its restriction to the valuation *rings*.
The global field detection theorem has been discharged. -/
theorem cover_generic_zero_of_integer_pullbacks (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (x : (multiplicativeSheaf.{0,0} (integralRootCover p)).H 2)
    (h : let K := CyclotomicField p ℚ
      letI : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
      letI : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
      ∀ (v : HeightOneSpectrum (𝓞 K)) (hv : (p : 𝓞 K) ∉ v.asIdeal),
        etaleBrauerPullback (valuationIntegersPointOnRootCover p
          (IsCyclotomicExtension.zeta_spec p ℚ K) v hv) x = 0) :
    etaleBrauerPullback (canonicalNumberFieldPoint p) x = 0 := by
  let K := CyclotomicField p ℚ
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let hz := IsCyclotomicExtension.zeta_spec p ℚ K
  apply Native436.cyclotomicStacksH2_detected_by_completions K p hp
  intro v hv
  let i := Spec.map (CommRingCat.ofHom (algebraMap K (v.adicCompletion K)))
  let j := Spec.map (CommRingCat.ofHom (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)))
  change etaleBrauerPullback i (etaleBrauerPullback (numberFieldPointOnRootCover p hz) x) = 0
  apply (etaleBrauerPullback_comp_zero_iff _ _ x).mpr
  rw [valuedPlace_generic_square p hz v hv]
  apply (etaleBrauerPullback_comp_zero_iff (valuationIntegersPointOnRootCover p hz v hv) j x).mp
  rw [h v hv, map_zero]

#print axioms etaleBrauerPullback_comp_zero_iff
#print axioms cover_generic_zero_of_integer_pullbacks
end K124
