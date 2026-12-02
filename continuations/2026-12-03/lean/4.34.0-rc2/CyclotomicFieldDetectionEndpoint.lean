import CyclotomicCoverGenericInjection

open CategoryTheory AlgebraicGeometry Stacks.Kummer NumberField IsDedekindDomain
noncomputable section
namespace K124

local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

def etale63ToCyclotomicFieldBrauer (p : ℕ) [Fact p.Prime] :
    integerEtaleH2Twist63 p →+ (multiplicativeSheaf.{0,0} (Spec (.of (CyclotomicField p ℚ)))).H 2 :=
  (etaleBrauerPullback (canonicalNumberFieldPoint p)).comp (etale63ToCoverBrauer p)

theorem etale63ToCyclotomicFieldBrauer_injective_below100 (p : ℕ) [Fact p.Prime]
    (hp : 2 < p) (hlt : p < 100) : Function.Injective (etale63ToCyclotomicFieldBrauer p) :=
  (cyclotomicCover_generic_Brauer_injective p hp).comp (etale63ToCoverBrauer_injective_below100 p hp hlt)

theorem etale63ToCyclotomicFieldBrauer_locally_zero_away (p : ℕ) [Fact p.Prime]
    (v : HeightOneSpectrum (𝓞 (CyclotomicField p ℚ))) (hv : (p : 𝓞 (CyclotomicField p ℚ)) ∉ v.asIdeal)
    (x : integerEtaleH2Twist63 p) :
    etaleBrauerPullback (Spec.map (CommRingCat.ofHom
      (algebraMap (CyclotomicField p ℚ) (v.adicCompletion (CyclotomicField p ℚ)))))
      (etale63ToCyclotomicFieldBrauer p x) = 0 := by
  let K := CyclotomicField p ℚ
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  exact genericBrauer_localizes_zero_away p (IsCyclotomicExtension.zeta_spec p ℚ K) v hv
    (etale63ToCoverBrauer p x) (etale63ToCoverBrauer_p_torsion p x)

theorem etale63ToCyclotomicFieldBrauer_p_torsion (p : ℕ) [Fact p.Prime] (x : integerEtaleH2Twist63 p) :
    p • etale63ToCyclotomicFieldBrauer p x = 0 := by
  change p • etaleBrauerPullback _ (etale63ToCoverBrauer p x) = 0
  rw [← map_nsmul, etale63ToCoverBrauer_p_torsion, map_zero]

theorem integerK124Subsingleton_of_field_detection_and_high_irregular_classes
    (hfg : AddGroup.FG IntegerK124)
    (hTwo : ∀ x : IntegerK124, (2 : ℕ) • x = 0 → x = 0)
    (comp : ∀ p : ℕ, [Fact p.Prime] → 2 < p → NsmulQuotient p IntegerK124 →+ integerEtaleH2Twist63 p)
    (hinj : ∀ (p : ℕ) [Fact p.Prime] (hp : 2 < p), Function.Injective (comp p hp))
    (hfield : ∀ (p : ℕ) [Fact p.Prime], 2 < p → fieldEtaleBrauerDetectedAway p)
    (hClass : ∀ (p : ℕ) [Fact p.Prime], 100 ≤ p → ¬ IsRegularPrime p → canonicalClassWeight63Vanishes p) :
    Subsingleton IntegerK124 :=
  integerK124Subsingleton_of_etale_local_global_and_classes hfg hTwo comp hinj
    (fun p _ hp => cyclotomicCover_generic_torsion_detected p hp) hfield hClass

#print axioms etale63ToCyclotomicFieldBrauer_injective_below100
#print axioms etale63ToCyclotomicFieldBrauer_locally_zero_away
#print axioms etale63ToCyclotomicFieldBrauer_p_torsion
#print axioms integerK124Subsingleton_of_field_detection_and_high_irregular_classes
end K124
