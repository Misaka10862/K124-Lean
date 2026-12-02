import CyclotomicValuedBrauerRestriction

open CategoryTheory AlgebraicGeometry Stacks.Kummer NumberField IsDedekindDomain
noncomputable section
namespace K124

local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

/-- The canonical projection to the cyclotomic number field from the chosen
ring presentation of the integral cover, expressed contravariantly on Spec. -/
def canonicalNumberFieldPoint (p : ℕ) [Fact p.Prime] : Spec (.of (CyclotomicField p ℚ)) ⟶ integralRootCover p := by
  let K := CyclotomicField p ℚ
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  exact numberFieldPointOnRootCover p (IsCyclotomicExtension.zeta_spec p ℚ K)

/-- Detection by the actual finite completions away from p on the field étale
p-torsion, in the same model and compiler as the Kummer sequence. -/
def fieldEtaleBrauerDetectedAway (p : ℕ) [Fact p.Prime] : Prop :=
  let K := CyclotomicField p ℚ
  ∀ b : (multiplicativeSheaf.{0,0} (Spec (.of K))).H 2, p • b = 0 →
    (∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∉ v.asIdeal →
      etaleBrauerPullback (Spec.map (CommRingCat.ofHom (algebraMap K (v.adicCompletion K)))) b = 0) →
    b = 0

def coverBrauerGenericDetectsTorsion (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ b : (multiplicativeSheaf.{0,0} (integralRootCover p)).H 2, p • b = 0 →
    etaleBrauerPullback (canonicalNumberFieldPoint p) b = 0 → b = 0

theorem coverBrauer_p_torsion_zero_of_local_global (p : ℕ) [Fact p.Prime]
    (hgen : coverBrauerGenericDetectsTorsion p) (hfield : fieldEtaleBrauerDetectedAway p)
    (b : (multiplicativeSheaf.{0,0} (integralRootCover p)).H 2) (hb : p • b = 0) : b = 0 := by
  let K := CyclotomicField p ℚ
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  apply hgen b hb
  apply hfield
  · rw [← map_nsmul, hb, map_zero]
  · intro v hv
    exact genericBrauer_localizes_zero_away p hζ v hv b hb

theorem integerK124Subsingleton_of_etale_local_global_and_classes
    (hfg : AddGroup.FG IntegerK124)
    (hTwo : ∀ x : IntegerK124, (2 : ℕ) • x = 0 → x = 0)
    (comp : ∀ p : ℕ, [Fact p.Prime] → 2 < p → NsmulQuotient p IntegerK124 →+ integerEtaleH2Twist63 p)
    (hinj : ∀ (p : ℕ) [Fact p.Prime] (hp : 2 < p), Function.Injective (comp p hp))
    (hgen : ∀ (p : ℕ) [Fact p.Prime], 2 < p → coverBrauerGenericDetectsTorsion p)
    (hfield : ∀ (p : ℕ) [Fact p.Prime], 2 < p → fieldEtaleBrauerDetectedAway p)
    (hClass : ∀ (p : ℕ) [Fact p.Prime], 100 ≤ p → ¬ IsRegularPrime p → canonicalClassWeight63Vanishes p) :
    Subsingleton IntegerK124 :=
  integerK124Subsingleton_of_brauer_and_high_irregular_classes hfg hTwo comp hinj
    (fun p _ hp => coverBrauer_p_torsion_zero_of_local_global p (hgen p hp) (hfield p hp)) hClass

#print axioms coverBrauer_p_torsion_zero_of_local_global
#print axioms integerK124Subsingleton_of_etale_local_global_and_classes
end K124
