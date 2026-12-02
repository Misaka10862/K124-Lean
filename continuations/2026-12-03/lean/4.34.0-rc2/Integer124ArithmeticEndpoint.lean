import CyclotomicClassEigenDetection
import IntegerK124EtaleEndpoint
import RegularTateBrauerReduction

open CategoryTheory AlgebraicGeometry Stacks.Kummer NumberField
noncomputable section
namespace K124

local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

/-- The remaining large-prime class condition, spelled entirely in terms of the
canonical cyclotomic field and the actual action by extension of integral ideals. -/
def canonicalClassWeight63Vanishes (p : ℕ) [Fact p.Prime] : Prop :=
  let K := CyclotomicField p ℚ
  letI : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  letI : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  ∀ z : NsmulQuotient p (Additive (ClassGroup (𝓞 K))),
    (∀ σ : Gal(K/ℚ), nsmulQuotientMap p
      (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv)).toMonoidHom.toAdditive z =
      (((((IsCyclotomicExtension.Rat.galEquivZMod p K σ)⁻¹)^62 : (ZMod p)ˣ) : ZMod p).val) • z) → z = 0

/-- A route through the actual Kummer sheaf and ordinary cyclotomic ideal
classes. No comparison with restricted-group cohomology occurs as a premise.
The remaining inputs are explicitly displayed. -/
theorem integerK124Subsingleton_of_brauer_and_high_irregular_classes
    (hfg : AddGroup.FG IntegerK124)
    (hTwo : ∀ x : IntegerK124, (2 : ℕ) • x = 0 → x = 0)
    (comp : ∀ p : ℕ, [Fact p.Prime] → 2 < p → NsmulQuotient p IntegerK124 →+ integerEtaleH2Twist63 p)
    (hinj : ∀ (p : ℕ) [Fact p.Prime] (hp : 2 < p), Function.Injective (comp p hp))
    (hBr : ∀ (p : ℕ) [Fact p.Prime], 2 < p →
      ∀ z : (multiplicativeSheaf.{0,0} (integralRootCover p)).H 2, p • z = 0 → z = 0)
    (hClass : ∀ (p : ℕ) [Fact p.Prime], 100 ≤ p → ¬ IsRegularPrime p → canonicalClassWeight63Vanishes p) :
    Subsingleton IntegerK124 := by
  apply integerK124SubsingletonOfEtaleComparisonsWithoutRationalVanishing hfg hTwo comp hinj
  intro p hp hodd
  by_cases hsmall : p < 100
  · exact etaleH2Twist63_below100_of_noCoverBrauer p hodd hsmall (hBr p hodd)
  let K := CyclotomicField p ℚ
  letI : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  letI : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  apply etale63_zero_of_classEigen_zero p hζ (hBr p hodd)
  by_cases hr : IsRegularPrime p
  · have := cyclotomicResidueQuotientSubsingletonOfRegularPrime p K hr
    exact fun z _ => Subsingleton.elim z 0
  · exact hClass p (Nat.le_of_not_gt hsmall) hr

#print axioms integerK124Subsingleton_of_brauer_and_high_irregular_classes
end K124
