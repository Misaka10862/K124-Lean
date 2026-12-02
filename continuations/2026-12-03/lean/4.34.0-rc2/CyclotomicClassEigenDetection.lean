import SmallPrimeEtaleBrauerEndpoint
import CyclotomicPicardIdealAction

open CategoryTheory AlgebraicGeometry Stacks.Kummer Stacks.EtaleCohomology NumberField
noncomputable section
namespace K124

local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)
  (hBr : ∀ z : (multiplicativeSheaf.{0,0} (integralRootCover p)).H 2, p • z = 0 → z = 0)

def etale63ClassDetector :
    integerEtaleH2Twist63 p →+ NsmulQuotient p (Additive (ClassGroup (𝓞 K))) :=
  (integralRootCoverPicardModEquiv p hζ).toAddMonoidHom.comp
    ((canonicalKummerPicardEquiv _ (Fact.out : p.Prime).ne_zero (primeCover_isUnit_in_sections p) hBr).toAddMonoidHom.comp
      (integerTate63RestrictionToKummer p))

theorem etale63ClassDetector_injective : Function.Injective (etale63ClassDetector p hζ hBr) :=
  (integralRootCoverPicardModEquiv p hζ).injective.comp
    ((canonicalKummerPicardEquiv _ (Fact.out : p.Prime).ne_zero (primeCover_isUnit_in_sections p) hBr).injective.comp
      (integerTate63RestrictionToKummer_injective p))

/-- For each actual field automorphism the detected ideal class belongs to the
minus-62 eigenspace for the cyclotomic character. -/
theorem etale63ClassDetector_eigen (σ : Gal(K/ℚ)) (x : integerEtaleH2Twist63 p) :
    let u := IsCyclotomicExtension.Rat.galEquivZMod p K σ
    nsmulQuotientMap p (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv)).toMonoidHom.toAdditive
      (etale63ClassDetector p hζ hBr x) =
    (((u⁻¹)^62 : (ZMod p)ˣ) : ZMod p).val • etale63ClassDetector p hζ hBr x := by
  let u := IsCyclotomicExtension.Rat.galEquivZMod p K σ
  let d := (primeCyclotomicDeck p u).hom
  let y := integerTate63RestrictionToKummer p x
  let e := canonicalKummerPicardEquiv _ (Fact.out : p.Prime).ne_zero (primeCover_isUnit_in_sections p) hBr
  let B := integralRootCoverPicardModEquiv p hζ
  have hc : nsmulQuotientMap p (Stacks.Picard.schemePullbackClassHom d) (e y) =
      (((u⁻¹)^62 : (ZMod p)ˣ) : ZMod p).val • e y := by
    have hn := canonicalKummerPicardEquiv_naturality d (Fact.out : p.Prime).ne_zero
      (primeCover_isUnit_in_sections p) hBr hBr y
    exact hn.symm.trans ((congrArg e (integerTate63RestrictionToKummer_standardEigen p u x)).trans
      (map_nsmul e _ y))
  exact (integralRootCoverPicardModEquiv_deck p hζ σ (e y)).symm.trans
    ((congrArg B hc).trans (map_nsmul B _ (e y)))

include hζ hBr in
theorem etale63_zero_of_classEigen_zero
    (hclass : ∀ z : NsmulQuotient p (Additive (ClassGroup (𝓞 K))),
      (∀ σ : Gal(K/ℚ), nsmulQuotientMap p
        (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv)).toMonoidHom.toAdditive z =
        (((((IsCyclotomicExtension.Rat.galEquivZMod p K σ)⁻¹)^62 : (ZMod p)ˣ) : ZMod p).val) • z) → z = 0) :
    Subsingleton (integerEtaleH2Twist63 p) := by
  apply subsingleton_of_forall_eq 0
  intro x
  apply etale63ClassDetector_injective p hζ hBr
  rw [map_zero]
  exact hclass _ fun σ => etale63ClassDetector_eigen p hζ hBr σ x

#print axioms etale63ClassDetector_injective
#print axioms etale63ClassDetector_eigen
#print axioms etale63_zero_of_classEigen_zero
end K124
