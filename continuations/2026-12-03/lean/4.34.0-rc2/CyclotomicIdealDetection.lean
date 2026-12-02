import AffinePicardClassGroup
import CyclotomicPicardDetection
import CyclotomicLocalizedClassGroup
import CyclotomicIntegerCoverSplit
import NsmulQuotientInjection

open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace K124

local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

/-- The Picard group of the cyclotomic cover is the ordinary class group of
the cyclotomic integer ring. Inverting the conductor preserves this class group. -/
def integralRootCoverPicardClassGroup (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {ℓ} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) :
    Stacks.Picard.ofScheme (integralRootCover ℓ) ≃+ Additive (ClassGroup (𝓞 K)) := by
  let A := AdjoinRoot (Polynomial.cyclotomic ℓ (Localization.Away (ℓ : ℤ)))
  let B := Localization.Away (ℓ : 𝓞 K)
  letI : IsDomain A := primeIntegerCyclotomicCover_isDomain ℓ
  letI : IsDedekindDomain B := cyclotomicLocalization_isDedekindDomain ℓ K
  let e := primeCyclotomicAlgebraLocalizedEquiv ℓ hζ
  exact (affineRingPicardEquiv (.of A)).symm.trans <|
    (ClassGroup.equivPic A).toAdditive.symm.trans <|
      (ClassGroup.mulEquiv e).toAdditive.trans (cyclotomicClassGroupAwayEquiv ℓ K hζ).toAdditive.symm

def integralRootCoverPicardModEquiv (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {ℓ} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) :
    NsmulQuotient ℓ (Stacks.Picard.ofScheme (integralRootCover ℓ)) ≃+
      NsmulQuotient ℓ (Additive (ClassGroup (𝓞 K))) := by
  let e := integralRootCoverPicardClassGroup ℓ hζ
  exact QuotientAddGroup.congr _ _ e (e.map_range_nsmulAddMonoidHom ℓ)

/-- Inject the original degree-two arithmetic cohomology into the ordinary
cyclotomic ideal class group modulo the coefficient prime. The only extra
arithmetic premise here concerns Brauer torsion on the cover. -/
def integerTate63ToIdealClasses (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {ℓ} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ)
    (hBr : ∀ x : (etaleUnitsSheaf (integralRootCover ℓ)).H 2, ℓ • x = 0 → x = 0) :
    integerEtaleH2Twist63 ℓ →+ NsmulQuotient ℓ (Additive (ClassGroup (𝓞 K))) :=
  (integralRootCoverPicardModEquiv ℓ hζ).toAddMonoidHom.comp (integerTate63ToPicardQuotient ℓ hBr)

theorem integerTate63ToIdealClasses_injective (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {ℓ} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ)
    (hBr : ∀ x : (etaleUnitsSheaf (integralRootCover ℓ)).H 2, ℓ • x = 0 → x = 0) :
    Function.Injective (integerTate63ToIdealClasses ℓ hζ hBr) :=
  (integralRootCoverPicardModEquiv ℓ hζ).injective.comp (integerTate63ToPicardQuotient_injective ℓ hBr)

#print axioms integralRootCoverPicardClassGroup
#print axioms integerTate63ToIdealClasses_injective
end K124
