import CyclotomicCoverTensorPowers
import CyclotomicTateRestriction
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Picard.MultiplicativeFirstCohomology

noncomputable section
namespace K124
open CategoryTheory AlgebraicGeometry Opposite
open Stacks.EtaleCohomology
open scoped MonoidalCategory
private abbrev moduleUnderlying (ℓ : ℕ) :=
  forget₂ (ModuleCat.{0} (ZMod ℓ)) AddCommGrpCat.{0} ⋙ AddCommGrpCat.uliftFunctor.{1,0}

section
variable {X Y : Scheme.{0}} (f : Y ⟶ X) [Etale f] (ℓ : ℕ)
private abbrev resSite := (Scheme.Etale.smallEtaleCompose f).op

private def rootsPresheafRestrictIso :
    resSite f ⋙ etaleRootsPresheaf X ℓ ≅ etaleRootsPresheaf Y ℓ :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

/-- A change of the base étale scheme retains the global section rings and
their restriction maps. This extends to every pointwise tensor power. -/
private def tatePresheafRestrictIso (k : ℕ) :
    resSite f ⋙ etaleTatePresheaf X ℓ k ≅ etaleTatePresheaf Y ℓ k := by
  induction k with
  | zero => exact NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)
  | succ k ih =>
    let b : resSite f ⋙ (etaleTatePresheaf X ℓ k ⊗ etaleRootsPresheaf X ℓ) ≅
        (resSite f ⋙ etaleTatePresheaf X ℓ k) ⊗ (resSite f ⋙ etaleRootsPresheaf X ℓ) :=
      NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp)
    exact b ≪≫ (ih ⊗ᵢ rootsPresheafRestrictIso f ℓ)

/-- Actual inverse image along an étale map commutes with the project's
construction by sheafification of pointwise tensor powers. -/
def etalePullbackTateSheafIso (k : ℕ) :
    (smallEtalePullbackAb f).obj (etaleTateSheaf X ℓ k) ≅ etaleTateSheaf Y ℓ k := by
  let G := Scheme.Etale.smallEtaleCompose f
  let U := moduleUnderlying ℓ
  let P := etaleTatePresheaf X ℓ k
  let iso := (smallEtaleAdjunctionAb f).leftAdjointUniq (etaleRestrictionAbelianDirectImageAdj.{0,0} f)
  let e := G.pushforwardContinuousSheafificationCompatibility AddCommGrpCat.{1}
    Y.smallEtaleTopology X.smallEtaleTopology
  exact iso.app _ ≪≫ (e.app (P ⋙ U)).symm ≪≫
    (presheafToSheaf Y.smallEtaleTopology AddCommGrpCat.{1}).mapIso
      ((Functor.associator G.op P U).symm ≪≫ Functor.isoWhiskerRight (tatePresheafRestrictIso f ℓ k) U)
end

/-- The coefficient in the actual trace restriction target is constant. -/
def integerCyclotomicPullbackConstantTate (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) :
    (smallEtalePullbackAb (integerCyclotomicProjection ℓ)).obj (etaleTateSheaf (integerPrimeInvertedSpec ℓ) ℓ k) ≅
    etaleConstantSheaf (integralRootCover ℓ) (ZMod ℓ) :=
  etalePullbackTateSheafIso (integerCyclotomicProjection ℓ) ℓ k ≪≫ (primeCoverConstantIsoTate ℓ k).symm

/-- After restriction the degree-63 twist can be compared with the
ordinary Kummer coefficients over the actual cover. -/
def integerCyclotomicPullbackTateIsoKummer (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) :
    (smallEtalePullbackAb (integerCyclotomicProjection ℓ)).obj (etaleTateSheaf (integerPrimeInvertedSpec ℓ) ℓ k) ≅
    Stacks.Kummer.rootsOfUnitySheaf.{0,0} (integralRootCover ℓ) ℓ :=
  integerCyclotomicPullbackConstantTate ℓ k ≪≫ primeCoverConstantIsoKummerRoots ℓ

local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

/-- Inject the actual base H² with weight 63 into the usual Kummer H² on
the cyclotomic cover. Further control is needed on the image upstairs. -/
def integerTate63RestrictionToKummer (ℓ : ℕ) [Fact ℓ.Prime] :
    integerEtaleH2Twist63 ℓ →+ Sheaf.H.{1} (Stacks.Kummer.rootsOfUnitySheaf.{0,0} (integralRootCover ℓ) ℓ) 2 :=
  (AlgebraicGeometry.SmallEtale.extPostcompIsoAddEquiv
    (integerCyclotomicPullbackTateIsoKummer ℓ 63) 2).toAddMonoidHom.comp
      (etaleCohomologyPullback (integerCyclotomicProjection ℓ) (𝟙 _) 2)

theorem integerTate63RestrictionToKummer_injective (ℓ : ℕ) [Fact ℓ.Prime] :
    Function.Injective (integerTate63RestrictionToKummer ℓ) :=
  (AlgebraicGeometry.SmallEtale.extPostcompIsoAddEquiv
    (integerCyclotomicPullbackTateIsoKummer ℓ 63) 2).injective.comp
      (integerEtaleH2Twist63_cyclotomicRestriction_injective ℓ)

#print axioms etalePullbackTateSheafIso
#print axioms integerCyclotomicPullbackConstantTate
#print axioms integerTate63RestrictionToKummer_injective
end K124
end
