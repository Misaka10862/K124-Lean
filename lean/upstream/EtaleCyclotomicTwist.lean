import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Sites.CompatibleSheafification
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! The mod-`ℓ` Tate twist on the small étale site of the integers with `ℓ` inverted. -/

namespace K124

open AlgebraicGeometry CategoryTheory
open scoped MonoidalCategory

noncomputable section

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

local instance rootsOfUnityModule (n : ℕ) (R : Type) [CommRing R] :
    Module (ZMod n) (Additive (rootsOfUnity n R)) :=
  AddCommGroup.zmodModule fun x ↦ by
    apply Additive.toMul.injective
    apply Subtype.ext
    exact x.toMul.property

/-- The module of roots of unity and its covariant functoriality in the coefficient ring. -/
def commRingRootsOfUnity (n : ℕ) : CommRingCat.{0} ⥤ ModuleCat.{0} (ZMod n) where
  obj R := .of _ (Additive (rootsOfUnity n R))
  map f := ModuleCat.ofHom ((restrictRootsOfUnity f.hom.toMonoidHom n).toAdditive.toZModLinearMap n)
  map_id R := by
    apply ModuleCat.hom_ext
    ext x
    apply Additive.toMul.injective
    apply rootsOfUnity.coe_injective
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    ext x
    apply Additive.toMul.injective
    apply rootsOfUnity.coe_injective
    rfl

/-- The presheaf with sections given by roots of unity in the actual global section ring. -/
def etaleRootsPresheaf (X : Scheme.{0}) (n : ℕ) :
    X.Etaleᵒᵖ ⥤ ModuleCat.{0} (ZMod n) :=
  (Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ ⋙ commRingRootsOfUnity n

/-- Take the pointwise tensor power over the same `ZMod n` used on the Galois side. -/
def etaleTatePresheaf (X : Scheme.{0}) (n : ℕ) :
    ℕ → X.Etaleᵒᵖ ⥤ ModuleCat.{0} (ZMod n)
  | 0 => 𝟙_ (X.Etaleᵒᵖ ⥤ ModuleCat.{0} (ZMod n))
  | m + 1 => etaleTatePresheaf X n m ⊗ etaleRootsPresheaf X n

/-- The underlying étale abelian sheaf of the Tate twist, obtained by sheafifying the
pointwise tensor power of the roots-of-unity presheaf. -/
def etaleTateSheaf (X : Scheme.{0}) (n m : ℕ) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{1} :=
  (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{1}).obj
    (etaleTatePresheaf X n m ⋙ forget₂ (ModuleCat (ZMod n)) AddCommGrpCat.{0} ⋙
      AddCommGrpCat.uliftFunctor.{1, 0})

/-- The scheme of integers with the specified integer inverted. -/
abbrev integerPrimeInvertedSpec (ℓ : ℕ) : Scheme.{0} :=
  Spec (.of (Localization.Away (ℓ : ℤ)))

theorem isUnit_in_integerPrimeInvertedRing (ℓ : ℕ) :
    IsUnit (ℓ : Localization.Away (ℓ : ℤ)) := by
  simpa only [map_natCast] using
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (ℓ : ℤ)) (ℓ : ℤ))

local instance etaleAbelianHasExt (X : Scheme.{0}) :
    HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) := by
  have : EssentiallySmall.{1} X.Etale := inferInstance
  letI : IsGrothendieckAbelian.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall X.smallEtaleTopology AddCommGrpCat.{1}
  exact IsGrothendieckAbelian.hasExt _

/-- The actual degree-two étale cohomology group with weight 63 coefficients. -/
abbrev integerEtaleH2Twist63 (ℓ : ℕ) : Type 1 :=
  (etaleTateSheaf (integerPrimeInvertedSpec ℓ) ℓ 63).H 2

#print axioms commRingRootsOfUnity
#print axioms etaleTateSheaf
#print axioms isUnit_in_integerPrimeInvertedRing
#print axioms integerEtaleH2Twist63

end

end K124
