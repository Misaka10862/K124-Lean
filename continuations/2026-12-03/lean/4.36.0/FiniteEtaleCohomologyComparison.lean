import ValuationFiniteEtaleEquivalence436
import Nyll.EtaleCohomology.Sites.FieldFiniteEtaleBasis
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.CategoryTheory.Sites.CoverLifting

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry EtaleCohomology
open Stacks.EtaleCohomology Opposite
noncomputable section
namespace K124.FiniteSite
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 120000
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

abbrev topology (X : Scheme.{0}) := (finiteEtaleInclusion X).restrictedTopology X.smallEtaleTopology
abbrev Ab (X : Scheme.{0}) := Sheaf (topology X) AddCommGrpCat.{1}
instance finiteSiteHasExt (X : Scheme.{0}) : HasExt.{1} (Ab X) := by
  let : IsGrothendieckAbelian.{1} (Ab X) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1,1,0,2,1} (topology X) AddCommGrpCat.{1}
  exact IsGrothendieckAbelian.hasExt _

variable (X : Scheme.{0}) [(finiteEtaleInclusion X).LocallyCoverDense X.smallEtaleTopology]

instance continuousInclusion : (finiteEtaleInclusion X).IsContinuous (topology X) X.smallEtaleTopology := by
  letI : RepresentablyFlat (finiteEtaleInclusion X) := flat_of_preservesFiniteLimits _
  exact Functor.isContinuous_iff_coverPreserving.mpr
    ((finiteEtaleInclusion X).coverPreserving_restrictedTopology X.smallEtaleTopology)

abbrev restriction := (finiteEtaleInclusion X).sheafPushforwardContinuous AddCommGrpCat.{1} (topology X) X.smallEtaleTopology
abbrev extension := Functor.sheafPullbackConstruction.sheafPullback
  (finiteEtaleInclusion X) AddCommGrpCat.{1} (topology X) X.smallEtaleTopology
abbrev adj : extension X ⊣ restriction X :=
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _

instance extensionLeftAdjoint : (extension X).IsLeftAdjoint := (adj X).isLeftAdjoint
instance restrictionRightAdjoint : (restriction X).IsRightAdjoint := (adj X).isRightAdjoint

/-- Refinement of covers over finite objects makes restriction a left adjoint
as well, hence exact on the abelian sheaf categories. -/
instance restrictionLeftAdjoint : (restriction X).IsLeftAdjoint :=
  ((finiteEtaleInclusion X).sheafAdjunctionCocontinuous AddCommGrpCat.{1} (topology X)
    X.smallEtaleTopology).isLeftAdjoint

/-- Extension is exact: this is the filtered Kan-extension calculation for the
actual inclusion, which preserves finite limits. -/
instance extensionPreservesFiniteLimits : PreservesFiniteLimits (extension X) := by
  let G := finiteEtaleInclusion X
  letI : RepresentablyFlat G := flat_of_preservesFiniteLimits _
  have : PreservesFiniteLimits
      (G.op.lan : ((FiniteEtale X)ᵒᵖ ⥤ AddCommGrpCat.{1}) ⥤ _) := by
    apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{1}
    intro J _ _
    apply preservesLimitsOfShape_of_evaluation _ J
    intro T
    have : IsFiltered (CostructuredArrow G.op T) :=
      IsFiltered.of_equivalence (structuredArrowOpEquivalence G T.unop)
    have : PreservesFilteredColimitsOfSize.{0,1} (forget AddCommGrpCat.{1}) :=
      preservesFilteredColimitsOfSize_of_univLE.{1,1,0,1} _
    have : PreservesFiniteLimits (colim : (CostructuredArrow G.op T ⥤ AddCommGrpCat.{1}) ⥤ _) := by infer_instance
    exact preservesLimitsOfShape_of_natIso (Stacks.Topology.lanCompEvaluationIsoColim AddCommGrpCat.{1} G.op T).symm
  infer_instance

instance extensionAdditive : (extension X).Additive := Functor.additive_of_preserves_binary_products _
instance restrictionAdditive : (restriction X).Additive := Functor.additive_of_preserves_binary_products _

def extensionConstant : constantSheaf (topology X) AddCommGrpCat.{1} ⋙ extension X ≅
    constantSheaf X.smallEtaleTopology AddCommGrpCat.{1} := by
  let T := ⊤_ (FiniteEtale X)
  let hT : IsTerminal T := terminalIsTerminal
  have hG := hT.isTerminalObj (finiteEtaleInclusion X) T
  exact ((constantSheafAdj _ _ hT).comp (adj X)).leftAdjointUniq (constantSheafAdj _ _ hG)

/-- Cohomology over X is computed on its finite étale site whenever covers of
finite étale objects refine there. No density over arbitrary étale objects is required. -/
def finiteEtaleCohomologyEquiv (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) (n : ℕ) :
    Sheaf.H.{1} F n ≃+ Sheaf.H.{1} ((restriction X).obj F) n :=
  let i := (extensionConstant X).app (AddCommGrpCat.of (ULift.{1} ℤ))
  let t := (((extFunctor.{1} n).mapIso i.op).app F).addCommGroupIsoToAddEquiv
  t.trans (adj X).extEquiv

#print axioms finiteEtaleCohomologyEquiv
end K124.FiniteSite
