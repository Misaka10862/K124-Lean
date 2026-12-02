import FiniteResidueSiteCohomology
import KummerFiniteSections
import HenselianLocalFiniteCover
import Nyll.SchemeTheory.FiniteEtale.AffineEquivalence

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry EtaleCohomology Opposite IsLocalRing
open K124.Native436
noncomputable section
namespace K124.FiniteSite
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] K124.HenselianRefinement.finiteEtale_locallyCoverDense
variable (R : Type) [CommRing R] [HenselianLocalRing R]

abbrev raisedRoots (X : Scheme.{0}) (n : ℕ) :=
  (raiseCoeffs X).obj (etaleRootsOfUnitySheaf X n)

def finiteRootsMap (n : ℕ) :
    (restriction (Spec (.of R))).obj (raisedRoots (Spec (.of R)) n) ⟶
      (residueSiteEquiv R).inverse.obj ((restriction (Spec (.of (ResidueField R)))).obj
        (raisedRoots (Spec (.of (ResidueField R))) n)) :=
  (restriction (Spec (.of R))).map ((raiseCoeffs (Spec (.of R))).map (rootsToPush (closedFiber R) n))

theorem finiteRootsMap_isIso (n : ℕ)
    (h : ∀ V : FiniteEtale (Spec (.of R)),
      Function.Bijective (restrictRootsOfUnity (projection R V).appTop.hom.toMonoidHom n)) :
    IsIso (finiteRootsMap R n) := by
  let f := finiteRootsMap R n
  have hi (V : (FiniteEtale (Spec (.of R)))ᵒᵖ) : IsIso (f.hom.app V) := by
    let U := (finiteEtaleInclusion (Spec (.of R))).obj V.unop
    let s := (rootsToPush (closedFiber R) n).hom.app (op U)
    have hs : IsIso s := (ConcreteCategory.isIso_iff_bijective s).mpr
      (rootsToPush_bijective_of_units (closedFiber R) n U (h V.unop))
    exact inferInstanceAs (IsIso (AddCommGrpCat.uliftFunctor.{1,0}.map s))
  let : ∀ V, IsIso (f.hom.app V) := hi
  let : IsIso f.hom := NatIso.isIso_of_isIso_app f.hom
  exact (ObjectProperty.isIso_hom_iff f).mp (inferInstance : IsIso f.hom)

/-- Full étale cohomology of the actual kernel of the power map, computed on
the residue field via the finite sites and their actual roots of unity. -/
def rootsCohomologyComparison (n i : ℕ)
    (h : ∀ V : FiniteEtale (Spec (.of R)),
      Function.Bijective (restrictRootsOfUnity (projection R V).appTop.hom.toMonoidHom n)) :
    Sheaf.H.{0} (etaleRootsOfUnitySheaf (Spec (.of R)) n) i ≃+
    Sheaf.H.{0} (etaleRootsOfUnitySheaf (Spec (.of (ResidueField R))) n) i := by
  let X := Spec (.of R)
  let Y := Spec (.of (ResidueField R))
  let : IsIso (finiteRootsMap R n) := finiteRootsMap_isIso R n h
  let e := henselianCohomologyEquivOfFiniteIso R (raisedRoots X n) (raisedRoots Y n)
    (asIso (finiteRootsMap R n)) i
  exact (smallEtaleHUlift X _ i).trans (e.trans (smallEtaleHUlift Y _ i).symm)

theorem rootsH2ToResidue_injective_of_finiteSections [Finite (ResidueField R)] (n : ℕ)
    (hp : 0 < n) (hu : IsUnit (n : R))
    (h : ∀ V : FiniteEtale (Spec (.of R)),
      Function.Bijective (restrictRootsOfUnity (projection R V).appTop.hom.toMonoidHom n)) :
    Function.Injective (rootsH2ToResidue R n) := by
  have hk : IsUnit (n : ResidueField R) := by simpa only [map_natCast] using hu.map (residue R)
  have hz := finiteField_etaleRootsH2 (ResidueField R) n hp hk
  intro x y _
  exact (rootsCohomologyComparison R n 2 h).injective (hz.elim _ _)

#print axioms finiteRootsMap_isIso
#print axioms rootsCohomologyComparison
#print axioms rootsH2ToResidue_injective_of_finiteSections
end K124.FiniteSite
