import FiniteClosedFiberSite
import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian EtaleCohomology Opposite
open IsLocalRing
noncomputable section
namespace K124.FiniteSite
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

instance fieldLocallyDense (k : Type) [Field k] :
    (finiteEtaleInclusion (Spec (.of k))).LocallyCoverDense (Spec (.of k)).smallEtaleTopology := by
  let : (finiteEtaleInclusion (Spec (.of k))).IsCoverDense (Spec (.of k)).smallEtaleTopology :=
    finiteEtaleInclusion_isCoverDense_of_field k
  infer_instance

variable (R : Type) [CommRing R] [HenselianLocalRing R]
  [(finiteEtaleInclusion (Spec (.of R))).LocallyCoverDense (Spec (.of R)).smallEtaleTopology]

theorem arrowCover_iff_points (X : Scheme.{0})
    [(finiteEtaleInclusion X).LocallyCoverDense X.smallEtaleTopology]
    {B : FiniteEtale X} {ι : Type*} {D : ι → FiniteEtale X} (f : ∀ i, D i ⟶ B) :
    Sieve.ofArrows _ f ∈ topology X B ↔ (⋃ i, Set.range (f i).left) = Set.univ := by
  rw [Functor.mem_restrictedTopology_iff, Sieve.functorPushforward_ofArrows]
  exact Scheme.ofArrows_mem_smallEtaleTopology_iff _

instance denseReduction : (reduction R).IsDenseSubsite (topology (Spec (.of R)))
    (topology (Spec (.of (ResidueField R)))) where
  functorPushforward_mem_iff := by
    intro B S
    obtain ⟨ι,D,f,rfl⟩ := S.exists_eq_ofArrows
    rw [Sieve.functorPushforward_ofArrows, arrowCover_iff_points, arrowCover_iff_points]
    exact (jointly_surjective_iff_closedFiber R f).symm

/-- Restriction of coefficients along the actual residue base change is an
equivalence on finite étale sites, with their actual covering topologies. -/
def residueSiteEquiv : Ab (Spec (.of R)) ≌ Ab (Spec (.of (ResidueField R))) :=
  Functor.IsDenseSubsite.sheafEquiv _ _ (reduction R) AddCommGrpCat.{1}

def residueCohomologyEquiv (F : Ab (Spec (.of (ResidueField R)))) (n : ℕ) :
    Sheaf.H.{1} F n ≃+ Sheaf.H.{1} ((residueSiteEquiv R).inverse.obj F) n := by
  let A := Spec (.of R)
  let k := Spec (.of (ResidueField R))
  let T := ⊤_ (FiniteEtale A)
  let hT : IsTerminal T := terminalIsTerminal
  let hG := hT.isTerminalObj (reduction R) T
  let c := (equivCommuteConstant (topology A) AddCommGrpCat.{1} (topology k) (reduction R) hT hG).app
    (AddCommGrpCat.of (ULift.{1} ℤ))
  let t := (((extFunctor.{1} n).mapIso c.op).app F).addCommGroupIsoToAddEquiv
  let : (residueSiteEquiv R).functor.Additive := Functor.additive_of_preserves_binary_products _
  let : (residueSiteEquiv R).inverse.Additive := Functor.additive_of_preserves_binary_products _
  exact t.trans (residueSiteEquiv R).toAdjunction.extEquiv

/-- This comparison only needs the identification of the two coefficients on
finite étale objects. Its conclusion is an equivalence on full-site cohomology. -/
def henselianCohomologyEquivOfFiniteIso
    (A : Sheaf (Spec (.of R)).smallEtaleTopology AddCommGrpCat.{1})
    (B : Sheaf (Spec (.of (ResidueField R))).smallEtaleTopology AddCommGrpCat.{1})
    (i : (restriction (Spec (.of R))).obj A ≅
      (residueSiteEquiv R).inverse.obj ((restriction (Spec (.of (ResidueField R)))).obj B)) (n : ℕ) :
    Sheaf.H.{1} A n ≃+ Sheaf.H.{1} B n :=
  (finiteEtaleCohomologyEquiv _ A n).trans
    ((((Sheaf.functorH.{1,1} _ n).mapIso i).addCommGroupIsoToAddEquiv).trans
      ((residueCohomologyEquiv R _ n).symm.trans (finiteEtaleCohomologyEquiv _ B n).symm))

#print axioms denseReduction
#print axioms residueCohomologyEquiv
#print axioms henselianCohomologyEquivOfFiniteIso
end K124.FiniteSite
