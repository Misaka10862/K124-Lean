import FiniteEtaleCohomologyComparison
import Nyll.SchemeTheory.FiniteEtale.AffineEquivalence
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.Finite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry EtaleCohomology
open IsLocalRing Opposite
noncomputable section
namespace K124.FiniteSite
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
set_option backward.isDefEq.respectTransparency false

variable (R : Type) [CommRing R] [IsLocalRing R]
abbrev closedFiber := Spec.map (CommRingCat.ofHom (residue R))
abbrev reduction := FiniteEtale.pullback (closedFiber R)

def projection (B : FiniteEtale (Spec (.of R))) : ((reduction R).obj B).left ⟶ B.left :=
  pullback.fst B.hom (closedFiber R)

theorem projection_map {B C : FiniteEtale (Spec (.of R))} (f : B ⟶ C) :
    ((reduction R).map f).left ≫ projection R C = projection R B ≫ f.left :=
  pullback.lift_fst _ _ _

/-- Every point of a finite cover specializes to the image of a point of its
closed fiber. This only uses closedness of its structure morphism. -/
theorem specializes_closedFiber (B : FiniteEtale (Spec (.of R))) (x : B.left) :
    ∃ z : ((reduction R).obj B).left, x ⤳ projection R B z := by
  have : IsFiniteEtale B.hom := B.prop
  have hc := B.hom.isClosedMap (closure {x}) isClosed_closure
  have hx : B.hom x ∈ B.hom '' closure {x} := ⟨x, subset_closure (by simp), rfl⟩
  obtain ⟨y,hy,hy'⟩ := (specializes_closedPoint (B.hom x)).mem_closed hc hx
  have hmem : y ∈ Set.range (pullback.fst B.hom (closedFiber R)) := by
    rw [Scheme.Pullback.range_fst]
    refine ⟨(⊥ : PrimeSpectrum (ResidueField R)), ?_⟩
    exact (PrimeSpectrum.comap_residue R _).trans hy'.symm
  obtain ⟨z,hz⟩ := hmem
  exact ⟨z, hz.symm ▸ (specializes_iff_mem_closure.mpr hy)⟩

/-- A family of finite étale arrows covers exactly when its closed fiber covers. -/
theorem jointly_surjective_iff_closedFiber {ι : Type*} {B : FiniteEtale (Spec (.of R))}
    {D : ι → FiniteEtale (Spec (.of R))} (f : ∀ i, D i ⟶ B) :
    (⋃ i, Set.range (f i).left) = Set.univ ↔
    (⋃ i, Set.range (((reduction R).map (f i)).left)) = Set.univ := by
  constructor
  · intro h
    let I := finiteEtaleInclusion (Spec (.of R))
    have hc := (Scheme.ofArrows_mem_smallEtaleTopology_iff (fun i => I.map (f i))).mpr h
    have hk := (etaleBaseChange_coverPreserving (closedFiber R)).cover_preserve hc
    rw [Sieve.functorPushforward_ofArrows] at hk
    exact (Scheme.ofArrows_mem_smallEtaleTopology_iff _).mp hk
  · intro h
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨z,hz⟩ := specializes_closedFiber R B x
    obtain ⟨i, w, hw⟩ := Set.mem_iUnion.mp (h.symm ▸ Set.mem_univ z)
    have he : (f i).left (projection R (D i) w) = projection R B z := by
      calc
        _ = projection R B (((reduction R).map (f i)).left w) :=
          congrArg (fun a : ((reduction R).obj (D i)).left ⟶ B.left => a w) (projection_map R (f i)).symm
        _ = _ := congrArg _ hw
    let g := (finiteEtaleInclusion (Spec (.of R))).map (f i)
    have ho : IsOpen (Set.range (f i).left) := g.left.isOpenMap.isOpen_range
    exact Set.mem_iUnion.mpr ⟨i, hz.mem_open ho ⟨_,he⟩⟩

/-- Reduction on the actual geometric finite étale categories is an equivalence. -/
instance reductionEquivalence (A : Type) [CommRing A] [HenselianLocalRing A] :
    (reduction A).IsEquivalence := by
  let k := ResidueField A
  let F := reduction A
  let : (CommAlgCat.FiniteEtale.baseChange.{0,0,0} A k).IsEquivalence := inferInstance
  let : (F.op ⋙ (FiniteEtale.affineEquivalence (.of k)).functor).IsEquivalence :=
    Functor.isEquivalence_of_iso (FiniteEtale.affineEquivalenceCompBaseChangeIso A k)
  let : F.op.IsEquivalence := Functor.isEquivalence_of_comp_right F.op (FiniteEtale.affineEquivalence (.of k)).functor
  let : F.op.unop.IsEquivalence := F.op.asEquivalence.unop.isEquivalence_functor
  exact Functor.isEquivalence_of_iso F.opUnopIso

#print axioms specializes_closedFiber
#print axioms jointly_surjective_iff_closedFiber
#print axioms reductionEquivalence
end K124.FiniteSite
