import PointedFiniteEtaleLift
import Nyll.EtaleCohomology.Sites.FieldFiniteEtaleBasis

open AlgebraicGeometry CategoryTheory EtaleCohomology IsLocalRing
noncomputable section
universe u
namespace K124.HenselianRefinement
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

theorem closed_eq (A : Type u) [CommRing A] [IsLocalRing A] :
    closed A default = IsLocalRing.closedPoint A := by
  change Spec.map (CommRingCat.ofHom (residue A)) default = _
  rw [Spec.map_apply]
  exact IsLocalRing.PrimeSpectrum.comap_residue A _

/-- Every étale cover of an actual finite étale object over a henselian local
ring refines locally by finite étale arrows. A point specializes over the
closed point by properness. Étale openness then returns to the original point. -/
theorem finiteEtale_locallyCoverDense (A : Type u) [CommRing A] [HenselianLocalRing A] :
    (finiteEtaleInclusion (Spec (.of A))).LocallyCoverDense (Spec (.of A)).smallEtaleTopology where
  functorPushforward_functorPullback_mem {U} S := by
    let X := Spec (.of A)
    let G := finiteEtaleInclusion X
    let V := G.obj U
    let sieve := (S.val.functorPullback G).functorPushforward G
    change sieve ∈ X.smallEtaleTopology V
    let J := X.smallPretopology (P := show MorphismProperty Scheme.{u} from @Etale)
      (Q := show MorphismProperty Scheme.{u} from @Etale)
    have hJ : X.smallEtaleTopology = J.toGrothendieck :=
      Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology X (le_refl _)
    apply (congrArg (fun T : GrothendieckTopology X.Etale => sieve ∈ T V) hJ).mpr
    apply (Scheme.mem_toGrothendieck_smallPretopology
      (P := show MorphismProperty Scheme.{u} from @Etale)
      (Q := show MorphismProperty Scheme.{u} from @Etale) V sieve).mpr
    intro x
    obtain ⟨u, hxu, hu⟩ := U.hom.isClosedMap.specializingMap
      (IsLocalRing.specializes_closedPoint (U.hom x))
    obtain ⟨Y,g,y,hg,hy⟩ := exists_etale_neighborhood_in_sieve S.val S.property u
    have hY : Y.hom y = closed A default := by
      calc
        _ = U.hom (g.left y) := congrArg (fun t : Y.left ⟶ X => t y) g.w.symm
        _ = U.hom u := congrArg U.hom hy
        _ = _ := hu.trans (closed_eq A).symm
    obtain ⟨B, _, _, _, _, _, _, s, hs,hs'⟩ := lift_closed_point A Y.hom y hY
    let b := Spec.map (CommRingCat.ofHom (algebraMap A B))
    have hf : IsFiniteEtale b := by
      rw [IsFiniteEtale.SpecMap_iff]
      change (algebraMap A B).FiniteEtale
      rw [RingHom.finiteEtale_algebraMap_iff, Algebra.finiteEtale_iff]
      exact ⟨inferInstance, inferInstance⟩
    let D : FiniteEtale X := FiniteEtale.mk b
    let k : G.obj D ⟶ Y := MorphismProperty.Over.homMk
      (P := show MorphismProperty Scheme.{u} from @Etale) (Q := ⊤) s hs
    let l : G.obj D ⟶ V := k ≫ g
    obtain ⟨q,hq⟩ := G.map_surjective l
    have hmem : sieve l := by
      refine ⟨D,q,𝟙 _,?_,?_⟩
      · change S.val (G.map q)
        rw [hq]; exact S.val.downward_closed hg k
      · rw [hq, Category.id_comp]
    have hu' : u ∈ Set.range l.left :=
      ⟨closed B default, (congrArg g.left hs').trans hy⟩
    have hx : x ∈ Set.range l.left := hxu.mem_open l.left.isOpenMap.isOpen_range hu'
    obtain ⟨z,hz⟩ := hx
    exact ⟨G.obj D,l,z,hmem,inferInstance,hz⟩

/-- Specialization to the actual arithmetic valuation rings in K124. -/
theorem valuationFiniteEtale_locallyCoverDense (K : Type) [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    (finiteEtaleInclusion (Spec (.of (v.adicCompletionIntegers K)))).LocallyCoverDense
      (Spec (.of (v.adicCompletionIntegers K))).smallEtaleTopology := by
  let A := v.adicCompletionIntegers K
  let : IsAdicComplete (maximalIdeal A) A :=
    GlobalTheory.SelfDualGenus.isAdicComplete_adicCompletionIntegers v
  let : HenselianLocalRing A := Native436.henselianLocalRing_of_isAdicComplete_maximalIdeal A
  exact finiteEtale_locallyCoverDense A

#print axioms finiteEtale_locallyCoverDense
#print axioms valuationFiniteEtale_locallyCoverDense
end K124.HenselianRefinement
