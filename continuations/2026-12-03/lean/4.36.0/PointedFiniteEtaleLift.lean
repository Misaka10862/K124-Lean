import MonogenicLocalLift
import Nyll.SchemeTheory.Etale.HenselianLocalSection
import Nyll.SchemeTheory.RingTheory.Henselian.ModuleFinite
import Nyll.EtaleCohomology.Sites.FieldFiniteCover
import Nyll.EtaleCohomology.Sites.FieldFiniteEtaleBasis
import Mathlib.AlgebraicGeometry.PullbackCarrier

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
noncomputable section
universe u
namespace K124.HenselianRefinement
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

abbrev closed (A : Type u) [CommRing A] [IsLocalRing A] :
    Spec (.of (ResidueField A)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (residue A))

/-- A point over a finite separable extension of the residue field lifts through
an arbitrary étale scheme, after a finite étale *local* extension of the base. -/
theorem lift_finite_residue_point (R : Type u) [CommRing R] [HenselianLocalRing R]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of R)) [Etale f]
    (L : Type u) [Field L] [Algebra (ResidueField R) L] [FiniteDimensional (ResidueField R) L]
    [Algebra.IsSeparable (ResidueField R) L]
    (t : Spec (.of L) ⟶ Y)
    (ht : t ≫ f = Spec.map (CommRingCat.ofHom (algebraMap (ResidueField R) L)) ≫ closed R) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsLocalRing B) (_ : Algebra R B)
      (_ : IsLocalHom (algebraMap R B)) (_ : Module.Finite R B) (_ : Algebra.Etale R B)
      (s : Spec (.of B) ⟶ Y), s ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R B)) ∧
        s ((closed B) default) = t default := by
  obtain ⟨B, _, _, _, _, _, _, ⟨e⟩⟩ :=
    FiniteEtaleLocalResidueLift.exists_residueField_algEquiv R L
  let : HenselianLocalRing B := HenselianLocalRing.of_moduleFinite_of_isLocalRing (R := R)
  let i := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  let b := Spec.map (CommRingCat.ofHom (algebraMap R B))
  have hc : (i ≫ t) ≫ f = closed B ≫ b := by
    rw [Category.assoc, ht]
    change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    ext x
    change e.symm (algebraMap (ResidueField R) L (residue R x)) = residue B (algebraMap R B x)
    rw [e.symm.commutes, ResidueField.algebraMap_residue]
  obtain ⟨s, ⟨hs,hs'⟩, _⟩ := Etale.existsUnique_lift_of_henselianLocalRing B f b (i ≫ t) hc
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, s, hs, ?_⟩
  change (closed B ≫ s) default = _
  rw [hs']
  exact congrArg t (Subsingleton.elim (i default) default)

/-- Every specified point over the closed point of a henselian local spectrum
lies in the image of a finite étale local neighborhood of that spectrum. -/
theorem lift_closed_point (R : Type u) [CommRing R] [HenselianLocalRing R]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of R)) [Etale f] (x : Y)
    (hx : f x = closed R default) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsLocalRing B) (_ : Algebra R B)
      (_ : IsLocalHom (algebraMap R B)) (_ : Module.Finite R B) (_ : Algebra.Etale R B)
      (s : Spec (.of B) ⟶ Y), s ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R B)) ∧
        s (closed B default) = x := by
  let k := ResidueField R
  let r := closed R
  let W : (Spec (.of k)).Etale := Scheme.Etale.mk (pullback.snd f r)
  obtain ⟨y₀,hy,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := r) x default hx
  obtain ⟨L,a,e,hfield,hsep,he,hlabel⟩ := Scheme.Etale.exists_iso_sigmaSpec_with_point_labels k W
  let y : W.left := y₀
  let l : Type u := L y
  let : Field l := (hfield y).toField
  let : Algebra k l := (a y).hom.toAlgebra
  let : Module.Finite k l := (hsep y).1
  let : Algebra.IsSeparable k l := (hsep y).2
  let j : Spec (.of l) ⟶ W.left := Sigma.ι (fun z => Spec (L z)) y ≫ e.hom
  have hj : j ≫ pullback.snd f r = Spec.map (a y) := by
    exact (Category.assoc (Sigma.ι (fun z => Spec (L z)) y) e.hom W.hom).trans
      ((congrArg (fun t => Sigma.ι (fun z => Spec (L z)) y ≫ t) he).trans (Sigma.ι_comp_desc _ _))
  let t := j ≫ pullback.fst f r
  have ht : t ≫ f = Spec.map (a y) ≫ r := by
    exact (Category.assoc j (pullback.fst f r) f).trans
      ((congrArg (fun t => j ≫ t) (pullback.condition (f := f) (g := r))).trans
        ((Category.assoc j (pullback.snd f r) r).symm.trans (congrArg (fun t => t ≫ r) hj)))
  obtain ⟨B, _, _, _, _, _, _, s, hs, hs'⟩ := lift_finite_residue_point R f l t ht
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, s, hs, hs'.trans ?_⟩
  obtain ⟨z, hz⟩ := hlabel y
  let z' : Spec (.of l) := z
  have hjy : j default = y := (congrArg j (Subsingleton.elim (default : Spec (.of l)) z')).trans hz
  exact (congrArg (pullback.fst f r) hjy).trans hy

#print axioms lift_finite_residue_point
#print axioms lift_closed_point
end K124.HenselianRefinement
