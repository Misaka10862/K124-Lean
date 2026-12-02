import ValuationFiniteEtaleEquivalence436
import Nyll.EtaleCohomology.Classical.KummerRootCover
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

open CategoryTheory AlgebraicGeometry EtaleCohomology Polynomial
noncomputable section
namespace K124.HenselianRefinement
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

/-- Ring-valued form of the spectrum/global-sections adjunction. -/
def pointRing (R : Type) [CommRing R] (U : Scheme.{0}) :
    (U ⟶ Spec (.of R)) ≃ (R →+* Γ(U, ⊤)) where
  toFun f := ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom
  invFun φ := (ΓSpec.adjunction.homEquiv U (Opposite.op (.of R))) (CommRingCat.ofHom φ).op
  left_inv f := by
    apply AlgebraicGeometry.ext_to_Spec
    exact ΓSpecIso_inv_ΓSpec_adjunction_homEquiv _
  right_inv φ := congrArg CommRingCat.Hom.hom (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (CommRingCat.ofHom φ))

theorem pointRing_postcomp {R S : Type} [CommRing R] [CommRing S] {U : Scheme.{0}}
    (f : U ⟶ Spec (.of S)) (a : R →+* S) :
    pointRing R U (f ≫ Spec.map (CommRingCat.ofHom a)) = (pointRing S U f).comp a := by
  have h : (Scheme.ΓSpecIso (.of R)).inv ≫ (f ≫ Spec.map (CommRingCat.ofHom a)).appTop =
    CommRingCat.ofHom a ≫ (Scheme.ΓSpecIso (.of S)).inv ≫ f.appTop := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  exact congrArg (fun t : CommRingCat.of R ⟶ Γ(U, ⊤) => t.hom) h

abbrev MU (R : Type) [CommRing R] (n : ℕ) := kummerRootAlgebra n (1 : Rˣ)
private abbrev rt (R : Type) [CommRing R] (n : ℕ) : MU R n :=
  AdjoinRoot.root (X^n - C (1 : R))

private def rootOfHom {R S : Type} [CommRing R] [CommRing S] (n : ℕ) [NeZero n]
    (g : MU R n →+* S) : rootsOfUnity n S :=
  rootsOfUnity.mkOfPowEq (g (rt R n)) (by
    rw [← map_pow]
    have h : rt R n ^ n = 1 := by
      simpa only [Units.val_one, map_one] using kummerRootAlgebra_root_pow n (1 : Rˣ)
    rw [h, map_one])

private theorem rootRelation {R S : Type} [CommRing R] [CommRing S] (n : ℕ)
    (base : R →+* S) (z : rootsOfUnity n S) :
    (X^n - C (1 : R)).eval₂ base ((z : Sˣ) : S) = 0 := by
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_one, eval₂_one]
  exact sub_eq_zero.mpr ((mem_rootsOfUnity' n _).mp z.property)

/-- The relative affine Kummer root algebra represents roots after fixing the structural ring map. -/
def relativeRootRingEquiv {R S : Type} [CommRing R] [CommRing S] (n : ℕ) [NeZero n]
    (base : R →+* S) : {g : MU R n →+* S // g.comp (algebraMap R _) = base} ≃ rootsOfUnity n S where
  toFun g := rootOfHom n g.val
  invFun z := ⟨AdjoinRoot.lift base ((z : Sˣ) : S) (rootRelation n base z),
    AdjoinRoot.lift_comp_of (rootRelation n base z)⟩
  left_inv g := by
    apply Subtype.ext
    apply AdjoinRoot.ringHom_ext
    · exact (AdjoinRoot.lift_comp_of (rootRelation n base (rootOfHom n g.val))).trans g.property.symm
    · exact AdjoinRoot.lift_root (rootRelation n base (rootOfHom n g.val))
  right_inv z := by
    apply rootsOfUnity.coe_injective
    exact AdjoinRoot.lift_root (rootRelation n base z)

abbrev rootProjection (R : Type) [CommRing R] (n : ℕ) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (MU R n)))

/-- Classification works for any source scheme over Spec R. -/
def relativeRootPointEquiv {R : Type} [CommRing R] (n : ℕ) [NeZero n]
    {U : Scheme.{0}} (f : U ⟶ Spec (.of R)) :
    {g : U ⟶ Spec (.of (MU R n)) // g ≫ rootProjection R n = f} ≃ rootsOfUnity n Γ(U, ⊤) := by
  let E := pointRing (MU R n) U
  let F := pointRing R U
  let equiv : {g : U ⟶ Spec (.of (MU R n)) // g ≫ rootProjection R n = f} ≃
      {g : MU R n →+* Γ(U, ⊤) // g.comp (algebraMap R _) = F f} :=
    E.subtypeEquiv (fun g => by
      constructor
      · intro h
        exact (pointRing_postcomp g _).symm.trans (congrArg F h)
      · intro h
        exact F.injective ((pointRing_postcomp g _).trans h))
  exact equiv.trans (relativeRootRingEquiv n (F f))

/-- Pulling back a classified point restricts its root by the actual map on sections. -/
theorem relativeRootPoint_natural {R : Type} [CommRing R] (n : ℕ) [NeZero n]
    {U V : Scheme.{0}} (f : U ⟶ Spec (.of R))
    (g : {g : U ⟶ Spec (.of (MU R n)) // g ≫ rootProjection R n = f}) (k : V ⟶ U) :
    relativeRootPointEquiv n (k ≫ f) ⟨k ≫ g.val, by rw [Category.assoc, g.property]⟩ =
      restrictRootsOfUnity k.appTop.hom.toMonoidHom n (relativeRootPointEquiv n f g) := by
  apply rootsOfUnity.coe_injective
  change ((Scheme.ΓSpecIso (.of (MU R n))).inv ≫ (k ≫ g.val).appTop) (rt R n) =
    k.appTop (((Scheme.ΓSpecIso (.of (MU R n))).inv ≫ g.val.appTop) (rt R n))
  rw [Scheme.Hom.comp_appTop]
  rfl

#print axioms relativeRootPointEquiv
#print axioms relativeRootPoint_natural
end K124.HenselianRefinement
