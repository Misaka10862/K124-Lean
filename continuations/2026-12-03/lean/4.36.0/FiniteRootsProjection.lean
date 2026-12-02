import GlobalRootPoints
import FiniteClosedFiberSite

open AlgebraicGeometry CategoryTheory Limits EtaleCohomology
open K124.FiniteSite
noncomputable section
namespace K124.HenselianRefinement
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

private def overPointEquiv {X : Scheme.{0}} (V M : FiniteEtale X) :
    (V ⟶ M) ≃ {g : V.left ⟶ M.left // g ≫ M.hom = V.hom} where
  toFun q := ⟨q.left,q.w⟩
  invFun q := MorphismProperty.Over.homMk q.val q.property
  left_inv q := MorphismProperty.Over.Hom.ext rfl
  right_inv q := Subtype.ext rfl

private def closedPointEquiv (R : Type) [CommRing R] [IsLocalRing R] (V M : FiniteEtale (Spec (.of R))) :
    ((reduction R).obj V ⟶ (reduction R).obj M) ≃
      {g : ((reduction R).obj V).left ⟶ M.left // g ≫ M.hom = projection R V ≫ V.hom} where
  toFun q := ⟨q.left ≫ projection R M, by
    calc
      _ = q.left ≫ (pullback.snd M.hom (closedFiber R)) ≫ closedFiber R :=
        (Category.assoc q.left (projection R M) M.hom).trans (congrArg (fun k => q.left ≫ k) pullback.condition)
      _ = ((reduction R).obj V).hom ≫ closedFiber R :=
        (Category.assoc q.left _ _).symm.trans (congrArg (fun k => k ≫ closedFiber R) q.w)
      _ = _ := pullback.condition.symm⟩
  invFun q := MorphismProperty.Over.homMk (pullback.lift q.val ((reduction R).obj V).hom
    (q.property.trans pullback.condition)) (pullback.lift_snd _ _ _)
  left_inv q := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact (pullback.lift_snd _ _ _).trans q.w.symm
  right_inv q := Subtype.ext (pullback.lift_fst _ _ _)

/-- For a finite étale neighborhood, pullback by the closed fiber projection gives
a bijection on actual n-th roots in the ring of global sections. -/
theorem projection_roots_bijective (R : Type) [CommRing R] [HenselianLocalRing R]
    (V : FiniteEtale (Spec (.of R))) (n : ℕ) [NeZero n] (hu : IsUnit (n : R)) :
    Function.Bijective (restrictRootsOfUnity (projection R V).appTop.hom.toMonoidHom n) := by
  have : IsFiniteEtale (rootProjection R n) := kummerRootCover_isFiniteEtale n (1 : Rˣ) hu
  let M := FiniteEtale.mk (rootProjection R n)
  let F := reduction R
  let E₁ : (V ⟶ M) ≃ rootsOfUnity n Γ(V.left, ⊤) :=
    (overPointEquiv V M).trans (relativeRootPointEquiv n V.hom)
  let E₂ : (F.obj V ⟶ F.obj M) ≃ rootsOfUnity n Γ((F.obj V).left, ⊤) :=
    (closedPointEquiv R V M).trans (relativeRootPointEquiv n (projection R V ≫ V.hom))
  let res := restrictRootsOfUnity (projection R V).appTop.hom.toMonoidHom n
  have square (g : V ⟶ M) : E₂ (F.map g) = res (E₁ g) := by
    let t := (overPointEquiv V M) g
    let C := relativeRootPointEquiv n (projection R V ≫ V.hom)
    have h : (closedPointEquiv R V M) (F.map g) =
        ⟨projection R V ≫ t.val, (Category.assoc _ _ _).trans (congrArg (fun k => projection R V ≫ k) t.property)⟩ :=
      Subtype.ext (projection_map R g)
    exact (congrArg C h).trans (relativeRootPoint_natural n V.hom t (projection R V))
  constructor
  · intro x y h
    obtain ⟨a,rfl⟩ := E₁.surjective x
    obtain ⟨b,rfl⟩ := E₁.surjective y
    exact congrArg E₁ (F.map_injective (E₂.injective ((square a).trans (h.trans (square b).symm))))
  · intro y
    obtain ⟨a,ha⟩ := E₂.surjective y
    obtain ⟨b,hb⟩ := F.map_surjective a
    exact ⟨E₁ b, (square b).symm.trans ((congrArg E₂ hb).trans ha)⟩

#print axioms projection_roots_bijective
end K124.HenselianRefinement
