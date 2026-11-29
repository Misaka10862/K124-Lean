import EtaleKummerPolynomial
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.Etale

/-!
A unit acquires a root on a finite étale cover. The construction uses the affine root
algebra and pulls it back along the canonical morphism to the spectrum of global
sections. See Stacks Project, Tag 03PK, for the Kummer argument.
-/

namespace K124

open AlgebraicGeometry CategoryTheory Limits

universe u

noncomputable section

/-- Pull the affine root cover back to an arbitrary scheme. -/
theorem exists_kummerUnitCover (X : Scheme.{u}) (n : ℕ)
    (h : IsUnit (n + 1 : Γ(X, ⊤))) (a : (Γ(X, ⊤) : Type u)ˣ) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X), Etale f ∧ IsFinite f ∧ Function.Surjective f ∧
      ∃ b : (Γ(Y, ⊤) : Type u)ˣ, b ^ (n + 1) = Units.map f.appTop.hom.toMonoidHom a := by
  let A : CommRingCat.{u} := .of (KummerRootAlgebra n a)
  let i : Γ(X, ⊤) ⟶ A := CommRingCat.ofHom (algebraMap _ _)
  let q := Spec.map i
  haveI : Etale q := kummerRootSpec_etale n a h
  haveI : IsFinite q := kummerRootSpec_finite n a
  haveI : Surjective q := ⟨kummerRootSpec_surjective n a⟩
  let Y : Scheme.{u} := pullback q X.toSpecΓ
  let p : Y ⟶ Spec A := pullback.fst q X.toSpecΓ
  let f : Y ⟶ X := pullback.snd q X.toSpecΓ
  let g : A ⟶ Γ(Y, ⊤) := (Scheme.ΓSpecIso A).inv ≫ p.appTop
  have hg : i ≫ g = f.appTop := by
    dsimp only [g, p, f, q]
    rw [Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.Hom.comp_appTop,
      pullback.condition, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
      Iso.inv_hom_id_assoc]
  let b := Units.map g.hom.toMonoidHom (kummerRootUnit n a)
  refine ⟨Y, f, inferInstance, inferInstance, f.surjective, b, ?_⟩
  dsimp only [b]
  rw [← map_pow, kummerRootUnit_pow]
  apply Units.ext
  exact congrArg (fun k : Γ(X, ⊤) ⟶ Γ(Y, ⊤) ↦ k (a : Γ(X, ⊤))) hg

/-- A unit on a small étale object has a root on a singleton covering family in the actual site. -/
theorem etaleUnit_locally_hasRoot (X : Scheme.{u}) (n : ℕ)
    (h : IsUnit (n + 1 : Γ(X, ⊤))) (U : X.Etale) (a : (Γ(U.left, ⊤) : Type u)ˣ) :
    ∃ (W : X.Etale) (f : W ⟶ U),
      Sieve.ofArrows (fun _ : Unit ↦ W) (fun _ ↦ f) ∈ X.smallEtaleTopology U ∧
      ∃ b : (Γ(W.left, ⊤) : Type u)ˣ, b ^ (n + 1) = Units.map f.left.appTop.hom.toMonoidHom a := by
  have hU : IsUnit (n + 1 : Γ(U.left, ⊤)) := by
    simpa only [map_add, map_natCast, map_one] using h.map U.hom.appTop.hom
  obtain ⟨Y, p, hp, _, hsurj, b, hb⟩ := exists_kummerUnitCover U.left n hU a
  letI : Etale p := hp
  let W := Scheme.Etale.mk (p ≫ U.hom)
  let f : W ⟶ U :=
    MorphismProperty.Over.homMk (P := (show MorphismProperty Scheme.{u} from @Etale))
      (Q := ⊤) p rfl
  refine ⟨W, f, ?_, b, hb⟩
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff (fun _ : Unit ↦ f)).2
  change (⋃ _ : Unit, Set.range p) = Set.univ
  apply Set.eq_univ_of_forall
  intro x
  exact Set.mem_iUnion.mpr ⟨(), hsurj x⟩

#print axioms exists_kummerUnitCover
#print axioms etaleUnit_locally_hasRoot

end

end K124
