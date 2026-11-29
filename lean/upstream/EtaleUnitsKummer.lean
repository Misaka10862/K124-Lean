import EtaleKummerCover
import EtaleRootsAbelian
import Mathlib.CategoryTheory.Sites.LocallySurjective

/-! The power map on the sheaf of étale units is locally surjective. -/

namespace K124

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Units of a ring, written additively as an abelian group. -/
def commRingUnits : CommRingCat.{0} ⥤ AddCommGrpCat.{0} where
  obj R := .of (Additive (R : Type)ˣ)
  map f := AddCommGrpCat.ofHom (Units.map f.hom.toMonoidHom).toAdditive
  map_id R := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Additive.toMul.injective
    apply Units.ext
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    apply Additive.toMul.injective
    apply Units.ext
    rfl

/-- Units in the actual section rings of the objects of the small étale site. -/
def etaleUnitsPresheaf (X : Scheme.{0}) : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{1} :=
  (Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ ⋙ commRingUnits ⋙
    AddCommGrpCat.uliftFunctor.{1, 0}

/-- Raise a unit to the given positive power. -/
def etaleUnitsPower (X : Scheme.{0}) (n : ℕ) : etaleUnitsPresheaf X ⟶ etaleUnitsPresheaf X where
  app U := AddCommGrpCat.ofHom {
    toFun := fun (a : ULift.{1} (Additive (Γ(U.unop.left, ⊤) : Type)ˣ)) ↦
      ULift.up (Additive.ofMul (a.down.toMul ^ (n + 1)))
    map_zero' := by
      change ULift.up (Additive.ofMul ((1 : (Γ(U.unop.left, ⊤) : Type)ˣ) ^ (n + 1))) = 0
      rw [one_pow]
      rfl
    map_add' := by
      intro a b
      let a₀ : (Γ(U.unop.left, ⊤) : Type)ˣ := a.down.toMul
      let b₀ : (Γ(U.unop.left, ⊤) : Type)ˣ := b.down.toMul
      apply ULift.ext
      apply Additive.toMul.injective
      change (a₀ * b₀) ^ (n + 1) = a₀ ^ (n + 1) * b₀ ^ (n + 1)
      exact mul_pow a₀ b₀ (n + 1) }
  naturality U V f := by
    apply ConcreteCategory.hom_ext
    intro a
    let a₀ : (Γ(U.unop.left, ⊤) : Type)ˣ := a.down.toMul
    apply ULift.ext
    apply Additive.toMul.injective
    let m := Units.map f.unop.left.appTop.hom.toMonoidHom
    change m a₀ ^ (n + 1) = m (a₀ ^ (n + 1))
    exact (map_pow m a₀ (n + 1)).symm

/-- The actual Kummer root covers witness local surjectivity of the power map. -/
theorem etaleUnitsPower_locallySurjective (X : Scheme.{0}) (n : ℕ)
    (h : IsUnit (n + 1 : Γ(X, ⊤))) :
    Presheaf.IsLocallySurjective X.smallEtaleTopology (etaleUnitsPower X n) where
  imageSieve_mem {U} a := by
    let a₀ : (Γ(U.left, ⊤) : Type)ˣ := a.down.toMul
    obtain ⟨W, f, hCover, b, hPow⟩ := etaleUnit_locally_hasRoot X n h U a₀
    apply X.smallEtaleTopology.superset_covering ?_ hCover
    have hf : Presheaf.imageSieve (etaleUnitsPower X n) a f := by
      refine ⟨ULift.up (Additive.ofMul b), ?_⟩
      exact congrArg (fun x : (Γ(W.left, ⊤) : Type)ˣ ↦
        (ULift.up (Additive.ofMul x) : ULift.{1} (Additive (Γ(W.left, ⊤) : Type)ˣ))) hPow
    intro V g hg
    obtain ⟨_, e, rfl⟩ := (Sieve.mem_ofArrows_iff
      (fun _ : Unit ↦ W) (fun _ ↦ f) g).1 hg
    exact (Presheaf.imageSieve (etaleUnitsPower X n) a).downward_closed hf e

/-- The additive sheaf associated to the presheaf of multiplicative units. -/
abbrev etaleUnitsSheaf (X : Scheme.{0}) : Sheaf X.smallEtaleTopology AddCommGrpCat.{1} :=
  (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{1}).obj (etaleUnitsPresheaf X)

/-- The Kummer power map on the associated units sheaf. -/
abbrev etaleUnitsSheafPower (X : Scheme.{0}) (n : ℕ) : etaleUnitsSheaf X ⟶ etaleUnitsSheaf X :=
  (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{1}).map (etaleUnitsPower X n)

theorem etaleUnitsSheafPower_epi (X : Scheme.{0}) (n : ℕ)
    (h : IsUnit (n + 1 : Γ(X, ⊤))) : Epi (etaleUnitsSheafPower X n) := by
  let J := X.smallEtaleTopology
  let F := etaleUnitsPresheaf X
  let f := etaleUnitsPower X n
  haveI : Presheaf.IsLocallySurjective J f := etaleUnitsPower_locallySurjective X n h
  letI : Presheaf.IsLocallySurjective J (f ≫ toSheafify J F) := inferInstance
  haveI : Sheaf.IsLocallySurjective (etaleUnitsSheafPower X n) :=
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac J (toSheafify_naturality J f).symm
  exact Sheaf.epi_of_isLocallySurjective _

#print axioms commRingUnits
#print axioms etaleUnitsPower_locallySurjective
#print axioms etaleUnitsSheafPower_epi

end

end K124
