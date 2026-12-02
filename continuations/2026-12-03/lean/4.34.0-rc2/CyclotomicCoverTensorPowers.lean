import CyclotomicCoverConstantRoots
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Sites.Point.IsMonoidalW

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonoidalCategory
noncomputable section
namespace K124
private abbrev modLift (ℓ : ℕ) :=
  forget₂ (ModuleCat.{0} (ZMod ℓ)) AddCommGrpCat.{0} ⋙ AddCommGrpCat.uliftFunctor.{1,0}

private instance zmodForgetFull (ℓ : ℕ) : (forget₂ (ModuleCat.{0} (ZMod ℓ)) AddCommGrpCat.{0}).Full where
  map_surjective {M N} f := by
    let h : (M : Type) →+ (N : Type) := f.hom
    exact ⟨ModuleCat.ofHom (h.toZModLinearMap ℓ), by ext; rfl⟩

/-- Lifting the underlying abelian groups preserves and reflects local bijectivity. -/
private theorem modLift_W_iff (X : Scheme.{0}) (ℓ : ℕ) {P Q : X.Etaleᵒᵖ ⥤ ModuleCat.{0} (ZMod ℓ)}
    (f : P ⟶ Q) : X.smallEtaleTopology.W (Functor.whiskerRight f (modLift ℓ)) ↔
      X.smallEtaleTopology.W f := by
  let J := X.smallEtaleTopology
  let g := Functor.whiskerRight f (modLift ℓ)
  change J.W g ↔ J.W f
  rw [J.W_iff_isLocallyBijective, J.W_iff_isLocallyBijective]
  constructor
  · rintro ⟨hi,hs⟩
    constructor
    · refine ⟨fun {U} x y h => ?_⟩
      refine J.superset_covering ?_ (hi.equalizerSieve_mem (ULift.up x) (ULift.up y) (congrArg ULift.up h))
      intro V k hk
      exact congrArg ULift.down hk
    · refine ⟨fun {U} y => ?_⟩
      refine J.superset_covering ?_ (hs.imageSieve_mem (ULift.up y))
      rintro V k ⟨a,ha⟩
      exact ⟨a.down, congrArg ULift.down ha⟩
  · rintro ⟨hi,hs⟩
    constructor
    · refine ⟨fun {U} x y h => ?_⟩
      refine J.superset_covering ?_ (hi.equalizerSieve_mem x.down y.down (congrArg ULift.down h))
      intro V k hk
      exact ULift.ext _ _ hk
    · refine ⟨fun {U} y => ?_⟩
      refine J.superset_covering ?_ (hs.imageSieve_mem y.down)
      rintro V k ⟨a,ha⟩
      exact ⟨ULift.up a, ULift.ext _ _ ha⟩

private abbrev unitPresheaf (X : Scheme.{0}) (ℓ : ℕ) :=
  𝟙_ (X.Etaleᵒᵖ ⥤ ModuleCat.{0} (ZMod ℓ))

private def unitLiftConstIso (X : Scheme.{0}) (ℓ : ℕ) :
    (unitPresheaf X ℓ ⋙ modLift ℓ) ≅ (Functor.const X.Etaleᵒᵖ).obj
      (AddCommGrpCat.of (ULift.{1} (ZMod ℓ))) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

/-- The additive map on sections induced by the particular cyclotomic root,
with the unit presheaf identified with the constant presheaf before sheafification. -/
private def primeRootAbelianSeed (n : ℕ) [Fact (n+1).Prime] :
    let X := integralRootCover (n+1)
    (unitPresheaf X (n+1) ⋙ modLift (n+1)) ⟶ (etaleRootsPresheaf X (n+1) ⋙ modLift (n+1)) := by
  let X := integralRootCover (n+1)
  let e := primeCoverConstantIsoKummerRoots (n+1) ≪≫ kummerRootsIsoEtaleAbelianRoots X n
  let C := (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{1} (ZMod (n+1))))
  exact (unitLiftConstIso X (n+1)).hom ≫ toSheafify X.smallEtaleTopology C ≫ e.hom.hom

/-- Lift the specified map m ↦ ζ^m through the fully faithful underlying-group
functor. Its image is exactly the given map by `Functor.map_preimage`. -/
def primeRootModuleGenerator (n : ℕ) [Fact (n+1).Prime] :
    unitPresheaf (integralRootCover (n+1)) (n+1) ⟶ etaleRootsPresheaf (integralRootCover (n+1)) (n+1) :=
  ((Functor.whiskeringRight _ (ModuleCat.{0} (ZMod (n+1))) AddCommGrpCat.{1}).obj (modLift (n+1))).preimage
    (primeRootAbelianSeed n)

private theorem primeRootModuleGenerator_underlying (n : ℕ) [Fact (n+1).Prime] :
    Functor.whiskerRight (primeRootModuleGenerator n) (modLift (n+1)) = primeRootAbelianSeed n := by
  exact Functor.map_preimage ((Functor.whiskeringRight _ (ModuleCat.{0} (ZMod (n+1))) AddCommGrpCat.{1}).obj (modLift (n+1))) (primeRootAbelianSeed n)

theorem primeRootModuleGenerator_W (n : ℕ) [Fact (n+1).Prime] :
    (integralRootCover (n+1)).smallEtaleTopology.W (primeRootModuleGenerator n) := by
  let X := integralRootCover (n+1)
  let e := primeCoverConstantIsoKummerRoots (n+1) ≪≫ kummerRootsIsoEtaleAbelianRoots X n
  let C := (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{1} (ZMod (n+1))))
  apply (modLift_W_iff _ _ _).mp
  rw [primeRootModuleGenerator_underlying]
  have he : X.smallEtaleTopology.W e.hom.hom :=
    X.smallEtaleTopology.W.of_isIso ((sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{1}).map e.hom)
  exact X.smallEtaleTopology.W.comp_mem _ _ (X.smallEtaleTopology.W.of_isIso _) <|
    X.smallEtaleTopology.W.comp_mem _ _ (X.smallEtaleTopology.W_toSheafify C) he

/-- The tensor power of a specified generator, normalized by the left unitor. -/
def tateTensorGenerator (X : Scheme.{0}) (ℓ : ℕ)
    (f : unitPresheaf X ℓ ⟶ etaleRootsPresheaf X ℓ) :
    (k : ℕ) → (unitPresheaf X ℓ ⟶ etaleTatePresheaf X ℓ k)
  | 0 => 𝟙 _
  | k+1 => (λ_ (unitPresheaf X ℓ)).inv ≫ (tateTensorGenerator X ℓ f k ⊗ₘ f)

theorem tateTensorGenerator_W (X : Scheme.{0}) (ℓ : ℕ)
    (f : unitPresheaf X ℓ ⟶ etaleRootsPresheaf X ℓ) (hf : X.smallEtaleTopology.W f)
    (k : ℕ) : X.smallEtaleTopology.W (tateTensorGenerator X ℓ f k) := by
  induction k with
  | zero => exact X.smallEtaleTopology.W.id_mem _
  | succ k ih =>
    exact X.smallEtaleTopology.W.comp_mem _ _ (X.smallEtaleTopology.W.of_isIso _)
      (X.smallEtaleTopology.W.tensorHom_mem _ _ ih hf)

/-- The very tensor powers used in the project are constant on its actual
cyclotomic cover. The isomorphism uses the tensor power of the explicitly
specified root generator in each degree. -/
def primeCoverConstantIsoTate (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) :
    Stacks.EtaleCohomology.etaleConstantSheaf (integralRootCover ℓ) (ZMod ℓ) ≅
      etaleTateSheaf (integralRootCover ℓ) ℓ k := by
  cases ℓ with
  | zero => exact False.elim ((Fact.out : Nat.Prime 0).ne_zero rfl)
  | succ n =>
    let X := integralRootCover (n+1)
    let f := primeRootModuleGenerator n
    let g := tateTensorGenerator X (n+1) f k
    have hg := (modLift_W_iff X (n+1) g).mpr (tateTensorGenerator_W X (n+1) f (primeRootModuleGenerator_W n) k)
    let S := presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{1}
    have hIso : IsIso (S.map (Functor.whiskerRight g (modLift (n+1)))) :=
      (X.smallEtaleTopology.W_iff _).mp hg
    exact S.mapIso (unitLiftConstIso X (n+1)).symm ≪≫ @asIso _ _ _ _ (S.map (Functor.whiskerRight g (modLift (n+1)))) hIso

#print axioms primeCoverConstantIsoTate

end K124
end
