import CyclotomicRootGeneratorAction
import CyclotomicDeckCharacter
import CyclotomicPullbackConstantTate
open CategoryTheory AlgebraicGeometry Opposite Polynomial
open scoped MonoidalCategory TensorProduct
noncomputable section
namespace K124

/-- Section rings see the original cyclotomic power map on composing an
étale test object with the deck automorphism. -/
theorem primeDeck_structMap (ℓ : ℕ) [Fact ℓ.Prime] (u : (ZMod ℓ)ˣ)
    (U : (integralRootCover ℓ).Etale) :
    Stacks.Kummer.OverRing.structMap (𝟙 (integralRootCover ℓ))
        ((Scheme.Etale.smallEtaleCompose (primeCyclotomicDeck ℓ u).hom).obj U) =
      (Stacks.Kummer.OverRing.structMap (𝟙 (integralRootCover ℓ)) U).comp
        (primeDeckPowerHom ℓ u).toRingHom := by
  let d := CommRingCat.ofHom (primeDeckPowerHom ℓ u).toRingHom
  let A := CommRingCat.of (primeDeckAlgebra ℓ)
  change ((Scheme.ΓSpecIso A).inv ≫ Scheme.Hom.appTop (𝟙 (Spec A)) ≫
    (U.hom ≫ Spec.map d).appTop).hom = _
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop, Category.id_comp,
    ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  simp only [Stacks.Kummer.OverRing.structMap, Scheme.Hom.id_appTop,
    Category.id_comp, Category.assoc, CommRingCat.hom_comp]
  rfl

/-- The scalar on the actual canonical root over each étale test object. -/
theorem primeDeck_generator_one_pow (n : ℕ) [Fact (n+1).Prime] (u : (ZMod (n+1))ˣ)
    (U : (integralRootCover (n+1)).Etale) :
    let V := (Scheme.Etale.smallEtaleCompose (primeCyclotomicDeck (n+1) u).hom).obj U
    ((primeRootModuleGenerator n).app (op V) (1 : ZMod (n+1))).toMul.val.val =
      ((primeRootModuleGenerator n).app (op U) (1 : ZMod (n+1))).toMul.val.val ^ (u : ZMod (n+1)).val := by
  dsimp only
  rw [primeRootModuleGenerator_one, primeRootModuleGenerator_one, primeDeck_structMap]
  change Stacks.Kummer.OverRing.structMap _ U
    (primeDeckPowerHom (n+1) u (primeDeckRoot (n+1))) = _
  rw [primeDeckPowerHom_root, map_pow]
  rfl

/-- The cyclotomic unit acts by precisely its residue scalar on the distinguished
degree-one generator (as a section of the project's module presheaf). -/
theorem primeDeck_generator_one_smul (n : ℕ) [Fact (n+1).Prime] (u : (ZMod (n+1))ˣ)
    (U : (integralRootCover (n+1)).Etale) :
    let V := (Scheme.Etale.smallEtaleCompose (primeCyclotomicDeck (n+1) u).hom).obj U
    (primeRootModuleGenerator n).app (op V) (1 : ZMod (n+1)) =
      (u : ZMod (n+1)) • (primeRootModuleGenerator n).app (op U) (1 : ZMod (n+1)) := by
  dsimp only
  have hpow := primeDeck_generator_one_pow n u U
  rw [← ZMod.natCast_zmod_val (u : ZMod (n+1)), Nat.cast_smul_eq_nsmul]
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Units.ext
  exact hpow

open private unitPresheaf from CyclotomicCoverTensorPowers
open private tatePresheafRestrictIso resSite from CyclotomicPullbackConstantTate

private theorem tateTensorGenerator_succ_one (X : Scheme.{0}) (ℓ : ℕ)
    (f : unitPresheaf X ℓ ⟶ etaleRootsPresheaf X ℓ) (k : ℕ) (U : X.Etaleᵒᵖ) :
    (tateTensorGenerator X ℓ f (k+1)).app U (1 : ZMod ℓ) =
      ((tateTensorGenerator X ℓ f k).app U (1 : ZMod ℓ)) ⊗ₜ[ZMod ℓ] (f.app U (1 : ZMod ℓ)) := by
  rfl

private theorem tateRestrict_tmul {X Y : Scheme.{0}} (d : Y ⟶ X) [Etale d] (ℓ k : ℕ)
    (U : Y.Etaleᵒᵖ)
    (a : (etaleTatePresheaf X ℓ k).obj ((resSite d).obj U))
    (b : (etaleRootsPresheaf X ℓ).obj ((resSite d).obj U)) :
    (tatePresheafRestrictIso d ℓ (k+1)).hom.app U (a ⊗ₜ[ZMod ℓ] b) =
      ((tatePresheafRestrictIso d ℓ k).hom.app U a) ⊗ₜ[ZMod ℓ] b := by
  rfl

private theorem smul_tmul_weight {R M N : Type} [CommSemiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (a : R) (k : ℕ) (x : M) (y : N) :
    (a ^ k • x) ⊗ₜ[R] (a • y) = a ^ (k+1) • (x ⊗ₜ[R] y) := by
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, pow_succ]

/-- The real deck automorphism acts on the degree-k tensor generator by u^k,
through the same restriction comparison used for the étale pullback isomorphism. -/
theorem primeDeck_tensorGenerator_one (n : ℕ) [Fact (n+1).Prime] (u : (ZMod (n+1))ˣ)
    (U : (integralRootCover (n+1)).Etale) (k : ℕ) :
    let X := integralRootCover (n+1)
    let d := (primeCyclotomicDeck (n+1) u).hom
    let V := (Scheme.Etale.smallEtaleCompose d).obj U
    let f := primeRootModuleGenerator n
    (tatePresheafRestrictIso d (n+1) k).hom.app (op U)
        ((tateTensorGenerator X (n+1) f k).app (op V) (1 : ZMod (n+1))) =
      ((u : ZMod (n+1)) ^ k) • ((tateTensorGenerator X (n+1) f k).app (op U) (1 : ZMod (n+1))) := by
  dsimp only
  induction k with
  | zero => simp only [pow_zero, one_smul]; rfl
  | succ k ih =>
    rw [tateTensorGenerator_succ_one, tateTensorGenerator_succ_one, tateRestrict_tmul,
      ih, primeDeck_generator_one_smul]
    exact smul_tmul_weight (u : ZMod (n+1)) k _ _

#print axioms primeDeck_tensorGenerator_one
#print axioms primeDeck_generator_one_smul
#print axioms primeDeck_structMap
#print axioms primeDeck_generator_one_pow
end K124
end
