import CyclotomicCoverTensorPowers

open CategoryTheory AlgebraicGeometry Opposite Polynomial
noncomputable section
namespace K124
open private primeRootModuleGenerator_underlying primeRootAbelianSeed unitLiftConstIso modLift from CyclotomicCoverTensorPowers

/-- On each étale object the distinguished generator evaluates at one to the
structure-map image of the same canonical cyclotomic root. -/
theorem primeRootModuleGenerator_one (n : ℕ) [Fact (n+1).Prime]
    (U : (integralRootCover (n+1)).Etale) :
    ((primeRootModuleGenerator n).app (op U) (1 : ZMod (n+1))).toMul.val.val =
      Stacks.Kummer.OverRing.structMap (𝟙 (integralRootCover (n+1))) U
        (AdjoinRoot.root (cyclotomic (n+1) (Localization.Away ((n+1 : ℕ) : ℤ)))) := by
  let ℓ := n+1
  let X := integralRootCover ℓ
  let R := Localization.Away (ℓ : ℤ)
  let A := primeCyclotomicAlgebra (R := R) ℓ
  let C := (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{1} (ZMod ℓ)))
  let hζ : AdjoinRoot.root (cyclotomic ℓ R) ^ ℓ = 1 := primeCyclotomicRoot_pow ℓ
  let hn : ℓ ≠ 0 := Nat.succ_ne_zero n
  let u := (toSheafify X.smallEtaleTopology C).app (op U) (ULift.up (1 : ZMod ℓ))
  let F := Stacks.Kummer.OverRing.rootsOfUnityConstantHom (𝟙 X) hζ hn
  let s := F.hom.app (op U) u
  let i := Stacks.Kummer.rootsOfUnityι.{0,0} X ℓ
  let valR : ULift.{1} (Additive (Γ(U.left, ⊤))ˣ) → Γ(U.left, ⊤) := fun t => t.down.toMul.val
  have hseed := ConcreteCategory.congr_hom (NatTrans.congr_app
    (primeRootModuleGenerator_underlying n) (op U)) (ULift.up (1 : ZMod ℓ))
  have hs : ((primeRootModuleGenerator n).app (op U) (1 : ZMod ℓ)).toMul.val.val = valR (i.hom.app (op U) s) := by
    exact congrArg (fun x : ULift.{1} (Additive (rootsOfUnity ℓ (Γ(U.left, ⊤)))) =>
      x.down.toMul.val.val) hseed
  rw [hs]
  have hki := Stacks.Kummer.OverRing.rootsOfUnityConstantHom_comp_ι (𝟙 X) hζ hn
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (fun m => (sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{1}).map m) hki) (op U)) u
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app
    (Stacks.Kummer.OverRing.toSheafify_rootSheafHom (𝟙 X) hζ hn) (op U)) (ULift.up (1 : ZMod ℓ))
  have h3 := Stacks.Kummer.OverRing.rootHom_intCast (𝟙 X) hζ hn U (1 : ℤ)
  have he : i.hom.app (op U) s = Stacks.Kummer.ofUnit.{0,0} (Stacks.Kummer.OverRing.rootOn (𝟙 X) hζ hn U) := by
    calc
      _ = _ := h1
      _ = _ := h2
      _ = _ := by
        change Stacks.Kummer.OverRing.rootHom (𝟙 X) hζ hn U (1 : ZMod ℓ) = _
        simpa only [Int.cast_one, one_zsmul] using h3
  rw [he]
  exact Stacks.Kummer.OverRing.coe_rootOn (𝟙 X) hζ hn U

#print axioms primeRootModuleGenerator_one
end K124
end
