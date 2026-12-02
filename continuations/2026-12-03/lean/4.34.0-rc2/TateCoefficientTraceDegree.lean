import EtaleCyclotomicTwist

namespace K124

open CategoryTheory AlgebraicGeometry
noncomputable section

private theorem modulus_smul (n : ℕ) (M : Type*) [AddCommGroup M] [Module (ZMod n) M] (a : M) : n • a = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]

/-- Multiplication by the coefficient modulus vanishes on the actual
abelian Tate sheaf, in every weight and over any small étale site. -/
theorem etaleTateSheaf_nsmul_id (X : Scheme.{0}) (n k : ℕ) :
    n • 𝟙 (etaleTateSheaf X n k) = 0 := by
  let P := etaleTatePresheaf X n k ⋙ forget₂ (ModuleCat (ZMod n)) AddCommGrpCat.{0} ⋙
    AddCommGrpCat.uliftFunctor.{1,0}
  have h : n • 𝟙 P = 0 := by
    apply NatTrans.ext
    funext U
    rw [NatTrans.app_nsmul, NatTrans.id_app]
    apply ConcreteCategory.hom_ext
    intro x
    exact congrArg ULift.up (modulus_smul n ((etaleTatePresheaf X n k).obj U) x.down)
  let F := presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{1}
  change n • 𝟙 (F.obj P) = 0
  rw [← F.map_id, ← F.map_nsmul, h, F.map_zero]

end
end K124
