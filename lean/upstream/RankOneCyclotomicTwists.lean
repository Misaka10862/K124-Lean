import Development.WeilBound.CoreStatements.PublishedTheorems.GlobalEulerCharacteristic.GaloisCohomologyRatios.NatCardInvariantsEqOfAddEquiv

namespace K124

open CategoryTheory PositivityTheory.Lit1.GEN.X
open GroundTheory.ProfCoh (IsDiscreteRep dualRep zmodRepOfTorsion zmodRepOfTorsionEquiv)

noncomputable section

attribute [local instance 2000] Rep.hV2

variable {G : Type} [Group G] {ℓ : ℕ}

/-- A rank-one representation with the indicated integral power of a
unit-valued residue character. Negative powers use inversion in the units. -/
abbrev rankOneTwist (π : G →* (ZMod ℓ)ˣ) (n : ℤ) : Rep.{0} (ZMod ℓ) G :=
  Rep.of (X := ZMod ℓ) {
    toFun g := {
      toFun a := (π g ^ n : (ZMod ℓ)ˣ).val * a
      map_add' a b := mul_add _ a b
      map_smul' a b := by
        change (π g ^ n : (ZMod ℓ)ˣ).val * (a * b) =
          a * ((π g ^ n : (ZMod ℓ)ˣ).val * b)
        exact mul_left_comm _ _ _ }
    map_one' := by
      apply LinearMap.ext
      intro a
      change (π 1 ^ n : (ZMod ℓ)ˣ).val * a = a
      rw [map_one, one_zpow, Units.val_one, one_mul]
    map_mul' g h := by
      apply LinearMap.ext
      intro a
      change (π (g * h) ^ n : (ZMod ℓ)ˣ).val * a =
        (π g ^ n : (ZMod ℓ)ˣ).val * ((π h ^ n : (ZMod ℓ)ˣ).val * a)
      rw [map_mul, mul_zpow, Units.val_mul, mul_assoc] }

theorem rankOneTwist_isDiscrete [TopologicalSpace G] [IsTopologicalGroup G]
    (π : G →* (ZMod ℓ)ˣ) (n : ℤ) (hπ : IsOpen (π.ker : Set G)) :
    IsDiscreteRep (rankOneTwist π n) := by
  constructor
  intro a
  apply Subgroup.isOpen_mono (H₁ := π.ker) _ hπ
  intro g hg
  change π g = 1 at hg
  change (π g ^ n : (ZMod ℓ)ˣ).val * a = a
  rw [hg, one_zpow, Units.val_one, one_mul]

def rankOneIntCoordinate (π : G →* (ZMod ℓ)ˣ) (n : ℤ) :
    intRep (rankOneTwist π n) ≃+ ZMod ℓ := AddEquiv.refl _

theorem rankOneIntCoordinate_action (π : G →* (ZMod ℓ)ˣ) (n : ℤ)
    (g : G) (m : intRep (rankOneTwist π n)) :
    rankOneIntCoordinate π n ((intRep (rankOneTwist π n)).ρ g m) =
      (π g ^ n : (ZMod ℓ)ˣ).val * rankOneIntCoordinate π n m := rfl

theorem rankOneInt_action_factors (π : G →* (ZMod ℓ)ˣ) (n : ℤ)
    {g h : G} (hgh : π g = π h) :
    (intRep (rankOneTwist π n)).ρ g = (intRep (rankOneTwist π n)).ρ h := by
  apply LinearMap.ext
  intro m
  apply (rankOneIntCoordinate π n).injective
  rw [rankOneIntCoordinate_action, rankOneIntCoordinate_action, hgh]

private def dualCoordinateZMod (π : G →* (ZMod ℓ)ˣ) (n : ℤ)
    (D : Rep.{0} (ULift.{0} ℤ) G) (hD : ∀ d : D, ℓ • d = 0)
    (eD : zmodRepOfTorsion ℓ D hD ≃+ ZMod ℓ) :
    dualRep (zmodRepOfTorsion ℓ D hD) (rankOneTwist π n) ≃+ ZMod ℓ where
  toFun f := eD (f 1)
  invFun y := {
    toFun a := (a : ZMod ℓ) • eD.symm y
    map_add' a b := add_smul (a : ZMod ℓ) (b : ZMod ℓ) _
    map_smul' a b := by
      change (a * (b : ZMod ℓ)) • eD.symm y = a • ((b : ZMod ℓ) • eD.symm y)
      exact mul_smul _ _ _ }
  left_inv f := by
    apply LinearMap.ext
    intro a
    change (a : ZMod ℓ) • eD.symm (eD (f 1)) = f a
    rw [eD.symm_apply_apply, ← LinearMap.map_smul]
    exact congrArg f (mul_one (a : ZMod ℓ))
  right_inv y := by
    change eD ((1 : ZMod ℓ) • eD.symm y) = y
    rw [one_smul, eD.apply_symm_apply]
  map_add' f g := map_add eD (f 1) (g 1)

/-- Coordinates on the Cartier dual relative to the roots-of-unity module.
The coordinate of a linear functional is its value at the basis vector 1. -/
def rankOneTateDualCoordinate (π : G →* (ZMod ℓ)ˣ) (n : ℤ)
    (D : Rep.{0} (ULift.{0} ℤ) G) (hD : ∀ d : D, ℓ • d = 0) (eD : D ≃+ ZMod ℓ) :
    dualRep D (intRep (rankOneTwist π n)) ≃+ ZMod ℓ :=
  (dualIntEquiv D hD (rankOneTwist π n)).trans
    (dualCoordinateZMod π n D hD ((zmodRepOfTorsionEquiv ℓ D hD).symm.trans eD))

/-- If roots of unity transform by `π`, the dual of weight `n` has
weight `1 - n`. In particular, the dual of weight `-62` has weight `63`. -/
theorem rankOneTateDualCoordinate_action (π : G →* (ZMod ℓ)ˣ) (n : ℤ)
    (D : Rep.{0} (ULift.{0} ℤ) G) (hD : ∀ d : D, ℓ • d = 0) (eD : D ≃+ ZMod ℓ)
    (hAct : ∀ g d, eD (D.ρ g d) = (π g).val * eD d)
    (g : G) (f : dualRep D (intRep (rankOneTwist π n))) :
    rankOneTateDualCoordinate π n D hD eD ((dualRep D (intRep (rankOneTwist π n))).ρ g f) =
      (π g ^ (1 - n) : (ZMod ℓ)ˣ).val * rankOneTateDualCoordinate π n D hD eD f := by
  let D' := zmodRepOfTorsion ℓ D hD
  let e : D' ≃+ ZMod ℓ := (zmodRepOfTorsionEquiv ℓ D hD).symm.trans eD
  let fZ : dualRep D' (rankOneTwist π n) := dualIntEquiv D hD (rankOneTwist π n) f
  let a : ZMod ℓ := (π g⁻¹ ^ n : (ZMod ℓ)ˣ).val
  have hfa : fZ (show rankOneTwist π n from a) = a • fZ 1 := by
    have h := (show rankOneTwist π n →ₗ[ZMod ℓ] zmodRepOfTorsion ℓ D hD from fZ).map_smul a 1
    change fZ (show rankOneTwist π n from a * 1) = a • fZ 1 at h
    simpa only [mul_one] using h
  let eZ : D' →ₗ[ZMod ℓ] ZMod ℓ := e.toAddMonoidHom.toZModLinearMap ℓ
  have ha : e (fZ (show rankOneTwist π n from a)) = a * e (fZ 1) := by
    rw [hfa]
    exact eZ.map_smul a (fZ 1)
  have hExp : π g * π g⁻¹ ^ n = π g ^ (1 - n) := by
    calc
      _ = π g ^ (1 : ℤ) * π g ^ (-n) := by rw [zpow_one, map_inv, inv_zpow, zpow_neg]
      _ = _ := by rw [← zpow_add, sub_eq_add_neg]
  have hAct' (g : G) (x : D') : e (D'.ρ g x) = (π g).val * e x :=
    hAct g ((zmodRepOfTorsionEquiv ℓ D hD).symm x)
  change e (D'.ρ g (fZ (show rankOneTwist π n from a * 1))) =
    (π g ^ (1 - n) : (ZMod ℓ)ˣ).val * e (fZ 1)
  rw [mul_one, hAct', ha, ← mul_assoc]
  exact congrArg (fun u : (ZMod ℓ)ˣ => u.val * e (fZ 1)) hExp

#print axioms rankOneTwist_isDiscrete
#print axioms rankOneIntCoordinate_action
#print axioms rankOneInt_action_factors
#print axioms rankOneTateDualCoordinate_action

end

end K124
