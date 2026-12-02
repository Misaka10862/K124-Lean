import Mathlib.RingTheory.PicardGroup

namespace K124
open CommRing
open scoped TensorProduct nonZeroDivisors
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- A surjective semilinear map between invertible modules identifies the target
Picard class with extension of the source class. -/
theorem pic_mapRingHom_mk_of_surjective_semilinear
    {R S : Type*} [CommRing R] [CommRing S] (e : R →+* S)
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    [Module.Invertible R M] [Module.Invertible S N] (E : M →ₛₗ[e] N) (hE : Function.Surjective E) :
    Pic.mapRingHom e (Pic.mk R M) = Pic.mk S N := by
  let : Algebra R S := e.toAlgebra
  let : Module R N := Module.compHom N e
  let : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let l : M →ₗ[R] N := { toFun := E, map_add' := E.map_add, map_smul' := E.map_smulₛₗ }
  let f := l.comp (Pic.mk.linearEquiv R M).toLinearMap
  change Pic.mk S (S ⊗[R] (Pic.mk R M).AsModule) = Pic.mk S N
  apply Pic.mk_eq_mk_iff.mpr
  refine ⟨LinearEquiv.ofBijective (f.liftBaseChange S) (Module.Invertible.bijective_of_surjective ?_)⟩
  intro y
  obtain ⟨x, rfl⟩ := hE y
  refine ⟨1 ⊗ₜ[R] (Pic.mk.linearEquiv R M).symm x, ?_⟩
  rw [LinearMap.liftBaseChange_one_tmul]
  change E ((Pic.mk.linearEquiv R M) ((Pic.mk.linearEquiv R M).symm x)) = E x
  rw [LinearEquiv.apply_symm_apply]

private theorem equivPic_representative {R : Type*} [CommRing R] [IsDomain R]
    (I : (FractionalIdeal R⁰ (FractionRing R))ˣ) :
    ClassGroup.equivPic R (QuotientGroup.mk I) =
    Pic.mk R (FractionalIdeal.unitsMulEquivSubmodule I) := by
  rfl

private theorem equiv_self_mk {R : Type*} [CommRing R] [IsDomain R]
    (I : (FractionalIdeal R⁰ (FractionRing R))ˣ) :
    ClassGroup.equiv (R := R) (FractionRing R) (QuotientGroup.mk I) = QuotientGroup.mk I := by
  change (ClassGroup.equiv (FractionRing R)) (Quot.mk _ I) = _
  rw [ClassGroup.Quot_mk_eq_mk I, ClassGroup.equiv_mk]
  simp only [FractionalIdeal.canonicalEquiv_self, RingEquiv.coe_mulEquiv_refl,
    QuotientGroup.mk'_apply]
  rfl

private theorem mulEquiv_mk {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (e : R ≃+* S) (I : (FractionalIdeal R⁰ (FractionRing R))ˣ) :
    ClassGroup.mulEquiv e (QuotientGroup.mk I) = QuotientGroup.mk (Units.mapEquiv
      (FractionalIdeal.ringEquivOfRingEquiv (FractionRing R) (FractionRing S) e) I) := by
  apply (ClassGroup.equiv (R := S) (FractionRing S)).injective
  rw [ClassGroup.mulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
    equiv_self_mk, equiv_self_mk]
  rfl

/-- The canonical identification of the divisor class group with the ring Picard
group commutes with every isomorphism of integral domains. -/
theorem classGroup_equivPic_natural {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (e : R ≃+* S) (c : ClassGroup R) :
    Pic.mapRingHom e.toRingHom (ClassGroup.equivPic R c) =
      ClassGroup.equivPic S (ClassGroup.mulEquiv e c) := by
  refine QuotientGroup.induction_on c fun I => ?_
  rw [equivPic_representative, mulEquiv_mk, equivPic_representative]
  let : RingHomInvPair (e : R →+* S) ↑e.symm := RingHomInvPair.of_ringEquiv e
  let : RingHomInvPair (e.symm : S →+* R) ↑e := RingHomInvPair.of_ringEquiv_symm e
  let t := IsFractionRing.semilinearEquivOfRingEquiv (FractionRing R) (FractionRing S) e
  let u := Submodule.equivMapOfInjective t.toLinearMap t.injective
    ((I : FractionalIdeal R⁰ (FractionRing R)) : Submodule R (FractionRing R))
  exact pic_mapRingHom_mk_of_surjective_semilinear e.toRingHom u.toLinearMap u.surjective

/-- In the direction from geometric classes to ideal classes, base change
by a ring isomorphism is the corresponding transport of fractional ideals. -/
theorem classGroup_equivPic_symm_natural {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] (e : R ≃+* S) (M : Pic R) :
    (ClassGroup.equivPic S).symm (Pic.mapRingHom e.toRingHom M) =
      ClassGroup.mulEquiv e ((ClassGroup.equivPic R).symm M) := by
  apply (ClassGroup.equivPic S).injective
  rw [MulEquiv.apply_symm_apply, ← classGroup_equivPic_natural, MulEquiv.apply_symm_apply]

#print axioms pic_mapRingHom_mk_of_surjective_semilinear
#print axioms classGroup_equivPic_natural
#print axioms classGroup_equivPic_symm_natural
end
end K124
