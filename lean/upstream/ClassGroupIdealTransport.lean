import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.FractionalIdeal.Operations

namespace K124

open scoped nonZeroDivisors

set_option backward.isDefEq.respectTransparency false in
private theorem fractionalIdealEquiv_maps_integral_ideal
    {R : Type*} [CommRing R] [IsDomain R]
    (f : R ≃+* R) (I : Ideal R) :
    FractionalIdeal.ringEquivOfRingEquiv (FractionRing R) (FractionRing R) f
      (I : FractionalIdeal R⁰ (FractionRing R)) =
      (I.map f.toRingHom : FractionalIdeal R⁰ (FractionRing R)) := by
  rw [FractionalIdeal.coe_ext_iff]
  change (FractionalIdeal.ringEquivOfRingEquiv (FractionRing R) (FractionRing R) f
    (I : FractionalIdeal R⁰ (FractionRing R))).val =
      (I.map f.toRingHom : FractionalIdeal R⁰ (FractionRing R)).val
  rw [FractionalIdeal.ringEquivOfRingEquiv_apply_val]
  ext x
  rw [Submodule.mem_map]
  change (∃ z : FractionRing R, z ∈ (I : FractionalIdeal R⁰ (FractionRing R)) ∧
    IsFractionRing.semilinearEquivOfRingEquiv (FractionRing R) (FractionRing R) f z = x) ↔
      x ∈ (I.map f.toRingHom : FractionalIdeal R⁰ (FractionRing R))
  rw [FractionalIdeal.mem_coeIdeal]
  have hAlgebra (a : R) :
      IsFractionRing.semilinearEquivOfRingEquiv (FractionRing R) (FractionRing R) f
        (algebraMap R (FractionRing R) a) = algebraMap R (FractionRing R) (f a) := by
    rw [IsFractionRing.semilinearEquivOfRingEquiv_apply, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  constructor
  · rintro ⟨z, hz, hx⟩
    obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp hz
    refine ⟨f a, Ideal.mem_map_of_mem f.toRingHom ha, ?_⟩
    rwa [hAlgebra] at hx
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective f.toRingHom f.surjective).mp hb
    exact ⟨_, (FractionalIdeal.mem_coeIdeal R⁰).mpr ⟨a, ha, rfl⟩, hAlgebra a⟩

set_option backward.isDefEq.respectTransparency false in
/-- The class group equivalence induced by a ring automorphism acts on
integral ideal classes by mapping their ideals. -/
theorem classGroupMulEquiv_mk0
    {R : Type*} [CommRing R] [IsDedekindDomain R] (f : R ≃+* R)
    (I J : (Ideal R)⁰) (hJ : J.val = I.val.map f.toRingHom) :
    ClassGroup.mulEquiv f (ClassGroup.mk0 I) = ClassGroup.mk0 J := by
  apply (ClassGroup.equiv (FractionRing R)).injective
  rw [ClassGroup.mulEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply, ClassGroup.equiv_mk0, ClassGroup.equiv_mk0,
    QuotientGroup.congr_mk']
  congr 1
  apply Units.ext
  simp only [Units.coe_mapEquiv, FractionalIdeal.coe_mk0]
  rw [hJ]
  exact fractionalIdealEquiv_maps_integral_ideal f I.val

#print axioms classGroupMulEquiv_mk0

end K124
