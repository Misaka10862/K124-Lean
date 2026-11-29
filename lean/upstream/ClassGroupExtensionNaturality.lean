import ClassGroupIdealTransport
import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.RingTheory.Localization.Away.Basic

/-! Functoriality of the ideal class map with respect to ring automorphisms. -/

namespace K124

open scoped nonZeroDivisors

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {R A : Type} [CommRing R] [CommRing A] [IsDedekindDomain R] [IsDedekindDomain A]
variable [Algebra R A] [Module.IsTorsionFree R A]

/-- The canonical extension of ideal classes is equivariant whenever
the given automorphism of the larger ring extends that of the smaller ring. -/
theorem classGroupExtension_commutes (e : R ≃+* R) (E : A ≃+* A)
    (h : E.toRingHom.comp (algebraMap R A) = (algebraMap R A).comp e.toRingHom)
    (x : ClassGroup R) :
    ClassGroup.extendedHom R A (ClassGroup.mulEquiv e x) =
      ClassGroup.mulEquiv E (ClassGroup.extendedHom R A x) := by
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective x
  let J : (Ideal R)⁰ := ⟨I.val.map e.toRingHom, by
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro hzero
    have hI : I.val = ⊥ :=
      (Ideal.map_eq_bot_iff_of_injective (f := e.toRingHom) e.injective).mp hzero
    exact (mem_nonZeroDivisors_iff_ne_zero.mp I.prop) hI⟩
  rw [classGroupMulEquiv_mk0 e I J rfl, ClassGroup.extendedHom_mk0, ClassGroup.extendedHom_mk0]
  symm
  apply classGroupMulEquiv_mk0
  change (I.val.map e.toRingHom).map (algebraMap R A) =
    (I.val.map (algebraMap R A)).map E.toRingHom
  rw [Ideal.map_map, Ideal.map_map, h]

private theorem automorphism_maps_natCast_powers (n : ℕ) (e : R ≃+* R) :
    (Submonoid.powers (n : R)).map e.toMonoidHom = Submonoid.powers (n : R) := by
  rw [Submonoid.map_powers]
  change Submonoid.powers (e (n : R)) = Submonoid.powers (n : R)
  rw [map_natCast]

variable (n : ℕ) [IsLocalization.Away (n : R) A]

include n in
/-- Ring automorphisms preserve the denominator powers of an integer. -/
def awayNatCastRingEquiv (e : R ≃+* R) : A ≃+* A :=
  IsLocalization.ringEquivOfRingEquiv A A e (automorphism_maps_natCast_powers n e)

theorem awayNatCastRingEquiv_commutes (e : R ≃+* R) :
    (awayNatCastRingEquiv (A := A) n e).toRingHom.comp (algebraMap R A) =
      (algebraMap R A).comp e.toRingHom := by
  ext x
  exact IsLocalization.ringEquivOfRingEquiv_eq (S := A) (Q := A) (automorphism_maps_natCast_powers n e) x

/-- The action on the localized class group extends the original action. -/
theorem classGroupExtension_awayNatCast (e : R ≃+* R) (x : ClassGroup R) :
    ClassGroup.extendedHom R A (ClassGroup.mulEquiv e x) =
      ClassGroup.mulEquiv (awayNatCastRingEquiv (A := A) n e) (ClassGroup.extendedHom R A x) :=
  classGroupExtension_commutes e _ (awayNatCastRingEquiv_commutes n e) x

#print axioms classGroupExtension_commutes
#print axioms awayNatCastRingEquiv_commutes
#print axioms classGroupExtension_awayNatCast

end

end K124
