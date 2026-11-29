import ClassGroupIdealTransport

namespace K124

open scoped nonZeroDivisors

noncomputable section

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

private def mapNonzeroIdeal (f : R ≃+* R) (I : (Ideal R)⁰) : (Ideal R)⁰ :=
  ⟨I.val.map f.toRingHom, by
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro h
    have hz : I.val = ⊥ := (Ideal.map_eq_bot_iff_of_injective (f := f.toRingHom) f.injective).mp h
    exact (mem_nonZeroDivisors_iff_ne_zero.mp I.property) hz⟩

/-- A ring automorphism acts on the ideal class group, functorially
under composition. -/
def classGroupRingAction : (R ≃+* R) →* MulAut (ClassGroup R) where
  toFun := ClassGroup.mulEquiv
  map_one' := by
    apply MulEquiv.ext
    intro c
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
    change ClassGroup.mulEquiv (1 : R ≃+* R) (ClassGroup.mk0 I) = ClassGroup.mk0 I
    apply classGroupMulEquiv_mk0
    change I.val = I.val.map (RingHom.id R)
    rw [Ideal.map_id]
  map_mul' f g := by
    apply MulEquiv.ext
    intro c
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
    let J := mapNonzeroIdeal g I
    let L := mapNonzeroIdeal f J
    change ClassGroup.mulEquiv (f * g) (ClassGroup.mk0 I) =
      ClassGroup.mulEquiv f (ClassGroup.mulEquiv g (ClassGroup.mk0 I))
    rw [classGroupMulEquiv_mk0 g I J rfl, classGroupMulEquiv_mk0 f J L rfl]
    apply classGroupMulEquiv_mk0
    change (I.val.map g.toRingHom).map f.toRingHom = I.val.map (f * g).toRingHom
    simp only [Ideal.map_map]
    rfl

#print axioms classGroupRingAction

end

end K124
