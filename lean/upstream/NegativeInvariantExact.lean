import UnitaryInvariantLift
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Dimension additivity for simultaneous invariants and negative vectors. -/

namespace K124

open Module

variable {F G : Type*} [Field F] [Group G]
variable {A B C : Type*}
  [AddCommGroup A] [Module F A]
  [AddCommGroup B] [Module F B]
  [AddCommGroup C] [Module F C]

/-- The intersection of finite group invariants with the negative eigenspace. -/
def fixedNegative (r : G →* A ≃ₗ[F] A) (J : A →ₗ[F] A) : Submodule F A where
  carrier := {v | (∀ g, r g v = v) ∧ J v = -v}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact ⟨fun g => by rw [map_add, hx.1 g, hy.1 g],
      by rw [map_add, hx.2, hy.2, neg_add]⟩
  smul_mem' := by
    intro c x hx
    exact ⟨fun g => by rw [map_smul, hx.1 g],
      by rw [map_smul, hx.2, smul_neg]⟩

/-- An equivariant map commuting with the two involutions restricts to fixed negative vectors. -/
def mapFixedNegative
    (rA : G →* A ≃ₗ[F] A) (rB : G →* B ≃ₗ[F] B)
    (JA : A →ₗ[F] A) (JB : B →ₗ[F] B) (f : A →ₗ[F] B)
    (hfG : ∀ g a, f (rA g a) = rB g (f a))
    (hfJ : ∀ a, f (JA a) = JB (f a)) :
    fixedNegative rA JA →ₗ[F] fixedNegative rB JB :=
  (f.comp (fixedNegative rA JA).subtype).codRestrict (fixedNegative rB JB) (fun a => by
    refine ⟨fun g => ?_, ?_⟩
    · change rB g (f a.val) = f a.val
      rw [← hfG, a.property.1 g]
    · change JB (f a.val) = -f a.val
      rw [← hfJ, a.property.2, map_neg])

/-- An equivariant short exact sequence gives dimension additivity on the
fixed negative spaces in characteristic zero. -/
theorem finrankFixedNegativeOfExact [Fintype G] [CharZero F] [FiniteDimensional F B]
    (rA : G →* A ≃ₗ[F] A) (rB : G →* B ≃ₗ[F] B) (rC : G →* C ≃ₗ[F] C)
    (JA : A →ₗ[F] A) (JB : B →ₗ[F] B) (JC : C →ₗ[F] C)
    (f : A →ₗ[F] B) (q : B →ₗ[F] C)
    (hf : Function.Injective f) (hq : Function.Surjective q)
    (hExact : LinearMap.range f = LinearMap.ker q)
    (hfG : ∀ g a, f (rA g a) = rB g (f a))
    (hfJ : ∀ a, f (JA a) = JB (f a))
    (hqG : ∀ g b, q (rB g b) = rC g (q b))
    (hqJ : ∀ b, q (JB b) = JC (q b))
    (hInv : ∀ b, JB (JB b) = b)
    (hStable : ∀ b, (∀ g, rB g b = b) → ∀ g, rB g (JB b) = JB b) :
    Module.finrank F (fixedNegative rC JC) + Module.finrank F (fixedNegative rA JA) =
      Module.finrank F (fixedNegative rB JB) := by
  let f' := mapFixedNegative rA rB JA JB f hfG hfJ
  let q' := mapFixedNegative rB rC JB JC q hqG hqJ
  have hinj : Function.Injective f' := by
    intro a b h
    apply Subtype.ext
    apply hf
    exact congrArg Subtype.val h
  have hsurj : Function.Surjective q' := by
    intro z
    have hcard : (Fintype.card G : F) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    obtain ⟨w, hw, hwG, hwJ⟩ := negativeInvariantVectorLift rB rC q hq hqG hcard
      two_ne_zero JB JC hInv hqJ hStable z.val z.property.1 z.property.2
    exact ⟨⟨w, ⟨hwG, hwJ⟩⟩, Subtype.ext hw⟩
  have hker : LinearMap.ker q' = LinearMap.range f' := by
    ext b
    constructor
    · intro hb
      have hzero : q b.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hb)
      have hmem : b.val ∈ LinearMap.range f := by
        rw [hExact]
        exact LinearMap.mem_ker.mpr hzero
      obtain ⟨a, ha⟩ := hmem
      have haG (g : G) : rA g a = a := hf (by
        rw [hfG, ha, b.property.1 g])
      have haJ : JA a = -a := hf (by
        rw [hfJ, map_neg, ha, b.property.2])
      exact ⟨⟨a, ⟨haG, haJ⟩⟩, Subtype.ext ha⟩
    · rintro ⟨a, rfl⟩
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      change q (f a.val) = 0
      have hm : f a.val ∈ LinearMap.range f := ⟨a.val, rfl⟩
      exact LinearMap.mem_ker.mp (hExact ▸ hm)
  have h := q'.finrank_range_add_finrank_ker
  rw [hker, LinearMap.range_eq_top.mpr hsurj, finrank_top,
    LinearMap.finrank_range_of_inj hinj] at h
  exact h

#print axioms finrankFixedNegativeOfExact

end K124
