import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.LinearCombination

/-!
# The actual anti-invariant additive line used by rank-three unipotents

These are field-level constructions.  In particular, `split` uses the inverse
of `2` in the field, and makes no claim that `2` is an integral unit.

The coordinates are used by `ActualRankThreeUnipotentCoordinates` and by the
Haar comparison in `ActualEisensteinHaarNormalization`.
-/

noncomputable section

namespace K124.UnitaryNeighbors.RankThreeHaar

variable {L : Type*} [Field L]

/-- The anti-invariant additive subgroup of the original coefficient field. -/
def skew (σ : L →+* L) : AddSubgroup L where
  carrier := {t | σ t = -t}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change σ (x + y) = -(x + y)
    rw [map_add, hx, hy, neg_add]
  neg_mem' := by
    intro x hx
    change σ (-x) = -(-x)
    rw [map_neg, hx]

@[simp] theorem mem_skew (σ : L →+* L) (t : L) :
    t ∈ skew σ ↔ σ t = -t := Iff.rfl

@[simp] theorem sigma_coe_skew (σ : L →+* L) (t : skew σ) :
    σ (t : L) = -(t : L) := t.property

/-- The scalar whose action is the second conjugation block. -/
def normUnit (σ : L →+* L) (a : Lˣ) : Lˣ :=
  a * Units.map σ.toMonoidHom a

@[simp] theorem coe_normUnit (σ : L →+* L) (a : Lˣ) :
    (normUnit σ a : L) = (a : L) * σ (a : L) := rfl

theorem sigma_normUnit (σ : L →+* L) (hσ : Function.Involutive σ)
    (a : Lˣ) : σ (normUnit σ a : L) = (normUnit σ a : L) := by
  simp only [coe_normUnit, map_mul]
  rw [hσ (a : L)]
  ring

section Topology

variable [TopologicalSpace L] [IsTopologicalRing L]

theorem isClosed_skew (σ : L →+* L) (hσ : Continuous σ) [T2Space L] :
    IsClosed (skew σ : Set L) :=
  isClosed_eq hσ continuous_neg

/-- Multiplication by an actual fixed scalar on the anti-invariant line. -/
def fixedScale (σ : L →+* L) (c : Lˣ) (hc : σ (c : L) = (c : L)) :
    skew σ ≃ₜ+ skew σ where
  toFun t := ⟨(c : L) * (t : L), by
    rw [mem_skew, map_mul, hc, sigma_coe_skew]
    ring⟩
  invFun t := ⟨((c⁻¹ : Lˣ) : L) * (t : L), by
    rw [mem_skew, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hc,
      sigma_coe_skew]
    ring⟩
  left_inv t := by
    apply Subtype.ext
    change ((c⁻¹ : Lˣ) : L) * ((c : L) * (t : L)) = (t : L)
    simp
  right_inv t := by
    apply Subtype.ext
    change (c : L) * (((c⁻¹ : Lˣ) : L) * (t : L)) = (t : L)
    simp
  map_add' x y := by
    apply Subtype.ext
    change (c : L) * ((x : L) + (y : L)) =
      (c : L) * (x : L) + (c : L) * (y : L)
    ring
  continuous_toFun := by
    exact (show Continuous (fun t : skew σ => (c : L) * (t : L)) from
      continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    exact (show Continuous (fun t : skew σ => ((c⁻¹ : Lˣ) : L) * (t : L)) from
      continuous_const.mul continuous_subtype_val).subtype_mk _

@[simp] theorem coe_fixedScale (σ : L →+* L) (c : Lˣ)
    (hc : σ (c : L) = (c : L)) (t : skew σ) :
    (fixedScale σ c hc t : L) = (c : L) * (t : L) := rfl

/-- The actual norm block in torus conjugation, with no residue assumption. -/
def normScale (σ : L →+* L) (hσ : Function.Involutive σ) (a : Lˣ) :
    skew σ ≃ₜ+ skew σ :=
  fixedScale σ (normUnit σ a) (sigma_normUnit σ hσ a)

@[simp] theorem coe_normScale (σ : L →+* L) (hσ : Function.Involutive σ)
    (a : Lˣ) (t : skew σ) :
    (normScale σ hσ a t : L) = (a : L) * σ (a : L) * (t : L) := rfl

variable [CharZero L]

/-- Split the field into two copies of its anti-invariant line.  The formula
is over the field; it is valid also in residue characteristic two. -/
def split (σ : L →+* L) (hσ : Function.Involutive σ) (hσc : Continuous σ)
    (δ : L) (hδ0 : δ ≠ 0) (hδ : σ δ = -δ) :
    (skew σ × skew σ) ≃ₜ+ L where
  toFun p := (p.1 : L) + δ * (p.2 : L)
  invFun z :=
    (⟨(2 : L)⁻¹ * (z - σ z), by
      rw [mem_skew, map_mul, map_inv₀, map_ofNat, map_sub, hσ z]
      ring⟩,
     ⟨(2 : L)⁻¹ * δ⁻¹ * (z + σ z), by
      rw [mem_skew, map_mul, map_mul, map_inv₀, map_inv₀, map_ofNat,
        hδ, map_add, hσ z, inv_neg]
      ring⟩)
  left_inv p := by
    rcases p with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    change σ x = -x at hx
    change σ y = -y at hy
    have hh : (2 : L)⁻¹ * 2 = 1 := inv_mul_cancel₀ (show (2 : L) ≠ 0 from Nat.cast_ne_zero.mpr (by decide))
    have hd : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ0
    apply Prod.ext <;> apply Subtype.ext
    · change (2 : L)⁻¹ * ((x + δ * y) - σ (x + δ * y)) = x
      rw [map_add, map_mul, hx, hy, hδ]
      linear_combination x * hh
    · change (2 : L)⁻¹ * δ⁻¹ * ((x + δ * y) + σ (x + δ * y)) = y
      rw [map_add, map_mul, hx, hy, hδ]
      linear_combination y * δ * δ⁻¹ * hh + y * hd
  right_inv z := by
    have hh : (2 : L)⁻¹ * 2 = 1 := inv_mul_cancel₀ (show (2 : L) ≠ 0 from Nat.cast_ne_zero.mpr (by decide))
    have hd : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ0
    change (2 : L)⁻¹ * (z - σ z) +
      δ * ((2 : L)⁻¹ * δ⁻¹ * (z + σ z)) = z
    linear_combination z * hh + (2 : L)⁻¹ * (z + σ z) * hd
  map_add' p q := by
    change ((p.1 : L) + (q.1 : L)) + δ * ((p.2 : L) + (q.2 : L)) =
      ((p.1 : L) + δ * (p.2 : L)) + ((q.1 : L) + δ * (q.2 : L))
    ring
  continuous_toFun := by
    exact (continuous_subtype_val.comp continuous_fst).add
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := by
    have h₁ : Continuous (fun z : L => (2 : L)⁻¹ * (z - σ z)) :=
      continuous_const.mul (continuous_id.sub hσc)
    have h₂ : Continuous (fun z : L => (2 : L)⁻¹ * δ⁻¹ * (z + σ z)) :=
      continuous_const.mul (continuous_id.add hσc)
    exact (h₁.subtype_mk _).prodMk (h₂.subtype_mk _)

@[simp] theorem split_apply (σ : L →+* L) (hσ : Function.Involutive σ)
    (hσc : Continuous σ) (δ : L) (hδ0 : δ ≠ 0) (hδ : σ δ = -δ)
    (p : skew σ × skew σ) :
    split σ hσ hσc δ hδ0 hδ p = (p.1 : L) + δ * (p.2 : L) := rfl

end Topology

end K124.UnitaryNeighbors.RankThreeHaar
