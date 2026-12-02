import Formalism.SatakeDualWeyl.StatementF
import Formalism.SatakeDualWeyl.AdelicIwasawaHecke.Stabstd

/-!
Stage 20: identify the literal `Formalism.UG.KU` used by the existing
unitary principal series as the full stabilizer of the original integral
lattice.  Construct its integral lift and reduction determinant without
assuming that a full lattice stabilizer is a connected parahoric.

All groups below are the existing `GU`, `KU`, `stdLat` and `stabGL`.
This file makes no building-theoretic or local-packet assertion.
-/

noncomputable section

open Matrix Formalism.UG

namespace K124.KPlusGeometry20

variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
  (σ : L →+* L) (n : ℕ)

/-- The actual full integral group in `psU` is the stabilizer of the
original standard lattice.  This does not identify its connected model. -/
theorem KU_eq_fullStabilizer :
    KU σ n = (stabGL (stdLat (n := Fin n) (A := L) (intL L))).comap
      (GU σ n).subtype := by
  have hs := Formalism.UG.P.stabilizer_standard_lattice L (intL L) (Fin n)
    (show Function.Injective (algebraMap (intL L) L) from Subtype.val_injective)
  ext g
  change (g.val ∈ GU σ n ∧ g.val ∈ (bc (n := Fin n) (intL L).subtype).range) ↔
    g.val ∈ stabGL (stdLat (n := Fin n) (A := L) (intL L))
  rw [hs]
  exact and_iff_right g.property

/-- Pointwise preservation, in both directions, of the actual integral
lattice is exactly membership of the original full `KU`. -/
theorem mem_KU_iff_preserves_lattice (g : GU σ n) :
    g ∈ KU σ n ↔ ∀ x : Fin n → L,
      x ∈ stdLat (n := Fin n) (A := L) (intL L) ↔
        g.val.val *ᵥ x ∈ stdLat (n := Fin n) (A := L) (intL L) := by
  rw [KU_eq_fullStabilizer]
  rfl

private theorem bc_integer_injective :
    Function.Injective (bc (n := Fin n) (intL L).subtype) := by
  intro A B h
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact Subtype.ext (congrArg (fun U : GL (Fin n) L => U.val i j) h)

/-- The integral matrix unit already present in the definition of KU. -/
def integralLift (k : KU σ n) : GL (Fin n) (intL L) :=
  Classical.choose ((Subgroup.mem_inf.1 (Subgroup.mem_subgroupOf.1 k.property)).2)

theorem integralLift_spec (k : KU σ n) :
    bc (intL L).subtype (integralLift σ n k) = k.val.val :=
  Classical.choose_spec ((Subgroup.mem_inf.1 (Subgroup.mem_subgroupOf.1 k.property)).2)

/-- Uniqueness of the integral lift proves actual multiplicativity. -/
def integralLiftHom : KU σ n →* GL (Fin n) (intL L) where
  toFun := integralLift σ n
  map_one' := by
    apply bc_integer_injective n
    rw [integralLift_spec, map_one]
    rfl
  map_mul' k h := by
    apply bc_integer_injective n
    rw [integralLift_spec, map_mul, integralLift_spec, integralLift_spec]
    rfl

/-- Reduction determinant of the actual integral lift, for a specified
residue map.  Specialization uses the original completed residue field. -/
def residueDeterminant {κ : Type} [Field κ] (red : intL L →+* κ) :
    KU σ n →* κˣ :=
  (Units.map (Matrix.detMonoidHom : Matrix (Fin n) (Fin n) κ →* κ)).comp
    ((GeneralLinearGroup.map red).comp (integralLiftHom σ n))

theorem residueDeterminant_val {κ : Type} [Field κ] (red : intL L →+* κ)
    (k : KU σ n) :
    (residueDeterminant σ n red k : κ) =
      Matrix.det (red.mapMatrix (integralLift σ n k).val) := rfl

/-- The actual central matrix -I in the same antidiagonal unitary group. -/
def minusIdentity : GU σ n :=
  ⟨-1, by
    change cT σ (-1 : Matrix (Fin n) (Fin n) L) * antiJ L n * (-1) = antiJ L n
    have hct : cT σ (-1 : Matrix (Fin n) (Fin n) L) = -1 := by
      simp [cT, Matrix.map_neg, Matrix.map_one]
    rw [hct]
    simp⟩

@[simp] theorem minusIdentity_val : (minusIdentity σ n).val.val = -1 := rfl

@[simp] theorem minusIdentity_mul_self :
    minusIdentity σ n * minusIdentity σ n = 1 := by
  apply Subtype.ext
  apply Units.ext
  change (-1 : Matrix (Fin n) (Fin n) L) * (-1) = 1
  simp

theorem minusIdentity_central (g : GU σ n) :
    g * minusIdentity σ n = minusIdentity σ n * g := by
  apply Subtype.ext
  apply Units.ext
  change g.val.val * (-1) = (-1) * g.val.val
  simp

/-- The full lattice stabilizer contains -I, with its actual integral
lift.  No assertion about a connected parahoric is inserted here. -/
def minusIdentityIntegral : KU σ n :=
  ⟨minusIdentity σ n, by
    change (minusIdentity σ n).val ∈ GU σ n ∧
      (minusIdentity σ n).val ∈ (bc (n := Fin n) (intL L).subtype).range
    refine ⟨(minusIdentity σ n).property, -1, ?_⟩
    apply Units.ext
    change (intL L).subtype.mapMatrix (-1 : Matrix (Fin n) (Fin n) (intL L)) = -1
    rw [map_neg, map_one]⟩

@[simp] theorem integralLift_minusIdentity :
    integralLift σ n (minusIdentityIntegral σ n) = -1 := by
  apply bc_integer_injective n
  rw [integralLift_spec]
  apply Units.ext
  change (-1 : Matrix (Fin n) (Fin n) L) =
    (intL L).subtype.mapMatrix (-1 : Matrix (Fin n) (Fin n) (intL L))
  rw [map_neg, map_one]

/-- In rank three the actual central integral element maps to -1. -/
theorem residueDeterminant_minusIdentity_three {κ : Type} [Field κ]
    (red : intL L →+* κ) :
    residueDeterminant σ 3 red (minusIdentityIntegral σ 3) = -1 := by
  apply Units.ext
  rw [residueDeterminant_val, integralLift_minusIdentity]
  change Matrix.det (red.mapMatrix (-1 : Matrix (Fin 3) (Fin 3) (intL L))) = -1
  rw [map_neg, map_one]
  norm_num [Matrix.det_neg]

#print axioms KU_eq_fullStabilizer
#print axioms mem_KU_iff_preserves_lattice
#print axioms integralLiftHom
#print axioms residueDeterminant_minusIdentity_three

end K124.KPlusGeometry20

end
