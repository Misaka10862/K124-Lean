import Cyclotomic311Periods
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace K124.Period311
open NumberField
open scoped BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
local instance : Fact (Nat.Prime 311) := ⟨by decide⟩
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {311} ℚ K] {ζ : K}

theorem independent_powers (hζ : IsPrimitiveRoot ζ 311) : LinearIndependent ℚ (powerValue ζ) := by
  let pb := hζ.powerBasis ℚ
  have hd : pb.dim = 310 := pb.finrank.symm.trans
    ((IsCyclotomicExtension.Rat.finrank 311 K).trans (Nat.totient_prime (by decide)))
  let idx (a : Exponent) : Fin pb.dim := ⟨(a : ZMod 311).val - 1, by
    rw [hd]
    have hlt := ZMod.val_lt (a : ZMod 311)
    omega⟩
  have inj : Function.Injective idx := by
    intro u v huv
    apply Units.ext
    apply ZMod.val_injective 311
    have hpos := ZMod.val_pos.mpr u.ne_zero
    have hpos' := ZMod.val_pos.mpr v.ne_zero
    have h := congrArg Fin.val huv
    change (u : ZMod 311).val - 1 = (v : ZMod 311).val - 1 at h
    omega
  let mul := (Units.mk0 ζ (hζ.ne_zero (by decide))).mulRightLinearEquiv ℚ
  let b := pb.basis.map mul
  have he (a : Exponent) : b (idx a) = powerValue ζ a := by
    change (pb.basis (idx a)) * ζ = ζ ^ (a : ZMod 311).val
    rw [pb.basis_eq_pow]
    change ζ ^ ((a : ZMod 311).val-1) * ζ = _
    rw [← pow_succ]
    exact congrArg (ζ ^ ·) (by have := ZMod.val_pos.mpr a.ne_zero; omega)
  exact (show (b ∘ idx) = powerValue ζ from funext he) ▸ (b.linearIndependent.comp idx inj)

theorem independent_period_values (hζ : IsPrimitiveRoot ζ 311) :
    LinearIndependent ℚ (periodValue ζ) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a h j
  have hv (i : Fin 5) (u : Exponent) :
      a i • (if character u = label i then powerValue ζ u else 0) =
        (if character u = label i then a i else 0) • powerValue ζ u := by
    split <;> simp
  simp only [periodValue, Finset.smul_sum, hv] at h
  rw [Finset.sum_comm] at h
  simp only [← Finset.sum_smul] at h
  have k := (Fintype.linearIndependent_iff.mp (independent_powers hζ)) _ h (generator ^ j.val)
  simpa only [character_generator, label_injective.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, if_true] using k

theorem independent_periods (hζ : IsPrimitiveRoot ζ 311) : LinearIndependent ℚ (period hζ) :=
  LinearIndependent.of_comp (weight63FixedField 311 K).val.toLinearMap (independent_period_values hζ)

def basis (hζ : IsPrimitiveRoot ζ 311) :
    Module.Basis (Fin 5) ℚ (weight63FixedField 311 K) :=
  basisOfLinearIndependentOfCardEqFinrank (independent_periods hζ) (by
    rw [Fintype.card_fin, weight63FixedField_degree]
    decide)

@[simp] theorem basis_apply (hζ : IsPrimitiveRoot ζ 311) (j : Fin 5) :
    basis hζ j = period hζ j := by
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank (independent_periods hζ) _) j

#print axioms independent_powers
#print axioms basis
#print axioms basis_apply
end K124.Period311
