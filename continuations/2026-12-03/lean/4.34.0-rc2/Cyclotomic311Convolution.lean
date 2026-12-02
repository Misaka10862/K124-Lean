import Cyclotomic311PeriodBasis

noncomputable section
namespace K124.Period311
open NumberField
open scoped BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
local instance : Fact (Nat.Prime 311) := ⟨by decide⟩
abbrev C := ZMod 311
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {311} ℚ K] {ζ : K}

def fourier (ζ : K) (f : C → ℤ) : K := ∑ x, (f x : K) * ζ^x.val
def conv (f g : C → ℤ) (t : C) : ℤ := ∑ x, f x*g (t-x)
def indicator (j : Fin 5) (x : C) : ℤ := if x^62 = label j then 1 else 0

theorem label_ne_zero (j : Fin 5) : label j ≠ 0 := pow_ne_zero _ (by decide : (17:C)≠0)

theorem fourier_add (f g : C → ℤ) : fourier ζ (fun x=>f x+g x) = fourier ζ f + fourier ζ g := by
  simp only [fourier, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem fourier_constant (hζ : IsPrimitiveRoot ζ 311) (a : ℤ) : fourier ζ (fun _=>a) = 0 := by
  have hz : ∑ x : C, ζ^x.val = 0 := by
    calc
      _ = ∑ x : Fin 311, ζ^x.val := (Equiv.sum_comp (ZMod.finEquiv 311).toEquiv (fun x : C => ζ^x.val)).symm
      _ = ∑ x ∈ Finset.range 311, ζ^x := Fin.sum_univ_eq_sum_range (fun n=>ζ^n) _
      _ = 0 := hζ.geom_sum_eq_zero (by decide)
  rw [fourier, ← Finset.mul_sum, hz, mul_zero]

theorem fourier_mul (hζ : IsPrimitiveRoot ζ 311) (f g : C → ℤ) :
    fourier ζ f * fourier ζ g = fourier ζ (conv f g) := by
  have hpow (x y : C) : ζ^(x+y).val = ζ^x.val * ζ^y.val := by
    rw [ZMod.val_add, ← pow_add]
    simpa only [← hζ.eq_orderOf] using pow_mod_orderOf ζ (x.val+y.val)
  calc
    _ = ∑ x : C, ∑ y : C, ((f x * g y : ℤ) : K) * ζ^(x+y).val := by
      unfold fourier
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [Int.cast_mul,hpow]; ring
    _ = ∑ x : C, ∑ t : C, ((f x * g (t-x) : ℤ) : K) * ζ^t.val := by
      apply Finset.sum_congr rfl
      intro x _
      simpa only [Equiv.subRight_apply, add_sub_cancel] using
        (Equiv.sum_comp (Equiv.subRight x) (fun y : C => ((f x * g y : ℤ) : K) * ζ^(x+y).val)).symm
    _ = fourier ζ (conv f g) := by
      rw [Finset.sum_comm]
      simp only [fourier, conv, Int.cast_sum, Finset.sum_mul]

theorem fourier_indicator (j : Fin 5) : fourier ζ (indicator j) = periodValue ζ j := by
  let f (x : C) := if x^62=label j then ζ^x.val else 0
  have hzero : f 0 = 0 := by simp [f, Ne.symm (label_ne_zero j)]
  have h1 : fourier ζ (indicator j) = ∑ x, f x := by
    unfold fourier
    apply Finset.sum_congr rfl
    intro x _
    simp only [indicator, f]
    split <;> simp
  rw [h1, ← Finset.sum_erase_add _ f (Finset.mem_univ (0 : C)), hzero, add_zero]
  symm
  apply Finset.sum_bij (fun (u : Exponent) _ => (u : C))
  · intro u _; simp [u.ne_zero]
  · intro u _ v _ h; exact Units.ext h
  · intro x hx
    refine ⟨Units.mk0 x (Finset.mem_erase.mp hx).1,Finset.mem_univ _,rfl⟩
  · intro u _; rfl

#print axioms fourier_constant
#print axioms fourier_mul
#print axioms fourier_indicator
end K124.Period311
