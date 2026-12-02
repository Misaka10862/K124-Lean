import Cyclotomic311Convolution

noncomputable section
namespace K124.Period311
open NumberField
open scoped BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
local instance : Fact (Nat.Prime 311) := ⟨by decide⟩

def representative (k : Fin 5) : C := (17:C)^k.val
theorem representative_character (k : Fin 5) : representative k ^ 62 = label k := (pow_mul _ _ _).symm
theorem representative_ne_zero (k : Fin 5) : representative k ≠ 0 := pow_ne_zero _ (by decide : (17:C)≠0)
theorem nonzero_has_label : ∀ t : C, t≠0 → ∃ k : Fin 5, t^62=label k := by decide +kernel

theorem indicator_translate (s t : C) (hs : s^62=1) (k : Fin 5) :
    indicator k (s*t) = indicator k t := by simp [indicator, mul_pow, hs]

theorem conv_translate (i j : Fin 5) (s t : C) (hs : s^62=1) :
    conv (indicator i) (indicator j) (s*t) = conv (indicator i) (indicator j) t := by
  have hn : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  let e : C ≃ C :=
    { toFun := fun x => s*x
      invFun := fun x => s⁻¹*x
      left_inv := fun x => by simp [←mul_assoc,hn]
      right_inv := fun x => by simp [←mul_assoc,hn] }
  unfold conv
  rw [← Equiv.sum_comp e (fun x : C => indicator i x * indicator j (s*t-x))]
  apply Finset.sum_congr rfl
  intro x _
  change indicator i (s*x) * indicator j (s*t-s*x) = _
  rw [← mul_sub, indicator_translate s x hs, indicator_translate s (t-x) hs]

abbrev Vec := Fin 5 → ℤ
def liftVec (v : Vec) (t : C) : ℤ := ∑ k, v k * indicator k t

theorem liftVec_zero (v : Vec) : liftVec v 0 = 0 := by simp [liftVec, indicator, Ne.symm (label_ne_zero _)]
theorem liftVec_at {t : C} {k : Fin 5} (ht : t^62=label k) (v : Vec) :
    liftVec v t = v k := by
  simp [liftVec,indicator,ht,label_injective.eq_iff,mul_ite]

theorem conv_eq_liftVec_add_const (i j : Fin 5) (v : Vec) (c : ℤ)
    (h0 : conv (indicator i) (indicator j) 0 = c)
    (hr : ∀ k, conv (indicator i) (indicator j) (representative k) = v k + c) :
    conv (indicator i) (indicator j) = fun t => liftVec v t + c := by
  funext t
  by_cases ht : t=0
  · subst t; rw [h0, liftVec_zero,zero_add]
  obtain ⟨k,hk⟩ := nonzero_has_label t ht
  let s := t / representative k
  have hs : s^62=1 := by
    rw [show s=t / representative k from rfl, div_pow, hk, representative_character, div_self (label_ne_zero k)]
  have hst : s * representative k = t := div_mul_cancel₀ _ (representative_ne_zero k)
  rw [liftVec_at hk]
  exact (congrArg (conv (indicator i) (indicator j)) hst.symm).trans ((conv_translate i j s _ hs).trans (hr k))

variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {311} ℚ K] {ζ : K}

def value (hζ : IsPrimitiveRoot ζ 311) (v : Vec) : weight63FixedField 311 K :=
  ∑ i, (v i : weight63FixedField 311 K) * period hζ i

theorem value_coe (hζ : IsPrimitiveRoot ζ 311) (v : Vec) :
    (value hζ v : K) = ∑ i, (v i : K)*periodValue ζ i := by
  change algebraMap (weight63FixedField 311 K) K (∑ i : Fin 5, (v i : weight63FixedField 311 K)*period hζ i) = _
  simp only [map_sum,map_mul,map_intCast]
  rfl

theorem fourier_liftVec (hζ : IsPrimitiveRoot ζ 311) (v : Vec) :
    fourier ζ (liftVec v) = (value hζ v : K) := by
  rw [value_coe]
  unfold fourier liftVec
  simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← fourier_indicator (ζ:=ζ) i]
  unfold fourier
  simp only [Finset.mul_sum, mul_assoc]

theorem mul_period_of_counts (hζ : IsPrimitiveRoot ζ 311) (i j : Fin 5) (v : Vec) (c : ℤ)
    (h0 : conv (indicator i) (indicator j) 0 = c)
    (hr : ∀ k, conv (indicator i) (indicator j) (representative k) = v k + c) :
    period hζ i * period hζ j = value hζ v := by
  apply Subtype.ext
  change periodValue ζ i * periodValue ζ j = _
  rw [← fourier_indicator i, ← fourier_indicator j, fourier_mul hζ,
    conv_eq_liftVec_add_const i j v c h0 hr, fourier_add, fourier_constant hζ,
    add_zero, fourier_liftVec hζ]

#print axioms conv_eq_liftVec_add_const
#print axioms mul_period_of_counts
end K124.Period311
