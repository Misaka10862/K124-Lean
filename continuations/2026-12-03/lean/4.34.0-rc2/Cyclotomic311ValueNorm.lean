import Cyclotomic311ProductTable
import Weight63Discriminant
import Mathlib.NumberTheory.NumberField.Norm

noncomputable section
namespace K124.Period311
open NumberField
open scoped BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
local instance : Fact (Nat.Prime 311) := ⟨by decide⟩
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {311} ℚ K] {ζ : K}

def vecMul (v w : Vec) (k : Fin 5) : ℤ :=
  ∑ i, ∑ j, v i * w j * productCoeff i j k
def rotate (v : Vec) (i : Fin 5) : ℤ := v (i-1)
def normVec (v : Vec) : Vec :=
  let a := rotate v
  let b := rotate a
  let c := rotate b
  vecMul (vecMul (vecMul (vecMul v a) b) c) (rotate c)

theorem value_sum (hζ : IsPrimitiveRoot ζ 311) {ι : Type*} [Fintype ι] (f : ι → Vec) :
    value hζ (fun k=>∑ t,f t k) = ∑ t,value hζ (f t) := by
  simp only [value, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem value_scale (hζ : IsPrimitiveRoot ζ 311) (r : ℤ) (v : Vec) :
    value hζ (fun k=>r*v k) = (r:weight63FixedField 311 K)*value hζ v := by
  simp only [value, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem value_mul (hζ : IsPrimitiveRoot ζ 311) (v w : Vec) :
    value hζ v * value hζ w = value hζ (vecMul v w) := by
  have hi (i j : Fin 5) : ((v i : weight63FixedField 311 K)*period hζ i) *
      ((w j : weight63FixedField 311 K)*period hζ j) =
        value hζ (fun k=> v i*w j*productCoeff i j k) := by
    rw [value_scale, Int.cast_mul, ← basis_mul hζ]
    ring
  calc
    _ = ∑ i, ∑ j, ((v i : weight63FixedField 311 K)*period hζ i) * ((w j : weight63FixedField 311 K)*period hζ j) := by
      unfold value
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _; rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [hi]
      unfold vecMul
      rw [value_sum]
      apply Finset.sum_congr rfl
      intro i _; rw [value_sum]

theorem value_rational (hζ : IsPrimitiveRoot ζ 311) (a : ℤ) :
    value hζ (fun _ => -a) = (a : weight63FixedField 311 K) := by
  have heq : liftVec (fun _=> -a) = fun t => (if t=0 then a else 0) + (-a) := by
    funext t
    by_cases ht : t=0
    · subst t; simp [liftVec_zero]
    · obtain ⟨k,hk⟩ := nonzero_has_label t ht
      rw [liftVec_at hk]
      simp [ht]
  apply Subtype.ext
  change (value hζ (fun _=> -a) : K) = (a:K)
  rw [← fourier_liftVec hζ, heq, fourier_add, fourier_constant hζ, add_zero]
  simp [fourier, ite_mul]

theorem value_isIntegral (hζ : IsPrimitiveRoot ζ 311) (v : Vec) : IsIntegral ℤ (value hζ v) := by
  apply IsIntegral.sum
  intro i _
  exact (isIntegral_intCast _).mul (period_isIntegral hζ i)

def integerValue (hζ : IsPrimitiveRoot ζ 311) (v : Vec) : 𝓞 (weight63FixedField 311 K) :=
  ⟨value hζ v,value_isIntegral hζ v⟩

theorem gen_period (hζ : IsPrimitiveRoot ζ 311) (j : Fin 5) :
    (IsCyclotomicExtension.Rat.galEquivZMod 311 K).symm generator (periodValue ζ j) =
      periodValue ζ (j+1) := by
  let g := (IsCyclotomicExtension.Rat.galEquivZMod 311 K).symm generator
  have hg : IsCyclotomicExtension.Rat.galEquivZMod 311 K g = generator := MulEquiv.apply_symm_apply _ _
  have hstep : ∀ k : Fin 5, label (k+1)=character generator*label k := by decide +kernel
  have hn : character generator ≠ 0 := pow_ne_zero _ generator.ne_zero
  let f (u : Exponent) := if character u=label (j+1) then powerValue ζ u else 0
  change g (∑ u,if character u=label j then powerValue ζ u else 0) = ∑ u,f u
  rw [map_sum, ← Equiv.sum_comp (Equiv.mulLeft generator) f]
  apply Finset.sum_congr rfl
  intro u _
  change g (if character u=label j then powerValue ζ u else 0) = if character (generator*u)=label (j+1) then powerValue ζ (generator*u) else 0
  simp only [apply_ite g, map_zero, automorphism_powerValue hζ, hg, character_mul, hstep, mul_right_inj' hn]

theorem norm_rotate (hζ : IsPrimitiveRoot ζ 311) (v : Vec) :
    Algebra.norm ℚ (value hζ (rotate v)) = Algebra.norm ℚ (value hζ v) := by
  let F := weight63FixedField 311 K
  let : IsGalois ℚ F := galois_weightField 311 K
  let g := (IsCyclotomicExtension.Rat.galEquivZMod 311 K).symm generator
  let s := g.restrictNormal F
  have hs (i : Fin 5) : s (period hζ i) = period hζ (i+1) := by
    apply Subtype.ext
    exact (g.restrictNormal_commutes F (period hζ i)).trans (gen_period hζ i)
  have he : s (value hζ v) = value hζ (rotate v) := by
    unfold value
    rw [map_sum]
    simp only [map_mul,map_intCast,hs]
    let f (j : Fin 5) := ((rotate v j : ℤ) : F) * period hζ j
    have hh := Equiv.sum_comp (Equiv.addRight (1 : Fin 5)) f
    change (∑ i, (v (i+1-1) : F) * period hζ (i+1)) = ∑ i,(v (i-1) : F)*period hζ i at hh
    simpa only [rotate, add_sub_cancel_right] using hh
  rw [← he]
  exact Algebra.norm_eq_of_algEquiv s _

theorem fieldNorm_of_certificate (hζ : IsPrimitiveRoot ζ 311) (v : Vec) (a : ℤ)
    (hc : normVec v = fun _ => -a) : Algebra.norm ℚ (value hζ v) = (a:ℚ) := by
  let F := weight63FixedField 311 K
  have h5 : Module.finrank ℚ F = 5 := (weight63FixedField_degree 311 K).trans (by decide)
  have h1 : Algebra.norm ℚ (value hζ (normVec v)) = (Algebra.norm ℚ (value hζ v)) ^ 5 := by
    simp only [normVec, ←value_mul, map_mul, norm_rotate]
    ring
  apply (show Odd 5 from by decide).pow_injective
  calc
    _ = Algebra.norm ℚ (value hζ (normVec v)) := h1.symm
    _ = Algebra.norm ℚ (a : F) := by rw [hc, value_rational hζ]
    _ = _ := by
      simpa only [map_intCast, h5] using Algebra.norm_algebraMap (R := ℚ) (S := F) (a:ℚ)

#print axioms value_mul
#print axioms fieldNorm_of_certificate
end K124.Period311
