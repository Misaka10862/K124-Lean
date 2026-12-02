import Weight63FixedField
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.ClassNumber

noncomputable section
namespace K124.Period311
open NumberField NumberField.IsCMField NumberField.InfinitePlace
open scoped Real
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K]

theorem galois_weightField : IsGalois ℚ (weight63FixedField p K) := by
  let χ := IsCyclotomicExtension.Rat.galEquivZMod p K
  have comm (g h : Gal(K/ℚ)) : g*h=h*g := χ.injective (by rw [map_mul, map_mul, mul_comm])
  let : (weight63Subgroup p K).Normal := ⟨fun h hh g => by rwa [comm g h, mul_assoc, mul_inv_cancel, mul_one]⟩
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  exact IsGalois.of_fixedField_normal_subgroup (weight63Subgroup p K)

theorem totallyReal_weightField (hp : 2 < p) : IsTotallyReal (weight63FixedField p K) := by
  let : IsCMField K := IsCyclotomicExtension.Rat.isCMField K (S := {p}) ⟨p,by simp,hp⟩
  let c := (complexConj K).restrictScalars ℚ
  let χ := IsCyclotomicExtension.Rat.galEquivZMod p K
  have h2 : c^2=1 := by
    apply AlgEquiv.ext
    intro x
    exact complexConj_apply_apply K x
  have hc : c ∈ weight63Subgroup p K := by
    refine ⟨χ c, ?_, χ.symm_apply_apply c⟩
    change (χ c)^62=1
    rw [show (62:ℕ)=2*31 from rfl, pow_mul, ← map_pow, h2, map_one, one_pow]
  apply (isTotallyReal_iff_le_maximalRealSubfield (E := (weight63FixedField p K).toSubfield)).mpr
  intro x hx
  exact (complexConj_eq_self_iff K x).mp ((IntermediateField.mem_fixedField_iff _ _).mp hx c hc)

/-- The full field discriminant in the tower bounds both the prime support
and the exponent of the discriminant of the character field. -/
theorem discriminant_prime_power :
    ∃ k : ℕ, (discr (weight63FixedField p K)).natAbs = p^k ∧ k * ((p-1).gcd 62) ≤ p-2 := by
  let F := weight63FixedField p K
  have hp : p.Prime := Fact.out
  have hK : (discr K).natAbs = p^(p-2) := by
    rw [IsCyclotomicExtension.Rat.discr_prime p K, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    simp
  have hrel : (discr F).natAbs ^ ((p-1).gcd 62) ∣ p^(p-2) := by
    rw [← hK, ← weight63FixedField_relative_degree p K,
      natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) K (𝓞 K)]
    exact dvd_mul_left _ _
  have hd : (discr F).natAbs ∣ p^(p-2) :=
    dvd_trans (dvd_pow_self _ (by have := Nat.gcd_pos_of_pos_right (p-1) (by decide : 0<62); omega)) hrel
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp hd
  refine ⟨k,hk,?_⟩
  rw [hk, ← pow_mul] at hrel
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hrel

section At311
local instance : Fact (Nat.Prime 311) := ⟨by decide⟩
variable (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {311} ℚ K]
theorem natAbs_discr_bound_311 : (discr (weight63FixedField 311 K)).natAbs ≤ 311^4 := by
  obtain ⟨k,hk,hs⟩ := discriminant_prime_power 311 K
  rw [hk]
  apply Nat.pow_le_pow_right (by decide : 0 < 311)
  change k * 62 ≤ 309 at hs
  omega

theorem minkowski_bound_311 :
    let F := weight63FixedField 311 K
    ⌊(4 / Real.pi) ^ nrComplexPlaces F *
      ((Module.finrank ℚ F).factorial / (Module.finrank ℚ F : ℝ) ^ Module.finrank ℚ F *
      Real.sqrt |(discr F : ℝ)|)⌋₊ ≤ 3714 := by
  let F := weight63FixedField 311 K
  let : IsTotallyReal F := totallyReal_weightField 311 K (by decide)
  have h5 : Module.finrank ℚ F = 5 := (weight63FixedField_degree 311 K).trans (by decide)
  have hd : |(discr F : ℝ)| ≤ (311:ℝ)^4 := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast natAbs_discr_bound_311 K
  have hr : Real.sqrt |(discr F : ℝ)| ≤ 96721 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num at hd ⊢; exact hd⟩)
  dsimp only
  rw [IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, one_mul, h5]
  apply Nat.le_of_lt_succ
  apply (Nat.floor_lt' (by decide : 3714+1≠0)).mpr
  norm_num [Nat.factorial]
  linarith

#print axioms galois_weightField
#print axioms totallyReal_weightField
#print axioms discriminant_prime_power
#print axioms minkowski_bound_311
end At311
end K124.Period311
