import LevelThreeCuspNorm
import QExpansionPeriodOrder
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

namespace K124

open UpperHalfPlane ModularGroup CongruenceSubgroup UpperTheory.V.Af
open scoped MatrixGroups ModularForm

local notation "Γ₃" => (Gamma 3 : Subgroup (GL (Fin 2) ℝ))
local notation "Γ₁₃" => (Gamma1 3 : Subgroup (GL (Fin 2) ℝ))

private theorem expansionOfPrincipalTranslateNeZero {k : ℤ} {f : CuspForm Γ₁₃ k}
    (hf : f ≠ 0) (γ : SL(2, ℤ)) : qExpansion 3 (principalThreeTranslate f γ) ≠ 0 := by
  intro h
  let g : ModularForm Γ₃ k := ModularFormClass.modularForm (principalThreeTranslate f γ)
  have hg : g = 0 :=
    (ModularForm.qExpansion_eq_zero_iff (by norm_num : 0 < (3 : ℝ)) three_mem_principalThreePeriods g).mp h
  have hfun : (⇑f ∣[k] γ) = (0 : ℍ → ℂ) := by
    change (g : ℍ → ℂ) = 0
    rw [hg]
    rfl
  apply hf
  have hzero := (SlashAction.slash_eq_zero_iff k γ (⇑f)).mp hfun
  exact CuspForm.ext fun z => congrFun hzero z

private theorem principalTranslateOrderPositive {k : ℤ} (f : CuspForm Γ₁₃ k) (γ : SL(2, ℤ)) :
    1 ≤ (qExpansion 3 (principalThreeTranslate f γ)).order := by
  refine PowerSeries.nat_le_order _ 1 fun i hi => ?_
  obtain rfl : i = 0 := by omega
  exact CuspFormClass.qExpansion_coeff_zero (principalThreeTranslate f γ)
    (by norm_num) three_mem_principalThreePeriods

/-- The four-translate norm turns vanishing through the `r - 1` coefficient
into order at least `2(r + 1)` at level one. The extra unit comes from
the three cusp translates of period three. -/
theorem levelThreeCuspEqZeroOfVanishing {k r : ℕ} {χ : DirichletCharacter ℂ 3}
    (f : CuspForm Γ₁₃ (k : ℤ)) (hf : HasChar k χ f) (hb : 8 * k / 12 < 2 * (r + 1))
    (hc : ∀ i < r, (qExpansion 1 f).coeff i = 0) : f = 0 := by
  by_contra hne
  let N := levelThreeCuspNorm f hf
  let Q (γ : SL(2, ℤ)) := qExpansion 3 (principalThreeTranslate f γ)
  have hOrd : (r : ℕ∞) ≤ (qExpansion 1 f).order := PowerSeries.nat_le_order _ _ hc
  have hpos : 0 < (3 : ℝ) := by norm_num
  have hper3 : Function.Periodic (⇑f ∘ ofComplex) ((3 : ℝ) : ℂ) := by
    simpa only [principalThreeTranslate_coe, SlashAction.slash_one] using
      SlashInvariantFormClass.periodic_comp_ofComplex (principalThreeTranslate f 1)
        three_mem_principalThreePeriods
  have hQone : (↑(3 * r : ℕ) : ℕ∞) ≤ (Q 1).order := by
    have hperiod := qExpansionOrderOfNatPeriod (m := 3) (by decide)
      (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_levelThreePeriods)
      hper3 f.holo' (ModularFormClass.bdd_at_infty f)
    simp only [Nat.cast_ofNat] at hperiod
    rw [show Q 1 = qExpansion 3 f by simp [Q], hperiod, ENat.natCast_mul]
    exact (ENat.mul_le_mul_left_iff (by norm_num : (3 : ℕ∞) ≠ 0)
      (by norm_num : (3 : ℕ∞) ≠ ⊤)).mpr hOrd
  have hQpos (γ : SL(2, ℤ)) : 1 ≤ (Q γ).order := principalTranslateOrderPositive f γ
  have hOrd3 : (3 : ℕ∞) * (↑(2 * (r + 1) : ℕ) : ℕ∞) ≤ (qExpansion 3 N).order := by
    rw [qExpansionThreeOfCuspNorm f hf]
    change _ ≤ ((Q 1 * Q 1) * (Q S * Q S) * (Q (S * T) * Q (S * T)) *
      (Q (S * T * T) * Q (S * T * T))).order
    simp only [PowerSeries.order_mul]
    calc
      _ = (↑(3 * r : ℕ) + ↑(3 * r : ℕ)) + (1 + 1) + (1 + 1) + (1 + 1) := by
        push_cast
        ring
      _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add hQone hQone)
        (add_le_add (hQpos S) (hQpos S))) (add_le_add (hQpos (S * T)) (hQpos (S * T))))
        (add_le_add (hQpos (S * T * T)) (hQpos (S * T * T)))
  have hpN : (3 : ℝ) ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [Subgroup.strictPeriods_SL2Z, AddSubgroup.mem_zmultiples_iff]
    exact ⟨3, by norm_num⟩
  have hNperiod := qExpansionOrderOfNatPeriod (m := 3) (by decide)
    (SlashInvariantFormClass.periodic_comp_ofComplex N one_mem_strictPeriods_SL)
    (SlashInvariantFormClass.periodic_comp_ofComplex N hpN) N.holo'
    (ModularFormClass.bdd_at_infty N)
  simp only [Nat.cast_ofNat] at hNperiod
  rw [hNperiod] at hOrd3
  have hOrd1 := (ENat.mul_le_mul_left_iff (by norm_num : (3 : ℕ∞) ≠ 0)
    (by norm_num : (3 : ℕ∞) ≠ ⊤)).mp hOrd3
  have hWeight : ((k : ℤ) + k) + (k + k : ℤ) + (k + k : ℤ) + (k + k : ℤ) =
      ((8 * k : ℕ) : ℤ) := by push_cast; ring
  have hThreshold : (((k : ℤ) + k) + (k + k : ℤ) + (k + k : ℤ) + (k + k : ℤ)).toNat / 12 =
      8 * k / 12 := by rw [hWeight, Int.toNat_natCast]
  have hNz : N = 0 := by
    apply ModularForm.sturm_bound_levelOne
    rw [hThreshold]
    exact (ENat.natCast_lt_natCast.mpr hb).trans_le hOrd1
  have hQne (γ : SL(2, ℤ)) : Q γ ≠ 0 := expansionOfPrincipalTranslateNeZero hne γ
  have hQN : qExpansion 3 N ≠ 0 := by
    rw [qExpansionThreeOfCuspNorm f hf]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hQne 1) (hQne 1))
      (mul_ne_zero (hQne S) (hQne S))) (mul_ne_zero (hQne (S * T)) (hQne (S * T))))
      (mul_ne_zero (hQne (S * T * T)) (hQne (S * T * T)))
  exact hQN (by rw [hNz]; exact qExpansion_zero 3)

theorem levelThreeCuspEqOfInitialCoefficients {k d : ℕ} {χ : DirichletCharacter ℂ 3}
    {f g : CuspForm Γ₁₃ (k : ℤ)} (hf : HasChar k χ f) (hg : HasChar k χ g)
    (hb : 8 * k / 12 < 2 * (d + 2))
    (he : ∀ i : Fin d, (qExpansion 1 f).coeff (i.val + 1) = (qExpansion 1 g).coeff (i.val + 1)) :
    f = g := by
  have hchar : HasChar k χ (f - g : CuspForm Γ₁₃ (k : ℤ)) := by
    intro γ hγ
    change ((f : ℍ → ℂ) - (g : ℍ → ℂ)) ∣[(k : ℤ)] γ = _
    change _ = χ (γ 1 1 : ZMod 3) • ((f : ℍ → ℂ) - (g : ℍ → ℂ))
    simp only [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash,
      hf γ hγ, hg γ hγ, smul_add, smul_neg]
  apply sub_eq_zero.mp
  refine levelThreeCuspEqZeroOfVanishing (r := d + 1) (f - g) hchar (by omega) ?_
  intro i hi
  by_cases hi0 : i = 0
  · subst i
    exact CuspFormClass.qExpansion_coeff_zero (f - g) one_pos one_mem_levelThreePeriods
  · have hj : i - 1 < d := by omega
    have hp : i - 1 + 1 = i := by omega
    have he' := he ⟨i - 1, hj⟩
    change (qExpansion 1 f).coeff (i - 1 + 1) = (qExpansion 1 g).coeff (i - 1 + 1) at he'
    rw [hp] at he'
    change (qExpansion 1 ((f : ℍ → ℂ) - (g : ℍ → ℂ))).coeff i = 0
    rw [ModularForm.qExpansion_sub one_pos one_mem_levelThreePeriods f g, map_sub, he', sub_self]

/-- The first 40 positive-index coefficients determine a weight-125
level-three cusp form with a fixed character. -/
theorem levelThreeWeight125Determined {χ : DirichletCharacter ℂ 3}
    {f g : CuspForm Γ₁₃ 125} (hf : HasChar 125 χ f) (hg : HasChar 125 χ g)
    (he : ∀ i : Fin 40, (qExpansion 1 f).coeff (i.val + 1) = (qExpansion 1 g).coeff (i.val + 1)) :
    f = g :=
  levelThreeCuspEqOfInitialCoefficients hf hg (by decide) he

/-- The first 20 positive-index coefficients determine a weight-63
level-three cusp form with a fixed character. -/
theorem levelThreeWeight63Determined {χ : DirichletCharacter ℂ 3}
    {f g : CuspForm Γ₁₃ 63} (hf : HasChar 63 χ f) (hg : HasChar 63 χ g)
    (he : ∀ i : Fin 20, (qExpansion 1 f).coeff (i.val + 1) = (qExpansion 1 g).coeff (i.val + 1)) :
    f = g :=
  levelThreeCuspEqOfInitialCoefficients hf hg (by decide) he

#print axioms levelThreeCuspEqZeroOfVanishing
#print axioms levelThreeWeight125Determined
#print axioms levelThreeWeight63Determined

end K124
