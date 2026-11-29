import GaussianEtaAtlases
import GaussianOddCharacters
import Mathlib.Tactic

namespace K124

open UpperHalfPlane ModularForm CongruenceSubgroup ModularGroup UpperTheory.V.Af
open scoped BigOperators Matrix MatrixGroups ModularForm

noncomputable section

set_option maxHeartbeats 2500000

def gaussianC4EtaExponents (j : ℕ) : Fin 4 → ℤ :=
  fun i => (![484, -238, 4, 0] : Fin 4 → ℤ) i + (j : ℤ) * ![-4, 2, -2, 4] i

def gaussianC8EtaExponents (j : ℕ) : Fin 4 → ℤ :=
  fun i => (![490, -243, 1, 2] : Fin 4 → ℤ) i + (j : ℤ) * ![-4, 2, -2, 4] i

def gaussianJplusEtaExponents (j : ℕ) : Fin 5 → ℤ :=
  fun i => (![240, -120, 6, 0, 0] : Fin 5 → ℤ) i + (j : ℤ) * ![-2, 1, 0, -1, 2] i

theorem gaussianC4CuspOrders (j : ℕ) (i : Fin 4) :
    gaussianEightEtaAtlas.orderTimesTwentyFour (gaussianC4EtaExponents j) i =
      ![24 * ((j : ℤ) + 1), 24 * (122 - (j : ℤ)), 24, 24] i := by
  fin_cases i <;>
    norm_num [EtaCuspAtlas.orderTimesTwentyFour, gaussianEightEtaAtlas, gaussianEightCuspFrequencies,
      gaussianC4EtaExponents, Fin.sum_univ_succ] <;> ring

theorem gaussianC8CuspOrders (j : ℕ) (i : Fin 4) :
    gaussianEightEtaAtlas.orderTimesTwentyFour (gaussianC8EtaExponents j) i =
      ![24 * ((j : ℤ) + 1), 24 * (123 - (j : ℤ)), 12, 12] i := by
  fin_cases i <;>
    norm_num [EtaCuspAtlas.orderTimesTwentyFour, gaussianEightEtaAtlas, gaussianEightCuspFrequencies,
      gaussianC8EtaExponents, Fin.sum_univ_succ] <;> ring

theorem gaussianJplusCuspOrders (j : ℕ) (i : Fin 6) :
    gaussianSixteenEtaAtlas.orderTimesTwentyFour (gaussianJplusEtaExponents j) i =
      ![24 * ((j : ℤ) + 1), 24 * (121 - (j : ℤ)), 24, 24, 24, 24] i := by
  fin_cases i <;>
    norm_num [EtaCuspAtlas.orderTimesTwentyFour, gaussianSixteenEtaAtlas, gaussianSixteenCuspFrequencies,
      gaussianJplusEtaExponents, Fin.sum_univ_succ] <;> ring

private theorem oddWeightNeg {N k : ℕ} {χ : DirichletCharacter ℂ N}
    (hk : Odd k) (hχ : χ.Odd) (f : ℍ → ℂ) :
    f ∣[(k : ℤ)] (-1 : SL(2, ℤ)) = χ (-1) • f := by
  have hDen (z : ℍ) : denom (-1 : SL(2, ℤ)) z = -1 := by
    rw [ModularGroup.denom_apply]
    simp
  have hPow : (-1 : ℂ) ^ (-(k : ℤ)) = -1 := by
    rw [zpow_neg, zpow_natCast, hk.neg_one_pow, inv_neg, inv_one]
  ext z : 1
  rw [SL_slash_apply, SL_neg_smul, one_smul, hDen, hPow, show χ (-1) = -1 from hχ]
  simp

private theorem parabolicChiFourEight (i : Fin 4) :
    gaussianChiFour (by decide : 4 ∣ 8) ((gaussianEightParabolics i 1 1 : ℤ) : ZMod 8) = 1 := by
  let d := gaussianEightParabolics i 1 1
  have hχ : ∀ j : Fin 4,
      ZMod.χ₄ (gaussianEightParabolics j 1 1 : ZMod 4) = 1 := by decide
  have hWitness : ∀ j : Fin 4,
      (gaussianEightParabolics j 1 1 : ℤ) * (![1, 1, 5, 5] : Fin 4 → ℤ) j =
        1 + 8 * (![0, 0, 3, 3] : Fin 4 → ℤ) j := by decide
  have hUnit : IsCoprime d (8 : ℤ) := by
    refine ⟨(![1, 1, 5, 5] : Fin 4 → ℤ) i, -(![0, 0, 3, 3] : Fin 4 → ℤ) i, ?_⟩
    dsimp only [d]
    linear_combination hWitness i
  rw [gaussianChiFourAtInt (by decide : 4 ∣ 8) d hUnit, hχ i, Int.cast_one]

private theorem parabolicChiMinusEight (i : Fin 4) :
    gaussianChiMinusEight ((gaussianEightParabolics i 1 1 : ℤ) : ZMod 8) =
      (((![1, 1, -1, -1] : Fin 4 → ℤ) i : ℤ) : ℂ) := by
  have h : ∀ j : Fin 4,
      ZMod.χ₈' (gaussianEightParabolics j 1 1 : ZMod 8) =
        (![1, 1, -1, -1] : Fin 4 → ℤ) j := by decide
  exact congrArg (fun s : ℤ => (s : ℂ)) (h i)

private theorem parabolicChiFourSixteen (i : Fin 6) :
    gaussianChiFour (by decide : 4 ∣ 16) ((gaussianSixteenParabolics i 1 1 : ℤ) : ZMod 16) = 1 := by
  let d := gaussianSixteenParabolics i 1 1
  have hχ : ∀ j : Fin 6,
      ZMod.χ₄ (gaussianSixteenParabolics j 1 1 : ZMod 4) = 1 := by decide
  have hWitness : ∀ j : Fin 6,
      (gaussianSixteenParabolics j 1 1 : ℤ) * (![1, 1, 9, 13, 5, 9] : Fin 6 → ℤ) j =
        1 + 16 * (![0, 0, 5, 4, -1, 5] : Fin 6 → ℤ) j := by decide
  have hUnit : IsCoprime d (16 : ℤ) := by
    refine ⟨(![1, 1, 9, 13, 5, 9] : Fin 6 → ℤ) i, -(![0, 0, 5, 4, -1, 5] : Fin 6 → ℤ) i, ?_⟩
    dsimp only [d]
    linear_combination hWitness i
  rw [gaussianChiFourAtInt (by decide : 4 ∣ 16) d hUnit, hχ i, Int.cast_one]

private theorem phaseOfTwentyFourMul (x : ℤ) : etaTranslationPhase (24 * x) = 1 := by
  have h : (24 * x) % 24 = 0 := by omega
  rw [etaTranslationPhaseOfRemainder (Or.inl h), if_pos h]

private theorem phaseOfTwelve : etaTranslationPhase 12 = -1 := by
  have h : (12 : ℤ) % 24 = 12 := by decide
  rw [etaTranslationPhaseOfRemainder (Or.inr h), if_neg (by rw [h]; decide)]

def gaussianC4EtaForm (j : Fin 122) :
    {f : CuspForm (Gamma1 8) 125 // HasChar 125 (gaussianChiFour (by decide : 4 ∣ 8)) f} :=
  etaCuspFormOfAtlas gaussianEightEtaAtlas (gaussianC4EtaExponents j.val)
    (by norm_num [gaussianC4EtaExponents, Fin.sum_univ_succ] <;> ring)
    (oddWeightNeg (by decide : Odd 125) (gaussianChiFourOdd _) _)
    (by
      intro i
      change etaTranslationPhase _ =
        gaussianChiFour (by decide : 4 ∣ 8) ((gaussianEightParabolics i 1 1 : ℤ) : ZMod 8)
      rw [parabolicChiFourEight, gaussianC4CuspOrders]
      fin_cases i
      · exact phaseOfTwentyFourMul ((j.val : ℤ) + 1)
      · exact phaseOfTwentyFourMul (122 - (j.val : ℤ))
      all_goals exact phaseOfTwentyFourMul 1
    )
    (by
      intro i
      rw [gaussianC4CuspOrders]
      have hj := j.isLt
      fin_cases i
      · change 0 < 24 * ((j.val : ℤ) + 1)
        omega
      · change 0 < 24 * (122 - (j.val : ℤ))
        omega
      all_goals exact (by decide : 0 < (24 : ℤ)))

def gaussianC8EtaForm (j : Fin 123) :
    {f : CuspForm (Gamma1 8) 125 // HasChar 125 gaussianChiMinusEight f} :=
  etaCuspFormOfAtlas gaussianEightEtaAtlas (gaussianC8EtaExponents j.val)
    (by norm_num [gaussianC8EtaExponents, Fin.sum_univ_succ] <;> ring)
    (oddWeightNeg (by decide : Odd 125) gaussianChiMinusEightOdd _)
    (by
      intro i
      change etaTranslationPhase _ =
        gaussianChiMinusEight ((gaussianEightParabolics i 1 1 : ℤ) : ZMod 8)
      rw [parabolicChiMinusEight, gaussianC8CuspOrders]
      fin_cases i
      · change etaTranslationPhase (24 * ((j.val : ℤ) + 1)) = ((1 : ℤ) : ℂ)
        rw [Int.cast_one, phaseOfTwentyFourMul]
      · change etaTranslationPhase (24 * (123 - (j.val : ℤ))) = ((1 : ℤ) : ℂ)
        rw [Int.cast_one, phaseOfTwentyFourMul]
      all_goals
        change etaTranslationPhase 12 = ((-1 : ℤ) : ℂ)
        simpa only [Int.cast_neg, Int.cast_one] using phaseOfTwelve)
    (by
      intro i
      rw [gaussianC8CuspOrders]
      have hj := j.isLt
      fin_cases i
      · change 0 < 24 * ((j.val : ℤ) + 1)
        omega
      · change 0 < 24 * (123 - (j.val : ℤ))
        omega
      all_goals exact (by decide : 0 < (12 : ℤ)))

def gaussianJplusEtaForm (j : Fin 121) :
    {f : CuspForm (Gamma1 16) 63 // HasChar 63 (gaussianChiFour (by decide : 4 ∣ 16)) f} :=
  etaCuspFormOfAtlas gaussianSixteenEtaAtlas (gaussianJplusEtaExponents j.val)
    (by norm_num [gaussianJplusEtaExponents, Fin.sum_univ_succ] <;> ring)
    (oddWeightNeg (by decide : Odd 63) (gaussianChiFourOdd _) _)
    (by
      intro i
      change etaTranslationPhase _ =
        gaussianChiFour (by decide : 4 ∣ 16) ((gaussianSixteenParabolics i 1 1 : ℤ) : ZMod 16)
      rw [parabolicChiFourSixteen, gaussianJplusCuspOrders]
      fin_cases i
      · exact phaseOfTwentyFourMul ((j.val : ℤ) + 1)
      · exact phaseOfTwentyFourMul (121 - (j.val : ℤ))
      all_goals exact phaseOfTwentyFourMul 1
    )
    (by
      intro i
      rw [gaussianJplusCuspOrders]
      have hj := j.isLt
      fin_cases i
      · change 0 < 24 * ((j.val : ℤ) + 1)
        omega
      · change 0 < 24 * (121 - (j.val : ℤ))
        omega
      all_goals exact (by decide : 0 < (24 : ℤ)))

#print axioms gaussianC4EtaForm
#print axioms gaussianC8EtaForm
#print axioms gaussianJplusEtaForm

end

end K124
