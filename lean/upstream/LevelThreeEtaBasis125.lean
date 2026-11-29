import LevelThreeEtaCuspMonomials
import LevelThreeFourierSpan
import LevelThreeEisensteinCoefficients

namespace K124

open UpperHalfPlane CongruenceSubgroup UpperTheory.V.Af
open scoped MatrixGroups ModularForm

noncomputable section

local notation "Γ₁₃" => (Gamma1 3 : Subgroup (GL (Fin 2) ℝ))

private def etaWeight123 (j : Fin 40) : CuspForm Γ₁₃ 123 :=
  (levelThreeEtaCuspMonomial (39 - j.val) j.val).mcast (by push_cast; omega)

private theorem etaWeight123HasChar (j : Fin 40) :
    HasChar 123 levelThreeOddCharacter (etaWeight123 j) := by
  have he : (39 - j.val + j.val + 2) = 41 := by omega
  have ho : Odd (39 - j.val + j.val + 2) := he.symm ▸ (by decide : Odd 41)
  have h := levelThreeEtaCuspMonomialHasChar (39 - j.val) j.val ho
  rw [levelThreeEtaCuspMonomial_coe, he] at h
  change HasChar 123 levelThreeOddCharacter (levelThreeEtaCuspMonomial (39 - j.val) j.val)
  rw [levelThreeEtaCuspMonomial_coe]
  exact h

def levelThreeWeight125EtaForms (j : Fin 40) : CuspForm Γ₁₃ 125 :=
  (etaWeight123 j).mulModularForm levelThreeEisensteinTwoModular

theorem levelThreeWeight125EtaFormsHasChar (j : Fin 40) :
    HasChar 125 levelThreeOddCharacter (levelThreeWeight125EtaForms j) := by
  intro γ hγ
  change ((etaWeight123 j : ℍ → ℂ) * levelThreeEisensteinTwo) ∣[(123 + 2 : ℤ)] γ =
    levelThreeOddCharacter (γ 1 1 : ZMod 3) • ((etaWeight123 j : ℍ → ℂ) * levelThreeEisensteinTwo)
  rw [ModularForm.mul_slash_SL2]
  change ((etaWeight123 j : ℍ → ℂ) ∣[((123 : ℕ) : ℤ)] γ) *
    (levelThreeEisensteinTwo ∣[(2 : ℤ)] γ) = _
  rw [etaWeight123HasChar j γ hγ, levelThreeEisensteinTwoInvariant γ hγ]
  ext z : 1
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem qExpansionLevelThreeWeight125EtaForms (j : Fin 40) :
    qExpansion 1 (levelThreeWeight125EtaForms j) =
      qExpansion 1 levelThreeEta0Modular ^ (39 - j.val + 1) *
        qExpansion 1 levelThreeEta1Modular ^ (j.val + 1) * qExpansion 1 levelThreeEisensteinTwoModular := by
  have h := ModularForm.qExpansion_mul_coe zero_lt_one one_mem_levelThreePeriods
    (etaWeight123 j) levelThreeEisensteinTwoModular
  change qExpansion 1 (levelThreeWeight125EtaForms j) = _ at h
  rw [h]
  change qExpansion 1 (levelThreeEtaCuspMonomial (39 - j.val) j.val) *
    qExpansion 1 levelThreeEisensteinTwoModular = _
  rw [qExpansionLevelThreeEtaCuspMonomial]

theorem levelThreeWeight125EtaFormsOrder (j : Fin 40) :
    (qExpansion 1 (levelThreeWeight125EtaForms j)).order = (↑(j.val + 1) : ℕ∞) := by
  have h := ModularForm.qExpansion_mul_coe zero_lt_one one_mem_levelThreePeriods
    (etaWeight123 j) levelThreeEisensteinTwoModular
  change qExpansion 1 (levelThreeWeight125EtaForms j) = _ at h
  rw [h, PowerSeries.order_mul, levelThreeEisensteinTwoOrder, add_zero]
  exact levelThreeEtaCuspMonomialOrder (39 - j.val) j.val

theorem levelThreeEtaFormsSpanWeight125 (f : CuspForm Γ₁₃ 125)
    (hf : HasChar 125 levelThreeOddCharacter f) :
    ∃ x : Fin 40 → ℂ, f = ∑ j, x j • levelThreeWeight125EtaForms j :=
  levelThreeCuspSpanOfOrders (by decide) hf levelThreeWeight125EtaForms
    levelThreeWeight125EtaFormsHasChar levelThreeWeight125EtaFormsOrder

#print axioms qExpansionLevelThreeWeight125EtaForms
#print axioms levelThreeEtaFormsSpanWeight125

end

end K124
