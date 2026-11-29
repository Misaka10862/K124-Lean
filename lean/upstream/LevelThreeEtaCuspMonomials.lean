import LevelThreeEtaLeadingCoefficients

namespace K124

open UpperHalfPlane CongruenceSubgroup UpperTheory.V.Af
open scoped MatrixGroups ModularForm

noncomputable section

local notation "Γ₁₃" => (Gamma1 3 : Subgroup (GL (Fin 2) ℝ))

/-- Products of positive powers of both eta quotients are cusp forms. -/
def levelThreeEtaCuspMonomial (a b : ℕ) : CuspForm Γ₁₃ (((a + b + 2) * 3 : ℕ) : ℤ) :=
  ((levelThreeEtaSixCusp.mulModularForm (levelThreeEta0Modular.pow a)).mulModularForm
    (levelThreeEta1Modular.pow b)).mcast (by push_cast; ring)

theorem levelThreeEtaCuspMonomial_coe (a b : ℕ) :
    (levelThreeEtaCuspMonomial a b : ℍ → ℂ) = levelThreeEta0 ^ (a + 1) * levelThreeEta1 ^ (b + 1) := by
  change ((levelThreeEtaSixCusp.mulModularForm (levelThreeEta0Modular.pow a)).mulModularForm
    (levelThreeEta1Modular.pow b) : ℍ → ℂ) = _
  simp only [CuspForm.coe_mulModularForm, ModularForm.coe_pow, pow_succ]
  change ((levelThreeEta0 * levelThreeEta1) * levelThreeEta0 ^ a) * levelThreeEta1 ^ b = _
  ac_rfl

private theorem slashNatPowSL (f : ℍ → ℂ) (k : ℤ) (γ : SL(2, ℤ)) (n : ℕ) :
    (f ^ n) ∣[(n : ℤ) * k] γ = (f ∣[k] γ) ^ n := by
  induction n with
  | zero => simpa using ModularForm.is_invariant_one γ
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, pow_succ, ModularForm.mul_slash_SL2, ih, pow_succ]

private theorem oddCharacterOddPower (x : ZMod 3) {n : ℕ} (hn : Odd n) :
    levelThreeOddCharacter x ^ n = levelThreeOddCharacter x := by
  have hn0 : n ≠ 0 := by obtain ⟨m, hm⟩ := hn; omega
  rcases (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = -1) x with rfl | rfl | rfl
  · rw [levelThreeOddCharacter.map_zero, zero_pow hn0]
  · simp
  · rw [show levelThreeOddCharacter (-1) = -1 from levelThreeOddCharacter_odd, hn.neg_one_pow]

theorem levelThreeEtaCuspMonomialHasChar (a b : ℕ) (ho : Odd (a + b + 2)) :
    HasChar ((a + b + 2) * 3) levelThreeOddCharacter (levelThreeEtaCuspMonomial a b) := by
  rw [levelThreeEtaCuspMonomial_coe]
  intro γ hγ
  rw [show (((a + b + 2) * 3 : ℕ) : ℤ) = ((a + 1 : ℕ) : ℤ) * 3 + ((b + 1 : ℕ) : ℤ) * 3 by
    push_cast; ring, ModularForm.mul_slash_SL2, slashNatPowSL, slashNatPowSL]
  change (levelThreeEta0 ∣[((3 : ℕ) : ℤ)] γ) ^ (a + 1) *
    (levelThreeEta1 ∣[((3 : ℕ) : ℤ)] γ) ^ (b + 1) = _
  rw [levelThreeEta0HasChar γ hγ, levelThreeEta1HasChar γ hγ]
  ext z : 1
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mul_pow]
  let c := levelThreeOddCharacter (γ 1 1 : ZMod 3)
  have hpow : c ^ (a + 1) * c ^ (b + 1) = c := by
    rw [← pow_add, show a + 1 + (b + 1) = a + b + 2 by omega]
    exact oddCharacterOddPower _ ho
  calc
    _ = (c ^ (a + 1) * c ^ (b + 1)) *
        (levelThreeEta0 z ^ (a + 1) * levelThreeEta1 z ^ (b + 1)) := by ring
    _ = _ := by rw [hpow]

theorem qExpansionLevelThreeEtaCuspMonomial (a b : ℕ) :
    qExpansion 1 (levelThreeEtaCuspMonomial a b) =
      qExpansion 1 levelThreeEta0Modular ^ (a + 1) * qExpansion 1 levelThreeEta1Modular ^ (b + 1) := by
  rw [levelThreeEtaCuspMonomial_coe]
  change qExpansion 1 ((levelThreeEta0Modular : ℍ → ℂ) ^ (a + 1) *
    (levelThreeEta1Modular : ℍ → ℂ) ^ (b + 1)) = _
  rw [← ModularForm.coe_pow, ← ModularForm.coe_pow,
    ModularForm.qExpansion_mul_coe zero_lt_one one_mem_levelThreePeriods,
    ModularForm.qExpansion_pow zero_lt_one one_mem_levelThreePeriods,
    ModularForm.qExpansion_pow zero_lt_one one_mem_levelThreePeriods]

theorem levelThreeEtaCuspMonomialOrder (a b : ℕ) :
    (qExpansion 1 (levelThreeEtaCuspMonomial a b)).order = (↑(b + 1) : ℕ∞) := by
  rw [qExpansionLevelThreeEtaCuspMonomial, PowerSeries.order_mul,
    PowerSeries.order_pow, PowerSeries.order_pow, levelThreeEta0Order, levelThreeEta1Order]
  simp [nsmul_eq_mul]

def levelThreeWeight63EtaForms (j : Fin 20) : CuspForm Γ₁₃ 63 :=
  (levelThreeEtaCuspMonomial (19 - j.val) j.val).mcast (by push_cast; omega)

theorem levelThreeWeight63EtaFormsHasChar (j : Fin 20) :
    HasChar 63 levelThreeOddCharacter (levelThreeWeight63EtaForms j) := by
  have he : (19 - j.val + j.val + 2) = 21 := by omega
  have ho : Odd (19 - j.val + j.val + 2) := he.symm ▸ (by decide : Odd 21)
  have h := levelThreeEtaCuspMonomialHasChar (19 - j.val) j.val ho
  rw [levelThreeEtaCuspMonomial_coe, he] at h
  change HasChar 63 levelThreeOddCharacter (levelThreeEtaCuspMonomial (19 - j.val) j.val)
  rw [levelThreeEtaCuspMonomial_coe]
  exact h

theorem levelThreeWeight63EtaFormsOrder (j : Fin 20) :
    (qExpansion 1 (levelThreeWeight63EtaForms j)).order = (↑(j.val + 1) : ℕ∞) :=
  levelThreeEtaCuspMonomialOrder (19 - j.val) j.val

#print axioms levelThreeWeight63EtaFormsHasChar
#print axioms levelThreeWeight63EtaFormsOrder

end

end K124
