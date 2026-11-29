import ClassicalProbeCharacters
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

namespace K124

/-- The Gaussian quadratic character induced to any multiple of four. -/
noncomputable def gaussianChiFour {N : ℕ} (h : 4 ∣ N) : DirichletCharacter ℂ N :=
  DirichletCharacter.changeLevel h (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ))

/-- The primitive odd character of conductor eight. -/
noncomputable def gaussianChiMinusEight : DirichletCharacter ℂ 8 :=
  ZMod.χ₈'.ringHomComp (Int.castRingHom ℂ)

theorem gaussianChiFourAtInt {N : ℕ} (h : 4 ∣ N) (n : ℤ) (hn : IsCoprime n (N : ℤ)) :
    gaussianChiFour h (n : ZMod N) = (ZMod.χ₄ (n : ZMod 4) : ℂ) := by
  rw [gaussianChiFour, DirichletCharacter.changeLevel_eq_cast_of_dvd' _ h hn]
  rfl

theorem gaussianChiFourOdd {N : ℕ} (h : 4 ∣ N) : (gaussianChiFour h).Odd := by
  change gaussianChiFour h (-1) = -1
  have hn : ((-1 : ℤ) : ZMod N) = -1 := by norm_num
  rw [← hn, gaussianChiFourAtInt h (-1) ⟨-1, 0, by simp⟩]
  rw [show ZMod.χ₄ ((-1 : ℤ) : ZMod 4) = -1 by decide]
  simp

theorem gaussianChiMinusEightOdd : gaussianChiMinusEight.Odd := by
  change (ZMod.χ₈' (-1) : ℂ) = -1
  rw [show ZMod.χ₈' (-1) = -1 by decide]
  simp

theorem gaussianChiFourAtThreeModEight : gaussianChiFour (by decide : 4 ∣ 8) 3 = -1 := by
  have hn : ((3 : ℤ) : ZMod 8) = 3 := by decide
  rw [← hn, gaussianChiFourAtInt (by decide : 4 ∣ 8) 3 ⟨3, -1, by norm_num⟩]
  rw [show ZMod.χ₄ ((3 : ℤ) : ZMod 4) = -1 by decide]
  simp

theorem gaussianChiMinusEightAtThree : gaussianChiMinusEight 3 = 1 := by
  change (ZMod.χ₈' 3 : ℂ) = 1
  rw [show ZMod.χ₈' 3 = 1 by decide]
  simp

private theorem oddLevelEightEqOfValueAtThree {χ ψ : DirichletCharacter ℂ 8}
    (hχ : χ.Odd) (hψ : ψ.Odd) (h3 : χ 3 = ψ 3) : χ = ψ := by
  change χ (-1) = -1 at hχ
  change ψ (-1) = -1 at hψ
  apply MulChar.ext
  intro u
  change χ (u : ZMod 8) = ψ (u : ZMod 8)
  have hu : (u : ZMod 8) = 1 ∨ (u : ZMod 8) = 3 ∨
      (u : ZMod 8) = -1 ∨ (u : ZMod 8) = -3 :=
    (by decide : ∀ u : (ZMod 8)ˣ, (u : ZMod 8) = 1 ∨ (u : ZMod 8) = 3 ∨
      (u : ZMod 8) = -1 ∨ (u : ZMod 8) = -3) u
  rcases hu with hu | hu | hu | hu
  · rw [hu, map_one, map_one]
  · rwa [hu]
  · rw [hu, hχ, hψ]
  · rw [hu, show (-3 : ZMod 8) = (-1) * 3 by decide, map_mul, map_mul, hχ, hψ, h3]

/-- An actual odd character modulo eight is one of the two used by the
Gaussian Type II matrices. -/
theorem gaussianLevelEightOddCharacterCases (χ : DirichletCharacter ℂ 8) (hχ : χ.Odd) :
    χ = gaussianChiFour (by decide : 4 ∣ 8) ∨ χ = gaussianChiMinusEight := by
  rcases (levelEightCharacterAtProbe χ).1 with hp | hn
  · exact Or.inr (oddLevelEightEqOfValueAtThree hχ gaussianChiMinusEightOdd
      (hp.trans gaussianChiMinusEightAtThree.symm))
  · exact Or.inl (oddLevelEightEqOfValueAtThree hχ (gaussianChiFourOdd _)
      (hn.trans gaussianChiFourAtThreeModEight.symm))

/-- The odd character induced from four to sixteen is uniquely the
Gaussian adjoint character in the recorded matrix. -/
theorem gaussianLevelSixteenOddCharacter (χ : DirichletCharacter ℂ 16)
    (ho : χ.Odd) (hf : χ.FactorsThrough 4) : χ = gaussianChiFour (by decide : 4 ∣ 16) := by
  obtain ⟨hd, ψ, rfl⟩ := hf
  have hn : ψ (-1) = -1 := by
    change DirichletCharacter.changeLevel hd ψ (-1) = -1 at ho
    have hr := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd
      (⟨-1, 0, by norm_num⟩ : IsCoprime (-1 : ℤ) 16)
    push_cast at hr
    rwa [hr] at ho
  have hψ : ψ = ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) := by
    apply MulChar.ext
    intro u
    change ψ (u : ZMod 4) = (ZMod.χ₄ (u : ZMod 4) : ℂ)
    rcases (by decide : ∀ u : (ZMod 4)ˣ, (u : ZMod 4) = 1 ∨ (u : ZMod 4) = -1) u with h | h
    · rw [h, map_one, map_one, Int.cast_one]
    · rw [h, hn, show ZMod.χ₄ (-1) = -1 by decide]
      simp
  simp only [hψ, gaussianChiFour]

#print axioms gaussianLevelEightOddCharacterCases
#print axioms gaussianLevelSixteenOddCharacter

end K124
