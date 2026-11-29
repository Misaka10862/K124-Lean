import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

namespace K124

open ModularGroup CongruenceSubgroup
open scoped MatrixGroups

/-- The level-three parabolic at the cusp zero, acting by `z ↦ z / (3z + 1)`. -/
def levelThreeLowerParabolic : SL(2, ℤ) := S * T ^ (-3 : ℤ) * S⁻¹

private def levelThreeCosetRep : Fin 4 → SL(2, ℤ) := ![1, S, S * T, S * T * T]

/-- The three matrices needed for the level-three transformation laws
generate the full group Γ₀(3). The proof uses the four explicit cosets. -/
theorem levelThreeGenerators : Gamma0 3 =
    Subgroup.closure ({T, levelThreeLowerParabolic, -1} : Set SL(2, ℤ)) := by
  let U := levelThreeLowerParabolic
  let H := Subgroup.closure ({T, U, -1} : Set SL(2, ℤ))
  have hT : T ∈ H := Subgroup.subset_closure (by simp)
  have hU : U ∈ H := Subgroup.subset_closure (by simp)
  have hNeg : (-1 : SL(2, ℤ)) ∈ H := Subgroup.subset_closure (by simp)
  have hΓ : H ≤ Gamma0 3 := by
    rw [Subgroup.closure_le]
    intro γ hγ
    change γ ∈ Gamma0 3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
    rcases hγ with rfl | rfl | rfl
    all_goals
      rw [Gamma0_mem]
      decide
  let R := levelThreeCosetRep
  let C : Set SL(2, ℤ) := {a | ∃ i, a * (R i)⁻¹ ∈ H}
  have move {b : SL(2, ℤ)} (p : Fin 4 → Fin 4) (hp : Function.Surjective p)
      (hr : ∀ i, R i * b * (R (p i))⁻¹ ∈ H) : ∀ a, a ∈ C ↔ a * b ∈ C := by
    intro a
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨p i, ?_⟩
      convert H.mul_mem hi (hr i) using 1
      group
    · rintro ⟨j, hj⟩
      obtain ⟨i, hi⟩ := hp j
      have hm : R i * b * (R j)⁻¹ ∈ H := by rw [← hi]; exact hr i
      have hi' : R j * b⁻¹ * (R i)⁻¹ ∈ H := by
        convert H.inv_mem hm using 1
        group
      refine ⟨i, ?_⟩
      convert H.mul_mem hj hi' using 1
      group
  let G : Subgroup SL(2, ℤ) :=
    { carrier := {b | ∀ a, a ∈ C ↔ a * b ∈ C}
      one_mem' := fun a => by rw [mul_one]
      mul_mem' := fun {b c} hb hc a => by
        rw [← mul_assoc]
        exact (hb a).trans (hc (a * b))
      inv_mem' := fun {b} hb a => by
        simpa only [mul_assoc, inv_mul_cancel, mul_one] using (hb (a * b⁻¹)).symm }
  have hSmove : S ∈ G := by
    refine move (![1, 0, 3, 2] : Fin 4 → Fin 4) (by decide) ?_
    intro i
    fin_cases i
    · change ((1 : SL(2, ℤ)) * S * S⁻¹) ∈ H
      simp
    · change S * S * (1 : SL(2, ℤ))⁻¹ ∈ H
      rw [show S * S * (1 : SL(2, ℤ))⁻¹ = -1 by decide]
      exact hNeg
    · change S * T * S * (S * T * T)⁻¹ ∈ H
      rw [show S * T * S * (S * T * T)⁻¹ = T⁻¹ * U by decide]
      exact H.mul_mem (H.inv_mem hT) hU
    · change S * T * T * S * (S * T)⁻¹ ∈ H
      rw [show S * T * T * S * (S * T)⁻¹ = (-1) * (U⁻¹ * T) by decide]
      exact H.mul_mem hNeg (H.mul_mem (H.inv_mem hU) hT)
  have hTmove : T ∈ G := by
    refine move (![0, 2, 3, 1] : Fin 4 → Fin 4) (by decide) ?_
    intro i
    fin_cases i
    · change (1 : SL(2, ℤ)) * T * (1 : SL(2, ℤ))⁻¹ ∈ H
      simpa using hT
    · change S * T * (S * T)⁻¹ ∈ H
      simp
    · change S * T * T * (S * T * T)⁻¹ ∈ H
      simp
    · change S * T * T * T * S⁻¹ ∈ H
      rw [show S * T * T * T * S⁻¹ = U⁻¹ by decide]
      exact H.inv_mem hU
  have hG : (⊤ : Subgroup SL(2, ℤ)) ≤ G := by
    rw [← SpecialLinearGroup.SL2Z_generators]
    rw [Subgroup.closure_le]
    intro b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · exact hSmove
    · exact hTmove
  apply le_antisymm _ hΓ
  intro a ha
  have hone : (1 : SL(2, ℤ)) ∈ C := ⟨0, by change 1 * (1 : SL(2, ℤ))⁻¹ ∈ H; simp⟩
  have hm : ∀ b, b ∈ C ↔ b * a ∈ C := hG (Subgroup.mem_top a)
  obtain ⟨i, hi⟩ := (show a ∈ C by simpa using (hm 1).mp hone)
  have hs : R i ∈ Gamma0 3 := by
    convert (Gamma0 3).mul_mem ((Gamma0 3).inv_mem (hΓ hi)) ha using 1
    group
  have hi0 : i = 0 := by
    fin_cases i
    · rfl
    · exact False.elim ((by rw [Gamma0_mem]; decide : ¬ R 1 ∈ Gamma0 3) hs)
    · exact False.elim ((by rw [Gamma0_mem]; decide : ¬ R 2 ∈ Gamma0 3) hs)
    · exact False.elim ((by rw [Gamma0_mem]; decide : ¬ R 3 ∈ Gamma0 3) hs)
  subst i
  change a * (1 : SL(2, ℤ))⁻¹ ∈ H at hi
  simpa using hi

#print axioms levelThreeGenerators

end K124
