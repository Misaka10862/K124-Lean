import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Lean.Elab.Tactic.Omega

/-! Negative functions on a finite set with an involution have one free
coordinate per two-element orbit. -/

namespace K124

noncomputable section

variable {ι : Type*} [Fintype ι] {j : ι → ι}

/-- The functions that change sign under `j`. -/
def negativeFunctions (F : Type*) [Field F] (j : ι → ι) : Submodule F (ι → F) where
  carrier := {f | ∀ i, f (j i) = -f i}
  zero_mem' := fun _ => neg_zero.symm
  add_mem' := by
    intro f g hf hg i
    change f (j i) + g (j i) = -(f i + g i)
    rw [hf i, hg i, neg_add]
  smul_mem' := by
    intro c f hf i
    change c * f (j i) = -(c * f i)
    rw [hf i, mul_neg]

private abbrev firstOfPair (j : ι → ι) (i : ι) : Prop :=
  Fintype.equivFin ι i < Fintype.equivFin ι (j i)

private theorem not_partner_first (h : Function.Involutive j) {i : ι}
    (hi : firstOfPair j i) : ¬ firstOfPair j (j i) := by
  intro hji
  change Fintype.equivFin ι (j i) < Fintype.equivFin ι (j (j i)) at hji
  rw [h i] at hji
  exact (not_lt_of_gt hi) hji

private theorem fixed_if_neither_first (h : Function.Involutive j) (i : ι)
    (hi : ¬ firstOfPair j i) (hji : ¬ firstOfPair j (j i)) : j i = i := by
  apply (Fintype.equivFin ι).injective
  change ¬ (Fintype.equivFin ι (j i) < Fintype.equivFin ι (j (j i))) at hji
  rw [h i] at hji
  exact le_antisymm (le_of_not_gt hi) (le_of_not_gt hji)

private def negativeRestriction (F : Type*) [Field F] (j : ι → ι) :
    negativeFunctions F j →ₗ[F] ({i : ι // firstOfPair j i} → F) where
  toFun f i := f.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem negativeRestriction_bijective (F : Type*) [Field F] [CharZero F]
    (h : Function.Involutive j) : Function.Bijective (negativeRestriction F j) := by
  constructor
  · intro f g hfg
    have valueEq (i : ι) (hi : firstOfPair j i) : f.val i = g.val i :=
      congrFun hfg ⟨i, hi⟩
    apply Subtype.ext
    funext i
    by_cases hi : firstOfPair j i
    · exact valueEq i hi
    by_cases hji : firstOfPair j (j i)
    · have hv := valueEq (j i) hji
      rw [f.property i, g.property i] at hv
      exact neg_injective hv
    have hfix := fixed_if_neither_first h i hi hji
    have zeroAtFixed (v : negativeFunctions F j) : v.val i = 0 := by
      have hz := v.property i
      rw [hfix] at hz
      have hadd : v.val i + v.val i = 0 := by
        calc
          v.val i + v.val i = v.val i + -v.val i := congrArg (v.val i + ·) hz
          _ = 0 := add_neg_cancel _
      exact (mul_eq_zero.mp ((two_mul _).trans hadd)).resolve_left two_ne_zero
    rw [zeroAtFixed f, zeroAtFixed g]
  · intro t
    let f (i : ι) : F :=
      if hi : firstOfPair j i then t ⟨i, hi⟩
      else if hji : firstOfPair j (j i) then -t ⟨j i, hji⟩ else 0
    have atFirst {i : ι} (hi : firstOfPair j i) : f i = t ⟨i, hi⟩ := by
      simp only [f, dif_pos hi]
    have atPartner {i : ι} (hi : ¬ firstOfPair j i) (hji : firstOfPair j (j i)) :
        f i = -t ⟨j i, hji⟩ := by
      simp only [f, dif_neg hi, dif_pos hji]
    have atFixed {i : ι} (hi : ¬ firstOfPair j i) (hji : ¬ firstOfPair j (j i)) :
        f i = 0 := by
      simp only [f, dif_neg hi, dif_neg hji]
    have hf : ∀ i, f (j i) = -f i := by
      intro i
      by_cases hi : firstOfPair j i
      · have hji := not_partner_first h hi
        have hii : firstOfPair j (j (j i)) := by simpa only [h i] using hi
        have he : (⟨j (j i), hii⟩ : {i : ι // firstOfPair j i}) = ⟨i, hi⟩ :=
          Subtype.ext (h i)
        rw [atPartner hji hii, atFirst hi, he]
      by_cases hji : firstOfPair j (j i)
      · rw [atFirst hji, atPartner hi hji, neg_neg]
      · have hii : ¬ firstOfPair j (j (j i)) := by simpa only [h i] using hi
        rw [atFixed hji hii, atFixed hi hji, neg_zero]
    refine ⟨⟨f, hf⟩, ?_⟩
    funext i
    change f i.val = t i
    simp [f, i.property]

private def pairPartition [DecidableEq ι] (h : Function.Involutive j) :
    ι ≃ ({i : ι // j i = i} ⊕ ({i : ι // firstOfPair j i} ⊕ {i : ι // firstOfPair j i})) where
  toFun i := if hf : j i = i then .inl ⟨i, hf⟩
    else if hi : firstOfPair j i then .inr (.inl ⟨i, hi⟩)
    else .inr (.inr ⟨j i, not_not.mp (fun hji => hf (fixed_if_neither_first h i hi hji))⟩)
  invFun
    | .inl i => i
    | .inr (.inl i) => i
    | .inr (.inr i) => j i
  left_inv i := by
    by_cases hf : j i = i
    · simp [hf]
    by_cases hi : firstOfPair j i
    · simp [hf, hi]
    · simp [hf, hi, h i]
  right_inv i := by
    have first_not_fixed : ∀ (a : ι), firstOfPair j a → j a ≠ a := by
      intro a ha hb
      change Fintype.equivFin ι a < Fintype.equivFin ι (j a) at ha
      rw [hb] at ha
      exact (lt_irrefl _ ha)
    rcases i with a | (a | a)
    · simp [a.property]
    · simp [first_not_fixed a.val a.property, a.property]
    · have hn : a.val ≠ j a.val := Ne.symm (first_not_fixed a.val a.property)
      simp [hn, h a.val]
      exact le_of_lt a.property

/-- The fixed points contribute zero to the negative space. Each remaining
pair contributes one dimension. -/
theorem finrankNegativeFunctions (F : Type*) [Field F] [CharZero F] [DecidableEq ι]
    (h : Function.Involutive j) : Module.finrank F (negativeFunctions F j) =
    (Fintype.card ι - Fintype.card {i : ι // j i = i}) / 2 := by
  have hcard := Fintype.card_congr (pairPartition h)
  simp only [Fintype.card_sum] at hcard
  calc
    _ = Module.finrank F ({i : ι // firstOfPair j i} → F) :=
      (LinearEquiv.ofBijective _ (negativeRestriction_bijective F h)).finrank_eq
    _ = _ := by rw [Module.finrank_fintype_fun_eq_card]; omega

#print axioms finrankNegativeFunctions

end

end K124
