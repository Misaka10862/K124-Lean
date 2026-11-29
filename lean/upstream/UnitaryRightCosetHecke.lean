import UnitarySingleClassEvaluation

/-! The supplied finite Hecke sum on the existing adelic equivariant-form space. -/

namespace K124

open GlobalTheory.BCT.TraceBlocks
open scoped BigOperators

noncomputable section

variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
variable {I : Type} [Fintype I]

/-- Right translations summed over representatives with a left permutation action. -/
def rightCosetHecke (ι : H →* G) (ρ : Representation ℂ H V) (L : Subgroup G)
    (r : I → G) (perm : L → Equiv.Perm I) (factor : L → I → L)
    (hPerm : ∀ (l : L) (i : I), (l : G) * r i = r (perm l i) * (factor l i : G)) :
    eqvM ι ρ L →ₗ[ℂ] eqvM ι ρ L where
  toFun f := ⟨fun g => ∑ i, f.val (g * r i), by
    constructor
    · intro a g
      simp_rw [mul_assoc, f.property.1, map_sum]
    · intro l hl g
      let l' : L := ⟨l, hl⟩
      calc
        (∑ i, f.val ((g * l) * r i)) =
            ∑ i, f.val (g * r (perm l' i)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_assoc, show l * r i = r (perm l' i) * (factor l' i : G) from hPerm l' i,
            ← mul_assoc, f.property.2 _ (factor l' i).property]
        _ = _ := Equiv.sum_comp (perm l') (fun i => f.val (g * r i))⟩
  map_add' f f' := by
    apply Subtype.ext
    funext g
    change (∑ i, (f.val (g * r i) + f'.val (g * r i))) =
      (∑ i, f.val (g * r i)) + (∑ i, f'.val (g * r i))
    rw [Finset.sum_add_distrib]
  map_smul' c f := by
    apply Subtype.ext
    funext g
    change (∑ i, c • f.val (g * r i)) = c • ∑ i, f.val (g * r i)
    rw [Finset.smul_sum]

/-- The Hecke sum on the actual form space acts on evaluation by its rational factors. -/
theorem rightCosetHeckeEvalOne (ι : H →* G) (ρ : Representation ℂ H V) (L : Subgroup G)
    (r : I → G) (perm : L → Equiv.Perm I) (factor : L → I → L)
    (hPerm : ∀ (l : L) (i : I), (l : G) * r i = r (perm l i) * (factor l i : G))
    (γ : I → H) (k : I → G) (hk : ∀ i, k i ∈ L)
    (hFactor : ∀ i, r i = ι (γ i) * k i) (f : eqvM ι ρ L) :
    (rightCosetHecke ι ρ L r perm factor hPerm f).val 1 =
      (∑ i, ρ (γ i)) (f.val 1) := by
  change (∑ i, f.val ((1 : G) * r i)) = _
  simp only [one_mul]
  exact evaluationAtOneCosetSum ι ρ L r γ k hk hFactor f

#print axioms rightCosetHecke
#print axioms rightCosetHeckeEvalOne

end

end K124
