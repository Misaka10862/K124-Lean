import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Tactic.Group

namespace K124

open ModularGroup CongruenceSubgroup
open scoped MatrixGroups

/-- A signed word in the cusp stabilizers. The first bit allows a central
factor `-I`; a bit in an individual letter denotes inversion. -/
abbrev GaussianParabolicWord (m : ℕ) := Bool × List (Fin m × Bool)

def evalGaussianParabolicWord {m : ℕ} (p : Fin m → SL(2, ℤ))
    (w : GaussianParabolicWord m) : SL(2, ℤ) :=
  (if w.1 then -1 else 1) * (w.2.map fun (i, inv) => if inv then (p i)⁻¹ else p i).prod

private theorem evalParabolicWord_mem {m : ℕ} {H : Subgroup SL(2, ℤ)}
    {p : Fin m → SL(2, ℤ)} (hneg : -1 ∈ H) (hp : ∀ i, p i ∈ H)
    (w : GaussianParabolicWord m) : evalGaussianParabolicWord p w ∈ H := by
  have letters (l : List (Fin m × Bool)) :
      (l.map fun (i, inv) => if inv then (p i)⁻¹ else p i).prod ∈ H := by
    induction l with
    | nil => exact H.one_mem
    | cons a l ih =>
      obtain ⟨i, inv⟩ := a
      apply H.mul_mem _ ih
      cases inv
      · exact hp i
      · exact H.inv_mem (hp i)
  unfold evalGaussianParabolicWord
  apply H.mul_mem _ (letters w.2)
  split
  · exact hneg
  · exact H.one_mem

/-- Verify the generators and the covering cosets from the two right-action
tables. The only matrix comparisons are the finite certificate premises. -/
theorem gamma0FromParabolicTables {N m n : ℕ} (p : Fin m → SL(2, ℤ))
    (R : Fin n → SL(2, ℤ)) (base : Fin n) (hbase : R base = 1)
    (hunique : ∀ i, (R i 1 0 : ZMod N) = 0 → i = base)
    (hneg : ((-1 : SL(2, ℤ)) 1 0 : ZMod N) = 0)
    (hp : ∀ i, (p i 1 0 : ZMod N) = 0)
    (sMove tMove : Fin n → Fin n) (hS : Function.Surjective sMove)
    (hT : Function.Surjective tMove)
    (sWord tWord : Fin n → GaussianParabolicWord m)
    (hs : ∀ i, R i * S * (R (sMove i))⁻¹ = evalGaussianParabolicWord p (sWord i))
    (ht : ∀ i, R i * T * (R (tMove i))⁻¹ = evalGaussianParabolicWord p (tWord i)) :
    Gamma0 N = Subgroup.closure (insert (-1) (Set.range p)) ∧
      ∀ a : SL(2, ℤ), ∃ i, a * (R i)⁻¹ ∈ Gamma0 N := by
  let H := Subgroup.closure (insert (-1) (Set.range p))
  have hNeg : (-1 : SL(2, ℤ)) ∈ H := Subgroup.subset_closure (by simp)
  have hP (i : Fin m) : p i ∈ H := Subgroup.subset_closure (by simp)
  have hΓ : H ≤ Gamma0 N := by
    rw [Subgroup.closure_le]
    intro γ hγ
    change γ ∈ Gamma0 N
    apply Gamma0_mem.2
    simp only [Set.mem_insert_iff] at hγ
    rcases hγ with rfl | ⟨i, rfl⟩
    · exact hneg
    · exact hp i
  let C : Set SL(2, ℤ) := {a | ∃ i, a * (R i)⁻¹ ∈ H}
  have move {b : SL(2, ℤ)} (perm : Fin n → Fin n) (hperm : Function.Surjective perm)
      (hw : Fin n → GaussianParabolicWord m)
      (hR : ∀ i, R i * b * (R (perm i))⁻¹ = evalGaussianParabolicWord p (hw i)) :
      ∀ a, a ∈ C ↔ a * b ∈ C := by
    have hstep (i : Fin n) : R i * b * (R (perm i))⁻¹ ∈ H := by
      rw [hR]
      exact evalParabolicWord_mem hNeg hP _
    intro a
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨perm i, ?_⟩
      convert H.mul_mem hi (hstep i) using 1
      group
    · rintro ⟨j, hj⟩
      obtain ⟨i, hi⟩ := hperm j
      have hm : R i * b * (R j)⁻¹ ∈ H := by rw [← hi]; exact hstep i
      have hinv : R j * b⁻¹ * (R i)⁻¹ ∈ H := by
        convert H.inv_mem hm using 1
        group
      refine ⟨i, ?_⟩
      convert H.mul_mem hj hinv using 1
      group
  let G : Subgroup SL(2, ℤ) :=
    { carrier := {b | ∀ a, a ∈ C ↔ a * b ∈ C}
      one_mem' := fun a => by rw [mul_one]
      mul_mem' := fun {b c} hb hc a => by
        rw [← mul_assoc]
        exact (hb a).trans (hc (a * b))
      inv_mem' := fun {b} hb a => by
        simpa only [mul_assoc, inv_mul_cancel, mul_one] using (hb (a * b⁻¹)).symm }
  have hG : (⊤ : Subgroup SL(2, ℤ)) ≤ G := by
    rw [← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    intro b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · exact move sMove hS sWord hs
    · exact move tMove hT tWord ht
  have hC (a : SL(2, ℤ)) : a ∈ C := by
    have hone : (1 : SL(2, ℤ)) ∈ C := ⟨base, by rw [hbase, inv_one, mul_one]; exact H.one_mem⟩
    have hm : ∀ b, b ∈ C ↔ b * a ∈ C := hG (Subgroup.mem_top a)
    simpa using (hm 1).mp hone
  constructor
  · apply le_antisymm _ hΓ
    intro a ha
    obtain ⟨i, hi⟩ := hC a
    have hRi : R i ∈ Gamma0 N := by
      convert (Gamma0 N).mul_mem ((Gamma0 N).inv_mem (hΓ hi)) ha using 1
      group
    rw [hunique i (Gamma0_mem.mp hRi), hbase, inv_one, mul_one] at hi
    exact hi
  · intro a
    obtain ⟨i, hi⟩ := hC a
    exact ⟨i, hΓ hi⟩

#print axioms gamma0FromParabolicTables

end K124
