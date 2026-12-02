import Fermat.Irregular.CircularUnitResidues

namespace K124.ResidueMatrix
open scoped BigOperators

def entry (a : Array ℕ) (n i j : ℕ) : ℕ := a[i * n + j]?.getD 0

def matrix (p n : ℕ) (a : Array ℕ) : Matrix (Fin n) (Fin n) (ZMod p) :=
  fun i j => (entry a n i.val j.val : ZMod p)

def dot (p n : ℕ) (a b : Array ℕ) (i j : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | k + 1, acc => dot p n a b i j k ((acc + entry a n i k * entry b n k j) % p)

theorem cast_dot (p n : ℕ) (a b : Array ℕ) (i j k acc : ℕ) :
    (dot p n a b i j k acc : ZMod p) = (acc : ZMod p) +
      ∑ t ∈ Finset.range k, (entry a n i t : ZMod p) * (entry b n t j : ZMod p) := by
  induction k generalizing acc with
  | zero => simp [dot]
  | succ k ih =>
    rw [dot, ih, Finset.sum_range_succ]
    simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
    ring

theorem mul_apply (p n : ℕ) (a b : Array ℕ) (i j : Fin n) :
    (matrix p n a * matrix p n b) i j = (dot p n a b i.val j.val n 0 : ZMod p) := by
  rw [Matrix.mul_apply, cast_dot]
  simpa only [matrix, Nat.cast_zero, zero_add] using
    Fin.sum_univ_eq_sum_range
      (fun k : ℕ => (entry a n i.val k : ZMod p) * (entry b n k j.val : ZMod p)) n

end K124.ResidueMatrix
