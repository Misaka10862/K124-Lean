import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic

namespace K124

open scoped BigOperators

/-- The Leibniz formula bounds the determinant by the product of the absolute column sums. -/
theorem absDetLeProdColumnSums {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    |A.det| ≤ ∏ j, ∑ i, |A i j| := by
  classical
  let permToFun : Equiv.Perm (Fin n) ↪ (Fin n → Fin n) :=
    ⟨fun σ => σ, fun _ _ h => Equiv.ext (congrFun h)⟩
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n),
        |(↑(Equiv.Perm.sign σ) : ℤ) * ∏ j, A (σ j) j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ j, |A (σ j) j| := by
      simp [abs_mul, Finset.abs_prod]
    _ ≤ ∑ f : Fin n → Fin n, ∏ j, |A (f j) j| := by
      have hsum : (∑ σ : Equiv.Perm (Fin n), ∏ j, |A (σ j) j|) =
          ∑ f ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).map permToFun, ∏ j, |A (f j) j| := by
        rw [Finset.sum_map]
        rfl
      rw [hsum]
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro f _ _
      exact Finset.prod_nonneg fun j _ => abs_nonneg (A (f j) j)
    _ = ∏ j, ∑ i, |A i j| := (Fintype.prod_sum (fun j i : Fin n => |A i j|)).symm

private theorem primeCoprimeProdOfDistinct {s : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hS : ∀ q ∈ s, q.Prime) (hn : p ∉ s) : Nat.Coprime p (∏ q ∈ s, q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hqs ih =>
      rw [Finset.prod_insert hqs, Nat.coprime_mul_iff_right]
      have hq := hS q (Finset.mem_insert_self q s)
      have hpq : p ≠ q := fun e => hn (e ▸ Finset.mem_insert_self q s)
      exact ⟨(Nat.coprime_primes hp hq).mpr hpq,
        ih (fun r hr => hS r (Finset.mem_insert_of_mem hr))
          (fun hr => hn (Finset.mem_insert_of_mem hr))⟩

private theorem productDvdOfPrimeDivisors (s : Finset ℕ) (m : ℕ)
    (hS : ∀ p ∈ s, p.Prime) (hd : ∀ p ∈ s, p ∣ m) : (∏ p ∈ s, p) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
      rw [Finset.prod_insert hps]
      have hp := hS p (Finset.mem_insert_self p s)
      have htail : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      exact (primeCoprimeProdOfDistinct hp htail hps).mul_dvd_of_dvd_of_dvd
        (hd p (Finset.mem_insert_self p s)) (ih htail (fun q hq => hd q (Finset.mem_insert_of_mem hq)))

/-- A signed integer determinant is fixed by checked prime residues once their
product exceeds twice a bound on the determinant magnitude. -/
theorem determinantEqOfCheckedPrimeResidues {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℤ) (s : Finset ℕ) (b d : ℤ)
    (hPrime : ∀ p ∈ s, p.Prime) (hColumn : ∀ j, (∑ i, |A i j|) ≤ b)
    (hValue : |d| ≤ b ^ n) (hProduct : 2 * b ^ n < ((∏ p ∈ s, p : ℕ) : ℤ))
    (hResidue : ∀ p ∈ s, (A.map fun z => (z : ZMod p)).det = (d : ZMod p)) :
    A.det = d := by
  have ha : |A.det| ≤ b ^ n := by
    apply (absDetLeProdColumnSums A).trans
    calc
      _ ≤ ∏ _j : Fin n, b := Finset.prod_le_prod
        (fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg (A i j))
        (fun j _ => hColumn j)
      _ = b ^ n := by simp
  have hdiv : (∏ p ∈ s, p) ∣ (A.det - d).natAbs :=
    productDvdOfPrimeDivisors s (A.det - d).natAbs hPrime (by
      intro p hp
      have h := hResidue p hp
      rw [← Int.cast_det] at h
      have hz : ((A.det - d : ℤ) : ZMod p) = 0 := by rw [Int.cast_sub, h, sub_self]
      have hpDvd : (p : ℤ) ∣ A.det - d := (CharP.intCast_eq_zero_iff (ZMod p) p _).mp hz
      simpa using Int.natAbs_dvd_natAbs.mpr hpDvd)
  let P : ℤ := ((∏ p ∈ s, p : ℕ) : ℤ)
  have hNat : P.natAbs ∣ (A.det - d).natAbs := by
    simpa only [P, Int.natAbs_natCast] using hdiv
  have hdvd : P ∣ A.det - d := Int.natAbs_dvd_natAbs.mp hNat
  have hsmall : |A.det - d| < P := by
    have htriangle : |A.det - d| ≤ |A.det| + |d| := by
      simpa [sub_eq_add_neg] using (abs_add_le A.det (-d))
    calc
      _ ≤ |A.det| + |d| := htriangle
      _ ≤ b ^ n + b ^ n := add_le_add ha hValue
      _ = 2 * b ^ n := by ring
      _ < P := hProduct
  have hP : 0 < P := lt_of_le_of_lt (abs_nonneg _) hsmall
  obtain ⟨k, hk⟩ := hdvd
  apply sub_eq_zero.mp
  by_contra hn
  have hkn : k ≠ 0 := fun e => hn (by rw [hk, e, mul_zero])
  have h1 : (1 : ℤ) ≤ |k| := by have := abs_pos.mpr hkn; omega
  have hlarge : P ≤ |A.det - d| := by
    rw [hk, abs_mul, abs_of_pos hP]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hP.le
  exact (not_le_of_gt hsmall) hlarge

#print axioms absDetLeProdColumnSums
#print axioms determinantEqOfCheckedPrimeResidues

end K124
