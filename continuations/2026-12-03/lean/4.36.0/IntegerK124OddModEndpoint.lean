import IntegerK124FinitenessReduction
import NsmulQuotientInjection
import Mathlib.RingTheory.Finiteness.Nakayama

set_option linter.concreteInstances false
set_option linter.style.haveILetI false

namespace K124

/-- A single vanishing prime quotient of a finitely generated abelian group
already gives finiteness: Nakayama produces a nonzero integer annihilator. -/
theorem finiteOfFgOfPrimeQuotientSubsingleton
    (A : Type*) [AddCommGroup A] (p : ℕ) (hp : p.Prime)
    (hfg : AddGroup.FG A) (hq : Subsingleton (NsmulQuotient p A)) : Finite A := by
  let : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr hfg
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hmult : (⊤ : Submodule ℤ A) ≤ I • (⊤ : Submodule ℤ A) := by
    intro x _
    obtain ⟨y, hy⟩ := (QuotientAddGroup.eq_zero_iff x).mp
      (hq.elim (QuotientAddGroup.mk x) 0)
    change p • y = x at hy
    rw [← hy]
    exact_mod_cast (Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _))
      (show y ∈ (⊤ : Submodule ℤ A) from trivial) : (p : ℤ) • y ∈ I • (⊤ : Submodule ℤ A))
  obtain ⟨r, hr, hzero⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I (⊤ : Submodule ℤ A) Module.Finite.fg_top hmult
  have hnonzero : r ≠ 0 := by
    rintro rfl
    have hd : (p : ℤ) ∣ -1 := by simpa [I, Ideal.mem_span_singleton] using hr
    have hn : (p : ℤ) ∣ 1 := by simpa using hd
    exact hp.not_dvd_one (by exact_mod_cast hn)
  apply Module.finite_of_fg_torsion
  intro x
  exact ⟨⟨r, mem_nonZeroDivisors_iff_ne_zero.mpr hnonzero⟩, hzero x trivial⟩

/-- The odd-prime comparisons, including the one at three, remove the separate
rational vanishing input from the degree-124 endpoint. -/
theorem integerK124SubsingletonOfFiniteGenerationAndOddQuotients
    (hfg : AddGroup.FG IntegerK124)
    (hTwo : ∀ x : IntegerK124, (2 : ℕ) • x = 0 → x = 0)
    (hOdd : ∀ (p : ℕ), p.Prime → 2 < p → Subsingleton (NsmulQuotient p IntegerK124)) :
    Subsingleton IntegerK124 := by
  let : Finite IntegerK124 := finiteOfFgOfPrimeQuotientSubsingleton IntegerK124 3
    Nat.prime_three hfg (hOdd 3 Nat.prime_three (by decide))
  apply integerK124SubsingletonOfPrimeExclusion (integerK124TwoNotDvdOfNoTwoTorsion hTwo)
  intro p hp hodd hd
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := nonzeroModPrimeOfCardDvd IntegerK124 p hd
  exact hx ((hOdd p hp hodd).elim x 0)

#print axioms finiteOfFgOfPrimeQuotientSubsingleton
#print axioms integerK124SubsingletonOfFiniteGenerationAndOddQuotients

end K124
