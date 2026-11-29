import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Sylow

namespace K124

/-- If a prime divides the order of a finite abelian group, the quotient
by its subgroup of prime multiples is nonzero. -/
theorem nonzeroModPrimeOfCardDvd (A : Type*) [AddCommGroup A] [Finite A]
    (p : ℕ) [Fact p.Prime] (hCard : p ∣ Nat.card A) :
    ∃ x : A ⧸ (p • AddMonoidHom.id A).range, x ≠ 0 := by
  classical
  let : Fintype (Multiplicative A) := Fintype.ofFinite _
  have hCard' : p ∣ Fintype.card (Multiplicative A) := by
    rw [Fintype.card_eq_nat_card]
    exact hCard
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p hCard'
  have hx0 : x.toAdd ≠ 0 := by
    intro hx0
    have hx1 : x = 1 := hx0
    rw [hx1, orderOf_one] at hx
    exact (Fact.out : p.Prime).ne_one hx.symm
  have hxZ : p • x.toAdd = 0 := by
    change x ^ p = 1
    rw [← hx, pow_orderOf_eq_one]
  let f : A →+ A := p • AddMonoidHom.id A
  have hNoninj : ¬ Function.Injective f := by
    intro hi
    apply hx0
    apply hi
    simpa [f] using hxZ
  obtain ⟨y, hy⟩ : ∃ y : A, y ∉ f.range := by
    by_contra h
    apply hNoninj
    apply Finite.injective_iff_surjective.mpr
    intro y
    by_contra hy
    exact h ⟨y, hy⟩
  refine ⟨QuotientAddGroup.mk y, fun hz => hy ?_⟩
  exact (QuotientAddGroup.eq_zero_iff y).mp hz

#print axioms nonzeroModPrimeOfCardDvd

end K124
