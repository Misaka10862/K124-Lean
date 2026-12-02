import RegularCyclotomicTransport
import NsmulQuotientInjection

namespace K124
open NumberField

/-- Regularity kills the entire residue class group in the actual cyclotomic
field chosen by the arithmetic endpoint, in all prime degrees. -/
theorem cyclotomicResidueQuotientSubsingletonOfRegularPrime
    (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [NumberField C]
    [IsCyclotomicExtension {p} ℚ C] (h : IsRegularPrime p) :
    Subsingleton (NsmulQuotient p (Additive (ClassGroup (𝓞 C)))) := by
  let A := Additive (ClassGroup (𝓞 C))
  have hcard : (Nat.card A).Coprime p := by
    change (Nat.card (ClassGroup (𝓞 C))).Coprime p
    rw [← Fintype.card_eq_nat_card]
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (notDvdClassNumberOfRegularPrime C h)).symm
  have hs : Function.Surjective (fun x : A => p • x) := hcard.nsmul_right_bijective.surjective
  suffices hz : ∀ x : NsmulQuotient p A, x = 0 from ⟨fun x y => (hz x).trans (hz y).symm⟩
  intro x
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (p • AddMonoidHom.id A).range x
  exact (QuotientAddGroup.eq_zero_iff a).mpr (by obtain ⟨b, hb⟩ := hs a; exact ⟨b, hb⟩)

#print axioms cyclotomicResidueQuotientSubsingletonOfRegularPrime
end K124
