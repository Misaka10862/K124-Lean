import FltRegular.NumberTheory.RegularPrimes
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber

namespace K124
open NumberField

/-- Regularity of the canonical cyclotomic field transports to an
arbitrary cyclotomic field inside the chosen algebraic closure. -/
theorem notDvdClassNumberOfRegularPrime {ℓ : ℕ} [Fact ℓ.Prime]
    (C : Type) [Field C] [NumberField C] [IsCyclotomicExtension {ℓ} ℚ C]
    (h : IsRegularPrime ℓ) : ¬ ℓ ∣ classNumber C := by
  classical
  let L := CyclotomicField ℓ ℚ
  let : NeZero (ℓ : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero⟩
  let : IsCyclotomicExtension {ℓ} ℚ L := CyclotomicField.isCyclotomicExtension ℓ ℚ
  let e : L ≃ₐ[ℚ] C := IsCyclotomicExtension.algEquiv {ℓ} ℚ L C
  let eCl := ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv e.toRingEquiv)
  have hCard : classNumber L = classNumber C :=
    Fintype.card_congr eCl.toEquiv
  rw [← hCard]
  exact (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mp h

#print axioms notDvdClassNumberOfRegularPrime

end K124
