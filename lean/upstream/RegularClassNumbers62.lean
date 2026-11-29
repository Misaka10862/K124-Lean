import SmallOddPrimeSplit62
import SelmerFromClassEigenvector
import KummerCriterion.BernoulliFast.PrimesUpTo100

namespace K124

open NumberField

theorem isRegularPrimeOfSmallClassNumberList62 {ℓ : ℕ} [Fact ℓ.Prime]
    (h : ℓ ∈ smallOddPrimesForClassNumbers62) : IsRegularPrime ℓ := by
  simp only [smallOddPrimesForClassNumbers62, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact KummerCriterion.isRegularPrime_three_lt100
  · exact KummerCriterion.isRegularPrime_five_lt100
  · exact KummerCriterion.isRegularPrime_seven_lt100
  · exact KummerCriterion.isRegularPrime_eleven_lt100
  · exact KummerCriterion.isRegularPrime_thirteen_lt100
  · exact KummerCriterion.isRegularPrime_seventeen_lt100
  · exact KummerCriterion.isRegularPrime_nineteen_lt100
  · exact KummerCriterion.isRegularPrime_twentythree_lt100
  · exact KummerCriterion.isRegularPrime_twentynine_lt100
  · exact KummerCriterion.isRegularPrime_fortyone_lt100
  · exact KummerCriterion.isRegularPrime_eightythree_lt100

/-- Regularity of the canonical cyclotomic field transports to an
arbitrary cyclotomic field inside the chosen algebraic closure. -/
theorem notDvdClassNumberOfRegularPrime {ℓ : ℕ} [Fact ℓ.Prime]
    (C : Type) [Field C] [NumberField C] [IsCyclotomicExtension {ℓ} ℚ C]
    (h : IsRegularPrime ℓ) : ¬ ℓ ∣ classNumber C := by
  classical
  let L := CyclotomicField ℓ ℚ
  let e : L ≃ₐ[ℚ] C := IsCyclotomicExtension.algEquiv {ℓ} ℚ L C
  let eCl := ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv e.toRingEquiv)
  have hCard : classNumber L = classNumber C :=
    Fintype.card_congr eCl.toEquiv
  rw [← hCard]
  exact (Fact.out : ℓ.Prime).coprime_iff_not_dvd.mp h

/-- A class-number unit annihilates the entire mod-prime class group. -/
theorem classGroupModPrimeEqZeroOfNotDvdClassNumber {ℓ : ℕ} [Fact ℓ.Prime]
    (C : Type) [Field C] [NumberField C] (h : ¬ ℓ ∣ classNumber C)
    (x : ClassGroupModPrime ℓ C) : x = 0 := by
  have hUnit : (classNumber C : ZMod ℓ) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff (classNumber C) ℓ).mp h
  obtain ⟨a, ha⟩ := classGroupResidue_surjective ℓ C x
  have hPow : classNumber C • a = 0 := by
    change a.toMul ^ Fintype.card (ClassGroup (𝓞 C)) = 1
    exact pow_card_eq_one
  have hAnn : (classNumber C : ZMod ℓ) • x = 0 := by
    rw [← ha, Nat.cast_smul_eq_nsmul, ← map_nsmul, hPow, map_zero]
  exact (smul_eq_zero.mp hAnn).resolve_left hUnit

#print axioms isRegularPrimeOfSmallClassNumberList62
#print axioms notDvdClassNumberOfRegularPrime
#print axioms classGroupModPrimeEqZeroOfNotDvdClassNumber

end K124
