import ActualKPlusGeometry20
import ActualEisensteinPositiveFrameObstruction5

/-!
The actual completed Eisenstein residue field has three elements.  On
the literal full `KU` of the original antidiagonal unitary group this
produces a surjective reduction-determinant character with quotient of
order two.  The nontrivial coset is represented by the actual -I.

The kernel is named explicitly as a reduction-determinant kernel; no
identification with a connected parahoric is assumed or claimed.
-/

noncomputable section

namespace K124.UnitaryNeighbors

open NumberField IsDedekindDomain Matrix Formalism.UG UpperTheory.V
open AdicCompletionResidueComparison KPlusGeometry20

variable (w : HeightOneSpectrum (𝓞 (Kstar 3)))
  [w.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})]

local notation "L3" => w.adicCompletion (Kstar 3)
local notation "O3" => Integers (Kstar 3) w
local notation "κ3" => CompletedResidue (Kstar 3) w
local notation "hw3" => eisensteinRamifiedConjugationFixed62 w
local notation "σ3" => cmConjAtFixedCompletion w hw3

/-- This is reduction of the actual integral matrix lift in the original
completed residue field, not a character on an auxiliary model. -/
def eisensteinKUResidueDet20 : KU σ3 3 →* κ3ˣ :=
  residueDeterminant σ3 3 (IsLocalRing.residue O3)

def eisensteinKUSignKernel20 : Subgroup (KU σ3 3) :=
  (eisensteinKUResidueDet20 w).ker

theorem eisensteinCompletedResidue_charP20 : CharP κ3 3 := by
  apply (CharP.charP_iff_prime_eq_zero (R := κ3) Nat.prime_three).2
  have hm : (3 : 𝓞 (Kstar 3)) ∈ w.asIdeal := by
    have h : (3 : ℤ) ∈ w.asIdeal.under ℤ := by
      rw [← Ideal.over_def w.asIdeal (Ideal.span {(3 : ℤ)})]
      exact Ideal.mem_span_singleton_self _
    change (algebraMap ℤ (𝓞 (Kstar 3))) (3 : ℤ) ∈ w.asIdeal at h
    simpa using h
  have hz := (globalResidueMap_eq_zero_iff (Kstar 3) w (3 : 𝓞 (Kstar 3))).2 hm
  have hcast : globalResidueMap (Kstar 3) w (3 : 𝓞 (Kstar 3)) = (3 : κ3) :=
    map_natCast (globalResidueMap (Kstar 3) w) 3
  exact hcast.symm.trans hz

theorem eisensteinCompletedResidue_neg_one_ne_one20 : (-1 : κ3ˣ) ≠ 1 := by
  letI := eisensteinCompletedResidue_charP20 w
  intro h
  have h' : (-1 : κ3) = 1 := congrArg Units.val h
  have htwo : (2 : κ3) = 0 := by linear_combination -h'
  have hthree : (3 : κ3) = 0 := CharP.cast_eq_zero κ3 3
  have hone : (1 : κ3) = 0 := by linear_combination hthree - htwo
  exact one_ne_zero hone

/-- Each unit of this original residue field is one of the two signs. -/
theorem eisensteinCompletedResidue_unit_cases20 (u : κ3ˣ) : u = 1 ∨ u = -1 := by
  letI : Finite κ3 := Nat.finite_of_card_ne_zero (by
    rw [eisensteinRamified_completedResidue_natCard w]
    decide)
  letI : Fintype κ3 := Fintype.ofFinite κ3
  have hcard : Fintype.card κ3 = 3 := by
    simpa only [Nat.card_eq_fintype_card] using eisensteinRamified_completedResidue_natCard w
  have hsq : (u : κ3) ^ 2 = (1 : κ3) ^ 2 := by
    simpa [hcard] using FiniteField.pow_card_sub_one_eq_one (u : κ3) u.ne_zero
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext h)

@[simp] theorem eisensteinKUResidueDet_minusIdentity20 :
    eisensteinKUResidueDet20 w (minusIdentityIntegral σ3 3) = -1 :=
  residueDeterminant_minusIdentity_three σ3 (IsLocalRing.residue O3)

/-- Actual surjectivity: one and -I lift the two residue units. -/
theorem eisensteinKUResidueDet_surjective20 :
    Function.Surjective (eisensteinKUResidueDet20 w) := by
  intro u
  rcases eisensteinCompletedResidue_unit_cases20 w u with h | h
  · exact ⟨1, (map_one _).trans h.symm⟩
  · exact ⟨minusIdentityIntegral σ3 3,
      (eisensteinKUResidueDet_minusIdentity20 w).trans h.symm⟩

/-- The precise finite quotient retained when comparing the full lattice
group with its reduction-determinant kernel. -/
theorem eisensteinKU_signQuotient_card20 :
    Nat.card ((KU σ3 3) ⧸ eisensteinKUSignKernel20 w) = 2 := by
  change Nat.card ((KU σ3 3) ⧸ (eisensteinKUResidueDet20 w).ker) = 2
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
    (eisensteinKUResidueDet20 w) (eisensteinKUResidueDet_surjective20 w)).toEquiv]
  rw [Nat.card_units, eisensteinRamified_completedResidue_natCard w]

theorem eisensteinKU_minusIdentity_not_signKernel20 :
    minusIdentityIntegral σ3 3 ∉ eisensteinKUSignKernel20 w := by
  intro h
  have h' : eisensteinKUResidueDet20 w (minusIdentityIntegral σ3 3) = 1 := h
  rw [eisensteinKUResidueDet_minusIdentity20] at h'
  exact eisensteinCompletedResidue_neg_one_ne_one20 w h'

/-- Every element belongs to exactly the positive or negative sign
coset; here the negative-coset representative is the original -I. -/
theorem eisensteinKU_twoCosets20 (k : KU σ3 3) :
    ∃ h : KU σ3 3, h ∈ eisensteinKUSignKernel20 w ∧
      (k = h ∨ k = minusIdentityIntegral σ3 3 * h) := by
  rcases eisensteinCompletedResidue_unit_cases20 w (eisensteinKUResidueDet20 w k) with hk | hk
  · exact ⟨k, hk, Or.inl rfl⟩
  · refine ⟨minusIdentityIntegral σ3 3 * k, ?_, Or.inr ?_⟩
    · change eisensteinKUResidueDet20 w (minusIdentityIntegral σ3 3 * k) = 1
      rw [map_mul, eisensteinKUResidueDet_minusIdentity20, hk]
      simp
    · have hm : minusIdentityIntegral σ3 3 * minusIdentityIntegral σ3 3 = 1 :=
        Subtype.ext (minusIdentity_mul_self σ3 3)
      rw [← mul_assoc, hm, one_mul]

/-- The finite quotient is not silently discarded: full-KU fixedness
is precisely kernel fixedness together with the action of its -I coset. -/
theorem eisensteinKU_fixed_iff_kernel_and_minus20
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GU σ3 3) V) (v : V) :
    (∀ k ∈ KU σ3 3, π k v = v) ↔
      (∀ k : KU σ3 3, k ∈ eisensteinKUSignKernel20 w → π k.val v = v) ∧
        π (minusIdentity σ3 3) v = v := by
  constructor
  · intro h
    exact ⟨fun k _ => h k.val k.property,
      h (minusIdentity σ3 3) (minusIdentityIntegral σ3 3).property⟩
  · rintro ⟨hker, hminus⟩ k hk
    obtain ⟨h, hh, he | he⟩ := eisensteinKU_twoCosets20 w ⟨k, hk⟩
    · have he' : k = h.val := congrArg Subtype.val he
      rw [he']
      exact hker h hh
    · have he' : k = minusIdentity σ3 3 * h.val := congrArg Subtype.val he
      rw [he', map_mul, Module.End.mul_apply, hker h hh, hminus]

#print axioms eisensteinKUResidueDet_surjective20
#print axioms eisensteinKU_signQuotient_card20
#print axioms eisensteinKU_minusIdentity_not_signKernel20
#print axioms eisensteinKU_twoCosets20
#print axioms eisensteinKU_fixed_iff_kernel_and_minus20

end K124.UnitaryNeighbors

end
