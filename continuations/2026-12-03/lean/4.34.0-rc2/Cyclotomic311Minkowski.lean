import Weight63Discriminant
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import CMIdealNorm

open NumberField IsDedekindDomain NumberField.InfinitePlace Ideal
open scoped Real
noncomputable section
namespace K124
open private eq_of_le_of_absNorm from CMIdealNorm
namespace Period311
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
local instance : Fact (Nat.Prime 311) := ⟨by decide⟩
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {311} ℚ K]

private theorem inertia_dvd_card {A B : Type*} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [Algebra A B] [Module.Finite A B] [Module.Flat A B] (G : Type*) [Group G] [Finite G]
    [MulSemiringAction G B] [IsGaloisGroup G A B] (P : Ideal A) [P.IsPrime] (Q : Ideal B)
    [Q.IsPrime] [Q.LiesOver P] : Q.inertiaDeg A ∣ Nat.card G := by
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P B G
  rw [Ideal.inertiaDegIn_eq_inertiaDeg P Q G] at h
  rw [← h]
  exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

theorem conductor_character_of_residue_degree_one (l : ℕ) [Fact l.Prime] (hneq : l ≠ 311)
    (P : Ideal (𝓞 (weight63FixedField 311 K))) [P.IsPrime] [P.LiesOver (Ideal.span {(l : ℤ)})]
    (hf : P.inertiaDeg ℤ = 1) : l^62 % 311 = 1 := by
  let F := weight63FixedField 311 K
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {311} ℚ K
  let : IsGalois F K := IsGalois.tower_top_of_isGalois ℚ F K
  obtain ⟨Q,hQ⟩ := Ideal.nonempty_primesOver (S := 𝓞 K) P
  let : Q.IsPrime := hQ.1
  let : Q.LiesOver P := hQ.2
  let : Q.LiesOver (Ideal.span {(l : ℤ)}) := Ideal.LiesOver.trans Q P _
  have hnd : ¬ l ∣ 311 := fun h =>
    hneq ((Nat.prime_dvd_prime_iff_eq (Fact.out : l.Prime) (by decide)).mp h)
  have hfull : Q.inertiaDeg ℤ = orderOf (l : ZMod 311) :=
    IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd (m := 311) l K Q hnd
  have hdiv := inertia_dvd_card Gal(K/F) P Q
  rw [IsGalois.card_aut_eq_finrank F K, weight63FixedField_relative_degree] at hdiv
  change Q.inertiaDeg (𝓞 F) ∣ 62 at hdiv
  have ht := Ideal.inertiaDeg_tower (R := ℤ) P Q
  rw [hfull, hf, one_mul] at ht
  have hp : (l : ZMod 311)^62 = 1 := orderOf_dvd_iff_pow_eq_one.mp (ht ▸ hdiv)
  have hval := congrArg ZMod.val hp
  simpa only [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] using hval

private theorem principal_of_witness {F : Type} [Field F] [NumberField F] {l : ℕ} (hl : l.Prime)
    (a : 𝓞 F) (ha : (Algebra.norm ℤ a).natAbs = l) :
    ∃ P ∈ primesOver (Ideal.span {(l : ℤ)}) (𝓞 F), Submodule.IsPrincipal P := by
  let P := Ideal.span ({a} : Set (𝓞 F))
  have hN : P.absNorm = l := (Ideal.absNorm_span_singleton a).trans ha
  have hP : P.absNorm.Prime := hN ▸ hl
  have hI : P.IsPrime := Ideal.isPrime_of_irreducible_absNorm (Nat.prime_iff.mp hP).irreducible
  have hL : P.LiesOver (Ideal.span {(l : ℤ)}) := (Ideal.liesOver_iff P _).mpr
    (by rw [← hN]; exact Ideal.span_singleton_absNorm hP)
  exact ⟨P,⟨hI,hL⟩,⟨a,rfl⟩⟩

private theorem principal_of_full_inertia {F : Type} [Field F] [NumberField F]
    (l : ℕ) [Fact l.Prime] (P : Ideal (𝓞 F)) [P.IsPrime] [hP : P.LiesOver (Ideal.span {(l:ℤ)})]
    (hf : P.inertiaDeg ℤ = Module.finrank ℚ F) : Submodule.IsPrincipal P := by
  have hm : (l : ℤ) ∈ P.under ℤ := by
    rw [← (Ideal.liesOver_iff P _).mp hP]
    exact Ideal.subset_span (Set.mem_singleton _)
  change algebraMap ℤ (𝓞 F) (l:ℤ) ∈ P at hm
  have hle : Ideal.span ({(l : 𝓞 F)} : Set (𝓞 F)) ≤ P :=
    (Ideal.span_singleton_le_iff_mem P).mpr (by simpa using hm)
  have hnorm := Ideal.natAbs_pow_inertiaDeg (l:ℤ) P
  have heq : Ideal.span ({(l : 𝓞 F)} : Set (𝓞 F)) = P := by
    apply eq_of_le_of_absNorm _ _ _ hle
    rw [Ideal.absNorm_span_natCast, ← IsFractionRing.finrank_eq ℤ ℚ (𝓞 F) F, ← hf]
    simpa only [Int.natAbs_natCast] using hnorm
  exact ⟨(l:𝓞 F),heq.symm⟩

/-- It suffices to supply exactly one element of absolute norm l for each split
or ramified rational prime up to 3714, in the original degree-five field. -/
theorem classNumber_one_of_norm_witnesses_311
    (h : ∀ l : ℕ, l.Prime → l ≤ 3714 → (l=311 ∨ l^62 % 311=1) →
      ∃ a : 𝓞 (weight63FixedField 311 K), (Algebra.norm ℤ a).natAbs = l) :
    classNumber (weight63FixedField 311 K) = 1 := by
  let F := weight63FixedField 311 K
  let : IsGalois ℚ F := galois_weightField 311 K
  have hdeg : Module.finrank ℚ F = 5 := (weight63FixedField_degree 311 K).trans (by decide)
  apply classNumber_eq_one_iff.mpr
  apply RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_lt_or_isPrincipal_of_mem_primesOver_of_mem_Icc
  intro l hl hlp
  let : Fact l.Prime := ⟨hlp⟩
  have hbound := (Finset.mem_Icc.mp hl).2.trans (minkowski_bound_311 K)
  by_cases hs : l=311 ∨ l^62%311=1
  · obtain ⟨a,ha⟩ := h l hlp hbound hs
    obtain ⟨P,hP,hpr⟩ := principal_of_witness hlp a ha
    exact ⟨P,hP,Or.inr hpr⟩
  let L := Ideal.span ({(l:ℤ)} : Set ℤ)
  let : L.IsMaximal := Int.ideal_span_isMaximal_of_prime l
  obtain ⟨P,hP⟩ := Ideal.nonempty_primesOver (S := 𝓞 F) L
  let : P.IsPrime := hP.1
  let : P.LiesOver L := hP.2
  have hd := inertia_dvd_card Gal(F/ℚ) L P
  rw [IsGalois.card_aut_eq_finrank ℚ F, hdeg] at hd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd with h1|h5
  · exact ((not_or.mp hs).2 (conductor_character_of_residue_degree_one l (not_or.mp hs).1 P h1)).elim
  · exact ⟨P,hP,Or.inr (principal_of_full_inertia l P (h5.trans hdeg.symm))⟩

#print axioms conductor_character_of_residue_degree_one
#print axioms classNumber_one_of_norm_witnesses_311
end Period311
end K124
