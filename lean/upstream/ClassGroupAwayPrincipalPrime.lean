import Mathlib.RingTheory.ClassGroup.ExtendedHom
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal

/-! The class group of a Dedekind domain is unchanged on inverting a principal prime. -/

namespace K124

open scoped nonZeroDivisors

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {R A : Type} [CommRing R] [CommRing A] [IsDedekindDomain R] [IsDedekindDomain A]
variable [Algebra R A] [Module.IsTorsionFree R A]
variable (p : R) [IsLocalization.Away p A]

include p in
/-- Every ideal class of a localization comes from contraction of one of its
nonzero integral ideal representatives. -/
theorem classGroup_away_surjective : Function.Surjective (ClassGroup.extendedHom R A) := by
  intro c
  obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective c
  let I := J.val.under R
  have hm : I.map (algebraMap R A) = J.val :=
    IsLocalization.map_under (Submonoid.powers p) A J.val
  have hi : I ∈ (Ideal R)⁰ := by
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro h
    apply mem_nonZeroDivisors_iff_ne_zero.mp J.prop
    refine hm.symm.trans ?_
    rw [h]
    exact map_zero (Ideal.mapHom (algebraMap R A))
  refine ⟨ClassGroup.mk0 ⟨I, hi⟩, ?_⟩
  rw [ClassGroup.extendedHom_mk0]
  exact congrArg ClassGroup.mk0 (Subtype.ext hm)

private theorem under_map_of_coprime (I : Ideal R)
    (hc : IsCoprime I (Ideal.span ({p} : Set R))) :
    (I.map (algebraMap R A)).under R = I := by
  obtain ⟨a, ha, b, hb, hsum⟩ := hc.exists
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
  have cancel (x : R) (hx : p * x ∈ I) : x ∈ I := by
    have h : (a + p * c) * x ∈ I := by
      rw [add_mul, mul_assoc p c x, mul_left_comm p c x]
      exact I.add_mem (I.mul_mem_right x ha) (I.mul_mem_left c hx)
    rwa [hsum, one_mul] at h
  ext x
  change algebraMap R A x ∈ I.map (algebraMap R A) ↔ x ∈ I
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers p) A]
  constructor
  · rintro ⟨s, ⟨n, rfl⟩, h⟩
    induction n with
    | zero => simpa only [pow_zero, one_mul] using h
    | succ n ih =>
      apply ih
      apply cancel
      simpa only [pow_succ', mul_assoc] using h
  · intro h
    exact ⟨1, (Submonoid.powers p).one_mem, by simpa only [one_mul]⟩

private theorem class_remaining_after_inverting (I : (Ideal R)⁰)
    (hp0 : p ≠ 0) (hp : Prime p) :
    ∃ J : (Ideal R)⁰, ClassGroup.mk0 I = ClassGroup.mk0 J ∧
      (I.val.map (algebraMap R A)).under R = J.val := by
  classical
  let P : Ideal R := Ideal.span ({p} : Set R)
  have hP0 : P ≠ ⊥ := by simpa [P] using hp0
  have hPPrime : P.IsPrime := (Ideal.span_singleton_prime hp0).mpr hp
  letI : P.IsMaximal := hPPrime.isMaximal hP0
  obtain ⟨Q, hcop, hI⟩ :=
    Ideal.eq_prime_pow_mul_coprime (mem_nonZeroDivisors_iff_ne_zero.mp I.prop) P
  have hQ0 : Q ∈ (Ideal R)⁰ := by
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro h
    apply mem_nonZeroDivisors_iff_ne_zero.mp I.prop
    rw [hI, h, mul_zero]
  let P' : (Ideal R)⁰ := ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP0⟩
  let Q' : (Ideal R)⁰ := ⟨Q, hQ0⟩
  have hPprincipal : ClassGroup.mk0 P' = 1 :=
    (ClassGroup.mk0_eq_one_iff P'.prop).mpr ⟨⟨p, rfl⟩⟩
  have hI' : I = P' ^ (Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I.val)) * Q' :=
    Subtype.ext hI
  have hPmap : P.map (algebraMap R A) = 1 := by
    rw [Ideal.one_eq_top]
    change (Ideal.span ({p} : Set R)).map (algebraMap R A) = ⊤
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
    exact IsLocalization.Away.algebraMap_isUnit p
  refine ⟨Q', ?_, ?_⟩
  · rw [hI', map_mul, map_pow, hPprincipal, one_pow, one_mul]
  · rw [hI, Ideal.map_mul, Ideal.map_pow, hPmap, one_pow, one_mul]
    exact under_map_of_coprime p Q (Ideal.isCoprime_iff_sup_eq.2 ((sup_comm Q P).trans hcop))

private theorem class_eq_of_awayMap_eq (hp0 : p ≠ 0) (hp : Prime p)
    {I J : (Ideal R)⁰} (h : I.val.map (algebraMap R A) = J.val.map (algebraMap R A)) :
    ClassGroup.mk0 I = ClassGroup.mk0 J := by
  obtain ⟨I₀, hI, hIc⟩ := class_remaining_after_inverting (A := A) p I hp0 hp
  obtain ⟨J₀, hJ, hJc⟩ := class_remaining_after_inverting (A := A) p J hp0 hp
  have hSame : I₀ = J₀ := Subtype.ext (hIc.symm.trans ((congrArg (·.under R) h).trans hJc))
  rw [hI, hJ, hSame]

/-- Inverting a prime element of a Dedekind domain induces an injection on
its class group. Contraction recovers the factor coprime to that prime. -/
theorem classGroup_away_principalPrime_injective (hp : Prime p) :
    Function.Injective (ClassGroup.extendedHom R A) := by
  let F := ClassGroup.extendedHom R A
  have hker : ∀ x, F x = 1 → x = 1 := by
    intro x hx
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective x
    change ClassGroup.extendedHom R A (ClassGroup.mk0 I) = 1 at hx
    rw [ClassGroup.extendedHom_mk0] at hx
    let IA := ClassGroup.extendedIdeal R A I
    letI : IA.val.IsPrincipal := (ClassGroup.mk0_eq_one_iff IA.prop).mp hx
    let a := Submodule.IsPrincipal.generator IA.val
    have hgen : Ideal.span ({a} : Set A) = I.val.map (algebraMap R A) :=
      Ideal.span_singleton_generator IA.val
    obtain ⟨k, r, hr⟩ := IsLocalization.Away.surj p a
    have hrat : Associated a (algebraMap R A r) := by
      let hu := IsLocalization.Away.algebraMap_pow_isUnit (S := A) p k
      refine ⟨hu.unit, ?_⟩
      rw [hu.unit_spec]
      exact hr
    have hspan : I.val.map (algebraMap R A) =
        (Ideal.span ({r} : Set R)).map (algebraMap R A) := by
      rw [← hgen, Ideal.map_span, Set.image_singleton]
      exact Ideal.span_singleton_eq_span_singleton.mpr hrat
    have hr0 : Ideal.span ({r} : Set R) ∈ (Ideal R)⁰ := by
      apply mem_nonZeroDivisors_iff_ne_zero.mpr
      intro h
      apply mem_nonZeroDivisors_iff_ne_zero.mp IA.prop
      change I.val.map (algebraMap R A) = 0
      rw [hspan, h]
      exact map_zero (Ideal.mapHom (algebraMap R A))
    let J : (Ideal R)⁰ := ⟨Ideal.span ({r} : Set R), hr0⟩
    exact (class_eq_of_awayMap_eq (A := A) p hp.ne_zero hp (I := I) (J := J) hspan).trans
      ((ClassGroup.mk0_eq_one_iff J.prop).mpr ⟨⟨r, rfl⟩⟩)
  intro x y hxy
  apply div_eq_one.mp
  apply hker
  rw [map_div, hxy, div_self']

/-- The canonical extension map is an isomorphism for a principal prime. -/
def classGroupAwayPrincipalPrimeEquiv (hp : Prime p) : ClassGroup R ≃* ClassGroup A :=
  MulEquiv.ofBijective (ClassGroup.extendedHom R A)
    ⟨classGroup_away_principalPrime_injective p hp, classGroup_away_surjective p⟩

#print axioms classGroup_away_surjective
#print axioms classGroup_away_principalPrime_injective
#print axioms classGroupAwayPrincipalPrimeEquiv

end

end K124
