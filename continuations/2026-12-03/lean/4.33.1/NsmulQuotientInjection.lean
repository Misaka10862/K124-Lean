import FiniteAbelianPrimeQuotient
import Mathlib.Tactic

/-!
# Maps on quotients by multiples

This file isolates the algebra actually needed from a localization sequence.
It constructs the induced map, proves its exact injectivity criterion, and
reduces that criterion to exactness and the absence of prime torsion in the
next term. No localization theorem is assumed as an axiom.

Target: the Lean / Mathlib versions fixed by the K124 baseline.
-/

namespace K124

noncomputable section

/-- Quotient of an additive commutative group by its subgroup of `p` multiples. -/
abbrev NsmulQuotient (p : ℕ) (A : Type*) [AddCommGroup A] :=
  A ⧸ (p • AddMonoidHom.id A).range

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- An additive homomorphism induces a homomorphism on quotients by `p` multiples. -/
def nsmulQuotientMap (p : ℕ) (f : A →+ B) :
    NsmulQuotient p A →+ NsmulQuotient p B := by
  let g : A →+ NsmulQuotient p B :=
    (QuotientAddGroup.mk' (p • AddMonoidHom.id B).range).comp f
  refine QuotientAddGroup.lift (p • AddMonoidHom.id A).range g ?_
  rintro _ ⟨a, rfl⟩
  change (QuotientAddGroup.mk (f (p • a)) : NsmulQuotient p B) = 0
  rw [map_nsmul]
  exact (QuotientAddGroup.eq_zero_iff (p • f a)).2 ⟨f a, rfl⟩

@[simp]
theorem nsmulQuotientMap_mk (p : ℕ) (f : A →+ B) (a : A) :
    nsmulQuotientMap p f (QuotientAddGroup.mk a) =
      (QuotientAddGroup.mk (f a) : NsmulQuotient p B) := rfl

/-- This is the precise condition required for injectivity modulo `p`.
Injectivity of `f` alone does not suffice. -/
theorem nsmulQuotientMap_injective_iff (p : ℕ) (f : A →+ B) :
    Function.Injective (nsmulQuotientMap p f) ↔
      ∀ a : A, f a ∈ (p • AddMonoidHom.id B).range →
        a ∈ (p • AddMonoidHom.id A).range := by
  constructor
  · intro hi a ha
    have hq : nsmulQuotientMap p f (QuotientAddGroup.mk a) =
        nsmulQuotientMap p f 0 := by
      rw [nsmulQuotientMap_mk, map_zero]
      exact (QuotientAddGroup.eq_zero_iff (f a)).2 ha
    exact (QuotientAddGroup.eq_zero_iff a).1 (hi hq)
  · intro hs
    have hzero : ∀ z : NsmulQuotient p A,
        nsmulQuotientMap p f z = 0 → z = 0 := by
      intro z
      obtain ⟨a, rfl⟩ :=
        QuotientAddGroup.mk'_surjective (p • AddMonoidHom.id A).range z
      intro hz
      change (QuotientAddGroup.mk (f a) : NsmulQuotient p B) = 0 at hz
      exact (QuotientAddGroup.eq_zero_iff a).2
        (hs a ((QuotientAddGroup.eq_zero_iff (f a)).1 hz))
    intro x y hxy
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, hxy, sub_self]

/-- It suffices that the kernel is contained in the subgroup of `p` multiples,
and that the image is saturated with respect to multiplication by `p`.
This version permits a nonzero kernel. -/
theorem nsmulQuotientMap_injective_of_kernel_and_saturated_range
    (p : ℕ) (f : A →+ B)
    (hKernel : ∀ a : A, f a = 0 → a ∈ (p • AddMonoidHom.id A).range)
    (hRange : ∀ b : B, p • b ∈ f.range → b ∈ f.range) :
    Function.Injective (nsmulQuotientMap p f) := by
  apply (nsmulQuotientMap_injective_iff p f).2
  intro a ha
  obtain ⟨b, hb⟩ := ha
  change p • b = f a at hb
  obtain ⟨c, hc⟩ := hRange b ⟨a, hb.symm⟩
  have hzero : f (a - p • c) = 0 := by
    rw [map_sub, map_nsmul, hc, hb, sub_self]
  obtain ⟨d, hd⟩ := hKernel (a - p • c) hzero
  change p • d = a - p • c at hd
  refine ⟨d + c, ?_⟩
  change p • (d + c) = a
  rw [nsmul_add, hd, sub_add_cancel]

/-- A cokernel formulation of the same sufficient condition. -/
theorem nsmulQuotientMap_injective_of_kernel_and_cokernel
    (p : ℕ) (f : A →+ B)
    (hKernel : ∀ a : A, f a = 0 → a ∈ (p • AddMonoidHom.id A).range)
    (hCoker : ∀ z : B ⧸ f.range, p • z = 0 → z = 0) :
    Function.Injective (nsmulQuotientMap p f) := by
  apply nsmulQuotientMap_injective_of_kernel_and_saturated_range p f hKernel
  intro b hb
  have hzero : (QuotientAddGroup.mk (p • b) : B ⧸ f.range) = 0 :=
    (QuotientAddGroup.eq_zero_iff (p • b)).2 hb
  have hz : p • (QuotientAddGroup.mk b : B ⧸ f.range) = 0 := by
    change p • (QuotientAddGroup.mk' f.range) b = 0
    rw [← map_nsmul]
    exact hzero
  exact (QuotientAddGroup.eq_zero_iff b).1 (hCoker _ hz)

/-- The form needed for the Quillen localization sequence:
`A → B → C` is exact, the first map is injective, and `C` has no `p` torsion.
No surjectivity onto `C` is needed. -/
theorem nsmulQuotientMap_injective_of_exact
    (p : ℕ) (f : A →+ B) (g : B →+ C)
    (hf : Function.Injective f)
    (hExact : ∀ b : B, g b = 0 ↔ ∃ a : A, f a = b)
    (hNoTorsion : ∀ c : C, p • c = 0 → c = 0) :
    Function.Injective (nsmulQuotientMap p f) := by
  apply (nsmulQuotientMap_injective_iff p f).2
  intro a ha
  obtain ⟨b, hb⟩ := ha
  change p • b = f a at hb
  have hgb : p • g b = 0 := by
    rw [← map_nsmul, hb]
    exact (hExact (f a)).2 ⟨a, rfl⟩
  obtain ⟨c, hc⟩ := (hExact b).1 (hNoTorsion (g b) hgb)
  refine ⟨c, hf ?_⟩
  change f (p • c) = f a
  rw [map_nsmul, hc, hb]

/-- A group killed by `p^(r+1)-1` has no `p` torsion.
For the boundary `K₁₂₃(𝔽_p)`, the intended specialization is `r = 61`.
The finite-field K-theory exponent remains a separate required theorem. -/
theorem noNsmulTorsionOfPowSubOneAnnihilator
    (p r : ℕ) (hp : 0 < p)
    (hExp : ∀ c : C, (p ^ (r + 1) - 1) • c = 0) :
    ∀ c : C, p • c = 0 → c = 0 := by
  intro c hc
  have hPowPos : 0 < p ^ (r + 1) := pow_pos hp _
  have hPow : p ^ (r + 1) • c = 0 := by
    rw [pow_succ', mul_nsmul, hc, nsmul_zero]
  have hOne : (p ^ (r + 1) - 1 + 1) • c = 0 := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p ^ (r + 1))]
    exact hPow
  simpa only [add_nsmul, hExp c, one_nsmul, zero_add] using hOne

/-- Injection into a zero group excludes a prime divisor; an isomorphism is
strictly more information than this arithmetic step uses. -/
theorem primeNotDvdCardOfInjectiveModMap
    (A : Type*) [AddCommGroup A] [Finite A]
    (p : ℕ) [Fact p.Prime]
    {D : Type*} (hD : Subsingleton D)
    (f : NsmulQuotient p A → D) (hf : Function.Injective f) :
    ¬ p ∣ Nat.card A := by
  intro hd
  obtain ⟨x, hx⟩ := nonzeroModPrimeOfCardDvd A p hd
  exact hx (hf (hD.elim (f x) (f 0)))

/-- A negative control: even an injective map on groups need not be injective
after reduction modulo a prime. Multiplication by two on `ℤ` becomes zero
modulo two. This is why the cokernel/exactness condition above is necessary. -/
theorem multiplicationTwoInt_injective_but_not_modTwo :
    Function.Injective ((2 • AddMonoidHom.id ℤ) : ℤ →+ ℤ) ∧
      ¬ Function.Injective (nsmulQuotientMap 2 (2 • AddMonoidHom.id ℤ)) := by
  constructor
  · intro a b h
    change (2 : ℕ) • a = (2 : ℕ) • b at h
    simp only [two_nsmul] at h
    omega
  · intro hi
    have hOne : (1 : ℤ) ∈ (2 • AddMonoidHom.id ℤ).range :=
      (nsmulQuotientMap_injective_iff 2 (2 • AddMonoidHom.id ℤ)).1 hi 1 ⟨1, rfl⟩
    obtain ⟨a, ha⟩ := hOne
    change (2 : ℕ) • a = (1 : ℤ) at ha
    simp only [two_nsmul] at ha
    omega

#print axioms nsmulQuotientMap
#print axioms nsmulQuotientMap_injective_iff
#print axioms nsmulQuotientMap_injective_of_exact
#print axioms noNsmulTorsionOfPowSubOneAnnihilator
#print axioms primeNotDvdCardOfInjectiveModMap
#print axioms multiplicationTwoInt_injective_but_not_modTwo

end

end K124
