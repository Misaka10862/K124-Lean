import CyclotomicPicardIdealAction
import FermatPlusClasses

open CategoryTheory AlgebraicGeometry NumberField
noncomputable section
namespace K124
set_option backward.isDefEq.respectTransparency false
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [NumberField K] [IsCMField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)

def cmDeckCharacter : (ZMod p)ˣ :=
  IsCyclotomicExtension.Rat.galEquivZMod p K ((IsCMField.complexConj K).restrictScalars ℚ)

theorem cmDeckCharacter_sq : (cmDeckCharacter (K := K) p) ^ 2 = 1 := by
  let s : Gal(K/ℚ) := (IsCMField.complexConj K).restrictScalars ℚ
  have hs : s ^ 2 = 1 := by
    apply AlgEquiv.ext
    intro x
    change IsCMField.complexConj K (IsCMField.complexConj K x) = x
    exact IsCMField.complexConj_apply_apply K x
  change ((IsCyclotomicExtension.Rat.galEquivZMod p K) s) ^ 2 = 1
  rw [← map_pow, hs, map_one]

theorem cmDeckCharacter_pow62 : (cmDeckCharacter (K := K) p) ^ 62 = 1 := by
  rw [show 62 = 2 * 31 by decide, pow_mul, cmDeckCharacter_sq, one_pow]

private theorem classMap_fixed (x : NsmulQuotient p (Stacks.Picard.ofScheme (integralRootCover p)))
    (hfix : nsmulQuotientMap p (Stacks.Picard.schemePullbackClassHom
      (primeCyclotomicDeck p (cmDeckCharacter (K := K) p)).hom) x = x) :
    nsmulQuotientMap p (cmClassConjugation K) (integralRootCoverPicardModEquiv p hζ x) =
      integralRootCoverPicardModEquiv p hζ x := by
  let s : Gal(K/ℚ) := (IsCMField.complexConj K).restrictScalars ℚ
  have h := integralRootCoverPicardModEquiv_deck p hζ s x
  change integralRootCoverPicardModEquiv p hζ (nsmulQuotientMap p
    (Stacks.Picard.schemePullbackClassHom (primeCyclotomicDeck p (cmDeckCharacter (K := K) p)).hom) x) =
      nsmulQuotientMap p (cmClassConjugation K) (integralRootCoverPicardModEquiv p hζ x) at h
  rw [hfix] at h
  exact h.symm

/-- For an odd prime, a deck-fixed Picard residue on the actual integral
cover is zero when the real subfield class number is prime to the conductor. -/
theorem integralRootCoverPicardMod_eq_zero_of_cmFixed (hp : 2 < p)
    (hplus : ¬ p ∣ classNumber (maximalRealSubfield K))
    (x : NsmulQuotient p (Stacks.Picard.ofScheme (integralRootCover p)))
    (hfix : nsmulQuotientMap p (Stacks.Picard.schemePullbackClassHom
      (primeCyclotomicDeck p (cmDeckCharacter (K := K) p)).hom) x = x) : x = 0 := by
  let ζ := IsCyclotomicExtension.zeta p ℚ K
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ K
  apply (integralRootCoverPicardModEquiv p hζ).injective
  rw [map_zero]
  exact cmFixedResidueClass_eq_zero K p hp hplus _ (classMap_fixed p hζ x hfix)

/-- The same geometric fixed-class vanishing throughout the verified finite range. -/
theorem integralRootCoverPicardMod_eq_zero_of_cmFixed_below100 (hp : 2 < p) (h100 : p < 100)
    (x : NsmulQuotient p (Stacks.Picard.ofScheme (integralRootCover p)))
    (hfix : nsmulQuotientMap p (Stacks.Picard.schemePullbackClassHom
      (primeCyclotomicDeck p (cmDeckCharacter (K := K) p)).hom) x = x) : x = 0 := by
  let ζ := IsCyclotomicExtension.zeta p ℚ K
  have hζ : IsPrimitiveRoot ζ p := IsCyclotomicExtension.zeta_spec p ℚ K
  apply (integralRootCoverPicardModEquiv p hζ).injective
  rw [map_zero]
  exact cmFixedResidueClass_eq_zero_below100 p hp h100 K _ (classMap_fixed p hζ x hfix)

/-- A field-free form for geometric cohomology arguments: any Picard
residue fixed by deck characters of exponent dividing 62 vanishes below 100. -/
theorem integralRootCoverPicardMod_eq_zero_below100_of_pow62_fixed (p : ℕ) [Fact p.Prime]
    (hp : 2 < p) (h100 : p < 100) (x : NsmulQuotient p (Stacks.Picard.ofScheme (integralRootCover p)))
    (hfix : ∀ u : (ZMod p)ˣ, u ^ 62 = 1 →
      nsmulQuotientMap p (Stacks.Picard.schemePullbackClassHom (primeCyclotomicDeck p u).hom) x = x) :
    x = 0 := by
  let C := CyclotomicField p ℚ
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ C := CyclotomicField.isCyclotomicExtension p ℚ
  let : IsCMField C := IsCyclotomicExtension.Rat.isCMField C (S := {p}) ⟨p, by simp, hp⟩
  exact integralRootCoverPicardMod_eq_zero_of_cmFixed_below100 (K := C) p hp h100 x
    (hfix _ (cmDeckCharacter_pow62 (K := C) p))

#print axioms integralRootCoverPicardMod_eq_zero_below100_of_pow62_fixed
#print axioms cmDeckCharacter_pow62
#print axioms integralRootCoverPicardMod_eq_zero_of_cmFixed
#print axioms integralRootCoverPicardMod_eq_zero_of_cmFixed_below100
end K124
