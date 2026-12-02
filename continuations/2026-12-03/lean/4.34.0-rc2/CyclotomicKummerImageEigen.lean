import CyclotomicKummerDeckClass
import CyclotomicKummerRestrictionCore
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
noncomputable section
namespace K124
local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

theorem cyclotomicKummerScalar_succ (ℓ : ℕ) (u : (ZMod ℓ)ˣ) (m : ℕ) :
    cyclotomicKummerScalar ℓ u (m+1) = (((u⁻¹)^m : (ZMod ℓ)ˣ) : ZMod ℓ).val := by
  unfold cyclotomicKummerScalar
  rw [pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, inv_pow]

/-- The image of the actual injective Kummer restriction in degree two is in
the -62 cyclotomic eigenspace of the original cover automorphisms. -/
theorem integerTate63RestrictionToKummer_eigen (ℓ : ℕ) [Fact ℓ.Prime] (u : (ZMod ℓ)ˣ)
    (x : integerEtaleH2Twist63 ℓ) :
    etaleCohomologyPullback (primeCyclotomicDeck ℓ u).hom (cyclotomicKummerDeckMap ℓ u) 2
        (integerTate63RestrictionToKummer ℓ x) =
      (((u⁻¹)^62 : (ZMod ℓ)ˣ) : ZMod ℓ).val • integerTate63RestrictionToKummer ℓ x := by
  have h := tateRestriction_class_scalar
    (X := integerPrimeInvertedSpec ℓ) (Y := integralRootCover ℓ)
    (integerCyclotomicProjection ℓ) (primeCyclotomicDeck ℓ u).hom (primeCyclotomicDeck_over ℓ u)
    ℓ 63 (Stacks.Kummer.rootsOfUnitySheaf.{0,0} (integralRootCover ℓ) ℓ)
    (coverTateIsoKummer ℓ 63).hom (integerCyclotomicPullbackTateIsoKummer ℓ 63).hom
    (integerCyclotomicPullbackTateIsoKummer_hom ℓ 63)
    (cyclotomicKummerDeckMap ℓ u) (cyclotomicKummerScalar ℓ u 63) (primeDeck_kummer_square ℓ u 63) 2 x
  rw [restrictionToKummer_asPullback]
  exact h.trans (congrArg (fun a : ℕ => a • _) (cyclotomicKummerScalar_succ ℓ u 62))

/-- This degree-two cohomological vanishing criterion only asks for the minus-62
eigenspace of ordinary Kummer cohomology on the actual cyclotomic cover. -/
theorem integerEtaleH2Twist63_subsingleton_of_kummer_eigenspace (ℓ : ℕ) [Fact ℓ.Prime]
    (h : ∀ y : Sheaf.H.{1} (Stacks.Kummer.rootsOfUnitySheaf.{0,0} (integralRootCover ℓ) ℓ) 2,
      (∀ u : (ZMod ℓ)ˣ, etaleCohomologyPullback (primeCyclotomicDeck ℓ u).hom
        (cyclotomicKummerDeckMap ℓ u) 2 y = (((u⁻¹)^62 : (ZMod ℓ)ˣ) : ZMod ℓ).val • y) → y = 0) :
    Subsingleton (integerEtaleH2Twist63 ℓ) := by
  apply subsingleton_of_forall_eq 0
  intro x
  apply integerTate63RestrictionToKummer_injective ℓ
  rw [map_zero]
  exact h _ (fun u => integerTate63RestrictionToKummer_eigen ℓ u x)

#print axioms integerTate63RestrictionToKummer_eigen
#print axioms integerEtaleH2Twist63_subsingleton_of_kummer_eigenspace
end K124
end
