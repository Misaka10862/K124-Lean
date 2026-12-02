import IntegerEtaleUnitsPicard
import EtaleKummerPowerAction
import CyclotomicPullbackConstantTate

open CategoryTheory AlgebraicGeometry
noncomputable section
namespace K124

local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

/-- Only the n-primary torsion of the unit cohomology in degree two needs to
vanish to identify Kummer cohomology with Picard modulo n. -/
def kummerH2PicardQuotientOfNoTorsion (X : Scheme.{0}) (n : ℕ)
    (hunit : IsUnit (n + 1 : Γ(X, ⊤)))
    (hBr : ∀ x : (etaleUnitsSheaf X).H 2, (n+1) • x = 0 → x = 0) :
    (Stacks.Kummer.rootsOfUnitySheaf.{0,0} X (n+1)).H 2 ≃+
      (Stacks.Picard.ofScheme X ⧸ ((n+1) • AddMonoidHom.id (Stacks.Picard.ofScheme X)).range) := by
  let S := etaleKummerSheafComplex X n
  have hinj : Function.Injective (Sheaf.H.map S.g 2) := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    exact hBr x ((etaleUnitsPower_on_cohomology X n 2 x).symm.trans hx)
  let e := etaleUnitsH1AddEquivPicard X
  let ρ := kummerRootsIsoEtaleAbelianRoots X n ≪≫ (etaleKummerSheafComplex_rootsIso X n).symm
  refine (AlgebraicGeometry.SmallEtale.extPostcompIsoAddEquiv ρ 2).trans
    ((etaleKummerH2OfUnitsPowerInjective X n hunit hinj).symm.trans (QuotientAddGroup.congr _ _ e ?_))
  have hpow : (Sheaf.H.map S.g 1 : (etaleUnitsSheaf X).H 1 →+ (etaleUnitsSheaf X).H 1) =
      nsmulAddMonoidHom (n+1) := AddMonoidHom.ext (etaleUnitsPower_on_cohomology X n 1)
  change (Sheaf.H.map S.g 1).range.map e.toAddMonoidHom = (nsmulAddMonoidHom (n+1)).range
  rw [hpow]
  exact e.map_range_nsmulAddMonoidHom (n+1)

/-- Comparison upstairs using only vanishing of the relevant Brauer torsion. -/
def cyclotomicKummerToPicardQuotient (ℓ : ℕ) [Fact ℓ.Prime]
    (hBr : ∀ x : (etaleUnitsSheaf (integralRootCover ℓ)).H 2, ℓ • x = 0 → x = 0) :
    (Stacks.Kummer.rootsOfUnitySheaf.{0,0} (integralRootCover ℓ) ℓ).H 2 ≃+
      (Stacks.Picard.ofScheme (integralRootCover ℓ) ⧸
        (ℓ • AddMonoidHom.id (Stacks.Picard.ofScheme (integralRootCover ℓ))).range) := by
  cases ℓ with
  | zero => exact False.elim ((Fact.out : Nat.Prime 0).ne_zero rfl)
  | succ n =>
    apply kummerH2PicardQuotientOfNoTorsion _ n _ hBr
    let R := Localization.Away ((n+1 : ℕ) : ℤ)
    let B := primeCyclotomicAlgebra (R := R) (n+1)
    have h₁ := (isUnit_in_integerPrimeInvertedRing (n+1)).map (algebraMap R B)
    have h₂ := h₁.map (Scheme.ΓSpecIso (.of B)).inv.hom
    simpa only [map_natCast, Nat.cast_add, Nat.cast_one, map_add, map_one] using h₂

/-- The group downstairs injects into the Picard quotient on the actual
cyclotomic cover once its degree-two unit cohomology has no ℓ-torsion. -/
def integerTate63ToPicardQuotient (ℓ : ℕ) [Fact ℓ.Prime]
    (hBr : ∀ x : (etaleUnitsSheaf (integralRootCover ℓ)).H 2, ℓ • x = 0 → x = 0) :=
  (cyclotomicKummerToPicardQuotient ℓ hBr).toAddMonoidHom.comp (integerTate63RestrictionToKummer ℓ)

theorem integerTate63ToPicardQuotient_injective (ℓ : ℕ) [Fact ℓ.Prime]
    (hBr : ∀ x : (etaleUnitsSheaf (integralRootCover ℓ)).H 2, ℓ • x = 0 → x = 0) :
    Function.Injective (integerTate63ToPicardQuotient ℓ hBr) :=
  (cyclotomicKummerToPicardQuotient ℓ hBr).injective.comp (integerTate63RestrictionToKummer_injective ℓ)

#print axioms kummerH2PicardQuotientOfNoTorsion
#print axioms integerTate63ToPicardQuotient_injective
end K124
