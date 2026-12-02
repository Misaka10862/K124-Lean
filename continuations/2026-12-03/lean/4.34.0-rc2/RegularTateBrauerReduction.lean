import CyclotomicIdealDetection
import RegularCyclotomicQuotientBelow100

open CategoryTheory AlgebraicGeometry
noncomputable section
namespace K124
local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

/-- Over any regular coefficient prime the Picard quotient on the cover
contributes nothing. The remaining obstruction is Brauer torsion on the cover. -/
theorem integerEtaleH2Twist63_of_regular_noCoverBrauer (ℓ : ℕ) [Fact ℓ.Prime]
    (hreg : IsRegularPrime ℓ) (hBr : ∀ x : (etaleUnitsSheaf (integralRootCover ℓ)).H 2,
      ℓ • x = 0 → x = 0) : Subsingleton (integerEtaleH2Twist63 ℓ) := by
  let K := CyclotomicField ℓ ℚ
  letI : NeZero (ℓ : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero⟩
  letI : IsCyclotomicExtension {ℓ} ℚ K := CyclotomicField.isCyclotomicExtension ℓ ℚ
  have := cyclotomicResidueQuotientSubsingletonOfRegularPrime ℓ K hreg
  exact (integerTate63ToIdealClasses_injective ℓ (K := K) (IsCyclotomicExtension.zeta_spec ℓ ℚ K)
    hBr).subsingleton

theorem integerEtaleH2Twist63_below100_regular_noCoverBrauer (ℓ : ℕ) [Fact ℓ.Prime]
    (hodd : 2 < ℓ) (hlt : ℓ < 100) (h37 : ℓ ≠ 37) (h59 : ℓ ≠ 59) (h67 : ℓ ≠ 67)
    (hBr : ∀ x : (etaleUnitsSheaf (integralRootCover ℓ)).H 2, ℓ • x = 0 → x = 0) :
    Subsingleton (integerEtaleH2Twist63 ℓ) :=
  by
    let K := CyclotomicField ℓ ℚ
    letI : NeZero (ℓ : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero⟩
    letI : IsCyclotomicExtension {ℓ} ℚ K := CyclotomicField.isCyclotomicExtension ℓ ℚ
    have := cyclotomicResidueQuotientSubsingletonBelow100 ℓ hodd hlt h37 h59 h67 K
    exact (integerTate63ToIdealClasses_injective ℓ (K := K) (IsCyclotomicExtension.zeta_spec ℓ ℚ K)
      hBr).subsingleton

#print axioms integerEtaleH2Twist63_of_regular_noCoverBrauer
#print axioms integerEtaleH2Twist63_below100_regular_noCoverBrauer
end K124
