import AlpogeCompletedIntegerRing
import CyclotomicPlaceFunctoriality
import FiniteResidueEtaleBrauer
import StacksFrontier.RingTheory.Henselian.Criteria

open CategoryTheory AlgebraicGeometry Stacks.Kummer NumberField IsDedekindDomain
open GlobalTheory.SelfDualGenus
noncomputable section
namespace K124

local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

variable {K : Type} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
variable [IsCyclotomicExtension {p} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ p)

omit [IsCyclotomicExtension {p} ℚ K] in
private theorem prime_unit_in_numberField : IsUnit ((algebraMap (𝓞 K) K) (p : 𝓞 K)) := by
  rw [map_natCast]
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

def numberFieldPointOnRootCover : Spec (.of K) ⟶ integralRootCover p :=
  cyclotomicPointFromIntegers p hζ (algebraMap (𝓞 K) K) (prime_unit_in_numberField p)

def valuationIntegersPointOnRootCover (v : HeightOneSpectrum (𝓞 K)) (hv : (p : 𝓞 K) ∉ v.asIdeal) :
    Spec (.of (v.adicCompletionIntegers K)) ⟶ integralRootCover p :=
  cyclotomicPointFromIntegers p hζ (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
    ((isUnit_algebraMap_iff v _).mpr hv)

theorem valuedPlace_generic_square (v : HeightOneSpectrum (𝓞 K)) (hv : (p : 𝓞 K) ∉ v.asIdeal) :
    Spec.map (CommRingCat.ofHom (algebraMap K (v.adicCompletion K))) ≫ numberFieldPointOnRootCover p hζ =
    Spec.map (CommRingCat.ofHom (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K))) ≫
      valuationIntegersPointOnRootCover p hζ v hv := by
  unfold numberFieldPointOnRootCover valuationIntegersPointOnRootCover
  rw [cyclotomicPointFromIntegers_comp, cyclotomicPointFromIntegers_comp]
  have he :
      (algebraMap K (v.adicCompletion K)).comp (algebraMap (𝓞 K) K) =
      (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)).comp
        (algebraMap (𝓞 K) (v.adicCompletionIntegers K)) := by
    ext1 a
    rfl
  congr 1

theorem valuationIntegers_Brauer_zero_away (v : HeightOneSpectrum (𝓞 K)) (hv : (p : 𝓞 K) ∉ v.asIdeal)
    (b : (multiplicativeSheaf.{0,0} (integralRootCover p)).H 2) (hb : p • b = 0) :
    etaleBrauerPullback (valuationIntegersPointOnRootCover p hζ v hv) b = 0 := by
  let A := v.adicCompletionIntegers K
  have : IsAdicComplete (IsLocalRing.maximalIdeal A) A := isAdicComplete_adicCompletionIntegers v
  let : HenselianLocalRing A := henselianLocalRing_of_isAdicComplete_maximalIdeal A
  let : Finite (IsLocalRing.ResidueField A) := finite_residueField_adicCompletionIntegers v
  have hu : IsUnit (p : A) := by
    simpa only [map_natCast] using (isUnit_algebraMap_iff v _).mpr hv
  have ht : p • etaleBrauerPullback (valuationIntegersPointOnRootCover p hζ v hv) b = 0 := by
    rw [← map_nsmul, hb, map_zero]
  cases p with
  | zero => exact False.elim ((Fact.out : Nat.Prime 0).ne_zero rfl)
  | succ n => exact finiteResidue_henselian_Brauer_noTorsion A n hu _ ht

/-- The actual global field restriction of every p-torsion Brauer class on the
root cover has zero étale localization at every finite place away from p. -/
theorem genericBrauer_localizes_zero_away (v : HeightOneSpectrum (𝓞 K)) (hv : (p : 𝓞 K) ∉ v.asIdeal)
    (b : (multiplicativeSheaf.{0,0} (integralRootCover p)).H 2) (hb : p • b = 0) :
    etaleBrauerPullback (Spec.map (CommRingCat.ofHom (algebraMap K (v.adicCompletion K))))
      (etaleBrauerPullback (numberFieldPointOnRootCover p hζ) b) = 0 := by
  rw [etaleBrauerPullback_comp, valuedPlace_generic_square p hζ v hv, ← etaleBrauerPullback_comp,
    valuationIntegers_Brauer_zero_away p hζ v hv b hb, map_zero]

#print axioms valuedPlace_generic_square
#print axioms valuationIntegers_Brauer_zero_away
#print axioms genericBrauer_localizes_zero_away
end K124
