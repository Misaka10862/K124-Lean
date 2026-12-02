import EtaleUnitsInverseImageLift
import EtaleCoefficientKernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open Stacks.Sheaves.UniverseLift Stacks.Kummer Stacks.EtaleCohomology EtaleCohomology
noncomputable section
universe u
namespace K124.Native436
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] preservesInjectives preservesFiniteColimits_uliftSheafFunctor

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The Stacks restriction on the original unit sheaf, defined with its inverse-image morphism. -/
def stacksUnitRestriction (n : ℕ) :
    Sheaf.H.{u+1} (multiplicativeSheaf.{u,0} Y) n →+ Sheaf.H.{u+1} (multiplicativeSheaf.{u,0} X) n :=
  (Sheaf.H.map (multiplicativeInverseImageComparison f) n).comp
    (etaleCohomologyRestrictionMap.{u,0,u+1} f _ n)

/-- A zero of the Stacks pullback of a raised class gives a zero of the original
NYLL pullback of that same class in the small coefficient universe. -/
theorem etaleUnits_small_restriction_zero (n : ℕ)
    (x : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf Y) n)
    (h : stacksUnitRestriction f n (smallEtaleHUlift Y (etaleMultiplicativeGroupSheaf Y) n x) = 0) :
    etaleMultiplicativeGroupCohomologyPullback f n x = 0 := by
  let A := etaleMultiplicativeGroupSheaf Y
  let B := etaleMultiplicativeGroupSheaf X
  let φ := etaleMultiplicativeGroupPullback f
  apply compareCoeffPullKernel (A := A) (B := B) f φ n x
  let eval (k : (etaleAbelianInverseImage.{u,0} f).obj ((raiseCoeffs Y).obj A) ⟶
      (raiseCoeffs X).obj B) := bigCoeffPull f k n (smallEtaleHUlift Y A n x)
  exact (congrArg eval (inverseImageLift_units f)).trans h

open NumberField IsDedekindDomain

/-- Actual geometric pullbacks away from the conductor detect every class in the
large-universe Stacks H²(Gm) of a prime cyclotomic number field. -/
theorem cyclotomicStacksH2_detected_by_completions (K : Type u) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) [IsCyclotomicExtension {p} ℚ K]
    (a : Sheaf.H.{u+1} (multiplicativeSheaf.{u,0} (Spec (.of K))) 2)
    (ha : ∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∉ v.asIdeal →
      stacksUnitRestriction (Spec.map (CommRingCat.ofHom (algebraMap K (v.adicCompletion K)))) 2 a = 0) :
    a = 0 := by
  let S := Spec (.of K)
  let e := smallEtaleHUlift S (etaleMultiplicativeGroupSheaf S) 2
  obtain ⟨x,hx⟩ := e.surjective a
  have hz : x = 0 := K124.cyclotomicFieldEtaleUnitsH2_eq_zero_of_completion_pullbacks K p hp x (by
    intro v hv
    apply etaleUnits_small_restriction_zero
    exact (congrArg (stacksUnitRestriction (Spec.map (CommRingCat.ofHom (algebraMap K (v.adicCompletion K)))) 2) hx).trans (ha v hv))
  exact hx.symm.trans ((congrArg e hz).trans (map_zero e))

#print axioms etaleUnits_small_restriction_zero
#print axioms cyclotomicStacksH2_detected_by_completions
end K124.Native436
