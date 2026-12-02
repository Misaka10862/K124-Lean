import EtaleRestrictionKernelComparison
import IntegerK124EtaleEndpoint

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Stacks.Kummer Stacks.EtaleCohomology
noncomputable section
namespace K124
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

def etaleBrauerPullback {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (multiplicativeSheaf.{0,0} Y).H 2 →+ (multiplicativeSheaf.{0,0} X).H 2 :=
  (Sheaf.H.map (multiplicativeInverseImageComparison.{0} f) 2).comp
    (etaleCohomologyRestrictionMap.{0,0,1} f _ 2)

def fieldEtaleBrauerDetectedAway (p : ℕ) [Fact p.Prime] : Prop :=
  let K := CyclotomicField p ℚ
  ∀ b : (multiplicativeSheaf.{0,0} (Spec (.of K))).H 2, p • b = 0 →
    (∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∉ v.asIdeal →
      etaleBrauerPullback (Spec.map (CommRingCat.ofHom (algebraMap K (v.adicCompletion K)))) b = 0) →
    b = 0

theorem fieldEtaleBrauerDetectedAway_all_odd (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    fieldEtaleBrauerDetectedAway p := by
  let K := CyclotomicField p ℚ
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  intro b _ hlocal
  exact Native436.cyclotomicStacksH2_detected_by_completions K p hp b hlocal

/-- Localization is jointly injective on the whole field group, including classes
that are not killed by p. -/
theorem cyclotomicFieldBrauer_local_ext (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (x y : (multiplicativeSheaf.{0,0} (Spec (.of (CyclotomicField p ℚ)))).H 2)
    (h : ∀ v : HeightOneSpectrum (𝓞 (CyclotomicField p ℚ)), (p : 𝓞 (CyclotomicField p ℚ)) ∉ v.asIdeal →
      let r := etaleBrauerPullback (Spec.map (CommRingCat.ofHom (algebraMap _ (v.adicCompletion (CyclotomicField p ℚ)))))
      r x = r y) : x = y := by
  let K := CyclotomicField p ℚ
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  apply sub_eq_zero.mp
  apply Native436.cyclotomicStacksH2_detected_by_completions K p hp
  intro v hv
  rw [map_sub, sub_eq_zero]
  exact h v hv

#print axioms fieldEtaleBrauerDetectedAway_all_odd
#print axioms cyclotomicFieldBrauer_local_ext
end K124
