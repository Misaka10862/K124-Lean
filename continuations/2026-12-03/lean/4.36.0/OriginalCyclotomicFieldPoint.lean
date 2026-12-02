import CyclotomicLocalizedAlgebra
import OriginalFieldDetection436
open CategoryTheory AlgebraicGeometry Polynomial NumberField IsDedekindDomain
open IsDedekindDomain.HeightOneSpectrum
noncomputable section
namespace K124
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 1800000

abbrev primeCyclotomicAlgebra {R : Type} [CommRing R] (ℓ : ℕ) := AdjoinRoot (cyclotomic ℓ R)
abbrev integralRootCover (ℓ : ℕ) : Scheme.{0} :=
  Spec (.of (primeCyclotomicAlgebra (R := Localization.Away (ℓ : ℤ)) ℓ))

variable {K : Type} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p)

def cyclotomicLiftToRing {A : Type} [CommRing A] (f : 𝓞 K →+* A) (hf : IsUnit (f (p : 𝓞 K))) :
    AdjoinRoot (Polynomial.cyclotomic p (Localization.Away (p : ℤ))) →+* A :=
  (IsLocalization.Away.lift (p : 𝓞 K) (S := Localization.Away (p : 𝓞 K)) hf).comp
    (primeCyclotomicAlgebraLocalizedEquiv p hζ).toRingHom

def cyclotomicPointFromIntegers {A : Type} [CommRing A] (f : 𝓞 K →+* A)
    (hf : IsUnit (f (p : 𝓞 K))) : Spec (.of A) ⟶ integralRootCover p :=
  Spec.map (CommRingCat.ofHom (cyclotomicLiftToRing p hζ f hf))

theorem cyclotomicPointFromIntegers_comp {A B : Type} [CommRing A] [CommRing B]
    (f : 𝓞 K →+* A) (hf : IsUnit (f (p : 𝓞 K))) (g : A →+* B) :
    Spec.map (CommRingCat.ofHom g) ≫ cyclotomicPointFromIntegers p hζ f hf =
      cyclotomicPointFromIntegers p hζ (g.comp f) (hf.map g) := by
  let e := (primeCyclotomicAlgebraLocalizedEquiv p hζ).toRingHom
  have hg : g.comp (IsLocalization.Away.lift (p : 𝓞 K) (S := Localization.Away (p : 𝓞 K)) hf) =
      IsLocalization.Away.lift (p : 𝓞 K) (S := Localization.Away (p : 𝓞 K)) (g := g.comp f) (hf.map g) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (p : 𝓞 K))
    ext1 x
    simp only [RingHom.comp_apply, IsLocalization.Away.lift_eq]
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change g.comp ((IsLocalization.Away.lift (p : 𝓞 K) hf).comp e) =
    (IsLocalization.Away.lift (p : 𝓞 K) (g := g.comp f) (hf.map g)).comp e
  rw [← RingHom.comp_assoc, hg]

theorem isUnit_algebraMap_iff (v : HeightOneSpectrum (𝓞 K)) (s : 𝓞 K) :
    IsUnit (algebraMap (𝓞 K) (v.adicCompletionIntegers K) s) ↔ s ∉ v.asIdeal := by
  rw [adicCompletionIntegers.isUnit_iff_valued_eq_one, algebraMap_adicCompletionIntegers_apply,
    valuedAdicCompletion_eq_valuation', valuation_eq_one_iff_notMem]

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

def canonicalNumberFieldPoint (p : ℕ) [Fact p.Prime] : Spec (.of (CyclotomicField p ℚ)) ⟶ integralRootCover p := by
  let K := CyclotomicField p ℚ
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  exact numberFieldPointOnRootCover p (IsCyclotomicExtension.zeta_spec p ℚ K)

#print axioms canonicalNumberFieldPoint
#print axioms valuedPlace_generic_square
end K124
