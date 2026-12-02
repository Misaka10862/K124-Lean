import K124StollPlaces
import CyclotomicCoverConstantRoots
import CyclotomicLocalizedAlgebra

open IsDedekindDomain NumberField AlgebraicGeometry Polynomial
namespace K124.PrimeInvertedPlaces
noncomputable section
variable (p : ℕ) [Fact p.Prime]
abbrev coverRing := primeCyclotomicAlgebra (R := Localization.Away (p : ℤ)) p

/-- Read the actual point of the archived affine scheme as its prime ideal. -/
abbrev coverPrime (x : integralRootCover p) : PrimeSpectrum (coverRing p) := x
abbrev nonzeroCoverPoints := {x : integralRootCover p // (coverPrime p x).asIdeal ≠ ⊥}

def heightOneToCoverPoints : HeightOneSpectrum (coverRing p) ≃ nonzeroCoverPoints p where
  toFun v := ⟨(⟨v.asIdeal,v.isPrime⟩ : PrimeSpectrum (coverRing p)),v.ne_bot⟩
  invFun x := ⟨(coverPrime p x.val).asIdeal,(coverPrime p x.val).isPrime,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] {ζ : K}

omit [IsCyclotomicExtension {p} ℚ K] in
private theorem p_ne_zero_integers : (p : 𝓞 K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

/-- Pass directly from the height-one primes of the actual cover ring to
the finite places of the cyclotomic field that do not contain the conductor. -/
def cyclotomicCoverPlaces (hζ : IsPrimitiveRoot ζ p) :
    HeightOneSpectrum (coverRing p) ≃ {v : HeightOneSpectrum (𝓞 K) // (p : 𝓞 K) ∉ v.asIdeal} :=
  (HeightOneSpectrum.equivOfRingEquiv (primeCyclotomicAlgebraLocalizedEquiv p hζ)).trans
    (awayPlaces K (p : 𝓞 K) (p_ne_zero_integers p (K := K))).symm

/-- The contraction ideal on the number ring is exactly the prime returned
by the comparison; both maps are the original algebra maps. -/
theorem cyclotomicCoverPlaces_under (hζ : IsPrimitiveRoot ζ p) (w : HeightOneSpectrum (coverRing p)) :
    (cyclotomicCoverPlaces p hζ w).val.asIdeal =
      w.asIdeal.comap ((primeCyclotomicAlgebraLocalizedEquiv p hζ).symm.toRingHom.comp
        (algebraMap (𝓞 K) (Localization.Away (p : 𝓞 K)))) := by
  let t := HeightOneSpectrum.equivOfRingEquiv (primeCyclotomicAlgebraLocalizedEquiv p hζ) w
  let e := awayPlaces K (p : 𝓞 K) (p_ne_zero_integers p (K := K))
  let v := e.symm t
  have H := awayPlace_under K (p : 𝓞 K) (p_ne_zero_integers p (K := K)) v
  change ((e v).asIdeal).comap _ = v.val.asIdeal at H
  change v.val.asIdeal = _
  rw [← H, show e v = t from e.apply_symm_apply _]
  rfl

omit [Fact p.Prime] [IsCyclotomicExtension {p} ℚ K] in
/-- Here v does not divide p means precisely its prime ideal does not divide (p). -/
theorem off_conductor_iff_not_dvd (v : HeightOneSpectrum (𝓞 K)) :
    (p : 𝓞 K) ∉ v.asIdeal ↔ ¬ v.asIdeal ∣ Ideal.span {(p : 𝓞 K)} := by
  rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]

def actualCoverPointsAway (hζ : IsPrimitiveRoot ζ p) :
    nonzeroCoverPoints p ≃ {v : HeightOneSpectrum (𝓞 K) // ¬ v.asIdeal ∣ Ideal.span {(p : 𝓞 K)}} :=
  (heightOneToCoverPoints p).symm |>.trans ((cyclotomicCoverPlaces p hζ).trans
    (Equiv.subtypeEquivRight fun v => off_conductor_iff_not_dvd p v))

/-- No auxiliary field or externally supplied primitive root is needed for the
canonical pth cyclotomic number field. -/
def canonicalCoverPointsAway :
    nonzeroCoverPoints p ≃ {v : HeightOneSpectrum (𝓞 (CyclotomicField p ℚ)) //
      ¬ v.asIdeal ∣ Ideal.span {(p : 𝓞 (CyclotomicField p ℚ))}} := by
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  exact actualCoverPointsAway p (IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ))

#print axioms heightOneToCoverPoints
#print axioms cyclotomicCoverPlaces
#print axioms cyclotomicCoverPlaces_under
#print axioms off_conductor_iff_not_dvd
#print axioms actualCoverPointsAway
#print axioms canonicalCoverPointsAway
end
end K124.PrimeInvertedPlaces
