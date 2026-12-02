import ProbePrimes
import Development.AutomorphicArithmetic.AutomorphicVarieties.HeightAndVanishing.SplittingFieldIsoQuadratic

/-! Original `Kstar 3` field equivalence and instances, moved without changing
the public declarations or proof bodies. No strict Selmer result is imported. -/
noncomputable section
namespace K124
open NumberField Polynomial UpperTheory.V UpperTheory.V.HV
open scoped Cyclotomic

/-- The splitting-field model used in the upstream strict Selmer estimate
is the third cyclotomic field. -/
def eisensteinKstarEquiv : Kstar 3 ≃ₐ[ℚ] EisensteinCyclotomicField := by
  let F := EisensteinCyclotomicField
  let ζ : F := IsCyclotomicExtension.zeta 3 ℚ F
  have hζ : IsPrimitiveRoot ζ 3 := IsCyclotomicExtension.zeta_spec 3 ℚ F
  have hne : ζ - 1 ≠ 0 := by
    intro h
    have h1 : ζ ^ 1 = 1 := by simpa only [pow_one] using sub_eq_zero.mp h
    exact (by decide : ¬ (3 : ℕ) ∣ 1) (hζ.dvd_of_pow_eq_one 1 h1)
  have hz : ζ ^ 2 + ζ + 1 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hne
    calc
      (ζ - 1) * (ζ ^ 2 + ζ + 1) = ζ ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hζ.pow_eq_one
  let s : F := 2 * ζ + 1
  have hs : s ^ 2 = -(3 : F) := by
    dsimp [s]
    linear_combination 4 * hz
  let f : ℚ[X] := X ^ 2 + C ((3 : ℕ) : ℚ)
  have hsplit : Splits (f.map (algebraMap ℚ F)) := by
    have heq : f.map (algebraMap ℚ F) = (X + C s) * (X + C (-s)) := by
      change (X ^ 2 + C ((3 : ℕ) : ℚ)).map (algebraMap ℚ F) = _
      rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_natCast]
      have hThree : ((3 : ℕ) : F) = -(s ^ 2) := by
        linear_combination hs
      rw [hThree]
      simp only [map_neg, map_pow]
      ring
    rw [heq]
    exact (Splits.X_add_C _).mul (Splits.X_add_C _)
  letI : IsSplittingField ℚ (Kstar 3) f := by
    have h := Polynomial.IsSplittingField.splittingField (K := ℚ) f
    have h' : IsSplittingField ℚ f.SplittingField f := by
      convert h
      exact Subsingleton.elim _ _
    exact h'
  let φ : Kstar 3 →ₐ[ℚ] F := IsSplittingField.lift (Kstar 3) f hsplit
  have hsD := (kstar 3 Nat.prime_three (by decide)).2.2.1
  have hsF : Module.finrank ℚ F = 2 :=
    (IsCyclotomicExtension.Rat.finrank 3 F).trans (by decide)
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := φ.toLinearMap) (hsD.trans hsF.symm)).mp φ.injective
  exact AlgEquiv.ofBijective φ ⟨φ.injective, hsurj⟩

instance eisensteinKstarCyclotomic : IsCyclotomicExtension {3} ℚ (Kstar 3) :=
  IsCyclotomicExtension.equiv {3} ℚ EisensteinCyclotomicField eisensteinKstarEquiv.symm

instance eisensteinKstarCM : IsCMField (Kstar 3) :=
  IsCyclotomicExtension.Rat.isCMField (Kstar 3) (S := {3}) ⟨3, by simp, by decide⟩

#print axioms eisensteinKstarEquiv
#print axioms eisensteinKstarCyclotomic
#print axioms eisensteinKstarCM
end K124
