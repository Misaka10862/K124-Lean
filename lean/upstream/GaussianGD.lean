import GaussianField
import Development.AutomorphicArithmetic.AutomorphicVarieties.HeightAndVanishing.Counts
import Development.AutomorphicArithmetic.AutomorphicVarieties.CyclotomicInertiaSpan.CycIne
import Development.AutomorphicArithmetic.AutomorphicVarieties.CharacterLevelBounds.PlacesQ
import Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.SelmerTransport.Places

/- The inertia argument specializes the approach of UpperTheory.V.HV.kstarRam
   and the construction of SmallClassNumbers.gd to the fourth cyclotomic field. -/

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV
open scoped Cyclotomic Nat

private theorem valuation_not_lt_of_coprime
    {Ω : Type} [Field Ω] (A : ValuationSubring Ω) {p n : ℕ} (hc : p.Coprime n)
    (hp : A.valuation (p : Ω) < 1) : ¬ A.valuation (n : Ω) < 1 := by
  intro hn
  have hz : ∀ z : ℤ, A.valuation (z : Ω) ≤ 1 :=
    fun z => (A.valuation_le_one_iff _).2 (intCast_mem A z)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hc
  have he : (1 : Ω) = (a : Ω) * (p : Ω) + (b : Ω) * (n : Ω) := by
    exact_mod_cast congrArg (Int.cast : ℤ → Ω) hab.symm
  have hlt : A.valuation ((a : Ω) * (p : Ω) + (b : Ω) * (n : Ω)) < 1 := by
    refine A.valuation.map_add_lt ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hz a)) hp
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hz b)) hn
  rw [← he, map_one] at hlt
  exact lt_irrefl _ hlt

/-- An inertia element at 2 acts nontrivially on the primitive fourth root. -/
theorem gaussian_inertia_not_fixed
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] [Algebra GaussianField Ω]
    (A : ValuationSubring Ω) (hA : A.valuation (2 : Ω) < 1) :
    ¬ Ine (F := ℚ) A ≤ galOf ℚ GaussianField Ω := by
  intro hle
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hord : ordCompl[2] 4 = 1 := by
    change 4 / 2 ^ (Nat.factorization 4) 2 = 1
    have hfac : (Nat.factorization 4) 2 = 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide]
      exact Nat.factorization_pow_self Nat.prime_two
    norm_num [hfac]
  have hsub : Subsingleton (ZMod (ordCompl[2] 4))ˣ := by
    rw [hord]
    infer_instance
  have hmem : (-1 : (ZMod 4)ˣ) ∈ UpperTheory.V.B3.pPart 4 2 := by
    unfold UpperTheory.V.B3.pPart
    rw [MonoidHom.mem_ker]
    exact Subsingleton.elim _ _
  rw [← UpperTheory.V.B1.cycIne Ω 4 2 A hA] at hmem
  obtain ⟨g, hg, hgb⟩ := hmem
  let z : Ω := algebraMap GaussianField Ω gaussianI
  have hz : IsPrimitiveRoot z 4 :=
    gaussianI_primitive.map_of_injective (algebraMap GaussianField Ω).injective
  have hgz := (UpperTheory.V.B1.cycN_eq_iff ℚ Ω 4 g (-1)).mp hgb z hz.pow_eq_one
  have hval : ((-1 : (ZMod 4)ˣ) : ZMod 4).val = 3 := by decide
  rw [hval] at hgz
  have hfix : g z = z := hle hg gaussianI
  have hz3 : z ^ 3 = z := hgz.symm.trans hfix
  have hz2 : z ^ 2 = 1 := by
    apply mul_right_cancel₀ (hz.ne_zero (by decide))
    rw [← pow_succ, one_mul]
    exact hz3
  exact (by decide : ¬ 4 ∣ 2) (hz.dvd_of_pow_eq_one 2 hz2)

private theorem characterModTwo {O : Type} [CommRing O] (ψ : DirichletCharacter O 2) :
    ψ = 1 := by
  ext a
  rw [Subsingleton.elim a 1]
  simp

/-- All retained GD hypotheses for the Gaussian probe in degree 124. -/
theorem gaussianGD62
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] [Algebra GaussianField Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (hlarge : 2 ^ 31 < ℓ) {O : Type} [CommRing O] :
    GD Ω GaussianField ℓ 62 (1 : DirichletCharacter O 2) := by
  have h5 : 5 ≤ ℓ := by norm_num at hlarge; omega
  refine ⟨by omega, by decide, by decide, ?_, characterModTwo _, ?_,
    gaussianFinrank, gaussianTotallyComplex, ?_, ?_, ?_⟩
  · rw [orderOf_one, Nat.dvd_one]
    omega
  · show (1 : DirichletCharacter O 2) (-1) = (-1) ^ 62
    rw [(by decide : Even 62).neg_one_pow, MulChar.one_apply isUnit_one.neg]
  · rw [gaussianDiscriminant, gaussianClassNumber]
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < ((-4 : ℤ).natAbs * 1)) hd
    norm_num at this
    omega
  · intro hle
    obtain ⟨A, hA⟩ := (UpperTheory.V.Chr.placesQ Ω).1 2 Nat.prime_two
    refine gaussian_inertia_not_fixed Ω A hA (le_trans (le_inf (fun g hg => ?_) fun g _ => ?_) hle)
    · have hcop := (Nat.coprime_primes Nat.prime_two (Fact.out : Nat.Prime ℓ)).2 (by omega)
      have h1 : cycZ ℚ Ω ℓ g = 1 := (places ℚ Ω ℓ A).2.2.2
        (valuation_not_lt_of_coprime A hcop hA) hg
      show cycMod ℚ Ω ℓ 1 g = 1
      simp [cycMod, h1]
    · show (chiP ℓ (1 : DirichletCharacter O 2)).toUnitHom (Chr.cls ℚ Ω 2 g) = 1
      rw [Subsingleton.elim (Chr.cls ℚ Ω 2 g) 1, map_one]
  · intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2 * 62) hd
    norm_num at hlarge this
    omega

#print axioms gaussian_inertia_not_fixed
#print axioms gaussianGD62

end K124
