import EtaleKummerPolynomial
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-! The finite étale affine cover obtained by adjoining a primitive root of prime order. -/

namespace K124

open Polynomial AlgebraicGeometry

noncomputable section

variable {R : Type} [CommRing R] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The affine cyclotomic algebra before making any comparison with an integer ring. -/
abbrev primeCyclotomicAlgebra := AdjoinRoot (cyclotomic ℓ R)

private def cyclotomicEtalePair (h : IsUnit (ℓ : R)) : StandardEtalePair R where
  f := cyclotomic ℓ R
  monic_f := cyclotomic.monic ℓ R
  g := 1
  cond := by
    let f := cyclotomic ℓ R
    let d : Rˣ := h.unit
    have hd : (d : R) = (ℓ : R) := h.unit_spec
    let c : R[X] := C ((d⁻¹ : Rˣ) : R)
    have hFactor : f * (X - 1) = X ^ ℓ - 1 := cyclotomic_prime_mul_X_sub_one R ℓ
    have hDeriv : derivative f * (X - 1) + f = C (ℓ : R) * X ^ (ℓ - 1) := by
      simpa only [derivative_mul, derivative_sub, derivative_X, derivative_one, sub_zero,
        mul_one, derivative_X_pow] using congrArg derivative hFactor
    have hc : c * C (ℓ : R) = 1 := by
      dsimp only [c]
      rw [← map_mul, ← hd]
      simp
    have hProd : derivative f * (c * X * (X - 1)) + f * (c * X) = X ^ ℓ := by
      calc
        _ = (c * X) * (derivative f * (X - 1) + f) := by ring
        _ = (c * C (ℓ : R)) * (X ^ (ℓ - 1) * X) := by rw [hDeriv]; ring
        _ = _ := by rw [hc, one_mul, ← pow_succ, Nat.sub_add_cancel (Fact.out : ℓ.Prime).one_le]
    refine ⟨c * X * (X - 1), c * X - (X - 1), 0, ?_⟩
    change derivative f * (c * X * (X - 1)) + f * (c * X - (X - 1)) = (1 : R[X]) ^ 0
    calc
      _ = (derivative f * (c * X * (X - 1)) + f * (c * X)) - f * (X - 1) := by ring
      _ = _ := by rw [hProd, hFactor, pow_zero]; ring

theorem primeCyclotomicAlgebra_etale (h : IsUnit (ℓ : R)) :
    Algebra.Etale R (primeCyclotomicAlgebra (R := R) ℓ) := by
  let P := cyclotomicEtalePair ℓ h
  let s := AdjoinRoot.mk P.f P.g
  have hs : IsUnit s := by
    change IsUnit (AdjoinRoot.mk P.f 1)
    rw [map_one]
    exact isUnit_one
  let e : AdjoinRoot P.f ≃ₐ[AdjoinRoot P.f] Localization.Away s :=
    IsLocalization.atUnit _ _ _ hs
  exact Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans (e.symm.restrictScalars R))

theorem primeCyclotomicAlgebra_rank [Nontrivial R] :
    Module.finrank R (primeCyclotomicAlgebra (R := R) ℓ) = ℓ - 1 := by
  let b := AdjoinRoot.powerBasis' (cyclotomic.monic ℓ R)
  change Module.finrank R (AdjoinRoot (cyclotomic ℓ R)) = ℓ - 1
  rw [Module.finrank_eq_card_basis b.basis]
  change Fintype.card (Fin (cyclotomic ℓ R).natDegree) = ℓ - 1
  rw [Fintype.card_fin, natDegree_cyclotomic, Nat.totient_prime (Fact.out : ℓ.Prime)]

/-- The cyclotomic map is finite étale when the order is a unit. -/
theorem primeCyclotomicSpec_finite_etale (h : IsUnit (ℓ : R)) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R (primeCyclotomicAlgebra (R := R) ℓ)))
    IsFinite f ∧ Etale f := by
  constructor
  · rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
    exact (cyclotomic.monic ℓ R).finite_adjoinRoot
  · rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom, RingHom.etale_algebraMap]
    exact primeCyclotomicAlgebra_etale ℓ h

theorem primeCyclotomicSpec_surjective :
    Function.Surjective
      (Spec.map (CommRingCat.ofHom (algebraMap R (primeCyclotomicAlgebra (R := R) ℓ)))) := by
  change Function.Surjective (PrimeSpectrum.comap (algebraMap R (primeCyclotomicAlgebra (R := R) ℓ)))
  intro x
  letI : Nontrivial R := x.nontrivial
  let f := cyclotomic ℓ R
  let B := primeCyclotomicAlgebra (R := R) ℓ
  have hf : 0 < f.natDegree := by
    change 0 < (cyclotomic ℓ R).natDegree
    rw [natDegree_cyclotomic, Nat.totient_prime (Fact.out : ℓ.Prime)]
    exact Nat.sub_pos_of_lt (Fact.out : ℓ.Prime).one_lt
  have h1 : AdjoinRoot.mk f 1 ≠ 0 :=
    AdjoinRoot.mk_ne_zero_of_natDegree_lt (cyclotomic.monic ℓ R) one_ne_zero (by
      rw [natDegree_one]
      exact hf)
  letI : Nontrivial B := nontrivial_of_ne 1 0 (by simpa only [map_one] using h1)
  letI : Module.Free R B := (cyclotomic.monic ℓ R).free_adjoinRoot
  exact PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := B) x

theorem primeCyclotomicRoot_pow :
    AdjoinRoot.root (cyclotomic ℓ R) ^ ℓ = 1 := by
  have h := congrArg (AdjoinRoot.mk (cyclotomic ℓ R)) (cyclotomic_prime_mul_X_sub_one R ℓ)
  apply sub_eq_zero.mp
  simpa only [map_mul, map_sub, map_one, map_pow, AdjoinRoot.mk_self, AdjoinRoot.mk_X,
    zero_mul] using h.symm

/-- The primitive generator stays away from 1 on the finite étale cover. -/
theorem primeCyclotomicRoot_sub_one_isUnit (h : IsUnit (ℓ : R)) :
    IsUnit (AdjoinRoot.root (cyclotomic ℓ R) - 1) := by
  let f := cyclotomic ℓ R
  have hDeriv : derivative f * (X - 1) + f = C (ℓ : R) * X ^ (ℓ - 1) := by
    simpa only [derivative_mul, derivative_sub, derivative_X, derivative_one, sub_zero,
      mul_one, derivative_X_pow] using congrArg derivative (cyclotomic_prime_mul_X_sub_one R ℓ)
  have hr : IsUnit (AdjoinRoot.root f) := by
    refine IsUnit.of_mul_eq_one (AdjoinRoot.root f ^ (ℓ - 1)) ?_
    rw [← pow_succ', Nat.sub_one_add_one (Fact.out : ℓ.Prime).ne_zero]
    exact primeCyclotomicRoot_pow (R := R) ℓ
  let φ := AdjoinRoot.mk f
  have he : φ (derivative f) * (AdjoinRoot.root f - 1) = φ (C (ℓ : R)) * AdjoinRoot.root f ^ (ℓ - 1) := by
    simpa only [φ, map_mul, map_add, map_sub, map_one, map_pow, AdjoinRoot.mk_self,
      AdjoinRoot.mk_X, add_zero] using congrArg φ hDeriv
  have hh : IsUnit (φ (C (ℓ : R))) := h.map (φ.comp C)
  apply isUnit_of_mul_isUnit_left (y := φ (derivative f))
  rw [mul_comm, he]
  exact hh.mul (hr.pow (ℓ - 1))

#print axioms primeCyclotomicAlgebra_rank
#print axioms primeCyclotomicSpec_finite_etale
#print axioms primeCyclotomicSpec_surjective
#print axioms primeCyclotomicRoot_pow
#print axioms primeCyclotomicRoot_sub_one_isUnit

end

end K124
