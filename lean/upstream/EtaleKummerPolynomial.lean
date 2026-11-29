import Mathlib.Algebra.Polynomial.Monic
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Localization.Away.Basic

/-! The affine cover on which a given unit admits an étale-local root. -/

namespace K124

open Polynomial AlgebraicGeometry

noncomputable section

variable {R : Type*} [CommRing R]

/-- The coordinate ring obtained by adjoining an `(n + 1)`-st root of the unit `a`. -/
abbrev KummerRootAlgebra (n : ℕ) (a : Rˣ) :=
  AdjoinRoot (X ^ (n + 1) - C (a : R))

private def kummerPair (n : ℕ) (a : Rˣ) (h : IsUnit (n + 1 : R)) :
    StandardEtalePair R where
  f := X ^ (n + 1) - C (a : R)
  monic_f := monic_X_pow_sub_C _ (Nat.succ_ne_zero n)
  g := 1
  cond := by
    let d : Rˣ := h.unit
    have hd : (d : R) = (n + 1 : R) := h.unit_spec
    let b : R[X] := C ((a⁻¹ : Rˣ) : R)
    let c : R[X] := C (((d⁻¹ : Rˣ) : R) * ((a⁻¹ : Rˣ) : R))
    have hCoeff : C (n + 1 : R) * c = b := by
      dsimp only [c, b]
      rw [← map_mul, ← hd, ← mul_assoc]
      simp
    have hInv : C (a : R) * b = 1 := by
      dsimp only [b]
      rw [← map_mul]
      simp
    refine ⟨c * X, -b, 0, ?_⟩
    have hProd : (C (n + 1 : R) * X ^ n) * (c * X) = b * X ^ (n + 1) := by
      rw [pow_succ, ← hCoeff]
      ac_rfl
    simp only [derivative_sub, derivative_C, sub_zero, derivative_X_pow_succ, hProd,
      sub_mul, mul_neg, pow_zero, hInv]
    rw [mul_comm (X ^ (n + 1)) b]
    ring

/-- Adjoining a root of a unit has a finite free coordinate algebra. -/
theorem kummerRootAlgebra_finite_free (n : ℕ) (a : Rˣ) :
    Module.Finite R (KummerRootAlgebra n a) ∧ Module.Free R (KummerRootAlgebra n a) :=
  let hm := monic_X_pow_sub_C (a : R) (Nat.succ_ne_zero n)
  ⟨hm.finite_adjoinRoot, hm.free_adjoinRoot⟩

/-- The root algebra is étale by a standard étale presentation with denominator one. -/
theorem kummerRootAlgebra_etale (n : ℕ) (a : Rˣ) (h : IsUnit (n + 1 : R)) :
    Algebra.Etale R (KummerRootAlgebra n a) := by
  let P := kummerPair n a h
  let s := AdjoinRoot.mk P.f P.g
  have hs : IsUnit s := by
    change IsUnit ((AdjoinRoot.mk P.f) 1)
    rw [map_one]
    exact isUnit_one
  let e : AdjoinRoot P.f ≃ₐ[AdjoinRoot P.f] Localization.Away s :=
    IsLocalization.atUnit _ _ _ hs
  exact Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans (e.symm.restrictScalars R))

/-- The canonical generator is the required root of the original unit. -/
theorem kummerRoot_pow (n : ℕ) (a : Rˣ) :
    AdjoinRoot.root (X ^ (n + 1) - C (a : R)) ^ (n + 1) =
      algebraMap R (KummerRootAlgebra n a) (a : R) := by
  apply sub_eq_zero.mp
  have hz :=
    (AdjoinRoot.aeval_eq (f := X ^ (n + 1) - C (a : R)) (X ^ (n + 1) - C (a : R))).trans
      (AdjoinRoot.mk_self (f := X ^ (n + 1) - C (a : R)))
  simpa only [map_sub, map_pow, aeval_X, aeval_C] using hz

/-- The associated affine morphism is étale whenever the order is invertible. -/
theorem kummerRootSpec_etale (n : ℕ) (a : Rˣ) (h : IsUnit (n + 1 : R)) :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap R (KummerRootAlgebra n a)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom, RingHom.etale_algebraMap]
  exact kummerRootAlgebra_etale n a h

/-- The map to the base affine scheme is finite. -/
theorem kummerRootSpec_finite (n : ℕ) (a : Rˣ) :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R (KummerRootAlgebra n a)))) := by
  rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
  exact (kummerRootAlgebra_finite_free n a).1

/-- The affine étale root cover is surjective on points. -/
theorem kummerRootSpec_surjective (n : ℕ) (a : Rˣ) :
    Function.Surjective
      (Spec.map (CommRingCat.ofHom (algebraMap R (KummerRootAlgebra n a)))) := by
  change Function.Surjective (PrimeSpectrum.comap (algebraMap R (KummerRootAlgebra n a)))
  intro x
  letI : Nontrivial R := x.nontrivial
  let p : R[X] := X ^ (n + 1) - C (a : R)
  have hp : p.Monic := monic_X_pow_sub_C _ (Nat.succ_ne_zero n)
  have h1 : AdjoinRoot.mk p 1 ≠ 0 :=
    AdjoinRoot.mk_ne_zero_of_natDegree_lt hp one_ne_zero (by
      rw [natDegree_one, show p.natDegree = n + 1 from natDegree_X_pow_sub_C]
      exact Nat.succ_pos _)
  letI : Nontrivial (KummerRootAlgebra n a) :=
    nontrivial_of_ne 1 0 (by simpa only [map_one] using h1)
  letI : Module.Free R (KummerRootAlgebra n a) := (kummerRootAlgebra_finite_free n a).2
  exact PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := KummerRootAlgebra n a) x

/-- The chosen root is a unit in the root algebra. -/
def kummerRootUnit (n : ℕ) (a : Rˣ) : (KummerRootAlgebra n a)ˣ := by
  let r := AdjoinRoot.root (X ^ (n + 1) - C (a : R))
  let i := algebraMap R (KummerRootAlgebra n a)
  have h : r * (r ^ n * i ((a⁻¹ : Rˣ) : R)) = 1 := by
    rw [← mul_assoc, ← pow_succ', kummerRoot_pow, ← map_mul]
    simp
  exact (IsUnit.of_mul_eq_one _ h).unit

/-- The root relation holds in the unit group. -/
theorem kummerRootUnit_pow (n : ℕ) (a : Rˣ) :
    kummerRootUnit n a ^ (n + 1) =
      Units.map (algebraMap R (KummerRootAlgebra n a)).toMonoidHom a := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  change (↑(kummerRootUnit n a) : KummerRootAlgebra n a) ^ (n + 1) =
    algebraMap R (KummerRootAlgebra n a) (a : R)
  simpa only [kummerRootUnit, IsUnit.unit_spec] using kummerRoot_pow n a

#print axioms kummerRootAlgebra_finite_free
#print axioms kummerRootAlgebra_etale
#print axioms kummerRoot_pow
#print axioms kummerRootSpec_etale
#print axioms kummerRootSpec_finite
#print axioms kummerRootSpec_surjective
#print axioms kummerRootUnit_pow

end

end K124
