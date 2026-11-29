import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Tactic.Ring

/-! Integral matrix-pencil lemmas adapted from the supplied spectral coverage proof. -/

noncomputable section
open scoped BigOperators Matrix

namespace K124
namespace SpectralPencil

variable {R : Type*} [CommRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A unit determinant gives a trivial kernel over any commutative ring. -/
theorem eq_zero_of_mulVec_eq_zero_of_isUnit_det
    (A : Matrix ι ι R) (hA : IsUnit A.det)
    {v : ι → R} (hv : A *ᵥ v = 0) : v = 0 := by
  apply Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).2 hA)
  simpa using hv

/-- A nonzero kernel vector over a field gives a zero determinant. -/
theorem det_eq_zero_of_nonzero_kernel
    {K : Type*} [Field K] (A : Matrix ι ι K)
    {v : ι → K} (hv : v ≠ 0) (hAv : A *ᵥ v = 0) : A.det = 0 := by
  by_contra hdet
  exact hv (eq_zero_of_mulVec_eq_zero_of_isUnit_det A
    (isUnit_iff_ne_zero.2 hdet) hAv)

/-- The determinant polynomial of a matrix pencil. -/
def pencilPolynomial (E B : Matrix ι ι R) : Polynomial R :=
  ((Polynomial.X : Polynomial R) • E.map Polynomial.C -
    B.map Polynomial.C).det

/-- Evaluation commutes with the pencil determinant. -/
theorem eval_pencilPolynomial (E B : Matrix ι ι R) (t : R) :
    (pencilPolynomial E B).eval t = (t • E - B).det := by
  unfold pencilPolynomial
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact mul_comm _ _

/-- A unit polynomial value separates the test value from every root in R.
There is no splitting, diagonalizability, or simple-root assumption. -/
theorem isUnit_sub_of_eval_eq_zero
    (p : Polynomial R) {t a : R}
    (ht : IsUnit (p.eval t)) (ha : p.eval a = 0) : IsUnit (t - a) := by
  have hdiv : t - a ∣ p.eval t := by
    simpa only [ha, sub_zero] using Polynomial.sub_dvd_eval_sub t a p
  exact isUnit_of_dvd_unit hdiv ht

/-- A unit determinant evaluation separates the test value from every root. -/
theorem isUnit_sub_of_pencil_root
    (E B : Matrix ι ι R) {t a : R}
    (ht : IsUnit (t • E - B).det)
    (ha : (a • E - B).det = 0) : IsUnit (t - a) := by
  apply isUnit_sub_of_eval_eq_zero (pencilPolynomial E B)
  · simpa only [eval_pencilPolynomial] using ht
  · simpa only [eval_pencilPolynomial] using ha

/-- Base change of the pencil, stated entrywise to avoid a choice of bases
in any fraction field. -/
theorem map_pencil {S : Type*} [CommRing S] (φ : R →+* S)
    (E B : Matrix ι ι R) (a : R) :
    (a • E - B).map φ = φ a • E.map φ - B.map φ := by
  ext i j
  simp [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

/-- An integral scalar eigenvalue witnessed over a field extension is a
root of the integral pencil. -/
theorem pencil_root_of_mapped_eigenvector
    {K : Type*} [Field K] (φ : R →+* K) (hφ : Function.Injective φ)
    (E B : Matrix ι ι R) (a : R)
    {v : ι → K} (hv : v ≠ 0)
    (heig : B.map φ *ᵥ v = φ a • (E.map φ *ᵥ v)) :
    (a • E - B).det = 0 := by
  have hker : (a • E - B).map φ *ᵥ v = 0 := by
    rw [map_pencil, Matrix.sub_mulVec, Matrix.smul_mulVec, heig, sub_self]
  have hz := det_eq_zero_of_nonzero_kernel ((a • E - B).map φ) hv hker
  apply hφ
  simpa only [map_zero, RingHom.map_det, RingHom.mapMatrix_apply] using hz

/-- Separation in the coefficient ring from an eigenvector over an extension field. -/
theorem isUnit_sub_of_mapped_eigenvector
    {K : Type*} [Field K] (φ : R →+* K) (hφ : Function.Injective φ)
    (E B : Matrix ι ι R) {t a : R}
    (ht : IsUnit (t • E - B).det)
    {v : ι → K} (hv : v ≠ 0)
    (heig : B.map φ *ᵥ v = φ a • (E.map φ *ᵥ v)) :
    IsUnit (t - a) := by
  exact isUnit_sub_of_pencil_root E B ht
    (pencil_root_of_mapped_eigenvector φ hφ E B a hv heig)

section LocalRing
variable [IsLocalRing R]

/-- A Bézout identity with a nonunit modulus gives a unit in the local ring. -/
theorem isUnit_of_bezout_of_nonunit
    {d H x y : R} (h : x * d + y * H = 1) (hH : ¬ IsUnit H) :
    IsUnit d := by
  have hu : IsUnit (x * d + y * H) := by rw [h]; exact isUnit_one
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu with hd | hbad
  · exact isUnit_of_dvd_unit ⟨x, mul_comm _ _⟩ hd
  · exact (hH (isUnit_of_dvd_unit ⟨y, mul_comm _ _⟩ hbad)).elim

/-- Multiples of a nonunit integer remain nonunits in the coefficient ring. -/
theorem nonunit_intCast_of_dvd
    {ell H : ℤ} (hdiv : ell ∣ H) (hell : ¬ IsUnit (ell : R)) :
    ¬ IsUnit (H : R) := by
  rcases hdiv with ⟨k, rfl⟩
  intro h
  apply hell
  apply isUnit_of_dvd_unit (y := ((ell * k : ℤ) : R))
  · exact ⟨(k : R), by simp⟩
  · exact h

/-- The congruence `D = d + H * k` transfers the unit conclusion to the determinant. -/
theorem isUnit_of_bezout_of_congr
    {D d H x y k : R} (hbez : x * d + y * H = 1)
    (hcongr : D = d + H * k) (hH : ¬ IsUnit H) : IsUnit D := by
  apply isUnit_of_bezout_of_nonunit (x := x) (y := y - x * k) (H := H)
  · calc
      x * D + (y - x * k) * H = x * d + y * H := by rw [hcongr]; ring
      _ = 1 := hbez
  · exact hH

/-- A determinant congruence and an integer Bézout identity give a unit. -/
theorem isUnit_of_integer_residue_certificate
    {D k : R} {d H x y ell : ℤ}
    (hbez : x * d + y * H = 1) (hellH : ell ∣ H)
    (hell : ¬ IsUnit (ell : R))
    (hcongr : D = (d : R) + (H : R) * k) : IsUnit D := by
  have hc : (x : R) * (d : R) + (y : R) * (H : R) = 1 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_one] using
      congrArg (fun z : ℤ => (z : R)) hbez
  exact isUnit_of_bezout_of_congr hc hcongr (nonunit_intCast_of_dvd hellH hell)

/-- A congruence modulo the Gaussian candidate gives unit separation from
each integral scalar eigenvalue witnessed by the pencil. -/
theorem isUnit_sub_from_integer_residue_certificate
    {K : Type*} [Field K] (φ : R →+* K) (hφ : Function.Injective φ)
    (E B : Matrix ι ι R) {t a k : R}
    {d H x y ell : ℤ}
    (hbez : x * d + y * H = 1) (hellH : ell ∣ H)
    (hell : ¬ IsUnit (ell : R))
    (hcongr : (t • E - B).det = (d : R) + (H : R) * k)
    {v : ι → K} (hv : v ≠ 0)
    (heig : B.map φ *ᵥ v = φ a • (E.map φ *ᵥ v)) :
    IsUnit (t - a) := by
  exact isUnit_sub_of_mapped_eigenvector φ hφ E B
    (isUnit_of_integer_residue_certificate hbez hellH hell hcongr) hv heig

end LocalRing
#print axioms eval_pencilPolynomial
#print axioms pencil_root_of_mapped_eigenvector
#print axioms isUnit_sub_of_mapped_eigenvector
#print axioms isUnit_of_integer_residue_certificate
#print axioms isUnit_sub_from_integer_residue_certificate

end SpectralPencil
end K124
