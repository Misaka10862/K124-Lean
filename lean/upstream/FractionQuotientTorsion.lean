import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.Algebra.Defs

namespace K124

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

private abbrev IntegralCopy (R K : Type*) [CommRing R] [Field K] [Algebra R K] :=
  (Algebra.linearMap R K).range

private def divideBy (r : R) : R →ₗ[R] K where
  toFun x := algebraMap R K x * (algebraMap R K r)⁻¹
  map_add' x y := by rw [map_add, add_mul]
  map_smul' a x := by
    change algebraMap R K (a * x) * (algebraMap R K r)⁻¹ =
      a • (algebraMap R K x * (algebraMap R K r)⁻¹)
    rw [map_mul, Algebra.smul_def, mul_assoc]

/-- Dividing an integer by a nonzero scalar and taking its fraction class
identifies reduction modulo that scalar with the torsion it kills in K/R. -/
theorem fractionQuotientTorsion (r : R) (hr : r ≠ 0)
    (hInj : Function.Injective (algebraMap R K)) :
    ∃ i : (R ⧸ (Ideal.span {r} : Ideal R)) →ₗ[R] (K ⧸ IntegralCopy R K),
      Function.Injective i ∧
      ∀ m : K ⧸ IntegralCopy R K, r • m = 0 ↔ ∃ x, i x = m := by
  let S : Submodule R K := IntegralCopy R K
  let I : Submodule R R := Ideal.span {r}
  let f : R →ₗ[R] (K ⧸ S) := S.mkQ.comp (divideBy r)
  have hrK : algebraMap R K r ≠ 0 := fun h => hr (hInj (h.trans (map_zero _).symm))
  have hKer : f.ker = I := by
    ext x
    change (Submodule.Quotient.mk (algebraMap R K x * (algebraMap R K r)⁻¹) : K ⧸ S) = 0 ↔
      x ∈ (Ideal.span {r} : Ideal R)
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    change (∃ y : R, algebraMap R K y = algebraMap R K x * (algebraMap R K r)⁻¹) ↔ r ∣ x
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, hInj ?_⟩
      rw [map_mul, mul_comm (algebraMap R K r), hy, mul_assoc, inv_mul_cancel₀ hrK, mul_one]
    · rintro ⟨y, rfl⟩
      refine ⟨y, ?_⟩
      rw [map_mul, mul_comm (algebraMap R K r), mul_assoc, mul_inv_cancel₀ hrK, mul_one]
  let e : (R ⧸ I) ≃ₗ[R] f.range :=
    (Submodule.quotEquivOfEq I f.ker hKer.symm).trans f.quotKerEquivRange
  let i : (R ⧸ I) →ₗ[R] (K ⧸ S) := f.range.subtype.comp e.toLinearMap
  refine ⟨i, Subtype.val_injective.comp e.injective, fun m => ?_⟩
  have hRange : (∃ x, i x = m) ↔ m ∈ f.range := by
    constructor
    · rintro ⟨x, rfl⟩
      exact (e x).property
    · intro hm
      obtain ⟨x, hx⟩ := e.surjective ⟨m, hm⟩
      exact ⟨x, congrArg Subtype.val hx⟩
  rw [hRange, LinearMap.mem_range]
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective S m
  constructor
  · intro h
    have hy : (Submodule.Quotient.mk (r • y) : K ⧸ S) = 0 := by rwa [Submodule.Quotient.mk_smul]
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp ((Submodule.Quotient.mk_eq_zero S).mp hy)
    refine ⟨x, ?_⟩
    change (Submodule.Quotient.mk (algebraMap R K x * (algebraMap R K r)⁻¹) : K ⧸ S) =
      Submodule.Quotient.mk y
    congr 1
    change algebraMap R K x = r • y at hx
    rw [hx, Algebra.smul_def, mul_comm (algebraMap R K r), mul_assoc, mul_inv_cancel₀ hrK, mul_one]
  · rintro ⟨x, hx⟩
    rw [← hx]
    change r • (Submodule.Quotient.mk (algebraMap R K x * (algebraMap R K r)⁻¹) : K ⧸ S) = 0
    rw [← Submodule.Quotient.mk_smul, Algebra.smul_def, mul_comm (algebraMap R K r),
      mul_assoc, inv_mul_cancel₀ hrK, mul_one, Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range.mpr ⟨x, rfl⟩

#print axioms fractionQuotientTorsion

end K124
