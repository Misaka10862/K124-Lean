import UnitaryNeighborRealization
import GaussianField
import EisensteinStrictProbe
import Mathlib.Algebra.BigOperators.Fin

/-! The integral quadratic coordinates of the actual auxiliary fields. -/

namespace K124.UnitaryNeighbors

open Module NumberField UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000

variable {b : ℤ}

private def quadraticLift {A : Type*} [CommRing A]
    (P : PowerBasis ℤ A) (hrel : P.gen * P.gen = (-1 : ℤ) • 1 + b • P.gen) :
    Coeff b →ₐ[ℤ] A := QuadraticAlgebra.lift ⟨P.gen, hrel⟩

private def quadraticPowerBasisEquiv {A : Type*} [CommRing A]
    (P : PowerBasis ℤ A) (hd : P.dim = 2)
    (hrel : P.gen * P.gen = (-1 : ℤ) • 1 + b • P.gen) : Coeff b ≃ₐ[ℤ] A := by
  let B : Basis (Fin 2) ℤ A := P.basis.reindex (finCongr hd)
  have hB (i : Fin 2) : B i = P.gen ^ i.val := by
    change P.basis.reindex (finCongr hd) i = _
    rw [Basis.reindex_apply, P.basis_eq_pow] <;> rfl
  have h0 : B 0 = 1 := by simp [hB]
  have h1 : B 1 = P.gen := by simp [hB]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := h01.symm
  have hf (x : Coeff b) : quadraticLift P hrel x = x.re • B 0 + x.im • B 1 := by
    rw [h0, h1] <;> rfl
  have hr (x : Coeff b) : B.repr (quadraticLift P hrel x) =
      x.re • Finsupp.single 0 1 + x.im • Finsupp.single 1 1 := by
    rw [hf, map_add, map_smul, map_smul, Basis.repr_self, Basis.repr_self]
  refine AlgEquiv.ofBijective (quadraticLift P hrel) ⟨?_, ?_⟩
  · intro x y hxy
    apply QuadraticAlgebra.ext
    · have h := congrArg (fun a : A => B.repr a 0) hxy
      simpa [hr, Finsupp.single_apply, h01, h10] using h
    · have h := congrArg (fun a : A => B.repr a 1) hxy
      simpa [hr, Finsupp.single_apply, h01, h10] using h
  · intro a
    refine ⟨⟨B.repr a 0, B.repr a 1⟩, ?_⟩
    rw [hf]
    simpa only [Fin.sum_univ_two] using B.sum_repr a

variable {K : Type} [Field K] [NumberField K]

private theorem integral_generator_relation {n : ℕ} [NeZero n]
    [IsCyclotomicExtension {n} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hrel : ζ * ζ = -1 + (b : K) * ζ) :
    hζ.integralPowerBasis.gen * hζ.integralPowerBasis.gen =
      (-1 : ℤ) • 1 + b • hζ.integralPowerBasis.gen := by
  apply RingOfIntegers.ext
  simpa [Algebra.smul_def, hζ.integralPowerBasis_gen] using hrel

/-- A degree-two cyclotomic integral power basis identifies the archived coordinates. -/
def cyclotomicIntegerCoordinates {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hd : n.totient = 2)
    (hrel : ζ * ζ = -1 + (b : K) * ζ) : Coeff b ≃+* 𝓞 K :=
  (quadraticPowerBasisEquiv hζ.integralPowerBasis (hζ.integralPowerBasis_dim.trans hd)
    (integral_generator_relation hζ hrel)).toRingEquiv

theorem cyclotomicIntegerCoordinates_apply {n : ℕ} [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (hd : n.totient = 2)
    (hrel : ζ * ζ = -1 + (b : K) * ζ) (x : Coeff b) :
    coefficientEmbedding (cyclotomicIntegerCoordinates hζ hd hrel) x =
      (x.re : K) + (x.im : K) * ζ := by
  change algebraMap (𝓞 K) K
    (x.re • (1 : 𝓞 K) + x.im • hζ.integralPowerBasis.gen) = _
  simp [Algebra.smul_def, hζ.integralPowerBasis_gen]

private theorem primitive_conj_eq_inv [IsCMField K] {n : ℕ} [NeZero n]
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) : IsCMField.complexConj K ζ = ζ⁻¹ := by
  let u := (hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne n)).unit
  have hu : IsPrimitiveRoot u n := hζ.toInteger_isPrimitiveRoot.isUnit_unit (NeZero.ne n)
  have ht : u ∈ NumberField.Units.torsion K := (CommGroup.mem_torsion _).mpr ⟨n, NeZero.pos n, by
    rw [isPeriodicPt_mul_iff_pow_eq_one]
    exact hu.pow_eq_one⟩
  have hc : (u : K) = ζ := by
    change algebraMap (𝓞 K) K u.val = ζ
    rw [show u.val = hζ.toInteger from
      (hζ.toInteger_isPrimitiveRoot.isUnit (NeZero.ne n)).unit_spec] <;> rfl
  simpa only [hc] using IsCMField.complexConj_torsion K ⟨u, ht⟩

theorem cyclotomicIntegerCoordinates_conj [IsCMField K] {n : ℕ} [NeZero n]
    [IsCyclotomicExtension {n} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (hd : n.totient = 2) (hrel : ζ * ζ = -1 + (b : K) * ζ) (x : Coeff b) :
    coefficientEmbedding (cyclotomicIntegerCoordinates hζ hd hrel) (star x) =
      IsCMField.complexConj K (coefficientEmbedding (cyclotomicIntegerCoordinates hζ hd hrel) x) := by
  have hc : IsCMField.complexConj K ζ = (b : K) - ζ := by
    rw [primitive_conj_eq_inv hζ]
    have hn := hζ.ne_zero (NeZero.ne n)
    apply mul_right_cancel₀ hn
    rw [inv_mul_cancel₀ hn, sub_mul, hrel] <;> ring
  simp only [cyclotomicIntegerCoordinates_apply, QuadraticAlgebra.re_star,
    QuadraticAlgebra.im_star, Int.cast_add, Int.cast_mul, Int.cast_neg,
    map_add, map_mul, map_intCast, hc]
  ring

private theorem gaussian_relation : gaussianI * gaussianI = -1 + (↑(0 : ℤ) : GaussianField) * gaussianI := by
  simpa [pow_two] using gaussianI_sq

def gaussianIntegerCoordinates : Coeff 0 ≃+* 𝓞 GaussianField :=
  cyclotomicIntegerCoordinates gaussianI_primitive (by decide) gaussian_relation

theorem gaussianIntegerCoordinates_conj (x : Coeff 0) :
    coefficientEmbedding gaussianIntegerCoordinates (star x) =
      IsCMField.complexConj GaussianField (coefficientEmbedding gaussianIntegerCoordinates x) :=
  cyclotomicIntegerCoordinates_conj gaussianI_primitive (by decide) gaussian_relation x

private def eisensteinGenerator : Kstar 3 := IsCyclotomicExtension.zeta 3 ℚ (Kstar 3)

private theorem eisensteinGenerator_primitive : IsPrimitiveRoot eisensteinGenerator 3 :=
  IsCyclotomicExtension.zeta_spec 3 ℚ (Kstar 3)

private theorem eisenstein_relation : eisensteinGenerator * eisensteinGenerator =
    -1 + (↑(-1 : ℤ) : Kstar 3) * eisensteinGenerator := by
  let z := eisensteinGenerator
  have hn : z - 1 ≠ 0 := by
    intro h
    have h1 : z ^ 1 = 1 := by simpa only [pow_one] using sub_eq_zero.mp h
    exact (by decide : ¬ (3 : ℕ) ∣ 1) (eisensteinGenerator_primitive.dvd_of_pow_eq_one 1 h1)
  have h0 : z ^ 2 + z + 1 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hn
    calc
      (z - 1) * (z ^ 2 + z + 1) = z ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr eisensteinGenerator_primitive.pow_eq_one
  change z * z = -1 + (↑(-1 : ℤ) : Kstar 3) * z
  push_cast
  linear_combination h0

def eisensteinIntegerCoordinates : Coeff (-1) ≃+* 𝓞 (Kstar 3) :=
  cyclotomicIntegerCoordinates eisensteinGenerator_primitive (by decide) eisenstein_relation

theorem eisensteinIntegerCoordinates_conj (x : Coeff (-1)) :
    coefficientEmbedding eisensteinIntegerCoordinates (star x) =
      IsCMField.complexConj (Kstar 3) (coefficientEmbedding eisensteinIntegerCoordinates x) :=
  cyclotomicIntegerCoordinates_conj eisensteinGenerator_primitive (by decide) eisenstein_relation x

#print axioms gaussianIntegerCoordinates
#print axioms gaussianIntegerCoordinates_conj
#print axioms eisensteinIntegerCoordinates
#print axioms eisensteinIntegerCoordinates_conj

end

end K124.UnitaryNeighbors
