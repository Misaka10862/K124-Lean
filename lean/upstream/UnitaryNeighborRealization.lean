import UnitaryNeighborCertificate
import UnitaryRationalStabilizer
import Mathlib.GroupTheory.Coset.Defs

/-! The divisibility checks on integer numerators express equality of the
actual finite-adelic cosets represented by their inverses. -/

namespace K124.UnitaryNeighbors

open Matrix NumberField
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000

variable {b : ℤ}

theorem entriesDivisible_iff_smul (d : ℤ) (M : Numerator b) :
    entriesDivisible d M ↔ ∃ X : Numerator b, (d : Coeff b) • X = M := by
  constructor
  · intro h
    choose a ha using (fun (i j : Fin 3) => (h i j).1)
    choose c hc using (fun (i j : Fin 3) => (h i j).2)
    refine ⟨Matrix.of (fun i j => ⟨a i j, c i j⟩), ?_⟩
    ext i j : 1
    apply QuadraticAlgebra.ext
    · simpa [QuadraticAlgebra.re_mul] using (ha i j).symm
    · simpa [QuadraticAlgebra.im_mul] using (hc i j).symm
  · rintro ⟨X, rfl⟩ i j
    constructor
    · refine ⟨(X i j).re, ?_⟩
      simp [QuadraticAlgebra.re_mul]
    · refine ⟨(X i j).im, ?_⟩
      simp [QuadraticAlgebra.im_mul]

private theorem mapMatrix_smul {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (d : R) (M : Matrix (Fin 3) (Fin 3) R) :
    φ.mapMatrix (d • M) = φ d • φ.mapMatrix M := by
  exact Matrix.ext (fun i j => φ.map_mul d (M i j))

variable {K : Type} [Field K] [NumberField K] [IsCMField K]

def unscale (φ : Coeff b →+* K) (q : ℕ) (M : Numerator b) : Matrix (Fin 3) (Fin 3) K :=
  (q : K)⁻¹ • φ.mapMatrix M

theorem unscale_mul (φ : Coeff b →+* K) (q : ℕ) (M N : Numerator b) :
    unscale φ q M * unscale φ q N = (((q : K) ^ 2)⁻¹) • φ.mapMatrix (M * N) := by
  unfold unscale
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul, ← pow_two, inv_pow]

private theorem unscale_mul_eq_one (φ : Coeff b →+* K) {q : ℕ} (hq : q ≠ 0)
    (M N : Numerator b) (h : M * N = ((q : Coeff b) ^ 2) • (1 : Numerator b)) :
    unscale φ q M * unscale φ q N = 1 := by
  rw [unscale_mul, h, mapMatrix_smul, map_pow, map_natCast, map_one, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq)), one_smul]

private theorem unscale_adjoint (φ : Coeff b →+* K)
    (hφ : ∀ x, φ (star x) = IsCMField.complexConj K (φ x)) (q : ℕ) (M : Numerator b) :
    unscale φ q (adjoint M) =
      ((IsCMField.complexConj K).toRingHom.mapMatrix (unscale φ q M))ᵀ := by
  let c := (IsCMField.complexConj K).toRingHom
  ext i j : 1
  change (q : K)⁻¹ * φ (star (M j i)) = c ((q : K)⁻¹ * φ (M j i))
  rw [map_mul, map_inv₀, map_natCast]
  exact congrArg ((q : K)⁻¹ * ·) (hφ (M j i))

/-- The saved matrix `M` defines the rational unitary representative `M/q`. -/
def rationalRepresentative (φ : Coeff b →+* K)
    (hφ : ∀ x, φ (star x) = IsCMField.complexConj K (φ x))
    (q : ℕ) (hq : q ≠ 0) (M : Numerator b) (h : scaledUnitary q M) : UE K 3 := by
  refine ⟨⟨unscale φ q M, unscale φ q (adjoint M),
    unscale_mul_eq_one φ hq _ _ h.1, unscale_mul_eq_one φ hq _ _ h.2.1⟩, ?_⟩
  change (((IsCMField.complexConj K).toRingHom.mapMatrix (unscale φ q M))ᵀ * 1) *
    unscale φ q M = 1
  rw [mul_one, ← unscale_adjoint φ hφ]
  exact unscale_mul_eq_one φ hq _ _ h.2.1

theorem rationalRepresentative_val (φ : Coeff b →+* K)
    (hφ : ∀ x, φ (star x) = IsCMField.complexConj K (φ x))
    (q : ℕ) (hq : q ≠ 0) (M : Numerator b) (h : scaledUnitary q M) :
    (rationalRepresentative φ hφ q hq M h).val.val = unscale φ q M := rfl

theorem rationalRepresentative_inv_val (φ : Coeff b →+* K)
    (hφ : ∀ x, φ (star x) = IsCMField.complexConj K (φ x))
    (q : ℕ) (hq : q ≠ 0) (M : Numerator b) (h : scaledUnitary q M) :
    ((rationalRepresentative φ hφ q hq M h)⁻¹).val.val = unscale φ q (adjoint M) := rfl

def coefficientEmbedding (e : Coeff b ≃+* 𝓞 K) : Coeff b →+* K :=
  (algebraMap (𝓞 K) K).comp e.toRingHom

private theorem matrix_lift_iff_entriesDivisible (e : Coeff b ≃+* 𝓞 K)
    {d : ℤ} (hd : d ≠ 0) (M : Numerator b) :
    (∃ A : Matrix (Fin 3) (Fin 3) (𝓞 K), (algebraMap (𝓞 K) K).mapMatrix A =
      (d : K)⁻¹ • (coefficientEmbedding e).mapMatrix M) ↔ entriesDivisible d M := by
  let φ := coefficientEmbedding e
  let η := algebraMap (𝓞 K) K
  have hdK : (d : K) ≠ 0 := Int.cast_ne_zero.mpr hd
  constructor
  · rintro ⟨A, hA⟩
    apply (entriesDivisible_iff_smul d M).2
    let X := e.symm.toRingHom.mapMatrix A
    refine ⟨X, Matrix.ext fun i j => ?_⟩
    have hφ : Function.Injective φ := fun _ _ hxy => e.injective (RingOfIntegers.ext hxy)
    apply hφ
    have hX : φ (X i j) = η (A i j) := by
      change η (e (e.symm (A i j))) = η (A i j)
      rw [e.apply_symm_apply]
    have hij : η (A i j) = (d : K)⁻¹ * φ (M i j) := congrFun (congrFun hA i) j
    change φ ((d : Coeff b) * X i j) = φ (M i j)
    rw [map_mul, map_intCast, hX, hij, ← mul_assoc, mul_inv_cancel₀ hdK, one_mul]
  · intro h
    obtain ⟨X, hX⟩ := (entriesDivisible_iff_smul d M).1 h
    refine ⟨e.toRingHom.mapMatrix X, Matrix.ext fun i j => ?_⟩
    have hij : φ ((d : Coeff b) * X i j) = φ (M i j) :=
      congrArg φ (congrFun (congrFun hX i) j)
    rw [map_mul, map_intCast] at hij
    change φ (X i j) = (d : K)⁻¹ * φ (M i j)
    rw [← hij, ← mul_assoc, inv_mul_cancel₀ hdK, one_mul]

private theorem standardLevel_iff_matrix_lift (g : UE K 3) :
    finPtHom g ∈ finiteUnitaryStandardLevel K 3 ↔
      ∃ A : Matrix (Fin 3) (Fin 3) (𝓞 K), (algebraMap (𝓞 K) K).mapMatrix A = g.val.val := by
  rw [rationalUnitaryStandardLevel_iff_integral]
  constructor
  · rintro ⟨A, hA, _⟩
    exact ⟨A, hA⟩
  · rintro ⟨A, hA⟩
    refine ⟨A, hA, ?_⟩
    let η := algebraMap (𝓞 K) K
    let c := (IsCMField.ringOfIntegersComplexConj K).toRingHom
    let cK := (IsCMField.complexConj K).toRingHom
    have hAdj : η.mapMatrix ((c.mapMatrix A)ᵀ) = (cK.mapMatrix (η.mapMatrix A))ᵀ := rfl
    have hU : η.mapMatrix (((c.mapMatrix A)ᵀ) * A) = η.mapMatrix 1 := by
      rw [map_mul, hAdj, hA, map_one]
      have h := g.property
      change ((cK.mapMatrix g.val.val)ᵀ * 1) * g.val.val = 1 at h
      simpa only [mul_one] using h
    exact Matrix.ext (fun i j => RingOfIntegers.ext (congrFun (congrFun hU i) j))

/-- The two inverse representatives give the same coset of the actual
standard level exactly when the archived numerator congruence holds. -/
theorem cosetCongruence_iff_inverseCoset_eq (e : Coeff b ≃+* 𝓞 K)
    (hφ : ∀ x, coefficientEmbedding e (star x) = IsCMField.complexConj K (coefficientEmbedding e x))
    (q : ℕ) (hq : q ≠ 0) (M N : Numerator b) (hM : scaledUnitary q M) (hN : scaledUnitary q N) :
    cosetCongruence q M N ↔
      (finPtHom ((rationalRepresentative (coefficientEmbedding e) hφ q hq M hM)⁻¹) :
        finU K 3 ⧸ finiteUnitaryStandardLevel K 3) =
      (finPtHom ((rationalRepresentative (coefficientEmbedding e) hφ q hq N hN)⁻¹) :
        finU K 3 ⧸ finiteUnitaryStandardLevel K 3) := by
  let φ := coefficientEmbedding e
  let gM := rationalRepresentative φ hφ q hq M hM
  let gN := rationalRepresentative φ hφ q hq N hN
  change cosetCongruence q M N ↔ (finPtHom (gM⁻¹) : finU K 3 ⧸ finiteUnitaryStandardLevel K 3) =
    (finPtHom (gN⁻¹) : finU K 3 ⧸ finiteUnitaryStandardLevel K 3)
  rw [QuotientGroup.eq]
  have hg : (finPtHom (gM⁻¹))⁻¹ * finPtHom (gN⁻¹) = finPtHom (gM * gN⁻¹) := by simp
  rw [hg, standardLevel_iff_matrix_lift]
  have hh : (gM * gN⁻¹).val.val = ((↑((q : ℤ) ^ 2) : K)⁻¹) • φ.mapMatrix (M * adjoint N) := by
    change unscale φ q M * unscale φ q (adjoint N) = _
    simpa only [Int.cast_pow, Int.cast_natCast] using unscale_mul φ q M (adjoint N)
  rw [hh]
  exact (matrix_lift_iff_entriesDivisible e (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq)) _).symm

#print axioms entriesDivisible_iff_smul
#print axioms rationalRepresentative
#print axioms rationalRepresentative_inv_val
#print axioms cosetCongruence_iff_inverseCoset_eq

end

end K124.UnitaryNeighbors
