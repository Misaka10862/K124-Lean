import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-! The quadratic descent cocycle from the Witt form to the standard Hermitian form. -/

namespace K124.UnitaryDescent

open Matrix
open scoped Matrix

section General

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

private def inverseTransposeFun (A : GL n R) : GL n R :=
  ⟨A.invᵀ, A.valᵀ,
    by rw [← Matrix.transpose_mul, A.val_inv, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, A.inv_val, Matrix.transpose_one]⟩

/-- The automorphism of square invertible matrices given by inverse transpose. -/
def inverseTranspose : GL n R ≃* GL n R where
  toFun := inverseTransposeFun
  invFun := inverseTransposeFun
  left_inv A := Units.ext (Matrix.transpose_transpose A.val)
  right_inv A := Units.ext (Matrix.transpose_transpose A.val)
  map_mul' A B := Units.ext (by
    change (B.inv * A.inv)ᵀ = A.invᵀ * B.invᵀ
    rw [Matrix.transpose_mul])

theorem inverseTranspose_symmetric (J : GL n R) (hJ : J.valᵀ = J.val) :
    inverseTranspose J = J⁻¹ := by
  have h : inverseTranspose J * J = 1 := by
    apply Units.ext
    change J.invᵀ * J.val = 1
    rw [← hJ, ← Matrix.transpose_mul, J.val_inv, Matrix.transpose_one]
  calc
    inverseTranspose J = (inverseTranspose J * J) * J⁻¹ := by group
    _ = J⁻¹ := by rw [h, one_mul]

/-- The semilinear descent action corresponding to the identity Gram matrix. -/
def standardAction (σ : R →+* R) : GL n R →* GL n R :=
  inverseTranspose.toMonoidHom.comp (Matrix.GeneralLinearGroup.map σ)

/-- The semilinear descent action corresponding to the Gram matrix `J`. -/
def gramAction (σ : R →+* R) (J : GL n R) (g : GL n R) : GL n R :=
  J⁻¹ * standardAction σ g * J

theorem gramAction_fixed_iff (σ : R →+* R) (J g : GL n R) :
    gramAction σ J g = g ↔ (g.val.map σ)ᵀ * J.val * g.val = J.val := by
  let u := standardAction σ g
  have uInv : u.inv = (g.val.map σ)ᵀ := rfl
  change J⁻¹ * u * J = g ↔ (g.val.map σ)ᵀ * J.val * g.val = J.val
  constructor
  · intro h
    have h' : u⁻¹ * J * g = J := by
      rw [← h]
      group
    have hVal := congrArg (fun A : GL n R => A.val) h'
    change u.inv * J.val * g.val = J.val at hVal
    rwa [uInv] at hVal
  · intro h
    have h' : u⁻¹ * J * g = J := Units.ext (by
      change u.inv * J.val * g.val = J.val
      rwa [uInv])
    calc
      J⁻¹ * u * J = J⁻¹ * u * (u⁻¹ * J * g) := by rw [h']
      _ = g := by group

end General

section RankThree

variable (R : Type*) [CommRing R]

private def wittMatrix : Matrix (Fin 3) (Fin 3) R := !![0, 0, 1; 0, 1, 0; 1, 0, 0]

private theorem wittMatrix_sq : wittMatrix R * wittMatrix R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wittMatrix, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

/-- The rank-three antidiagonal Gram matrix as an invertible matrix. -/
def wittGram : GL (Fin 3) R := ⟨wittMatrix R, wittMatrix R, wittMatrix_sq R, wittMatrix_sq R⟩

private theorem wittGram_transpose : (wittGram R).valᵀ = (wittGram R).val := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem wittGram_map (σ : R →+* R) :
    Matrix.GeneralLinearGroup.map σ (wittGram R) = wittGram R := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply]
  fin_cases i <;> fin_cases j <;> simp [wittGram, wittMatrix]

/-- The value of the pure inner cocycle at the nontrivial quadratic element. -/
theorem rankThreeWittCocycle (σ : R →+* R) :
    wittGram R * gramAction σ (wittGram R) (wittGram R) = 1 := by
  change wittGram R * ((wittGram R)⁻¹ *
    inverseTranspose (Matrix.GeneralLinearGroup.map σ (wittGram R)) * wittGram R) = 1
  rw [wittGram_map,
    inverseTranspose_symmetric _ (wittGram_transpose R)]
  group

/-- Twisting by the rank-three cocycle sends the Witt action to the standard action. -/
theorem rankThreeWittTwist (σ : R →+* R) (g : GL (Fin 3) R) :
    wittGram R * gramAction σ (wittGram R) g * (wittGram R)⁻¹ = standardAction σ g := by
  unfold gramAction
  group

end RankThree

#print axioms gramAction_fixed_iff
#print axioms rankThreeWittCocycle
#print axioms rankThreeWittTwist

end K124.UnitaryDescent
