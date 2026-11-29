import RankThreeRamifiedLatticeBasis

/-! An integral Witt frame with the prescribed reference line as first column. -/

namespace K124.UnitaryNeighbors

open Matrix Formalism.UG
open scoped Matrix

noncomputable section

/-- The norm and trace equations give an integral Witt frame whose first
column is minus the particular isotropic vector `(1,u,0)`. -/
theorem wittBasisWithReferenceColumn {R : Type} [CommRing R] (σ : R →+* R)
    (u c : R) (hu : σ u * u = -1) (hc : σ c + c = 1) :
    ∃ T : GL (Fin 3) R, cT σ T.val * T.val = -antiHermitianGram3 R ∧
      ∀ i, T.val i 0 = -(![1, u, 0] i) := by
  let A : Matrix (Fin 3) (Fin 3) R :=
    !![-1, 0, 1 - c; -u, 0, -(c * u); 0, u, 0]
  have hGram : cT σ A * A = -antiHermitianGram3 R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, cT, antiHermitianGram3, Matrix.mul_apply, Fin.sum_univ_three, hu]
    · linear_combination c * hu
    · linear_combination σ c * hu
    · linear_combination (σ c * c) * hu - hc
  let B := (-antiHermitianGram3 R) * cT σ A
  have hJ : (-antiHermitianGram3 R) * (-antiHermitianGram3 R) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [antiHermitianGram3, Matrix.mul_apply, Fin.sum_univ_three]
  have hBA : B * A = 1 := by
    change ((-antiHermitianGram3 R) * cT σ A) * A = 1
    rw [Matrix.mul_assoc, hGram, hJ]
  refine ⟨⟨A, B, mul_eq_one_comm.1 hBA, hBA⟩, hGram, ?_⟩
  intro i
  fin_cases i <;> simp [A]

#print axioms wittBasisWithReferenceColumn

end

end K124.UnitaryNeighbors
