import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Block

namespace K124

variable {n : ℕ} {F L : Type*} [Field F] [Field L]

/-- Transport a nonzero eigenvector of an integral matrix pencil along a
field equivalence, with the coordinates mapped in the specified direction. -/
theorem pencilEigenvectorUnderRingEquiv (ι : F ≃+* L)
    (B E : Matrix (Fin n) (Fin n) ℤ) (μ : F) (v : Fin n → F) (hv : v ≠ 0)
    (he : (B.map fun x => (x : F)).mulVec v = μ • (E.map fun x => (x : F)).mulVec v) :
    ∃ v' : Fin n → L, v' ≠ 0 ∧
      (B.map fun x => (x : L)).mulVec v' = ι μ • (E.map fun x => (x : L)).mulVec v' := by
  refine ⟨ι ∘ v, ?_, ?_⟩
  · intro hz
    apply hv
    funext i
    exact ι.injective ((congrFun hz i).trans (map_zero ι).symm)
  · have hMap (A : Matrix (Fin n) (Fin n) ℤ) :
        ((A.map fun x => (x : F)).map ι.toRingHom) = A.map fun x => (x : L) := by
      ext i j
      change ι ((A i j : ℤ) : F) = ((A i j : ℤ) : L)
      exact map_intCast ι (A i j)
    have hValue (A : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
        (A.map fun x => (x : L)).mulVec (ι ∘ v) i = ι ((A.map fun x => (x : F)).mulVec v i) := by
      rw [← hMap A]
      exact (ι.toRingHom.map_mulVec _ v i).symm
    funext i
    rw [Pi.smul_apply, hValue, hValue, smul_eq_mul, ← map_mul]
    exact congrArg ι (congrFun he i)

theorem heckeEigenvectorUnderRingEquiv (ι : F ≃+* L)
    (T : Matrix (Fin n) (Fin n) ℤ) (a : F) (v : Fin n → F) (hv : v ≠ 0)
    (he : (T.map fun x => (x : F)).mulVec v = a • v) :
    ∃ v' : Fin n → L, v' ≠ 0 ∧ (T.map fun x => (x : L)).mulVec v' = ι a • v' := by
  have hOneF : (1 : Matrix (Fin n) (Fin n) ℤ).map (fun x => (x : F)) = 1 :=
    Matrix.map_one _ (Int.cast_zero) (Int.cast_one)
  have hOneL : (1 : Matrix (Fin n) (Fin n) ℤ).map (fun x => (x : L)) = 1 :=
    Matrix.map_one _ (Int.cast_zero) (Int.cast_one)
  have he' : (T.map fun x => (x : F)).mulVec v =
      a • (((1 : Matrix (Fin n) (Fin n) ℤ).map fun x => (x : F)).mulVec v) := by
    rwa [hOneF, Matrix.one_mulVec]
  obtain ⟨v', hv', h⟩ := pencilEigenvectorUnderRingEquiv ι T 1 a v hv he'
  rw [hOneL, Matrix.one_mulVec] at h
  exact ⟨v', hv', h⟩

#print axioms pencilEigenvectorUnderRingEquiv
#print axioms heckeEigenvectorUnderRingEquiv

end K124
