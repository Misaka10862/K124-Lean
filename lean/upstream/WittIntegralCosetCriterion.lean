import WittPrimitiveIsotropicColumns
import WittNeighborCosetCount

/-! The mod-square conjugation criterion in terms of two integral Witt columns. -/

namespace WittIntegralCosetCriterion

open Matrix WittPrimitiveIsotropicColumns
open scoped Matrix

noncomputable section

variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
variable {σ : O ≃+* O}

private theorem mul_relative (A B : WittUnitary σ) :
    matrix A * (A.1⁻¹ * B.1).val = matrix B := by
  change (A.1 * (A.1⁻¹ * B.1)).val = B.1.val
  rw [← mul_assoc, mul_inv_cancel, one_mul]

private theorem relative_gram (A B : WittUnitary σ) :
    WittPrimitiveIsotropicColumns.gram σ (A.1⁻¹ * B.1).val = WittPrimitiveIsotropicColumns.J := by
  let C := (A.1⁻¹ * B.1).val
  have hA : WittPrimitiveIsotropicColumns.gram σ (matrix A) = WittPrimitiveIsotropicColumns.J := A.2
  have hB : WittPrimitiveIsotropicColumns.gram σ (matrix B) = WittPrimitiveIsotropicColumns.J := B.2
  have hBC : matrix B = matrix A * C := (mul_relative A B).symm
  have hTranspose : ((matrix A * C).map σ).transpose =
      (C.map σ).transpose * ((matrix A).map σ).transpose := by
    change (σ.toRingHom.mapMatrix (matrix A * C)).transpose = _
    rw [map_mul, Matrix.transpose_mul] <;> rfl
  rw [hBC, WittPrimitiveIsotropicColumns.gram, hTranspose] at hB
  calc
    WittPrimitiveIsotropicColumns.gram σ C = (C.map σ).transpose * WittPrimitiveIsotropicColumns.gram σ (matrix A) * C := by
      rw [hA, WittPrimitiveIsotropicColumns.gram]
    _ = WittPrimitiveIsotropicColumns.J := by simpa only [WittPrimitiveIsotropicColumns.gram, Matrix.mul_assoc] using hB

private theorem relative_entry (A B : WittUnitary σ) :
    (A.1⁻¹ * B.1).val 2 0 = herm σ (column A) (column B) := by
  let C := (A.1⁻¹ * B.1).val
  let J₀ : Mat O := WittPrimitiveIsotropicColumns.J
  let D := ((matrix A).map σ).transpose * J₀
  have hAB : matrix A * C = matrix B := mul_relative A B
  have hA : D * matrix A = J₀ := A.2
  have h : D * matrix B = J₀ * C := by
    calc
      D * matrix B = D * (matrix A * C) := congrArg (fun X : Mat O => D * X) hAB.symm
      _ = (D * matrix A) * C := (Matrix.mul_assoc D (matrix A) C).symm
      _ = J₀ * C := by rw [hA]
  have hLeft : (D * matrix B) 0 0 = herm σ (column A) (column B) := by
    simp [D, J₀, WittPrimitiveIsotropicColumns.J, Matrix.mul_apply, Fin.sum_univ_three, herm, column] <;> ring
  have hRight : (J₀ * C) 0 0 = C 2 0 := by
    simp [J₀, WittPrimitiveIsotropicColumns.J, Matrix.mul_apply, Fin.sum_univ_three]
  exact hRight.symm.trans ((congrArg (fun M : Mat O => M 0 0) h).symm.trans hLeft)

private theorem sameLine_iff_axis (A B : WittUnitary σ) :
    line A = line B ↔
      WittNeighborCosetCount.ResidueAxis (IsLocalRing.residue O) (A.1⁻¹ * B.1).val := by
  let k := Residue O
  let red := IsLocalRing.residue O
  let C := (A.1⁻¹ * B.1).val
  let c : Vec k := fun i => red (C i 0)
  let AR := reducedMatrix A
  let e : Vec k := ![1, 0, 0]
  have hA : AR.val *ᵥ e = reducedColumn A := by
    funext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e, AR, reducedMatrix_column]
  have hB : AR.val *ᵥ c = reducedColumn B := by
    funext i
    change (∑ j : Fin 3, red (matrix A i j) * red (C j 0)) = red (matrix B i 0)
    have hAB : matrix A * C = matrix B := mul_relative A B
    simp only [← map_mul, ← map_sum, ← Matrix.mul_apply, hAB]
  have hscale (t : k) : AR.val *ᵥ (t • e) = t • reducedColumn A := by
    rw [← hA]
    funext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul] <;> ring
  have hInjective : Function.Injective (fun x : Vec k => AR.val *ᵥ x) := by
    intro x y h
    have hh := congrArg (fun z : Vec k => AR.inv *ᵥ z) h
    simpa only [Matrix.mulVec_mulVec, AR.inv_val, Matrix.one_mulVec] using hh
  have hProjective : line A = line B ↔ ∃ t : k, t • reducedColumn A = reducedColumn B := by
    constructor
    · intro h
      exact (Projectivization.mk_eq_mk_iff' k _ _
        (reducedColumn_ne_zero B) (reducedColumn_ne_zero A)).mp h.symm
    · intro h
      exact ((Projectivization.mk_eq_mk_iff' k _ _
        (reducedColumn_ne_zero B) (reducedColumn_ne_zero A)).mpr h).symm
  change line A = line B ↔ c 0 ≠ 0 ∧ c 1 = 0 ∧ c 2 = 0
  rw [hProjective]
  constructor
  · rintro ⟨t, ht⟩
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact reducedColumn_ne_zero B (ht.symm.trans (zero_smul k (reducedColumn A)))
    have hc : c = t • e := hInjective (hB.trans (ht.symm.trans (hscale t).symm))
    have h0 : c 0 = t := by simpa [e] using congrFun hc 0
    refine ⟨by simpa only [h0] using ht0, ?_, ?_⟩
    · simpa [e] using congrFun hc 1
    · simpa [e] using congrFun hc 2
  · rintro ⟨_, h1, h2⟩
    have hc : (c 0) • e = c := by
      funext i
      fin_cases i <;> simp [e, h1, h2]
    exact ⟨c 0, (hscale _).symm.trans ((congrArg (fun x : Vec k => AR.val *ᵥ x) hc).trans hB)⟩

/-- Equality of the first residue line and one mod-square pairing suffice
for all three divisibilities of the relative Witt matrix. -/
theorem threeDivisibilities_iff (π : O) (hπ : σ π = π)
    (hmax : IsLocalRing.maximalIdeal O = Ideal.span ({π} : Set O))
    (A B : WittUnitary σ) :
    WittNeighborCosetCount.ThreeDivisibilities π (A.1⁻¹ * B.1).val ↔
      line A = line B ∧ π ^ 2 ∣ herm σ (normalizedColumn A) (normalizedColumn B) := by
  let C := A.1⁻¹ * B.1
  have hOrth : WittPrimitiveIsotropicColumns.gram σ C.val 0 1 = (WittPrimitiveIsotropicColumns.J : Mat O) 0 1 :=
    congrArg (fun M : Mat O => M 0 1) (relative_gram A B)
  rw [WittPrimitiveIsotropicColumns.gram_apply] at hOrth
  have hPrimitive : ∃ i : Fin 3, IsLocalRing.residue O (C.val i 0) ≠ 0 :=
    exists_nonzero_coordinate _ (gl_column_ne_zero
      (Matrix.GeneralLinearGroup.map (IsLocalRing.residue O) C) 0)
  have hUnit (h : IsLocalRing.residue O (C.val 0 0) ≠ 0) : IsUnit (σ (C.val 0 0)) :=
    ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp h).map σ.toRingHom
  rw [WittNeighborCosetCount.threeDivisibilities_iff_residueAxis σ π hπ
    (IsLocalRing.residue O) (residue_eq_zero_iff_pi_dvd π hmax)
    C.val hPrimitive hUnit (by simpa [herm, WittPrimitiveIsotropicColumns.J] using hOrth),
    ← sameLine_iff_axis A B, relative_entry A B, dvd_normalized_pair_iff]

#print axioms threeDivisibilities_iff

end

end WittIntegralCosetCriterion
