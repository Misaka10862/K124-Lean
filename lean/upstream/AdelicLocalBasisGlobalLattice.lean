import AdelicRationalLocalBases
import Development.AbelianVarietyTheory.Proofs.DivisorProofs.IsLatticeLatticeOfLocalMatrixFamily

namespace K124

open NumberField IsDedekindDomain HeightOneSpectrum Matrix
open GlobalTheory.DefPt GlobalTheory.LocMatLat
open scoped Classical

noncomputable section

/-- An invertible matrix over the actual finite adeles determines a full
global lattice using the inverses of its rational local bases. -/
theorem finiteAdeleMatrixRationalGlobalLattice (K ι : Type) [Field K] [NumberField K]
    [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι (FiniteAdeleRing (𝓞 K) K))ˣ) :
    ∃ B : HeightOneSpectrum (𝓞 K) → Matrix ι ι K,
      (∀ v, IsUnit (B v)) ∧ IsAdelic (fun v => (B v)⁻¹) ∧
      Submodule.IsLattice K (locLat (fun v => (B v)⁻¹)) ∧
      ∀ v, ∃ P : Matrix ι ι (v.adicCompletionIntegers K), IsUnit P ∧
        (algebraMap K (v.adicCompletion K)).mapMatrix (B v) =
          finiteAdeleMatrixAt K ι v g.val * (v.adicCompletionIntegers K).subtype.mapMatrix P := by
  obtain ⟨S, hS, B, hBOff, hBUnit, hLocal⟩ := finiteAdeleMatrixRationalLocalBases K g
  let A (v : HeightOneSpectrum (𝓞 K)) := (B v)⁻¹
  have hA : IsAdelic A := by
    constructor
    · intro v
      have hUnit : IsUnit (A v) := Matrix.isUnit_nonsing_inv_iff.mpr (hBUnit v)
      exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (A v)).mp hUnit)
    · refine hS.subset ?_
      intro v hv
      by_contra hNot
      have hAOne : A v = 1 := by simp [A, hBOff v hNot]
      have hOne : IntAt v (1 : Matrix ι ι K) := by
        intro i j
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      have hInvOne : (1 : Matrix ι ι K)⁻¹ = 1 := by
        have h := Matrix.nonsing_inv_mul (1 : Matrix ι ι K) (by rw [Matrix.det_one]; exact isUnit_one)
        simpa only [Matrix.mul_one] using h
      apply hv
      rw [hAOne, hInvOne]
      exact ⟨hOne, hOne⟩
  exact ⟨B, hBUnit, hA, isLattice_locLat K ι A hA, hLocal⟩

#print axioms finiteAdeleMatrixRationalGlobalLattice

end

end K124
