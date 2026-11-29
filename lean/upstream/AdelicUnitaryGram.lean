import AdelicGlobalIntegralBasis
import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.ContinuousConjFin

namespace K124

open NumberField InfinitePlace IsDedekindDomain HeightOneSpectrum Module Matrix MeasureTheory
open GlobalTheory.CuspRep
open scoped Classical

noncomputable section

/-- A rational basis matching a unitary adelic lattice at every finite place
has an invertible integral Gram matrix at every finite place. -/
theorem finiteAdeleUnitaryCompletedGram (K ι : Type) [Field K] [NumberField K] [IsCMField K]
    [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι (FiniteAdeleRing (𝓞 K) K))ˣ)
    (hg : ((conjFin (IsCMField.complexConj K).toRingEquiv).mapMatrix g.val)ᵀ * g.val = 1)
    (B : Matrix ι ι K)
    (hB : ∀ (v : HeightOneSpectrum (𝓞 K)),
      ∃ P : Matrix ι ι (v.adicCompletionIntegers K), IsUnit P ∧
        (algebraMap K (v.adicCompletion K)).mapMatrix B =
          finiteAdeleMatrixAt K ι v g.val * (v.adicCompletionIntegers K).subtype.mapMatrix P) :
    ∀ (v : HeightOneSpectrum (𝓞 K)),
      ∃ P : Matrix ι ι (v.adicCompletionIntegers K), IsUnit P ∧
        (v.adicCompletionIntegers K).subtype.mapMatrix P =
          (algebraMap K (v.adicCompletion K)).mapMatrix
            (((IsCMField.complexConj K).toRingHom.mapMatrix B)ᵀ * B) := by
  let σ := (IsCMField.complexConj K).toRingEquiv
  let ca := conjFin σ
  let a := algebraMap K (FiniteAdeleRing (𝓞 K) K)
  let X := a.mapMatrix B
  let E := g.inv * X
  let H := ((σ.toRingHom.mapMatrix B)ᵀ * B)
  have hXE : X = g.val * E := by
    change X = g.val * (g.inv * X)
    rw [← mul_assoc, g.val_inv, Matrix.one_mul]
  have hCX : a.mapMatrix (((σ.toRingHom.mapMatrix B)ᵀ)) = (ca.mapMatrix X)ᵀ := by
    ext i j : 1
    exact (conjFin_algebraMap σ (B j i)).symm
  have hGram : a.mapMatrix H = (ca.mapMatrix E)ᵀ * E := by
    change a.mapMatrix ((σ.toRingHom.mapMatrix B)ᵀ * B) = _
    rw [map_mul, hCX]
    change (ca.mapMatrix X)ᵀ * X = _
    conv_lhs => rw [hXE, map_mul, Matrix.transpose_mul]
    simp only [mul_assoc]
    have hU : ((ca.mapMatrix g.val)ᵀ) * g.val = 1 := hg
    rw [← mul_assoc ((ca.mapMatrix g.val)ᵀ) g.val E, hU, Matrix.one_mul]
  have hE (v : HeightOneSpectrum (𝓞 K)) :
      ∃ P : Matrix ι ι (v.adicCompletionIntegers K), IsUnit P ∧
        finiteAdeleMatrixAt K ι v E = (v.adicCompletionIntegers K).subtype.mapMatrix P := by
    obtain ⟨P, hP, hMatch⟩ := hB v
    let p := finiteAdeleMatrixAt K ι v
    have hX : p X = (algebraMap K (v.adicCompletion K)).mapMatrix B := rfl
    have hInv : p g.inv * p g.val = 1 := by rw [← map_mul, g.inv_val, map_one]
    refine ⟨P, hP, ?_⟩
    change p (g.inv * X) = _
    rw [map_mul, hX, hMatch]
    change p g.inv * (p g.val * _) = _
    rw [← mul_assoc, hInv, Matrix.one_mul]
  intro v
  let w := conjSrc σ v
  let S := v.adicCompletionIntegers K
  let T := w.adicCompletionIntegers K
  let p := finiteAdeleMatrixAt K ι v
  let C := conjLoc σ v
  let c : T →+* S := (C.comp T.subtype).codRestrict S fun x => by
    change Valued.v (C (x : w.adicCompletion K)) ≤ 1
    exact ((conjLoc_spec σ v).2.2 x).trans_le x.property
  obtain ⟨P, hP, hPMap⟩ := hE v
  obtain ⟨Q, hQ, hQMap⟩ := hE w
  have hC (M : Matrix ι ι (FiniteAdeleRing (𝓞 K) K)) :
      p (ca.mapMatrix M) = C.mapMatrix (finiteAdeleMatrixAt K ι w M) := rfl
  have hMap : p ((ca.mapMatrix E)ᵀ) = S.subtype.mapMatrix ((c.mapMatrix Q)ᵀ) := by
    change (p (ca.mapMatrix E))ᵀ = _
    rw [hC, hQMap]
    rfl
  have hQT : IsUnit ((c.mapMatrix Q)ᵀ) :=
    (Matrix.isUnit_transpose (c.mapMatrix Q)).2 (hQ.map c.mapMatrix)
  refine ⟨((c.mapMatrix Q)ᵀ) * P, hQT.mul hP, ?_⟩
  have hEvalGram : p (a.mapMatrix H) = (algebraMap K (v.adicCompletion K)).mapMatrix H := rfl
  change S.subtype.mapMatrix (((c.mapMatrix Q)ᵀ) * P) =
    (algebraMap K (v.adicCompletion K)).mapMatrix H
  rw [← hEvalGram, hGram, map_mul, map_mul, hMap, hPMap]

/-- For the low-rank imaginary quadratic cases with the stated covolume bound,
every finite-adelic unitary matrix has one rational unitary representative
in its integral right coset at all places simultaneously. -/
theorem finiteAdeleUnitaryRationalRepresentative (K : Type) [Field K] [NumberField K] [IsCMField K]
    [IsPrincipalIdealRing (𝓞 K)] (hTwo : finrank ℚ K = 2)
    (w : {v : InfinitePlace K // IsComplex v})
    (hPlane : ZLattice.covolume (complexPlaceIntegerLattice K w) volume ≤ 1)
    (r : ℕ) (hr : r ≤ 3) (g : (Matrix (Fin r) (Fin r) (FiniteAdeleRing (𝓞 K) K))ˣ)
    (hg : ((conjFin (IsCMField.complexConj K).toRingEquiv).mapMatrix g.val)ᵀ * g.val = 1) :
    ∃ B : Matrix (Fin r) (Fin r) K, IsUnit B ∧
      (((IsCMField.complexConj K).toRingHom.mapMatrix B)ᵀ * B = 1) ∧
      ∀ (v : HeightOneSpectrum (𝓞 K)),
        ∃ P : Matrix (Fin r) (Fin r) (v.adicCompletionIntegers K), IsUnit P ∧
          (algebraMap K (v.adicCompletion K)).mapMatrix B =
            finiteAdeleMatrixAt K (Fin r) v g.val * (v.adicCompletionIntegers K).subtype.mapMatrix P := by
  obtain ⟨B, hB, hLoc⟩ := finiteAdeleMatrixHasGlobalIntegralBasis K (Fin r) g
  have hGram := finiteAdeleUnitaryCompletedGram K (Fin r) g hg B hLoc
  obtain ⟨U, hU, hBU, hUnitary⟩ := rationalUnitaryBasisOfCompletedGram K hTwo w hPlane r hr B hB hGram
  let η := algebraMap (𝓞 K) K
  refine ⟨B * η.mapMatrix U, hBU, hUnitary, ?_⟩
  intro v
  obtain ⟨P, hP, hMatch⟩ := hLoc v
  let S := v.adicCompletionIntegers K
  let W := (algebraMap (𝓞 K) S).mapMatrix U
  let ρ := S.subtype
  let e := algebraMap K (v.adicCompletion K)
  have hW : e.mapMatrix (η.mapMatrix U) = ρ.mapMatrix W := rfl
  refine ⟨P * W, hP.mul (hU.map (algebraMap (𝓞 K) S).mapMatrix), ?_⟩
  change e.mapMatrix (B * η.mapMatrix U) = _
  rw [map_mul, hMatch, hW, map_mul, mul_assoc]

#print axioms finiteAdeleUnitaryCompletedGram
#print axioms finiteAdeleUnitaryRationalRepresentative

end
end K124
