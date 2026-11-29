import AdelicUnitaryGram
import GaussianEisensteinHermitianStandard
import Development.AbelianVarietyTheory.Proofs.DivisorProofs.FinPtHomApply
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.DefiniteUnitaryClassSetFinite

namespace K124

open NumberField InfinitePlace IsDedekindDomain HeightOneSpectrum Module Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV
open scoped Classical

noncomputable section

/-- The finite matrix of an element of the finite-adelic unitary group. -/
def finiteUnitaryMatrix (K : Type) [Field K] [NumberField K] [IsCMField K] (r : ℕ) :
    finU K r →* (Matrix (Fin r) (Fin r) (FiniteAdeleRing (𝓞 K) K))ˣ :=
  (GeneralLinearGroup.map (pFin K)).comp ((UA K r).subtype.comp (finU K r).subtype)

private def finiteUnitaryLocalLevel (K : Type) [Field K] [NumberField K] [IsCMField K] (r : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) : Subgroup (finU K r) :=
  (Units.map (v.adicCompletionIntegers K).subtype.mapMatrix.toMonoidHom).range.comap
    ((Units.map (finiteAdeleMatrixAt K (Fin r) v).toMonoidHom).comp (finiteUnitaryMatrix K r))

/-- The standard level of finite-adelic unitary elements that act through
invertible matrices over the completed integer ring at every finite place. -/
def finiteUnitaryStandardLevel (K : Type) [Field K] [NumberField K] [IsCMField K] (r : ℕ) :
    Subgroup (finU K r) :=
  ⨅ v, finiteUnitaryLocalLevel K r v

private theorem finiteUnitaryStandardLevel_of_integral (K : Type) [Field K] [NumberField K] [IsCMField K]
    (r : ℕ) (g : finU K r)
    (h : ∀ v : HeightOneSpectrum (𝓞 K),
      ∃ u : (Matrix (Fin r) (Fin r) (v.adicCompletionIntegers K))ˣ,
        (v.adicCompletionIntegers K).subtype.mapMatrix u.val =
          finiteAdeleMatrixAt K (Fin r) v (finiteUnitaryMatrix K r g).val) :
    g ∈ finiteUnitaryStandardLevel K r := by
  rw [finiteUnitaryStandardLevel, Subgroup.mem_iInf]
  intro v
  obtain ⟨u, hu⟩ := h v
  exact ⟨u, Units.ext hu⟩

set_option maxHeartbeats 1000000 in
/-- The standard full-lattice level gives a single double coset in ranks at
most three for a principal imaginary quadratic integer ring of covolume at most one. -/
theorem lowRankUnitaryStandardLevelClassSet (K : Type) [Field K] [NumberField K] [IsCMField K]
    [IsPrincipalIdealRing (𝓞 K)] (hTwo : finrank ℚ K = 2)
    (w : {v : InfinitePlace K // IsComplex v})
    (hPlane : ZLattice.covolume (complexPlaceIntegerLattice K w) volume ≤ 1)
    (r : ℕ) (hr : r ≤ 3) :
    Subsingleton (DoubleCoset.Quotient (ratFinU K r : Set (finU K r)) (finiteUnitaryStandardLevel K r)) := by
  let R := ratFinU K r
  let S := finiteUnitaryStandardLevel K r
  have hClass (g : finU K r) : DoubleCoset.mk R S 1 = DoubleCoset.mk R S g := by
    let A := FiniteAdeleRing (𝓞 K) K
    let f := finiteUnitaryMatrix K r g
    have hf : ((conjFin (IsCMField.complexConj K).toRingEquiv).mapMatrix f.val)ᵀ * f.val = 1 :=
      GlobalTheory.DefU.ClassFin.cT_pFin g.val
    obtain ⟨B, ⟨b, rfl⟩, hb, hLoc⟩ := finiteAdeleUnitaryRationalRepresentative K hTwo w hPlane r hr f hf
    have hbU : b ∈ UE K r := by
      change (cT (IsCMField.complexConj K).toRingEquiv.toRingHom b.val * 1) * b.val = 1
      rw [mul_one]
      exact hb
    let β : UE K r := ⟨b, hbU⟩
    let δ : finU K r := finPtHom β
    let k := δ⁻¹ * g
    have hδ : δ ∈ R := by
      refine ⟨b, hbU, ?_⟩
      change finGL K r (ratF K r b) = δ.val.val
      change finGL K r (ratF K r b) = ((finPtHom β : finU K r) : UA K r).val
      rw [finPtHom_apply, FinPtLoc.finPt_eq]
    have hδA : finiteUnitaryMatrix K r δ = GeneralLinearGroup.map (algebraMap K A) b := by
      apply Units.ext
      apply Matrix.ext
      intro i j
      change pFin K (((finPtHom β : finU K r) : UA K r).val.val i j) = algebraMap K A (b.val i j)
      rw [finPtHom_apply, FinPtLoc.finPt_eq]
      exact FinPtLoc.snd_entry b i j
    have hkA : finiteUnitaryMatrix K r k⁻¹ = f⁻¹ * GeneralLinearGroup.map (algebraMap K A) b := by
      change finiteUnitaryMatrix K r (δ⁻¹ * g)⁻¹ = (finiteUnitaryMatrix K r g)⁻¹ * _
      rw [_root_.mul_inv_rev, inv_inv, map_mul, map_inv, hδA]
    have hkInv : k⁻¹ ∈ finiteUnitaryStandardLevel K r := by
      apply finiteUnitaryStandardLevel_of_integral K r
      intro v
      obtain ⟨P, ⟨u, rfl⟩, hP⟩ := hLoc v
      refine ⟨u, ?_⟩
      let e := finiteAdeleMatrixAt K (Fin r) v
      let ρ := (v.adicCompletionIntegers K).subtype
      change ρ.mapMatrix u.val = e (finiteUnitaryMatrix K r k⁻¹).val
      rw [hkA]
      have hbAt : e (GeneralLinearGroup.map (algebraMap K A) b).val =
          (algebraMap K (v.adicCompletion K)).mapMatrix b.val := rfl
      change ρ.mapMatrix u.val = e (f.inv * (GeneralLinearGroup.map (algebraMap K A) b).val)
      rw [map_mul, hbAt, hP]
      change ρ.mapMatrix u.val = e f.inv * (e f.val * ρ.mapMatrix u.val)
      rw [← mul_assoc, ← map_mul, f.inv_val, map_one, Matrix.one_mul]
    have hk : k ∈ S := by simpa only [inv_inv] using S.inv_mem hkInv
    refine (DoubleCoset.eq R S 1 g).2 ⟨δ, hδ, k, hk, ?_⟩
    rw [mul_one, show k = δ⁻¹ * g from rfl, mul_inv_cancel_left]
  refine ⟨fun x y => ?_⟩
  rw [← DoubleCoset.out_eq' R S x, ← DoubleCoset.out_eq' R S y]
  exact (hClass x.out).symm.trans (hClass y.out)

theorem gaussianLowRankUnitaryClassSet (w : {v : InfinitePlace GaussianField // IsComplex v})
    (r : ℕ) (hr : r ≤ 3) :
    Subsingleton (DoubleCoset.Quotient (ratFinU GaussianField r : Set (finU GaussianField r))
      (finiteUnitaryStandardLevel GaussianField r)) := by
  let _ : IsPrincipalIdealRing (𝓞 GaussianField) := classNumber_eq_one_iff.mp gaussianClassNumber
  exact lowRankUnitaryStandardLevelClassSet GaussianField gaussianFinrank w
    (gaussianComplexIntegerLatticeCovolume w).le r hr

theorem eisensteinLowRankUnitaryClassSet (w : {v : InfinitePlace (Kstar 3) // IsComplex v})
    (r : ℕ) (hr : r ≤ 3) :
    Subsingleton (DoubleCoset.Quotient (ratFinU (Kstar 3) r : Set (finU (Kstar 3) r))
      (finiteUnitaryStandardLevel (Kstar 3) r)) := by
  obtain ⟨hDisc, _, hRank, _⟩ := kstar 3 Nat.prime_three (by norm_num)
  have hComplex : nrComplexPlaces (Kstar 3) = 1 := by
    have h := IsTotallyComplex.finrank (K := Kstar 3)
    omega
  let _ : IsPrincipalIdealRing (𝓞 (Kstar 3)) := by
    apply RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
    rw [hDisc, hRank, hComplex]
    have hπ := Real.pi_gt_three
    norm_num [Nat.factorial]
    nlinarith [sq_nonneg (Real.pi - 3)]
  have hPlane : ZLattice.covolume (complexPlaceIntegerLattice (Kstar 3) w) volume ≤ 1 := by
    rw [eisensteinComplexIntegerLatticeCovolume, div_le_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact lowRankUnitaryStandardLevelClassSet (Kstar 3) hRank w hPlane r hr

#print axioms lowRankUnitaryStandardLevelClassSet
#print axioms gaussianLowRankUnitaryClassSet
#print axioms eisensteinLowRankUnitaryClassSet

end
end K124
