import LowRankUnitaryClassSet
import UnitaryIntegralMonomial

namespace K124

open NumberField InfinitePlace IsDedekindDomain HeightOneSpectrum Module Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open scoped Classical

noncomputable section

/-- The finite adelic image of a rational point is its entrywise image. -/
theorem finiteUnitaryMatrix_finPtHom (K : Type) [Field K] [NumberField K] [IsCMField K]
    (r : ℕ) (b : UE K r) :
    finiteUnitaryMatrix K r (finPtHom b) =
      GeneralLinearGroup.map (algebraMap K (FiniteAdeleRing (𝓞 K) K)) b.val := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change pFin K (((finPtHom b : finU K r) : UA K r).val.val i j) = _
  rw [finPtHom_apply, FinPtLoc.finPt_eq]
  exact FinPtLoc.snd_entry b.val i j

/-- The standard level is the simultaneous integral matrix-unit condition
at all completed finite places. -/
theorem finiteUnitaryStandardLevel_mem_iff (K : Type) [Field K] [NumberField K] [IsCMField K]
    (r : ℕ) (g : finU K r) :
    g ∈ finiteUnitaryStandardLevel K r ↔
    ∀ v : HeightOneSpectrum (𝓞 K),
      ∃ u : (Matrix (Fin r) (Fin r) (v.adicCompletionIntegers K))ˣ,
        (v.adicCompletionIntegers K).subtype.mapMatrix u.val =
          finiteAdeleMatrixAt K (Fin r) v (finiteUnitaryMatrix K r g).val := by
  rw [finiteUnitaryStandardLevel, Subgroup.mem_iInf]
  constructor
  · intro h v
    obtain ⟨u, hu⟩ := h v
    exact ⟨u, congrArg Units.val hu⟩
  · intro h v
    obtain ⟨u, hu⟩ := h v
    exact ⟨u, Units.ext hu⟩

/-- The rational stabilizer of the standard finite adelic lattice is
exactly the unitary matrices defined over the global ring of integers. -/
theorem rationalUnitaryStandardLevel_iff_integral (K : Type) [Field K] [NumberField K] [IsCMField K]
    (r : ℕ) (b : UE K r) :
    finPtHom b ∈ finiteUnitaryStandardLevel K r ↔
    ∃ M : Matrix (Fin r) (Fin r) (𝓞 K),
      (algebraMap (𝓞 K) K).mapMatrix M = b.val.val ∧
      ((IsCMField.ringOfIntegersComplexConj K).toRingHom.mapMatrix M)ᵀ * M = 1 := by
  let η := algebraMap (𝓞 K) K
  let c := (IsCMField.ringOfIntegersComplexConj K).toRingHom
  let cK := (IsCMField.complexConj K).toRingHom
  let B := b.val.val
  have hB : (cK.mapMatrix B)ᵀ * B = 1 := by
    have h := b.property
    change ((cK.mapMatrix B)ᵀ * 1) * B = 1 at h
    simpa only [mul_one] using h
  have hδ := finiteUnitaryMatrix_finPtHom K r b
  rw [finiteUnitaryStandardLevel_mem_iff]
  constructor
  · intro h
    have hEntry (i j : Fin r) : ∃ a : 𝓞 K, η a = B i j := by
      apply HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K
      intro v
      obtain ⟨u, hu⟩ := h v
      rw [hδ] at hu
      let e := algebraMap K (v.adicCompletion K)
      let ρ := (v.adicCompletionIntegers K).subtype
      have hv : ρ.mapMatrix u.val = e.mapMatrix B := hu
      have hEntryV : ρ (u.val i j) = e (B i j) := congrFun (congrFun hv i) j
      have hVal : Valued.v (e (B i j)) = v.valuation K (B i j) := valuedAdicCompletion_eq_valuation' v _
      rw [← hVal, ← hEntryV]
      exact (u.val i j).property
    choose a ha using hEntry
    let M := Matrix.of a
    have hM : η.mapMatrix M = B := Matrix.ext ha
    have hAdj : η.mapMatrix ((c.mapMatrix M)ᵀ) = (cK.mapMatrix (η.mapMatrix M))ᵀ := rfl
    have hU : η.mapMatrix (((c.mapMatrix M)ᵀ) * M) = η.mapMatrix 1 := by
      rw [map_mul, hAdj, hM, map_one]
      exact hB
    refine ⟨M, hM, Matrix.ext fun i j => ?_⟩
    exact RingOfIntegers.ext (congrFun (congrFun hU i) j)
  · rintro ⟨M, hM, hU⟩ v
    let D := (c.mapMatrix M)ᵀ
    have hLeft : D * M = 1 := hU
    let m : (Matrix (Fin r) (Fin r) (𝓞 K))ˣ := ⟨M, D, mul_eq_one_comm.1 hLeft, hLeft⟩
    let S := v.adicCompletionIntegers K
    let u := Units.map (algebraMap (𝓞 K) S).mapMatrix.toMonoidHom m
    let e := algebraMap K (v.adicCompletion K)
    let ρ := S.subtype
    refine ⟨u, ?_⟩
    rw [hδ]
    change ρ.mapMatrix ((algebraMap (𝓞 K) S).mapMatrix M) = e.mapMatrix B
    have hMatch : η.mapMatrix M = B := hM
    calc
      _ = e.mapMatrix (η.mapMatrix M) := rfl
      _ = _ := congrArg e.mapMatrix hMatch

/-- Over an imaginary quadratic field the actual rational stabilizer of
the standard level consists of monomial matrices with norm-one integer entries. -/
theorem rationalUnitaryStandardLevel_iff_monomial (K : Type) [Field K] [NumberField K] [IsCMField K]
    (hTwo : finrank ℚ K = 2) (w : {v : InfinitePlace K // IsComplex v}) (r : ℕ) (b : UE K r) :
    finPtHom b ∈ finiteUnitaryStandardLevel K r ↔
    ∃ (σ : Equiv.Perm (Fin r)) (d : Fin r → 𝓞 K),
      (∀ j, IsCMField.ringOfIntegersComplexConj K (d j) * d j = 1) ∧
      ∀ i j, b.val.val i j = if i = σ j then (algebraMap (𝓞 K) K (d j)) else 0 := by
  rw [rationalUnitaryStandardLevel_iff_integral]
  let η := algebraMap (𝓞 K) K
  constructor
  · rintro ⟨M, hM, hU⟩
    obtain ⟨σ, d, hd, hEntries⟩ := (quadraticIntegralUnitary_iff_monomial K hTwo w M).mp hU
    refine ⟨σ, d, hd, fun i j => ?_⟩
    have hB : η (M i j) = b.val.val i j := congrFun (congrFun hM i) j
    rw [← hB, hEntries i j]
    by_cases hij : i = σ j <;> simp [hij, η]
  · rintro ⟨σ, d, hd, hEntries⟩
    let M : Matrix (Fin r) (Fin r) (𝓞 K) := Matrix.of fun i j => if i = σ j then d j else 0
    refine ⟨M, Matrix.ext fun i j => ?_, ?_⟩
    · change η (if i = σ j then d j else 0) = b.val.val i j
      rw [hEntries i j]
      by_cases hij : i = σ j <;> simp [hij, η]
    · exact (quadraticIntegralUnitary_iff_monomial K hTwo w M).mpr ⟨σ, d, hd, fun _ _ => rfl⟩

#print axioms finiteUnitaryMatrix_finPtHom
#print axioms finiteUnitaryStandardLevel_mem_iff
#print axioms rationalUnitaryStandardLevel_iff_integral
#print axioms rationalUnitaryStandardLevel_iff_monomial

end
end K124
