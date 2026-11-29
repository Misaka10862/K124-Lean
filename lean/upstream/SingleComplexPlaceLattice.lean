import QuadraticIntegerLatticeCovolume

namespace K124

open MeasureTheory NumberField InfinitePlace
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV
open scoped Classical

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

/-- In an imaginary quadratic field, evaluating at the unique complex place
identifies the mixed space with the real plane underlying `ℂ`. -/
def singleComplexPlaceEquiv [IsTotallyComplex K] (hOne : nrComplexPlaces K = 1)
    (w : {v : InfinitePlace K // IsComplex v}) : mixedEmbedding.mixedSpace K ≃L[ℝ] ℂ := by
  let R := {v : InfinitePlace K // IsReal v}
  let C := {v : InfinitePlace K // IsComplex v}
  haveI : IsEmpty R := Fintype.card_eq_zero_iff.mp (IsTotallyComplex.nrRealPlaces_eq_zero K)
  haveI : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp hOne.le
  letI : Unique C := { default := w, uniq := fun _ => Subsingleton.elim _ _ }
  exact (ContinuousLinearEquiv.prodComm ℝ (R → ℝ) (C → ℂ)).trans
    ((ContinuousLinearEquiv.prodUnique ℝ (C → ℂ) (R → ℝ)).trans
      (ContinuousLinearEquiv.piUnique ℝ fun _ : C => ℂ))

@[simp]
theorem singleComplexPlaceEquiv_apply [IsTotallyComplex K] (hOne : nrComplexPlaces K = 1)
    (w : {v : InfinitePlace K // IsComplex v}) (x : mixedEmbedding.mixedSpace K) :
    singleComplexPlaceEquiv K hOne w x = x.2 w := rfl

/-- The unique complex coordinate carries the mixed-space volume to the
standard Lebesgue measure of `ℂ`. -/
theorem singleComplexPlaceVolumePreserving [IsTotallyComplex K] (hOne : nrComplexPlaces K = 1)
    (w : {v : InfinitePlace K // IsComplex v}) :
    MeasurePreserving (singleComplexPlaceEquiv K hOne w) volume volume := by
  let R := {v : InfinitePlace K // IsReal v}
  let C := {v : InfinitePlace K // IsComplex v}
  haveI : IsEmpty R := Fintype.card_eq_zero_iff.mp (IsTotallyComplex.nrRealPlaces_eq_zero K)
  haveI : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp hOne.le
  haveI : IsProbabilityMeasure (volume : Measure (R → ℝ)) :=
    ⟨by rw [volume_pi, Measure.pi_empty_univ]⟩
  have hSnd : MeasurePreserving (Prod.snd : mixedEmbedding.mixedSpace K → C → ℂ) volume volume := by
    rw [Measure.volume_eq_prod]
    exact measurePreserving_snd
  have hEval : MeasurePreserving (Function.eval w : (C → ℂ) → ℂ) volume volume := by
    refine ⟨measurable_pi_apply w, ?_⟩
    rw [volume_pi, Measure.pi_map_eval]
    have hErase : (Finset.univ : Finset C).erase w = ∅ := by
      ext v
      simp [Subsingleton.elim v w]
    rw [hErase, Finset.prod_empty, one_smul]
  change MeasurePreserving (fun x : mixedEmbedding.mixedSpace K => x.2 w) volume volume
  exact hEval.comp hSnd

/-- The image of the actual ring of integers at the chosen complex embedding. -/
abbrev complexPlaceIntegerLattice (w : {v : InfinitePlace K // IsComplex v}) : Submodule ℤ ℂ :=
  LinearMap.range ((w.val.embedding.comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap)

/-- The actual image at the unique complex place is the pullback of the
canonical integer lattice, with the same normalized covolume. -/
theorem complexPlaceIntegerLatticeCovolume [IsTotallyComplex K] (hOne : nrComplexPlaces K = 1)
    (w : {v : InfinitePlace K // IsComplex v}) :
    ZLattice.covolume (complexPlaceIntegerLattice K w) volume =
      ZLattice.covolume (mixedEmbedding.integerLattice K) volume := by
  let e := singleComplexPlaceEquiv K hOne w
  have hPres : MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume volume :=
    singleComplexPlaceVolumePreserving K hOne w
  have he : MeasurePreserving e.symm volume volume := hPres.symm
  have hL : ZLattice.comap ℝ (mixedEmbedding.integerLattice K) e.symm.toLinearMap =
      complexPlaceIntegerLattice K w := by
    ext z
    change (∃ a : 𝓞 K, mixedEmbedding K (a : K) = e.symm z) ↔
      ∃ a : 𝓞 K, w.val.embedding (a : K) = z
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      simpa [e] using congrArg e ha
    · rintro ⟨a, ha⟩
      refine ⟨a, e.injective ?_⟩
      simpa [e] using ha
  rw [← hL]
  exact ZLattice.covolume_comap _ _ _ he

theorem gaussianComplexIntegerLatticeCovolume (w : {v : InfinitePlace GaussianField // IsComplex v}) :
    ZLattice.covolume (complexPlaceIntegerLattice GaussianField w) volume = 1 := by
  let _ : IsTotallyComplex GaussianField := gaussianTotallyComplex
  have hc : nrComplexPlaces GaussianField = 1 :=
    (IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two
      (n := 4) (K := GaussianField)).trans (by decide)
  exact (complexPlaceIntegerLatticeCovolume _ hc w).trans gaussianIntegerLatticeCovolume

theorem eisensteinComplexIntegerLatticeCovolume
    (w : {v : InfinitePlace (Kstar 3) // IsComplex v}) :
    ZLattice.covolume (complexPlaceIntegerLattice (Kstar 3) w) volume = Real.sqrt 3 / 2 := by
  obtain ⟨_, hComplex, hRank, _⟩ := kstar 3 Nat.prime_three (by norm_num)
  let _ : IsTotallyComplex (Kstar 3) := hComplex
  have hc : nrComplexPlaces (Kstar 3) = 1 := by
    have := IsTotallyComplex.finrank (K := Kstar 3)
    omega
  exact (complexPlaceIntegerLatticeCovolume _ hc w).trans eisensteinIntegerLatticeCovolume

#print axioms singleComplexPlaceEquiv_apply
#print axioms singleComplexPlaceVolumePreserving
#print axioms complexPlaceIntegerLatticeCovolume
#print axioms gaussianComplexIntegerLatticeCovolume
#print axioms eisensteinComplexIntegerLatticeCovolume

end

end K124
