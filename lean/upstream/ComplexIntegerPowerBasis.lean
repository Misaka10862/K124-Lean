import SingleComplexPlaceLattice

namespace K124

open MeasureTheory NumberField InfinitePlace Module Set
open scoped BigOperators Classical

noncomputable section

private theorem fundamentalDomainVolumeMap {E F κ : Type*} [Finite κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace F] [BorelSpace F]
    (e : E ≃L[ℝ] F) (he : MeasurePreserving e volume volume) (b : Basis κ ℝ E) :
    volume (ZSpan.fundamentalDomain (b.map e.toLinearEquiv)) = volume (ZSpan.fundamentalDomain b) := by
  have h : MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume volume := he
  have hInv : MeasurePreserving e.symm volume volume := h.symm
  rw [← ZSpan.map_fundamentalDomain]
  change volume (e '' ZSpan.fundamentalDomain b) = _
  rw [e.image_eq_preimage_symm]
  exact hInv.measure_preimage (ZSpan.fundamentalDomain_measurableSet b).nullMeasurableSet

private theorem complexPiFundamentalDomainVolume {ι κ : Type*} [Fintype ι] (b : Basis κ ℝ ℂ) :
    volume (ZSpan.fundamentalDomain (Pi.basis fun _ : ι => b)) =
      volume (ZSpan.fundamentalDomain b) ^ Fintype.card ι := by
  have hDom : ZSpan.fundamentalDomain (Pi.basis fun _ : ι => b) =
      Set.univ.pi fun _ : ι => ZSpan.fundamentalDomain b := by
    ext x
    simp only [Set.mem_univ_pi, ZSpan.mem_fundamentalDomain, Pi.basis_repr]
    exact ⟨fun h i j => h ⟨i, j⟩, fun h p => h p.1 p.2⟩
  rw [hDom, volume_pi_pi, Finset.prod_const, Finset.card_univ]

private theorem complexCoordinateVolumePreserving (ι : Type*) [Fintype ι] :
    MeasurePreserving (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℂ)) volume volume := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℂ)
  let o := Pi.orthonormalBasis fun _ : ι => Complex.orthonormalBasisOneI
  let b := Pi.basis fun _ : ι => Complex.basisOneI
  have hb : o.toBasis.map e.toLinearEquiv = b := by
    dsimp only [o, b]
    rw [Pi.orthonormalBasis.toBasis]
    ext j i
    rfl
  have hPlane : volume (ZSpan.fundamentalDomain Complex.basisOneI) = 1 := by
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped Complex.basisOneI volume)]
    exact Complex.orthonormalBasisOneI.volume_parallelepiped
  refine ⟨e.continuous.measurable, ?_⟩
  rw [← o.addHaar_eq_volume, Basis.map_addHaar, hb, Basis.addHaar_eq_iff,
    Basis.coe_parallelepiped, ← measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped b volume)]
  change volume (ZSpan.fundamentalDomain (Pi.basis fun _ : ι => Complex.basisOneI)) = 1
  rw [complexPiFundamentalDomainVolume, hPlane, one_pow]

/-- The real basis of the planar image of the ring of integers, indexed by its integral basis. -/
def complexPlaceIntegerBasis (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    (hOne : nrComplexPlaces K = 1) (w : {v : InfinitePlace K // IsComplex v}) :
    Basis (Free.ChooseBasisIndex ℤ (𝓞 K)) ℝ ℂ :=
  (mixedEmbedding.latticeBasis K).map (singleComplexPlaceEquiv K hOne w).toLinearEquiv

@[simp]
theorem complexPlaceIntegerBasis_apply (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K]
    (hOne : nrComplexPlaces K = 1) (w : {v : InfinitePlace K // IsComplex v})
    (j : Free.ChooseBasisIndex ℤ (𝓞 K)) :
    complexPlaceIntegerBasis K hOne w j = w.val.embedding (integralBasis K j) := by
  simp [complexPlaceIntegerBasis]

/-- The basis of the embedded power of the ring of integers in complex Euclidean coordinates. -/
def complexPlaceIntegerPowerBasis (ι : Type*) [Fintype ι] (K : Type*) [Field K] [NumberField K]
    [IsTotallyComplex K] (hOne : nrComplexPlaces K = 1) (w : {v : InfinitePlace K // IsComplex v}) :
    Basis (ι × Free.ChooseBasisIndex ℤ (𝓞 K)) ℝ (EuclideanSpace ℂ ι) :=
  ((Pi.basis fun _ : ι => complexPlaceIntegerBasis K hOne w).map
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℂ)).symm.toLinearEquiv).reindex
    (Equiv.sigmaEquivProd _ _)

/-- The reference Euclidean basis has the power of the actual planar integer covolume. -/
theorem complexPlaceIntegerPowerBasisVolume (ι : Type*) [Fintype ι] (K : Type*)
    [Field K] [NumberField K] [IsTotallyComplex K]
    (hOne : nrComplexPlaces K = 1) (w : {v : InfinitePlace K // IsComplex v}) :
    (volume : Measure (EuclideanSpace ℂ ι)).real
      (ZSpan.fundamentalDomain (complexPlaceIntegerPowerBasis ι K hOne w)) =
      (ZLattice.covolume (complexPlaceIntegerLattice K w) volume) ^ Fintype.card ι := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℂ)
  have h : MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume volume :=
    complexCoordinateVolumePreserving ι
  have hInv : MeasurePreserving e.symm volume volume := h.symm
  have hPlane : volume.real (ZSpan.fundamentalDomain (complexPlaceIntegerBasis K hOne w)) =
      ZLattice.covolume (complexPlaceIntegerLattice K w) volume := by
    rw [complexPlaceIntegerBasis, measureReal_def,
      fundamentalDomainVolumeMap _ (singleComplexPlaceVolumePreserving K hOne w), ← measureReal_def,
      complexPlaceIntegerLatticeCovolume K hOne w,
      ZLattice.covolume_eq_measure_fundamentalDomain _ _ (mixedEmbedding.fundamentalDomain_integerLattice K)]
  let b := complexPlaceIntegerBasis K hOne w
  let bPi := Pi.basis fun _ : ι => b
  have hPow : volume (ZSpan.fundamentalDomain (bPi.map e.symm.toLinearEquiv)) =
      volume (ZSpan.fundamentalDomain b) ^ Fintype.card ι :=
    (fundamentalDomainVolumeMap e.symm hInv bPi).trans (complexPiFundamentalDomainVolume b)
  calc
    _ = (volume (ZSpan.fundamentalDomain (bPi.map e.symm.toLinearEquiv))).toReal := by
      rw [complexPlaceIntegerPowerBasis, ZSpan.fundamentalDomain_reindex]
      rfl
    _ = (volume (ZSpan.fundamentalDomain b)).toReal ^ Fintype.card ι := by
      rw [hPow, ENNReal.toReal_pow]
    _ = _ := congrArg (fun c : ℝ => c ^ Fintype.card ι) hPlane

#print axioms complexPlaceIntegerBasis_apply
#print axioms complexPlaceIntegerPowerBasisVolume

end

end K124
