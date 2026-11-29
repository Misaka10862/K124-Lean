import ComplexIntegerPowerBasis
import ComplexLatticeCovolume
import BlichfeldtShortVector

namespace K124

open MeasureTheory NumberField InfinitePlace Module
open scoped Classical ENNReal

noncomputable section

variable (K : Type*) [Field K] [NumberField K]

/-- Embed the integer coordinates using the chosen archimedean embedding. -/
def complexIntegerCoordinates (ι : Type*) [Fintype ι]
    (w : {v : InfinitePlace K // IsComplex v}) :
    (ι → 𝓞 K) →ₗ[ℤ] EuclideanSpace ℂ ι :=
  ((WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.restrictScalars ℤ).toLinearMap.comp
    (LinearMap.pi fun i =>
      ((w.val.embedding.comp (algebraMap (𝓞 K) K)).toIntAlgHom.toLinearMap).comp (LinearMap.proj i))

private theorem complexIntegerCoordinates_single (ι : Type*) [Fintype ι] [DecidableEq ι] [IsTotallyComplex K]
    (hOne : nrComplexPlaces K = 1) (w : {v : InfinitePlace K // IsComplex v})
    (i : ι) (j : Free.ChooseBasisIndex ℤ (𝓞 K)) :
    complexIntegerCoordinates K ι w (Pi.single i (RingOfIntegers.basis K j)) =
      complexPlaceIntegerPowerBasis ι K hOne w (i, j) := by
  rw [complexPlaceIntegerPowerBasis, Basis.reindex_apply, Equiv.sigmaEquivProd_symm_apply,
    Basis.map_apply, Pi.basis_apply]
  ext k
  change w.val.embedding (((Pi.single i (RingOfIntegers.basis K j) : ι → 𝓞 K) k : 𝓞 K) : K) =
    (Pi.single i (complexPlaceIntegerBasis K hOne w j) : ι → ℂ) k
  by_cases hk : k = i
  · subst k
    simp [integralBasis_apply]
  · simp [Pi.single_eq_of_ne, hk]

/-- For ranks one through three, a complex image of the integer coordinate lattice
contains a vector of squared length one when the determinant and integral lengths
give the Blichfeldt bound. -/
theorem complexIntegerPowerUnitVector [IsTotallyComplex K]
    (hOne : nrComplexPlaces K = 1) (w : {v : InfinitePlace K // IsComplex v})
    (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 3)
    (A : EuclideanSpace ℂ (Fin r) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r))
    (hDet : Complex.normSq (LinearMap.det A.toLinearMap) ≤ 1)
    (hPlane : ZLattice.covolume (complexPlaceIntegerLattice K w) volume ≤ 1)
    (hIntegral : ∀ x : Fin r → 𝓞 K, ∃ n : ℕ,
      ‖A (complexIntegerCoordinates K (Fin r) w x)‖ ^ (2 : ℕ) = n) :
    ∃ x : Fin r → 𝓞 K, x ≠ 0 ∧ ‖A (complexIntegerCoordinates K (Fin r) w x)‖ ^ (2 : ℕ) = 1 := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  let E := EuclideanSpace ℂ (Fin r)
  let b₀ := complexPlaceIntegerPowerBasis (Fin r) K hOne w
  let b := b₀.map (A.restrictScalars ℝ)
  let L : Submodule ℤ E := Submodule.span ℤ (Set.range b)
  have : DiscreteTopology L := inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range b)))
  have : IsZLattice ℝ L := inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range b)))
  let T := (A.restrictScalars ℤ).toLinearMap.comp (complexIntegerCoordinates K (Fin r) w)
  have hRange : L ≤ LinearMap.range T := by
    refine Submodule.span_le.mpr ?_
    rintro y ⟨⟨i, j⟩, rfl⟩
    refine ⟨Pi.single i (RingOfIntegers.basis K j), ?_⟩
    change A (complexIntegerCoordinates K (Fin r) w (Pi.single i (RingOfIntegers.basis K j))) =
      A (b₀ (i, j))
    exact congrArg A (complexIntegerCoordinates_single K (Fin r) hOne w i j)
  have hRealCovol : ZLattice.covolume L volume ≤ 1 := by
    have hMapped (j) : ((b.restrictScalars ℤ j : L) : E) = A.toLinearMap (b₀ j) := by
      simp [b]
    have hdet := complexLatticeCovolume L volume A.toLinearMap (b.restrictScalars ℤ) b₀ hMapped
    have hPower := complexPlaceIntegerPowerBasisVolume (Fin r) K hOne w
    rw [hdet, show volume.real (ZSpan.fundamentalDomain b₀) = _ from hPower]
    have hNonneg : 0 ≤ ZLattice.covolume (complexPlaceIntegerLattice K w) volume :=
      ENNReal.toReal_nonneg
    calc
      _ ≤ (1 : ℝ) * 1 :=
        mul_le_mul hDet (pow_le_one₀ hNonneg hPlane) (pow_nonneg hNonneg _) zero_le_one
      _ = 1 := one_mul 1
  let _ : MeasurableVAdd L E := inferInstanceAs (MeasurableVAdd L.toAddSubgroup E)
  let _ : VAddInvariantMeasure L E volume := inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup E volume)
  have hFD : IsAddFundamentalDomain L (ZSpan.fundamentalDomain b) volume :=
    ZSpan.isAddFundamentalDomain b volume
  have hFinite : addCovolume L E volume ≠ ⊤ := by
    rw [hFD.covolume_eq_volume volume]
    exact (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne
  have hCovol : addCovolume L E volume ≤ 1 := by
    apply (ENNReal.toReal_le_toReal hFinite ENNReal.one_ne_top).mp
    simpa only [ENNReal.toReal_one, ZLattice.covolume] using hRealCovol
  have hDim : finrank ℝ E = 2 * r := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex]
    exact congrArg (fun n : ℕ => 2 * n) (finrank_euclideanSpace_fin (𝕜 := ℂ))
  have hLengths (z : L) : ∃ n : ℕ, ‖(z : E)‖ ^ (2 : ℕ) = n := by
    obtain ⟨x, hx⟩ := hRange z.property
    change A (complexIntegerCoordinates K (Fin r) w x) = (z : E) at hx
    rw [← hx]
    exact hIntegral x
  obtain ⟨z, hz, hzLength⟩ := blichfeldtUnitVector r hr hr' hDim L hCovol hLengths
  obtain ⟨x, hx⟩ := hRange z.property
  change A (complexIntegerCoordinates K (Fin r) w x) = (z : E) at hx
  refine ⟨x, ?_, by rw [hx]; exact hzLength⟩
  intro hx0
  apply hz
  apply Subtype.ext
  simpa [hx0] using hx.symm

#print axioms complexIntegerPowerUnitVector

end

end K124
