import HermitianGramCompletion
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.NhdsWithin

namespace K124

open NumberField IsDedekindDomain HeightOneSpectrum Matrix
open scoped Classical

noncomputable section

/-- At a finite place a completion-valued invertible matrix has a rational
approximation in the same right coset of the integral general linear group. -/
theorem finitePlaceRationalBasisInLocalCoset (K : Type*) [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (v : HeightOneSpectrum (𝓞 K))
    (g : Matrix ι ι (v.adicCompletion K)) (hg : IsUnit g) :
    ∃ B : Matrix ι ι K, IsUnit B ∧
      ∃ P : Matrix ι ι (v.adicCompletionIntegers K), IsUnit P ∧
        (algebraMap K (v.adicCompletion K)).mapMatrix B = g * (v.adicCompletionIntegers K).subtype.mapMatrix P := by
  let L := v.adicCompletion K
  let M := Matrix ι ι L
  let e := algebraMap K L
  let ρ := (v.adicCompletionIntegers K).subtype
  let V := (Valued.v : Valuation L (WithZero (Multiplicative ℤ)))
  have hOpenV : IsOpen {x : L | V x ≤ 1} := by
    convert Valued.isOpen_integer (Γ₀ := WithZero (Multiplicative ℤ)) L using 1
    ext x
    exact (Valuation.mem_integer_iff V x).symm
  have hOpenEntry : IsOpen {A : M | ∀ i j, V (A i j) ≤ 1} := by
    have hset : {A : M | ∀ i j, V (A i j) ≤ 1} =
        ⋂ i : ι, ⋂ j : ι, (fun A : M => A i j) ⁻¹' {x : L | V x ≤ 1} := by
      ext A
      simp
    rw [hset]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      hOpenV.preimage (continuous_id.matrix_elem i j)
  have hOpenUnit : IsOpen {x : L | V x = 1} := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hx' : V x = 1 := hx
    have hnz : V x ≠ 0 := hx'.trans_ne one_ne_zero
    have hNear : {y : L | V y = V x} ∈ nhds x := Valued.locally_const hnz
    rw [hx'] at hNear
    exact hNear
  have hOpenDet : IsOpen {A : M | V A.det = 1} :=
    hOpenUnit.preimage continuous_id.matrix_det
  have hOpen : IsOpen ((fun A : M => g⁻¹ * A) ⁻¹'
      ({A : M | ∀ i j, V (A i j) ≤ 1} ∩ {A : M | V A.det = 1})) :=
    (hOpenEntry.inter hOpenDet).preimage (continuous_const.matrix_mul continuous_id)
  have hgDet : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hg
  have hCenter : g ∈ (fun A : M => g⁻¹ * A) ⁻¹'
      ({A : M | ∀ i j, V (A i j) ≤ 1} ∩ {A : M | V A.det = 1}) := by
    change (∀ i j, V ((g⁻¹ * g) i j) ≤ 1) ∧ V (g⁻¹ * g).det = 1
    rw [Matrix.nonsing_inv_mul g hgDet]
    constructor
    · intro i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · rw [Matrix.det_one, map_one]
  have he : DenseRange e := HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 K) (K := K) v
  have hRow : DenseRange (fun x : ι → K => fun i => e (x i)) :=
    DenseRange.piMap (fun _ : ι => he)
  have hDense : DenseRange (fun B : Matrix ι ι K => e.mapMatrix B) :=
    DenseRange.piMap (fun _ : ι => hRow)
  obtain ⟨B, hB⟩ := hDense.mem_nhds (hOpen.mem_nhds hCenter)
  let A := g⁻¹ * e.mapMatrix B
  have hA : (∀ i j, V (A i j) ≤ 1) ∧ V A.det = 1 := hB
  let P : Matrix ι ι (v.adicCompletionIntegers K) := Matrix.of fun i j => ⟨A i j, hA.1 i j⟩
  have hP : ρ.mapMatrix P = A := rfl
  have hPD : ρ P.det = A.det := by rw [RingHom.map_det, hP]
  have hPUnit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr
    (adicCompletionIntegers.isUnit_iff_valued_eq_one.mpr (by
      change V (ρ P.det) = 1
      rw [hPD]
      exact hA.2))
  have hFactor : e.mapMatrix B = g * ρ.mapMatrix P := by
    rw [hP]
    exact (Matrix.mul_nonsing_inv_cancel_left g (e.mapMatrix B) hgDet).symm
  have hFieldUnit : IsUnit (e.mapMatrix B) := hFactor.symm ▸ hg.mul (hPUnit.map ρ.mapMatrix)
  have hFieldDet : (e.mapMatrix B).det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det (e.mapMatrix B)).mp hFieldUnit)
  have hBDet : B.det ≠ 0 := fun hz => hFieldDet (by rw [← RingHom.map_det, hz, map_zero])
  exact ⟨B, (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hBDet), P, hPUnit, hFactor⟩

#print axioms finitePlaceRationalBasisInLocalCoset

end

end K124
