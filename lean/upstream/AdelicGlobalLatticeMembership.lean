import AdelicLocalBasisGlobalLattice

namespace K124

open NumberField IsDedekindDomain HeightOneSpectrum Matrix
open GlobalTheory.DefPt
open scoped BigOperators Classical

noncomputable section

private theorem subringIntegralVector_mulVec {R : Type*} [CommRing R] (S : Subring R)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι S) (x : ι → R)
    (hx : ∀ i, x i ∈ S) : ∀ i, ((S.subtype.mapMatrix P) *ᵥ x) i ∈ S := by
  intro i
  change (∑ j, (P i j : R) * x j) ∈ S
  exact S.sum_mem fun j _ => S.mul_mem (P i j).property (hx j)

/-- An integral change of basis with integral inverse preserves coordinate integrality. -/
theorem subringIntegralVector_mulVec_iff {R : Type*} [CommRing R] (S : Subring R)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι S) (hP : IsUnit P) (x : ι → R) :
    (∀ i, x i ∈ S) ↔ ∀ i, ((S.subtype.mapMatrix P) *ᵥ x) i ∈ S := by
  refine ⟨subringIntegralVector_mulVec S P x, ?_⟩
  obtain ⟨U, rfl⟩ := hP
  intro h
  have hId : S.subtype.mapMatrix U.inv * S.subtype.mapMatrix U.val = 1 := by
    rw [← map_mul, U.inv_val, map_one]
  have h' := subringIntegralVector_mulVec S U.inv ((S.subtype.mapMatrix U.val) *ᵥ x) h
  rw [Matrix.mulVec_mulVec, hId, Matrix.one_mulVec] at h'
  exact h'

/-- The global lattice built by testing rational local bases consists
exactly of the rational vectors lying in the original adelic local lattices. -/
theorem finiteAdeleGlobalLatticeMembership (K ι : Type) [Field K] [NumberField K]
    [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι (FiniteAdeleRing (𝓞 K) K))ˣ)
    (B : HeightOneSpectrum (𝓞 K) → Matrix ι ι K) (hB : ∀ v, IsUnit (B v))
    (hLocal : ∀ v, ∃ P : Matrix ι ι (v.adicCompletionIntegers K), IsUnit P ∧
      (algebraMap K (v.adicCompletion K)).mapMatrix (B v) =
        finiteAdeleMatrixAt K ι v g.val * (v.adicCompletionIntegers K).subtype.mapMatrix P)
    (x : ι → K) :
    x ∈ locLat (fun v => (B v)⁻¹) ↔
      ∀ (v : HeightOneSpectrum (𝓞 K)) (i : ι),
        (((finiteAdeleMatrixAt K ι v g.val)⁻¹) *ᵥ (fun j => algebraMap K (v.adicCompletion K) (x j))) i ∈
          v.adicCompletionIntegers K := by
  change (∀ (v : HeightOneSpectrum (𝓞 K)) i, v.valuation K (((B v)⁻¹ *ᵥ x) i) ≤ 1) ↔ _
  apply forall_congr'
  intro v
  obtain ⟨P, hP, hMap⟩ := hLocal v
  let L := v.adicCompletion K
  let e := algebraMap K L
  let S : Subring L := (v.adicCompletionIntegers K).toSubring
  let G := finiteAdeleMatrixAt K ι v g.val
  let X : ι → L := fun i => e (x i)
  let Y : ι → L := fun i => e (((B v)⁻¹ *ᵥ x) i)
  have hY : (∀ i, v.valuation K (((B v)⁻¹ *ᵥ x) i) ≤ 1) ↔ ∀ i, Y i ∈ S := by
    have hv (i : ι) : Valued.v (Y i) = v.valuation K (((B v)⁻¹ *ᵥ x) i) :=
      valuedAdicCompletion_eq_valuation' v _
    constructor <;> intro h i
    · change Valued.v (Y i) ≤ 1
      rw [hv]
      exact h i
    · rw [← hv]
      exact h i
  have hBDet : IsUnit (B v).det := (Matrix.isUnit_iff_isUnit_det (B v)).mp (hB v)
  have hBX : e.mapMatrix (B v) *ᵥ Y = X := by
    have hCancel : B v *ᵥ ((B v)⁻¹ *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (B v) hBDet, Matrix.one_mulVec]
    funext i
    calc
      (e.mapMatrix (B v) *ᵥ Y) i = e ((B v *ᵥ ((B v)⁻¹ *ᵥ x)) i) := by
        simp [Y, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, map_sum, map_mul]
      _ = X i := by rw [hCancel] <;> rfl
  have hA : e.mapMatrix (B v) = G * S.subtype.mapMatrix P := hMap
  have ht : G *ᵥ ((S.subtype.mapMatrix P) *ᵥ Y) = X := by
    rw [Matrix.mulVec_mulVec, ← hA]
    exact hBX
  have hGDet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp
    (g.isUnit.map (finiteAdeleMatrixAt K ι v))
  have hFactor : S.subtype.mapMatrix P *ᵥ Y = G⁻¹ *ᵥ X := by
    calc
      _ = G⁻¹ *ᵥ (G *ᵥ (S.subtype.mapMatrix P *ᵥ Y)) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hGDet, Matrix.one_mulVec]
      _ = _ := congrArg (fun y => G⁻¹ *ᵥ y) ht
  have hTransfer : (∀ i, Y i ∈ S) ↔ ∀ i, (G⁻¹ *ᵥ X) i ∈ S := by
    rw [← hFactor]
    exact subringIntegralVector_mulVec_iff S P hP Y
  change (∀ i, v.valuation K (((B v)⁻¹ *ᵥ x) i) ≤ 1) ↔ ∀ i, (G⁻¹ *ᵥ X) i ∈ S
  exact hY.trans hTransfer

/-- The intersection of the local lattices of a finite-adelic invertible
matrix with the diagonal rational vector space is a full global lattice. -/
theorem finiteAdeleMatrixIntersectionIsFullLattice (K ι : Type) [Field K] [NumberField K]
    [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι (FiniteAdeleRing (𝓞 K) K))ˣ) :
    ∃ Λ : Submodule (𝓞 K) (ι → K), Submodule.IsLattice K Λ ∧
      ∀ x, x ∈ Λ ↔ ∀ (v : HeightOneSpectrum (𝓞 K)) (i : ι),
        (((finiteAdeleMatrixAt K ι v g.val)⁻¹) *ᵥ (fun j => algebraMap K (v.adicCompletion K) (x j))) i ∈
          v.adicCompletionIntegers K := by
  obtain ⟨B, hB, _, hΛ, hLocal⟩ := finiteAdeleMatrixRationalGlobalLattice K ι g
  exact ⟨locLat (fun v => (B v)⁻¹), hΛ, finiteAdeleGlobalLatticeMembership K ι g B hB hLocal⟩

#print axioms subringIntegralVector_mulVec_iff
#print axioms finiteAdeleGlobalLatticeMembership
#print axioms finiteAdeleMatrixIntersectionIsFullLattice

end

end K124
