import AdelicLatticeRationalApproximation

namespace K124

open NumberField IsDedekindDomain HeightOneSpectrum Matrix
open scoped BigOperators Classical

noncomputable section

/-- At a specified finite place, the original local lattice has a basis whose
columns belong to the global rational intersection at every finite place. -/
theorem finiteAdeleGlobalLatticeHasLocalBasis (K ι : Type) [Field K] [NumberField K]
    [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι (FiniteAdeleRing (𝓞 K) K))ˣ)
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ B : Matrix ι ι K, IsUnit B ∧
      (∀ j (w : HeightOneSpectrum (𝓞 K)) i,
        (((finiteAdeleMatrixAt K ι w g.val)⁻¹) *ᵥ
          (fun k => algebraMap K (w.adicCompletion K) (B k j))) i ∈ w.adicCompletionIntegers K) ∧
      ∃ P : Matrix ι ι (v.adicCompletionIntegers K), IsUnit P ∧
        (algebraMap K (v.adicCompletion K)).mapMatrix B =
          finiteAdeleMatrixAt K ι v g.val * (v.adicCompletionIntegers K).subtype.mapMatrix P := by
  obtain ⟨d, hd, hD⟩ := finiteAdeleMatrixIntegralDenominator K ι g.inv
  obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff _).mp v.ne_bot
  let t := algebraMap (𝓞 K) K (d * p)
  have ht : t ≠ 0 :=
    fun h => mul_ne_zero hd hp0 ((IsFractionRing.injective (𝓞 K) K) (h.trans (map_zero _).symm))
  let H (w : HeightOneSpectrum (𝓞 K)) := finiteAdeleMatrixAt K ι w g.inv
  let G (w : HeightOneSpectrum (𝓞 K)) := finiteAdeleMatrixAt K ι w g.val
  have hInv (w : HeightOneSpectrum (𝓞 K)) : H w * G w = 1 := by
    change finiteAdeleMatrixAt K ι w g.inv * finiteAdeleMatrixAt K ι w g.val = 1
    rw [← map_mul, g.inv_val, map_one]
  have hScalar (w : HeightOneSpectrum (𝓞 K)) : algebraMap K (w.adicCompletion K) t =
      algebraMap (𝓞 K) (w.adicCompletion K) p * algebraMap (𝓞 K) (w.adicCompletion K) d := by
    rw [← IsScalarTower.algebraMap_apply (𝓞 K) K (w.adicCompletion K), mul_comm d p, map_mul]
  have hT (w : HeightOneSpectrum (𝓞 K)) (i j : ι) :
      algebraMap K (w.adicCompletion K) t * (H w) i j ∈ w.adicCompletionIntegers K := by
    rw [hScalar w, mul_assoc]
    exact mul_mem (coe_mem_adicCompletionIntegers w p) (hD w i j)
  have hY (j : ι) (w : HeightOneSpectrum (𝓞 K)) (i : ι) :
      (H w *ᵥ (fun k => (g.val k j) w)) i ∈ w.adicCompletionIntegers K := by
    change (H w * G w) i j ∈ w.adicCompletionIntegers K
    rw [hInv w]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  choose x z hz he hx using fun j =>
    finiteAdeleLatticeRationalApproximation K ι g t ht hT (fun i => g.val i j) (hY j)
  let B : Matrix ι ι K := Matrix.of fun i j => x j i
  let L := v.adicCompletion K
  let S := v.adicCompletionIntegers K
  let e := algebraMap K L
  let ρ := S.subtype
  let m := IsLocalRing.residue S
  let q : S := algebraMap (𝓞 K) S p
  have hq : m q = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff q).2
    apply (Valuation.mem_maximalIdeal_iff L (Valued.v : Valuation L (WithZero (Multiplicative ℤ)))).2
    change Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) p) < 1
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K)]
    have hv : Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K p)) =
        v.valuation K (algebraMap (𝓞 K) K p) := valuedAdicCompletion_eq_valuation' v _
    rw [hv, valuation_of_algebraMap]
    exact (v.intValuation_lt_one_iff_mem p).2 hp
  let W : Matrix ι ι S := Matrix.of fun i j => ⟨(z j i) v, hz j i v⟩
  let D : Matrix ι ι S := Matrix.of fun i j =>
    ⟨algebraMap (𝓞 K) L d * (H v) i j, hD v i j⟩
  let P : Matrix ι ι S := 1 - q • (D * W)
  have hMod : m.mapMatrix P = 1 := by
    change m.mapMatrix (1 - q • (D * W)) = 1
    rw [map_sub, map_one]
    have hZero : m.mapMatrix (q • (D * W)) = 0 := by
      ext i j
      change m (q * (D * W) i j) = 0
      rw [map_mul, hq, zero_mul]
    rw [hZero, sub_zero]
  have hPUnit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).2 <|
    (IsLocalRing.residue_ne_zero_iff_isUnit P.det).1 (by
      change m P.det ≠ 0
      rw [RingHom.map_det, hMod, Matrix.det_one]
      exact one_ne_zero)
  let Z := ρ.mapMatrix W
  have hSplit : G v = e.mapMatrix B + e t • Z := by
    ext i j : 1
    exact congrArg (fun a : FiniteAdeleRing (𝓞 K) K => a v) (he j i)
  have hScale : ρ.mapMatrix (q • (D * W)) = e t • (H v * Z) := by
    ext i j : 1
    change ρ (q * (D * W) i j) = e t * (H v * Z) i j
    have hProd : ρ ((D * W) i j) = algebraMap (𝓞 K) L d * (H v * Z) i j := by
      change (ρ.mapMatrix (D * W)) i j = _
      have hMapD : ρ.mapMatrix D = algebraMap (𝓞 K) L d • H v := rfl
      rw [map_mul, hMapD, Matrix.smul_mul]
      rfl
    rw [map_mul, hProd, hScalar v]
    exact (mul_assoc _ _ _).symm
  have hP : ρ.mapMatrix P = 1 - e t • (H v * Z) := by
    change ρ.mapMatrix (1 - q • (D * W)) = _
    rw [map_sub, map_one, hScale]
  have hEq : H v * e.mapMatrix B = ρ.mapMatrix P := by
    have h := congrArg (fun A => H v * A) hSplit
    change H v * G v = H v * (e.mapMatrix B + e t • Z) at h
    rw [hInv v, Matrix.mul_add, Matrix.mul_smul] at h
    rw [hP]
    exact eq_sub_of_add_eq h.symm
  have hFactor : e.mapMatrix B = G v * ρ.mapMatrix P := by
    have hId : G v * H v = 1 := by
      change finiteAdeleMatrixAt K ι v g.val * finiteAdeleMatrixAt K ι v g.inv = 1
      rw [← map_mul, g.val_inv, map_one]
    rw [← hEq, ← mul_assoc, hId, Matrix.one_mul]
  have hUnit : IsUnit (e.mapMatrix B) := hFactor.symm ▸
    (g.isUnit.map (finiteAdeleMatrixAt K ι v)).mul (hPUnit.map ρ.mapMatrix)
  have hBd : B.det ≠ 0 := by
    intro hzero
    have hn := isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det (e.mapMatrix B)).1 hUnit)
    exact hn (by rw [← RingHom.map_det, hzero, map_zero])
  exact ⟨B, (Matrix.isUnit_iff_isUnit_det B).2 (isUnit_iff_ne_zero.2 hBd), hx, P, hPUnit, hFactor⟩

#print axioms finiteAdeleGlobalLatticeHasLocalBasis

/-- The completed integer span of the global intersection is the original local lattice. -/
theorem finiteAdeleGlobalLatticeSpansAt (K ι : Type) [Field K] [NumberField K]
    [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι (FiniteAdeleRing (𝓞 K) K))ˣ)
    (Λ : Submodule (𝓞 K) (ι → K))
    (hΛ : ∀ x, x ∈ Λ ↔ ∀ (w : HeightOneSpectrum (𝓞 K)) i,
      (((finiteAdeleMatrixAt K ι w g.val)⁻¹) *ᵥ
        (fun j => algebraMap K (w.adicCompletion K) (x j))) i ∈ w.adicCompletionIntegers K)
    (v : HeightOneSpectrum (𝓞 K)) :
    (↑(Submodule.span (v.adicCompletionIntegers K)
        ((fun (x : ι → K) i => algebraMap K (v.adicCompletion K) (x i)) '' (Λ : Set (ι → K)))) :
      Set (ι → v.adicCompletion K)) =
      {y | ∀ i, ((finiteAdeleMatrixAt K ι v g.val)⁻¹ *ᵥ y) i ∈ v.adicCompletionIntegers K} := by
  let L := v.adicCompletion K
  let S := v.adicCompletionIntegers K
  let e := algebraMap K L
  let f := fun (x : ι → K) i => e (x i)
  let G := finiteAdeleMatrixAt K ι v g.val
  let M : Submodule S (ι → L) := {
    carrier := {y | ∀ i, (G⁻¹ *ᵥ y) i ∈ S}
    zero_mem' := by
      change ∀ i, (G⁻¹ *ᵥ (0 : ι → L)) i ∈ S
      intro i
      rw [Matrix.mulVec_zero, Pi.zero_apply]
      exact zero_mem _
    add_mem' := by
      intro x y hx hy
      change ∀ i, (G⁻¹ *ᵥ (x + y)) i ∈ S
      intro i
      rw [Matrix.mulVec_add, Pi.add_apply]
      exact add_mem (hx i) (hy i)
    smul_mem' := by
      intro a x hx
      change ∀ i, (G⁻¹ *ᵥ (a • x)) i ∈ S
      intro i
      rw [Matrix.mulVec_smul, Pi.smul_apply]
      exact mul_mem a.property (hx i) }
  let T := Submodule.span S (f '' (Λ : Set (ι → K)))
  change (T : Set (ι → L)) = (M : Set (ι → L))
  suffices T = M by rw [this]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact (hΛ x).1 hx v
  · obtain ⟨B, hB, hCol, P, hP, hFactor⟩ := finiteAdeleGlobalLatticeHasLocalBasis K ι g v
    let A := e.mapMatrix B
    let Q := S.subtype.mapMatrix P
    have hFactor' : A = G * Q := hFactor
    have hAG : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 (hB.map e.mapMatrix)
    have hGG : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).1
      (g.isUnit.map (finiteAdeleMatrixAt K ι v))
    intro y hy
    let c := A⁻¹ *ᵥ y
    have hAy : A *ᵥ c = y := by
      change A *ᵥ (A⁻¹ *ᵥ y) = y
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAG, Matrix.one_mulVec]
    have hGy : G *ᵥ (Q *ᵥ c) = y := by
      rw [Matrix.mulVec_mulVec, ← hFactor']
      exact hAy
    have hInvVec (z : ι → L) : G⁻¹ *ᵥ (G *ᵥ z) = z := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hGG, Matrix.one_mulVec]
    have hCy : Q *ᵥ c = G⁻¹ *ᵥ y :=
      (hInvVec _).symm.trans (congrArg (fun z => G⁻¹ *ᵥ z) hGy)
    have hc : ∀ i, c i ∈ S := by
      apply (subringIntegralVector_mulVec_iff S.toSubring P hP c).2
      change ∀ i, (Q *ᵥ c) i ∈ S
      rw [hCy]
      exact hy
    have hBasis (j : ι) : (fun i => A i j) ∈ T :=
      Submodule.subset_span ⟨fun i => B i j, (hΛ _).2 (hCol j), rfl⟩
    have hSum : A *ᵥ c = ∑ j : ι, (⟨c j, hc j⟩ : S) • (fun i => A i j) := by
      funext i
      rw [Finset.sum_apply]
      change (∑ j, A i j * c j) = ∑ j, c j * A i j
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [← hAy, hSum]
    exact Submodule.sum_mem T fun j _ => T.smul_mem (⟨c j, hc j⟩ : S) (hBasis j)

#print axioms finiteAdeleGlobalLatticeSpansAt

end
end K124
