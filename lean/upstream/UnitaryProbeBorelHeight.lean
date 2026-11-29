import RankThreeRamifiedPrincipalSeries

/-! The first diagonal valuation in Iwasawa decomposition is detected by the first lattice line. -/

namespace K124.UnitaryNeighbors

open Matrix Formalism.UG GlobalTheory.SatakeWeyl

noncomputable section

variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

local notation "V" => (Valued.v : Valuation L (WithZero (Multiplicative ℤ)))

private theorem integral_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) L) (x : Fin n → L)
    (hA : ∀ i j, V (A i j) ≤ 1) (hx : ∀ i, V (x i) ≤ 1) :
    ∀ i, V ((A *ᵥ x) i) ≤ 1 := by
  intro i
  change (∑ j, A i j * x j) ∈ intL L
  exact (intL L).sum_mem fun j _ => (intL L).mul_mem (hA i j) (hx j)

/-- Multiplication by an integral matrix whose inverse is integral
preserves and reflects membership in the standard lattice. -/
theorem integral_mulVec_iff {n : ℕ} (A : GL (Fin n) L) (x : Fin n → L)
    (hA : ∀ i j, V (A.val i j) ≤ 1) (hAi : ∀ i j, V ((A⁻¹).val i j) ≤ 1) :
    (∀ i, V ((A.val *ᵥ x) i) ≤ 1) ↔ ∀ i, V (x i) ≤ 1 := by
  refine ⟨fun hx => ?_, integral_mulVec A.val x hA⟩
  have h := integral_mulVec (A⁻¹).val (A.val *ᵥ x) hAi hx
  rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec] at h

private theorem borel_mulVec_first {σ : L →+* L} (b : upperTriangularUnitary σ 3) (a : L) :
    mat b.val *ᵥ (Pi.single (0 : Fin 3) a) =
      Pi.single (0 : Fin 3) (mat b.val 0 0 * a) := by
  ext i
  have h : (mat b.val *ᵥ (Pi.single (0 : Fin 3) a)) i = mat b.val i 0 * a := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply]
  rw [h]
  fin_cases i
  · simp
  · have h := b.property (1 : Fin 3) 0 (by decide)
    simpa [h]
  · have h := b.property (2 : Fin 3) 0 (by decide)
    simpa [h]

/-- If the inverse representative is (b k) with (k) integral and
(b) upper triangular, the lattice test on the first line depends
only on the valuation of the first diagonal entry of (b). -/
theorem wittBorelValuationThreshold {σ : L →+* L}
    (hσv : ∀ x, V (σ x) = V x) (g : GU σ 3)
    (b : upperTriangularUnitary σ 3) (k : GU σ 3) (hk : k ∈ KU σ 3)
    (hg : g⁻¹ = b.val * k) (a : L) :
    (∀ i, V ((mat g *ᵥ (Pi.single (0 : Fin 3) a)) i) ≤ 1) ↔
      V a ≤ V (mat b.val 0 0) := by
  have hg' : g = k⁻¹ * (b⁻¹ : upperTriangularUnitary σ 3).val := by
    simpa only [_root_.mul_inv_rev, inv_inv, Subgroup.coe_inv] using congrArg (fun a : GU σ 3 => a⁻¹) hg
  rw [hg', mat_mul, ← Matrix.mulVec_mulVec]
  have hk' := (KU σ 3).inv_mem hk
  have hkVal (i j : Fin 3) : V ((((k⁻¹).val)⁻¹).val i j) ≤ 1 := by
    change V (mat ((k⁻¹)⁻¹) i j) ≤ 1
    rw [inv_inv]
    exact (mem_KU_iff hσv k).mp hk i j
  have hApply := integral_mulVec_iff (k⁻¹).val
    (mat (b⁻¹ : upperTriangularUnitary σ 3).val *ᵥ Pi.single (0 : Fin 3) a)
    ((mem_KU_iff hσv k⁻¹).mp hk') hkVal
  rw [hApply, borel_mulVec_first]
  let d := unitaryBorelDiagonal (σ := σ) (n := 3) (0 : Fin 3)
  have hInv : mat (b⁻¹ : upperTriangularUnitary σ 3).val 0 0 = (mat b.val 0 0)⁻¹ := by
    change (d b⁻¹ : L) = (d b : L)⁻¹
    rw [map_inv, Units.val_inv_eq_inv_val]
  have hPos : 0 < V (mat b.val 0 0) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff V).2 (d b).ne_zero)
  rw [hInv]
  have hLine : (∀ i, V ((Pi.single (0 : Fin 3) ((mat b.val 0 0)⁻¹ * a) : Fin 3 → L) i) ≤ 1) ↔
      V ((mat b.val 0 0)⁻¹ * a) ≤ 1 := by
    refine ⟨fun h => by simpa using h 0, fun h i => ?_⟩
    by_cases hi : i = 0
    · simpa [hi] using h
    · simp [Pi.single_eq_of_ne hi]
  rw [hLine, mul_comm, ← div_eq_mul_inv, map_div₀, div_le_one₀ hPos]

#print axioms integral_mulVec_iff
#print axioms wittBorelValuationThreshold

end

end K124.UnitaryNeighbors
