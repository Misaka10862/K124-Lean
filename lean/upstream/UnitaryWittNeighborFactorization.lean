import RankThreeRamifiedFullLatticeIwasawa
import Mathlib.GroupTheory.DoubleCoset

/-! The first nonintegral rank-three unitary double coset in Witt coordinates.
The proof uses integral Iwasawa decomposition and an explicit completion of
a primitive isotropic vector. -/

namespace K124.UnitaryNeighbors

open Matrix Formalism.UG
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000

namespace Witt

variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {σ : L →+* L}

local notation "O" => intL L
local notation "V" => (Valued.v : Valuation L (WithZero (Multiplicative ℤ)))
local notation "J" => antiJ L 3
local notation "mat" => GlobalTheory.SatakeWeyl.mat

private theorem gramEntry (A : Matrix (Fin 3) (Fin 3) L) (i j : Fin 3) :
    (cT σ A * J * A) i j = σ (A 0 i) * A 2 j + σ (A 1 i) * A 1 j + σ (A 2 i) * A 0 j := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [cT, Matrix.transpose_apply, Matrix.map_apply, GlobalTheory.SatakeWeyl.antiJ_mul_apply] <;> rfl

private theorem unitaryColumnPairing (g : GU σ 3) (i j : Fin 3) :
    σ (mat g 0 i) * mat g 2 j + σ (mat g 1 i) * mat g 1 j + σ (mat g 2 i) * mat g 0 j = J i j :=
  (gramEntry (mat g) i j).symm.trans (congrFun (congrFun g.property i) j)

private theorem invertIntegralOfUnitValue {x : L} (hx : V x = 1) : x⁻¹ ∈ O := by
  change V x⁻¹ ≤ 1
  rw [map_inv₀, hx, inv_one]

private theorem nonzeroOfUnitValue {x : L} (hx : V x = 1) : x ≠ 0 := by
  rintro rfl
  exact zero_ne_one ((map_zero V).symm.trans hx)

private theorem unitValueOfNormOne (hσv : ∀ x, V (σ x) = V x) {x : L}
    (hx : σ x * x = 1) : V x = 1 := by
  have h : V x * V x = 1 := by simpa only [map_mul, map_one, hσv] using congrArg V hx
  have hn : V x ≠ 0 := by intro hz; simp [hz] at h
  let m := WithZero.log (V x)
  have hm : WithZero.exp m = V x := WithZero.exp_log hn
  rw [← hm, ← WithZero.exp_add, WithZero.exp_eq_one] at h
  have hm0 : m = 0 := by omega
  rw [← hm, hm0, WithZero.exp_zero]

private theorem scaledNonintegralHasUnitValue {π x : L} (hπ : V π = WithZero.exp (-1 : ℤ))
    (hx : x ∉ O) (hInt : π * x ∈ O) : V (π * x) = 1 := by
  have hpos : 1 < V x := lt_of_not_ge hx
  let m := WithZero.log (V x)
  have hm : WithZero.exp m = V x := WithZero.exp_log (ne_of_gt (lt_trans zero_lt_one hpos))
  have hmpos : 0 < m := by
    rwa [← hm, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hpos
  have hle : -1 + m ≤ 0 := by
    change V (π * x) ≤ 1 at hInt
    rwa [map_mul, hπ, ← hm, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp] at hInt
  have hm1 : m = 1 := by omega
  rw [map_mul, hπ, ← hm, ← WithZero.exp_add, hm1]
  rfl

private theorem isIntegral_mul (g h : GU σ 3) (π : L)
    (hg : ∀ i j, π * mat g i j ∈ O) (hh : ∀ i j, mat h i j ∈ O) :
    ∀ i j, π * mat (g * h) i j ∈ O := by
  intro i j
  rw [GlobalTheory.SatakeWeyl.mat_mul, Matrix.mul_apply, Finset.mul_sum]
  exact Subring.sum_mem O fun a _ => by simpa only [mul_assoc] using mul_mem (hg i a) (hh a j)

private theorem mul_isIntegral (g h : GU σ 3) (π : L)
    (hg : ∀ i j, mat g i j ∈ O) (hh : ∀ i j, π * mat h i j ∈ O) :
    ∀ i j, π * mat (g * h) i j ∈ O := by
  intro i j
  rw [GlobalTheory.SatakeWeyl.mat_mul, Matrix.mul_apply, Finset.mul_sum]
  exact Subring.sum_mem O fun a _ => by simpa only [mul_left_comm] using mul_mem (hg i a) (hh a j)

private theorem firstColumn_mul (g h : GU σ 3) :
    (mat (g * h)).col 0 = (mat g) *ᵥ (mat h).col 0 := by
  funext i
  change (mat g * mat h) i 0 = ∑ j, mat g i j * mat h j 0
  rw [Matrix.mul_apply]

private theorem reverseMatrix_exists : ∃ w : GU σ 3, mat w = J := by
  apply GlobalTheory.SatakeWeyl.exists_mat
  have hJ : cT σ J = J := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cT, antiJ]
  rw [hJ, GlobalTheory.UnitarySwap.antiJ_mul_self, Matrix.one_mul]

private def reverseUnitary : GU σ 3 := Classical.choose reverseMatrix_exists

private theorem reverseUnitary_mat : mat (reverseUnitary (σ := σ)) = J :=
  Classical.choose_spec reverseMatrix_exists

private theorem reverseUnitary_mem (hσv : ∀ x, V (σ x) = V x) : reverseUnitary (σ := σ) ∈ KU σ 3 := by
  apply (GlobalTheory.SatakeWeyl.mem_KU_iff hσv _).2
  intro i j
  rw [reverseUnitary_mat, antiJ]
  split_ifs <;> simp only [one_mem, zero_mem]

private def stepMatrix (π : L) : Matrix (Fin 3) (Fin 3) L :=
  !![π⁻¹, 0, 0; 0, 1, 0; 0, 0, π]

private theorem stepMatrix_unitary {π : L} (hπ0 : π ≠ 0) (hσπ : σ π = π) :
    cT σ (stepMatrix π) * J * stepMatrix π = J := by
  ext i j
  rw [gramEntry]
  fin_cases i <;> fin_cases j <;> simp [stepMatrix, antiJ, map_inv₀, hσπ, hπ0]

/-- The translation with Witt diagonal `π⁻¹, 1, π`. -/
def wittNeighborStep (π : L) (hπ0 : π ≠ 0) (hσπ : σ π = π) : GU σ 3 :=
  Classical.choose (GlobalTheory.SatakeWeyl.exists_mat (stepMatrix π) (stepMatrix_unitary hπ0 hσπ))

theorem wittNeighborStep_mat (π : L) (hπ0 : π ≠ 0) (hσπ : σ π = π) :
    mat (wittNeighborStep π hπ0 hσπ) = stepMatrix π :=
  Classical.choose_spec (GlobalTheory.SatakeWeyl.exists_mat (stepMatrix π) (stepMatrix_unitary hπ0 hσπ))

private theorem stepInverse_mat (π : L) (hπ0 : π ≠ 0) (hσπ : σ π = π) :
    mat (wittNeighborStep π hπ0 hσπ)⁻¹ = !![π, 0, 0; 0, 1, 0; 0, 0, π⁻¹] := by
  ext i j
  rw [GlobalTheory.SatakeWeyl.mat_inv_apply, wittNeighborStep_mat]
  fin_cases i <;> fin_cases j <;> simp [stepMatrix, Fin.rev, hσπ, map_inv₀]

private theorem completeIsotropicFirstUnit (hσσ : ∀ x, σ (σ x) = x) (hσv : ∀ x, V (σ x) = V x)
    (x : Fin 3 → L) (hx : ∀ i, x i ∈ O) (h0 : V (x 0) = 1)
    (hIso : σ (x 0) * x 2 + σ (x 1) * x 1 + σ (x 2) * x 0 = 0) :
    ∃ u ∈ KU σ 3, (mat u).col 0 = x := by
  let r := σ (x 0)
  let s := σ (x 1)
  have hrV : V r = 1 := (hσv (x 0)).trans h0
  have hr : r ≠ 0 := nonzeroOfUnitValue hrV
  have hx0 := nonzeroOfUnitValue h0
  let C : Matrix (Fin 3) (Fin 3) L := !![x 0, 0, 0; x 1, 1, 0; x 2, -s * r⁻¹, r⁻¹]
  have hC : cT σ C * J * C = J := by
    ext i j
    rw [gramEntry]
    fin_cases i <;> fin_cases j <;>
      simp [C, r, s, antiJ, hIso, map_mul, map_inv₀, hσσ, hr, hx0] <;>
      field_simp [hr, hx0] <;> ring
  obtain ⟨u, hu⟩ := GlobalTheory.SatakeWeyl.exists_mat C hC
  have hs : s ∈ O := by change V (σ (x 1)) ≤ 1; rw [hσv]; exact hx 1
  have hri : r⁻¹ ∈ O := invertIntegralOfUnitValue hrV
  have hsr : -s * r⁻¹ ∈ O := mul_mem (neg_mem hs) hri
  refine ⟨u, (GlobalTheory.SatakeWeyl.mem_KU_iff hσv _).2 ?_, ?_⟩
  · intro i j
    rw [hu]
    fin_cases i <;> fin_cases j <;> simp only [C] <;>
      first | exact hx _ | exact zero_mem O | exact one_mem O | exact hri | exact hsr
  · rw [hu]
    funext i
    fin_cases i <;> rfl

private theorem completePrimitiveIsotropic (hσσ : ∀ x, σ (σ x) = x) (hσv : ∀ x, V (σ x) = V x)
    (x : Fin 3 → L) (hx : ∀ i, x i ∈ O) (hPrim : ∃ i, V (x i) = 1)
    (hIso : σ (x 0) * x 2 + σ (x 1) * x 1 + σ (x 2) * x 0 = 0) :
    ∃ u ∈ KU σ 3, (mat u).col 0 = x := by
  have hEnds : V (x 0) = 1 ∨ V (x 2) = 1 := by
    by_contra! h
    have h0 : V (x 0) < 1 := lt_of_le_of_ne (hx 0) h.1
    have h2 : V (x 2) < 1 := lt_of_le_of_ne (hx 2) h.2
    have hcross₁ : V (σ (x 0) * x 2) < 1 := by
      rw [map_mul, hσv]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' h0.le) h2
    have hcross₂ : V (σ (x 2) * x 0) < 1 := by
      rw [map_mul, hσv]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) h0
    obtain ⟨i, hi⟩ := hPrim
    fin_cases i
    · exact h.1 hi
    · have hMiddle : V (x 1) = 1 := hi
      have hnorm : V (σ (x 1) * x 1) < 1 := by
        rw [show σ (x 1) * x 1 = -(σ (x 0) * x 2 + σ (x 2) * x 0) by linear_combination hIso,
          Valuation.map_neg]
        exact lt_of_le_of_lt (Valuation.map_add V _ _) (max_lt_iff.mpr ⟨hcross₁, hcross₂⟩)
      rw [map_mul, hσv, hMiddle, one_mul] at hnorm
      exact (lt_irrefl 1) hnorm
    · exact h.2 hi
  rcases hEnds with h₀ | h₂
  · exact completeIsotropicFirstUnit hσσ hσv x hx h₀ hIso
  · let y (i : Fin 3) := x i.rev
    have hy : σ (y 0) * y 2 + σ (y 1) * y 1 + σ (y 2) * y 0 = 0 := by
      change σ (x 2) * x 0 + σ (x 1) * x 1 + σ (x 0) * x 2 = 0
      linear_combination hIso
    obtain ⟨u, hu, huC⟩ := completeIsotropicFirstUnit hσσ hσv y (fun i => hx i.rev) h₂ hy
    refine ⟨reverseUnitary * u, (KU σ 3).mul_mem (reverseUnitary_mem hσv) hu, ?_⟩
    funext i
    change (mat (reverseUnitary * u)) i 0 = x i
    rw [GlobalTheory.SatakeWeyl.mat_mul, reverseUnitary_mat, GlobalTheory.SatakeWeyl.antiJ_mul_apply]
    change (mat u).col 0 i.rev = _
    rw [huC]
    simp [y]

private theorem borColumnsIntegral (hσv : ∀ x, V (σ x) = V x) (b : GU σ 3) (hb : IsBorelU b)
    (h0 : ∀ i, mat b i 0 ∈ O) (h2 : ∀ i, mat b i 2 ∈ O) : b ∈ KU σ 3 := by
  let B := mat b
  have h10 : B 1 0 = 0 := hb 1 0 (by decide)
  have h20 : B 2 0 = 0 := hb 2 0 (by decide)
  have h21 : B 2 1 = 0 := hb 2 1 (by decide)
  have h0₂ : σ (B 0 0) * B 2 2 = 1 := by
    simpa [B, h10, h20, antiJ] using unitaryColumnPairing b 0 2
  have h11 : σ (B 1 1) * B 1 1 = 1 := by
    simpa [B, h21, antiJ] using unitaryColumnPairing b 1 1
  have h12 : σ (B 0 1) * B 2 2 + σ (B 1 1) * B 1 2 = 0 := by
    simpa [B, h21, antiJ] using unitaryColumnPairing b 1 2
  have hV : V (B 0 0) * V (B 2 2) = 1 := by
    simpa only [map_mul, map_one, hσv] using congrArg V h0₂
  have h22 : V (B 2 2) = 1 := le_antisymm (h2 2) (by
    rw [← hV]
    exact mul_le_of_le_one_left' (h0 0))
  have hσ11 : σ (B 1 1) ∈ O := by change V (σ (B 1 1)) ≤ 1; rw [hσv, unitValueOfNormOne hσv h11]
  have h01 : B 0 1 ∈ O := by
    change V (B 0 1) ≤ 1
    rw [← hσv (B 0 1)]
    change σ (B 0 1) ∈ O
    have hn := nonzeroOfUnitValue h22
    have h := show σ (B 0 1) = -(σ (B 1 1) * B 1 2) * (B 2 2)⁻¹ by
      field_simp [hn]
      linear_combination h12
    rw [h]
    exact mul_mem (neg_mem (mul_mem hσ11 (h2 1))) (invertIntegralOfUnitValue h22)
  apply (GlobalTheory.SatakeWeyl.mem_KU_iff hσv _).2
  intro i j
  fin_cases j
  · exact h0 i
  · fin_cases i
    · exact h01
    · change V (B 1 1) ≤ 1; rw [unitValueOfNormOne hσv h11]
    · change B 2 1 ∈ O; rw [h21]; exact zero_mem O
  · exact h2 i

private theorem normalizedLeftStep (hσv : ∀ x, V (σ x) = V x) {π : L} (hπ0 : π ≠ 0)
    (hσπ : σ π = π) (g : GU σ 3)
    (hScaled : ∀ i j, π * mat g i j ∈ O)
    (hCol : (mat g).col 0 = ![π⁻¹, 0, 0]) : (wittNeighborStep π hπ0 hσπ)⁻¹ * g ∈ KU σ 3 := by
  let B := mat g
  have h00 : B 0 0 = π⁻¹ := congrFun hCol 0
  have h10 : B 1 0 = 0 := congrFun hCol 1
  have h20 : B 2 0 = 0 := congrFun hCol 2
  have hRow (j : Fin 3) : B 2 j = π * J 0 j := by
    have h := unitaryColumnPairing g 0 j
    change σ (B 0 0) * B 2 j + σ (B 1 0) * B 1 j + σ (B 2 0) * B 0 j = J 0 j at h
    rw [h00, h10, h20, map_inv₀, hσπ, map_zero, zero_mul, zero_mul, add_zero, add_zero] at h
    simpa only [← mul_assoc, mul_inv_cancel₀ hπ0, one_mul] using congrArg (π * ·) h
  have h21 : B 2 1 = 0 := by simp [hRow, antiJ]
  have h22 : B 2 2 = π := by simp [hRow, antiJ]
  have h11 : σ (B 1 1) * B 1 1 = 1 := by
    have h := unitaryColumnPairing g 1 1
    change σ (B 0 1) * B 2 1 + σ (B 1 1) * B 1 1 + σ (B 2 1) * B 0 1 = J 1 1 at h
    simpa [h21, antiJ] using h
  have h12 : σ (B 0 1) * π + σ (B 1 1) * B 1 2 = 0 := by
    have h := unitaryColumnPairing g 1 2
    change σ (B 0 1) * B 2 2 + σ (B 1 1) * B 1 2 + σ (B 2 1) * B 0 2 = J 1 2 at h
    simpa [h21, h22, antiJ] using h
  have hV : V (B 1 1) = 1 := unitValueOfNormOne hσv h11
  have hσV : V (σ (B 1 1)) = 1 := (hσv _).trans hV
  have h12Int : B 1 2 ∈ O := by
    have hn := nonzeroOfUnitValue hσV
    have h := show B 1 2 = -(σ (B 1 1))⁻¹ * σ (π * B 0 1) by
      rw [map_mul, hσπ]
      field_simp [hn]
      linear_combination h12
    have hv : σ (π * B 0 1) ∈ O := by change V (σ _) ≤ 1; rw [hσv]; exact hScaled 0 1
    rw [h]
    exact mul_mem (neg_mem (invertIntegralOfUnitValue hσV)) hv
  apply (GlobalTheory.SatakeWeyl.mem_KU_iff hσv _).2
  intro i j
  rw [GlobalTheory.SatakeWeyl.mat_mul, stepInverse_mat, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i
  · simpa using hScaled 0 j
  · have hmid (j : Fin 3) : B 1 j ∈ O := by
      fin_cases j
      · change B 1 0 ∈ O; rw [h10]; exact zero_mem O
      · change V (B 1 1) ≤ 1; rw [hV]
      · exact h12Int
    simpa using hmid j
  · change (0 * B 0 j + 0 * B 1 j + π⁻¹ * B 2 j) ∈ O
    rw [zero_mul, zero_mul, zero_add, zero_add, hRow, ← mul_assoc, inv_mul_cancel₀ hπ0, one_mul]
    rw [antiJ]
    split_ifs <;> simp only [zero_mem, one_mem]

private theorem factorWithFirstColumnPole (hσσ : ∀ x, σ (σ x) = x) (hσv : ∀ x, V (σ x) = V x)
    {π : L} (hπ0 : π ≠ 0) (hσπ : σ π = π) (hπ : V π = WithZero.exp (-1 : ℤ))
    (g : GU σ 3) (hScaled : ∀ i j, π * mat g i j ∈ O) (hPole : ∃ i, mat g i 0 ∉ O) :
    ∃ u ∈ KU σ 3, ∃ k ∈ KU σ 3, g = u * wittNeighborStep π hπ0 hσπ * k := by
  let x : Fin 3 → L := π • (mat g).col 0
  have hx : ∀ i, x i ∈ O := fun i => hScaled i 0
  have hX : σ (x 0) * x 2 + σ (x 1) * x 1 + σ (x 2) * x 0 = 0 := by
    have h := unitaryColumnPairing g 0 0
    change σ (π * mat g 0 0) * (π * mat g 2 0) + σ (π * mat g 1 0) * (π * mat g 1 0) +
      σ (π * mat g 2 0) * (π * mat g 0 0) = 0
    simp only [map_mul, hσπ]
    simp [antiJ] at h
    linear_combination π ^ 2 * h
  obtain ⟨i, hi⟩ := hPole
  obtain ⟨u, hu, huc⟩ := completePrimitiveIsotropic hσσ hσv x hx
    ⟨i, scaledNonintegralHasUnitValue hπ hi (hScaled i 0)⟩ hX
  let g' := u⁻¹ * g
  have hg' : ∀ i j, π * mat g' i j ∈ O :=
    mul_isIntegral _ _ π ((GlobalTheory.SatakeWeyl.mem_KU_iff hσv _).1 ((KU σ 3).inv_mem hu)) hScaled
  have hgCol : (mat g).col 0 = π⁻¹ • (mat u).col 0 := by
    rw [huc]
    funext j
    change mat g j 0 = π⁻¹ * (π * mat g j 0)
    rw [← mul_assoc, inv_mul_cancel₀ hπ0, one_mul]
  have hCol : (mat g').col 0 = ![π⁻¹, 0, 0] := by
    change (mat (u⁻¹ * g)).col 0 = _
    rw [firstColumn_mul, hgCol, Matrix.mulVec_smul, ← firstColumn_mul, inv_mul_cancel,
      GlobalTheory.SatakeWeyl.mat_one]
    funext j
    fin_cases j <;> simp [Matrix.col]
  let k := (wittNeighborStep π hπ0 hσπ)⁻¹ * g'
  exact ⟨u, hu, k, normalizedLeftStep hσv hπ0 hσπ g' hg' hCol, by dsimp [k, g']; group⟩

/-- In Witt coordinates a nonintegral unitary matrix whose entries become
integral after multiplying by `π` belongs to the neighbor double coset. -/
theorem mem_wittNeighborDoubleCoset (hσσ : ∀ x, σ (σ x) = x) (hσv : ∀ x, V (σ x) = V x)
    {π : L} (hπ0 : π ≠ 0) (hσπ : σ π = π) (hπ : V π = WithZero.exp (-1 : ℤ))
    (g : GU σ 3) (hScaled : ∀ i j, π * mat g i j ∈ O) (hNot : g ∉ KU σ 3) :
    g ∈ DoubleCoset.doubleCoset (wittNeighborStep π hπ0 hσπ) (KU σ 3) (KU σ 3) := by
  obtain ⟨b, k, hb, hk, hg⟩ := unitaryIwasawaWithFullIntegralGroup σ hσσ hσv 3 g
  have hb' : b = g * k⁻¹ := by rw [hg, mul_assoc, mul_inv_cancel, mul_one]
  have hbI : ∀ i j, π * mat b i j ∈ O := by
    rw [hb']
    exact isIntegral_mul g k⁻¹ π hScaled ((GlobalTheory.SatakeWeyl.mem_KU_iff hσv _).1 ((KU σ 3).inv_mem hk))
  have hbNot : b ∉ KU σ 3 := fun h => hNot (hg ▸ (KU σ 3).mul_mem h hk)
  apply DoubleCoset.mem_doubleCoset.mpr
  by_cases h0 : ∀ i, mat b i 0 ∈ O
  · have h2 : ∃ i, mat b i 2 ∉ O := by
      by_contra! h
      exact hbNot (borColumnsIntegral hσv b hb h0 h)
    let w := reverseUnitary (σ := σ)
    have hw : w ∈ KU σ 3 := reverseUnitary_mem hσv
    have hWI : ∀ i j, π * mat (b * w) i j ∈ O :=
      isIntegral_mul b w π hbI ((GlobalTheory.SatakeWeyl.mem_KU_iff hσv _).1 hw)
    have hWP : ∃ i, mat (b * w) i 0 ∉ O := by
      obtain ⟨i, hi⟩ := h2
      refine ⟨i, ?_⟩
      simpa [w, GlobalTheory.SatakeWeyl.mat_mul, reverseUnitary_mat, Matrix.mul_apply,
        Fin.sum_univ_three, antiJ] using hi
    obtain ⟨u, hu, t, ht, he⟩ := factorWithFirstColumnPole hσσ hσv hπ0 hσπ hπ (b * w) hWI hWP
    have hB : b = u * wittNeighborStep π hπ0 hσπ * t * w⁻¹ := by rw [← he, mul_assoc, mul_inv_cancel, mul_one]
    exact ⟨u, hu, t * w⁻¹ * k, (KU σ 3).mul_mem ((KU σ 3).mul_mem ht ((KU σ 3).inv_mem hw)) hk,
      by rw [hg, hB]; simp only [mul_assoc]⟩
  · push_neg at h0
    obtain ⟨u, hu, t, ht, he⟩ := factorWithFirstColumnPole hσσ hσv hπ0 hσπ hπ b hbI h0
    exact ⟨u, hu, t * k, (KU σ 3).mul_mem ht hk, by rw [hg, he, mul_assoc]⟩

#print axioms wittNeighborStep_mat
#print axioms mem_wittNeighborDoubleCoset

end Witt

end

end K124.UnitaryNeighbors
