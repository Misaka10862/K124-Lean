import FiniteCuspNormBound
import GaussianModularGroupTables
import GaussianOddCharacters

namespace K124

open UpperHalfPlane ModularForm ModularGroup CongruenceSubgroup UpperTheory.V.Af
open scoped BigOperators MatrixGroups ModularForm

open private gaussianEightSMove gaussianEightTMove gaussianSixteenSMove gaussianSixteenTMove from GaussianModularGroupTables

noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private def eightS : Equiv.Perm (Fin 12) :=
  Equiv.ofBijective gaussianEightSMove (by decide)

private theorem eightSCoset (i : Fin 12) :
    gaussianEightCosets i * S * (gaussianEightCosets (eightS i))⁻¹ ∈ Gamma0 8 :=
  Gamma0_mem.mpr ((by decide : ∀ j : Fin 12,
    ((gaussianEightCosets j * S * (gaussianEightCosets (gaussianEightSMove j))⁻¹) 1 0 : ZMod 8) = 0) i)

private def eightT : Equiv.Perm (Fin 12) :=
  Equiv.ofBijective gaussianEightTMove (by decide)

private theorem eightTCoset (i : Fin 12) :
    gaussianEightCosets i * T * (gaussianEightCosets (eightT i))⁻¹ ∈ Gamma0 8 :=
  Gamma0_mem.mpr ((by decide : ∀ j : Fin 12,
    ((gaussianEightCosets j * T * (gaussianEightCosets (gaussianEightTMove j))⁻¹) 1 0 : ZMod 8) = 0) i)

private def sixteenS : Equiv.Perm (Fin 24) :=
  Equiv.ofBijective gaussianSixteenSMove (by decide)

private theorem sixteenSCoset (i : Fin 24) :
    gaussianSixteenCosets i * S * (gaussianSixteenCosets (sixteenS i))⁻¹ ∈ Gamma0 16 :=
  Gamma0_mem.mpr ((by decide : ∀ j : Fin 24,
    ((gaussianSixteenCosets j * S * (gaussianSixteenCosets (gaussianSixteenSMove j))⁻¹) 1 0 : ZMod 16) = 0) i)

private def sixteenT : Equiv.Perm (Fin 24) :=
  Equiv.ofBijective gaussianSixteenTMove (by decide)

private theorem sixteenTCoset (i : Fin 24) :
    gaussianSixteenCosets i * T * (gaussianSixteenCosets (sixteenT i))⁻¹ ∈ Gamma0 16 :=
  Gamma0_mem.mpr ((by decide : ∀ j : Fin 24,
    ((gaussianSixteenCosets j * T * (gaussianSixteenCosets (gaussianSixteenTMove j))⁻¹) 1 0 : ZMod 16) = 0) i)

private theorem gamma0EntryUnit {N : ℕ} {a : SL(2, ℤ)} (ha : a ∈ Gamma0 N) :
    IsUnit (a 1 1 : ZMod N) :=
  (Group.isUnit (⟨a, ha⟩ : Gamma0 N)).map (Gamma0Map N)

private theorem chiFourValueOnGamma0 {N : ℕ} (h : 4 ∣ N) (a : SL(2, ℤ)) (ha : a ∈ Gamma0 N) :
    gaussianChiFour h (a 1 1 : ZMod N) = (ZMod.χ₄ (a 1 1 : ZMod 4) : ℂ) := by
  obtain ⟨u, hu⟩ := gamma0EntryUnit ha
  rw [← hu, gaussianChiFour, DirichletCharacter.changeLevel_eq_cast_of_dvd]
  have he : ZMod.cast (u : ZMod N) = (a 1 1 : ZMod 4) := by
    rw [hu, ZMod.cast_intCast h]
  rw [he] <;> rfl

private theorem chiFourSquaredOnGamma0 {N : ℕ} (h : 4 ∣ N) (a : SL(2, ℤ)) (ha : a ∈ Gamma0 N) :
    gaussianChiFour h (a 1 1 : ZMod N) ^ (2 : ℕ) = 1 := by
  obtain ⟨u, hu⟩ := gamma0EntryUnit ha
  rw [← hu, gaussianChiFour, DirichletCharacter.changeLevel_eq_cast_of_dvd]
  have hCo : ZMod.cast (u : ZMod N) = (ZMod.unitsMap h u : ZMod 4) := by
    simp only [ZMod.unitsMap_val]
  rw [hCo, ← map_pow,
    (by decide : ∀ v : (ZMod 4)ˣ, (v : ZMod 4) ^ (2 : ℕ) = 1) (ZMod.unitsMap h u), map_one]

private theorem chiMinusEightSquaredOnGamma0 (a : SL(2, ℤ)) (ha : a ∈ Gamma0 8) :
    gaussianChiMinusEight (a 1 1 : ZMod 8) ^ (2 : ℕ) = 1 := by
  obtain ⟨u, hu⟩ := gamma0EntryUnit ha
  rw [← hu, ← map_pow, (by decide : ∀ v : (ZMod 8)ˣ, (v : ZMod 8) ^ (2 : ℕ) = 1) u, map_one]

private def widthC4 (i : Fin 12) : ℕ := gaussianEightWidths (gaussianEightCuspOfCoset i).1

private def widthC8 (i : Fin 12) : ℕ :=
  let c := (gaussianEightCuspOfCoset i).1
  if c.val < 2 then gaussianEightWidths c else 2 * gaussianEightWidths c

private def widthJplus (i : Fin 24) : ℕ := gaussianSixteenWidths (gaussianSixteenCuspOfCoset i).1

private theorem parabolicAtC4Coset (i : Fin 12) :
    let P := gaussianEightCosets i * T ^ (widthC4 i : ℤ) * (gaussianEightCosets i)⁻¹
    P ∈ Gamma0 8 ∧ (gaussianChiFour (by decide : 4 ∣ 8)) (P 1 1 : ZMod 8) = 1 := by
  let P (j : Fin 12) := gaussianEightCosets j * T ^ (widthC4 j : ℤ) * (gaussianEightCosets j)⁻¹
  have hΓ : P i ∈ Gamma0 8 :=
    Gamma0_mem.mpr ((by decide : ∀ j : Fin 12, (P j 1 0 : ZMod 8) = 0) i)
  refine ⟨hΓ, ?_⟩
  change (gaussianChiFour (by decide : 4 ∣ 8)) (P i 1 1 : ZMod 8) = 1
  rw [chiFourValueOnGamma0 _ _ hΓ,
    (by decide : ∀ j : Fin 12, ZMod.χ₄ (P j 1 1 : ZMod 4) = 1) i, Int.cast_one]

theorem gaussianC4EqZeroOfVanishing (f : CuspForm (Gamma1 8) 125)
    (hf : HasChar 125 (gaussianChiFour (by decide : 4 ∣ 8)) f)
    (hz : ∀ j < 123, (qExpansion 1 f).coeff j = 0) : f = 0 :=
  cuspEqZeroOfFiniteNormBound (by decide) gaussianEightCosets
    eightS eightT eightSCoset eightTCoset
    (0 : Fin 12) (by decide) widthC4 (fun i => 8 / widthC4 i)
    (by decide) (by decide) (by decide) f hf (chiFourSquaredOnGamma0 (by decide : 4 ∣ 8))
    parabolicAtC4Coset (by decide) hz

private theorem parabolicAtC8Coset (i : Fin 12) :
    let P := gaussianEightCosets i * T ^ (widthC8 i : ℤ) * (gaussianEightCosets i)⁻¹
    P ∈ Gamma0 8 ∧ gaussianChiMinusEight (P 1 1 : ZMod 8) = 1 := by
  let P (j : Fin 12) := gaussianEightCosets j * T ^ (widthC8 j : ℤ) * (gaussianEightCosets j)⁻¹
  have hΓ : P i ∈ Gamma0 8 :=
    Gamma0_mem.mpr ((by decide : ∀ j : Fin 12, (P j 1 0 : ZMod 8) = 0) i)
  refine ⟨hΓ, ?_⟩
  change (ZMod.χ₈' (P i 1 1 : ZMod 8) : ℂ) = 1
  rw [(by decide : ∀ j : Fin 12, ZMod.χ₈' (P j 1 1 : ZMod 8) = 1) i, Int.cast_one]

theorem gaussianC8EqZeroOfVanishing (f : CuspForm (Gamma1 8) 125)
    (hf : HasChar 125 gaussianChiMinusEight f)
    (hz : ∀ j < 124, (qExpansion 1 f).coeff j = 0) : f = 0 :=
  cuspEqZeroOfFiniteNormBound (by decide) gaussianEightCosets
    eightS eightT eightSCoset eightTCoset
    (0 : Fin 12) (by decide) widthC8 (fun i => 8 / widthC8 i)
    (by decide) (by decide) (by decide) f hf chiMinusEightSquaredOnGamma0
    parabolicAtC8Coset (by decide) hz

private theorem parabolicAtJplusCoset (i : Fin 24) :
    let P := gaussianSixteenCosets i * T ^ (widthJplus i : ℤ) * (gaussianSixteenCosets i)⁻¹
    P ∈ Gamma0 16 ∧ (gaussianChiFour (by decide : 4 ∣ 16)) (P 1 1 : ZMod 16) = 1 := by
  let P (j : Fin 24) := gaussianSixteenCosets j * T ^ (widthJplus j : ℤ) * (gaussianSixteenCosets j)⁻¹
  have hΓ : P i ∈ Gamma0 16 :=
    Gamma0_mem.mpr ((by decide : ∀ j : Fin 24, (P j 1 0 : ZMod 16) = 0) i)
  refine ⟨hΓ, ?_⟩
  change (gaussianChiFour (by decide : 4 ∣ 16)) (P i 1 1 : ZMod 16) = 1
  rw [chiFourValueOnGamma0 _ _ hΓ,
    (by decide : ∀ j : Fin 24, ZMod.χ₄ (P j 1 1 : ZMod 4) = 1) i, Int.cast_one]

theorem gaussianJplusEqZeroOfVanishing (f : CuspForm (Gamma1 16) 63)
    (hf : HasChar 63 (gaussianChiFour (by decide : 4 ∣ 16)) f)
    (hz : ∀ j < 122, (qExpansion 1 f).coeff j = 0) : f = 0 :=
  cuspEqZeroOfFiniteNormBound (by decide) gaussianSixteenCosets
    sixteenS sixteenT sixteenSCoset sixteenTCoset
    (0 : Fin 24) (by decide) widthJplus (fun i => 16 / widthJplus i)
    (by decide) (by decide) (by decide) f hf (chiFourSquaredOnGamma0 (by decide : 4 ∣ 16))
    parabolicAtJplusCoset (by decide) hz

#print axioms gaussianC4EqZeroOfVanishing
#print axioms gaussianC8EqZeroOfVanishing
#print axioms gaussianJplusEqZeroOfVanishing

end

end K124
