import EtaFourierOfActualProducts
import Mathlib.NumberTheory.ModularForms.Cusps

namespace K124

open UpperHalfPlane CongruenceSubgroup
open scoped BigOperators ModularForm

theorem one_mem_Gamma1_periods (N : ℕ) :
    (1 : ℝ) ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp

def etaExponentArray {s : ℕ} (precision : ℕ) (δ p : Fin s → ℕ) : Array ℤ :=
  etaFactorArray precision (List.ofFn fun i => (δ i, p i))

def integerFourierColumn {d : ℕ} (precision : ℕ) (basis : ℕ → Fin d → ℤ) (j : Fin d) : Array ℤ :=
  Array.ofFn fun i : Fin (precision + 1) => basis i.val j

/-- Check a tabulated Fourier basis against actual eta products by checking
the full convolution in the first column and along the fixed recurrence. -/
theorem actualEtaFourierRowsOfCheckedProducts {N k d s precision : ℕ} [NeZero N]
    (forms : Fin d → CuspForm (Gamma1 N) (k : ℤ)) (hd : 0 < d)
    (basis : ℕ → Fin d → ℤ)
    (δ p₀ d₀ p₁ d₁ : Fin s → ℕ) (r : ℕ → Fin s → ℤ)
    (hδ : ∀ i, 0 < δ i)
    (hForm : ∀ j : Fin d, (forms j : ℍ → ℂ) = dilatedEtaProduct (fun i => (δ i : ℤ)) (r j.val))
    (hFreq : ∀ j, (∑ i, (δ i : ℤ) * r j i) = 24 * ((j : ℤ) + 1))
    (hStart : ∀ i, r 0 i = (p₀ i : ℤ) - (d₀ i : ℤ))
    (hShift : ∀ j i, r (j + 1) i = r j i + (p₁ i : ℤ) - (d₁ i : ℤ))
    (hCheckInitial :
      seriesProduct precision (integerFourierColumn precision basis ⟨0, hd⟩)
        (etaExponentArray precision δ d₀) =
      seriesProduct precision (seriesX precision) (etaExponentArray precision δ p₀))
    (hCheckStep : ∀ j : Fin d, ∀ hj : j.val + 1 < d,
      seriesProduct precision (integerFourierColumn precision basis ⟨j.val + 1, hj⟩)
        (etaExponentArray precision δ d₁) =
      seriesProduct precision (seriesX precision)
        (seriesProduct precision (integerFourierColumn precision basis j) (etaExponentArray precision δ p₁))) :
    ∀ n ≤ precision, ∀ j, (qExpansion 1 (forms j)).coeff n = (basis n j : ℂ) := by
  let factors (p : Fin s → ℕ) := List.ofFn fun i => (δ i, p i)
  have hmem (p : Fin s → ℕ) : ∀ f ∈ factors p, 0 < f.1 := by
    intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact hδ i
  let cols (j : ℕ) := if hj : j < d then integerFourierColumn precision basis ⟨j, hj⟩ else #[]
  let Q (j : ℕ) := if hj : j < d then qExpansion 1 (forms ⟨j, hj⟩) else 0
  have hRec₀ : Q 0 * etaFactorSeries (factors d₀) = PowerSeries.X * etaFactorSeries (factors p₀) := by
    let f : ModularForm (Gamma1 N) 0 := 1
    let g := forms ⟨0, hd⟩
    have hf : (f : ℍ → ℂ) = dilatedEtaProduct (fun i => (δ i : ℤ)) (0 : Fin s → ℤ) := by
      ext z : 1
      change (1 : ℂ) = _
      simp [dilatedEtaProduct]
    have hfQ : qExpansion 1 f = 1 := qExpansion_one 1
    have h := qExpansionEtaProductStep δ p₀ d₀ (0 : Fin s → ℤ) (r 0) hδ
      (by simpa only [Pi.zero_apply, zero_add] using hStart)
      (by simp [hFreq]) hf (hForm ⟨0, hd⟩)
      (ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_mem_Gamma1_periods N))
      (ModularFormClass.analyticAt_cuspFunction_zero g one_pos (one_mem_Gamma1_periods N))
      (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_Gamma1_periods N))
      (SlashInvariantFormClass.periodic_comp_ofComplex g (one_mem_Gamma1_periods N))
      (CuspFormClass.cuspFunction_apply_zero g one_pos (one_mem_Gamma1_periods N))
    rw [etaFactorSeriesOfFn, etaFactorSeriesOfFn]
    simpa only [Q, dif_pos hd, hfQ, one_mul] using h
  have hRec (j : ℕ) (hj : j + 1 < d) :
      Q (j + 1) * etaFactorSeries (factors d₁) =
        PowerSeries.X * (Q j * etaFactorSeries (factors p₁)) := by
    have hj' : j < d := by omega
    let f := forms ⟨j, hj'⟩
    let g := forms ⟨j + 1, hj⟩
    have h := qExpansionEtaProductStep δ p₁ d₁ (r j) (r (j + 1)) hδ (hShift j)
      (by rw [hFreq, hFreq, Nat.cast_add, Nat.cast_one]; ring)
      (hForm ⟨j, hj'⟩) (hForm ⟨j + 1, hj⟩)
      (ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_mem_Gamma1_periods N))
      (ModularFormClass.analyticAt_cuspFunction_zero g one_pos (one_mem_Gamma1_periods N))
      (SlashInvariantFormClass.periodic_comp_ofComplex f (one_mem_Gamma1_periods N))
      (SlashInvariantFormClass.periodic_comp_ofComplex g (one_mem_Gamma1_periods N))
      (CuspFormClass.cuspFunction_apply_zero g one_pos (one_mem_Gamma1_periods N))
    rw [etaFactorSeriesOfFn, etaFactorSeriesOfFn]
    simpa only [Q, dif_pos hj, dif_pos hj'] using h
  have hFirst (i : Fin (precision + 1)) :
      seriesEntry (seriesProduct precision (cols 0) (etaExponentArray precision δ d₀)) i.val =
        seriesEntry (seriesProduct precision (seriesX precision) (etaExponentArray precision δ p₀)) i.val :=
    congrArg (fun a => seriesEntry a i.val) (by simpa [cols, hd] using hCheckInitial)
  have hNext j (hj : j + 1 < d) (i : Fin (precision + 1)) :
      seriesEntry (seriesProduct precision (cols (j + 1)) (etaExponentArray precision δ d₁)) i.val =
        seriesEntry (seriesProduct precision (seriesX precision)
          (seriesProduct precision (cols j) (etaExponentArray precision δ p₁))) i.val := by
    have hj' : j < d := by omega
    simpa only [cols, dif_pos hj, dif_pos hj'] using
      congrArg (fun a => seriesEntry a i.val) (hCheckStep ⟨j, hj'⟩ hj)
  have hAll := representsEtaFourierColumns cols Q
    (etaFactorArrayRepresents precision _ (hmem d₀)) (etaFactorArrayRepresents precision _ (hmem p₀))
    (etaFactorArrayRepresents precision _ (hmem d₁)) (etaFactorArrayRepresents precision _ (hmem p₁))
    (by rw [etaFactorSeriesConstant (hmem d₀)]; exact one_ne_zero)
    (by rw [etaFactorSeriesConstant (hmem d₁)]; exact one_ne_zero)
    hRec₀ hRec hFirst hNext
  intro n hn j
  have h := hAll j.val j.isLt n hn
  rw [show cols j.val = integerFourierColumn precision basis j by simp [cols, j.isLt],
    show Q j.val = qExpansion 1 (forms j) by simp [Q, j.isLt],
    integerFourierColumn, seriesEntryOfFn _ _ (Nat.lt_succ_of_le hn)] at h
  exact h.symm

#print axioms actualEtaFourierRowsOfCheckedProducts

end K124
