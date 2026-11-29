import EtaSeriesFiniteCertificates

namespace K124

/-- Use binary exponentiation for a truncated coefficient array. -/
def seriesPowerByHalves (N : ℕ) (a : Array ℤ) (n : ℕ) : Array ℤ :=
  if h : n = 0 then seriesOne N else
    let half := seriesPowerByHalves N a (n / 2)
    let square := seriesProduct N half half
    if n % 2 = 0 then square else seriesProduct N square a
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem seriesPowerByHalvesRepresents {N : ℕ} {a : Array ℤ} {f : PowerSeries ℂ}
    (ha : RepresentsSeries N a f) (n : ℕ) :
    RepresentsSeries N (seriesPowerByHalves N a n) (f ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 0
    · subst n
      rw [seriesPowerByHalves, dif_pos rfl, pow_zero]
      exact seriesOneRepresents N
    · have hd := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
      have hsq := seriesProductRepresents hd hd
      rw [seriesPowerByHalves, dif_neg hn]
      dsimp only
      by_cases hEven : n % 2 = 0
      · rw [if_pos hEven]
        have hpow : f ^ (n / 2) * f ^ (n / 2) = f ^ n := by
          rw [← pow_add, show n / 2 + n / 2 = n by omega]
        exact hpow ▸ hsq
      · rw [if_neg hEven]
        have hpow : f ^ (n / 2) * f ^ (n / 2) * f = f ^ n := by
          rw [← pow_add, ← pow_succ, show n / 2 + n / 2 + 1 = n by omega]
        exact hpow ▸ seriesProductRepresents hsq ha

/-- A list of pairs `(δ, r)` denotes the product of the unit Euler
factors at `q^δ` raised to nonnegative powers `r`. -/
def etaFactorArray (N : ℕ) : List (ℕ × ℕ) → Array ℤ
  | [] => seriesOne N
  | (δ, r) :: fs => seriesProduct N
      (seriesPowerByHalves N (etaEulerPartialArray N δ N) r) (etaFactorArray N fs)

noncomputable def etaFactorSeries : List (ℕ × ℕ) → PowerSeries ℂ
  | [] => 1
  | (δ, r) :: fs => etaEulerTaylor δ ^ r * etaFactorSeries fs

theorem etaFactorArrayRepresents (N : ℕ) (factors : List (ℕ × ℕ))
    (h : ∀ f ∈ factors, 0 < f.1) :
    RepresentsSeries N (etaFactorArray N factors) (etaFactorSeries factors) := by
  induction factors with
  | nil => exact seriesOneRepresents N
  | cons f fs ih =>
    obtain ⟨δ, r⟩ := f
    have hδ := h (δ, r) (List.mem_cons_self ..)
    exact seriesProductRepresents (seriesPowerByHalvesRepresents (etaEulerArrayRepresents N δ hδ) r)
      (ih fun f hf => h f (List.mem_cons_of_mem _ hf))

/-- A unit denominator and a checked truncated product determine all
stored coefficients of a quotient uniquely. -/
theorem representsSeriesOfCheckedProduct {N : ℕ} {a den num : Array ℤ}
    {f df nf : PowerSeries ℂ} (hD : RepresentsSeries N den df) (hN : RepresentsSeries N num nf)
    (hunit : df.coeff 0 ≠ 0) (hidentity : f * df = nf)
    (hcheck : ∀ n : Fin (N + 1),
      seriesEntry (seriesProduct N a den) n.val = seriesEntry num n.val) :
    RepresentsSeries N a f := by
  have hL := seriesProductRepresents (arrayFormalSeriesRepresents N a) hD
  intro n hn
  rw [arrayFormalSeriesRepresents N a n hn]
  refine powerSeriesCoefficientsCancelUnit hunit ?_ n hn
  intro m hm
  rw [← hL m hm, hidentity, ← hN m hm]
  exact congrArg (fun x : ℤ => (x : ℂ)) (hcheck ⟨m, Nat.lt_succ_of_le hm⟩)

/-- Check a Fourier table by one initial eta quotient and the fixed eta
quotient between consecutive columns. Both checks use full convolution
through the precision required by the Hecke matrix. -/
theorem representsEtaFourierColumns {N d : ℕ} (cols : ℕ → Array ℤ)
    (forms : ℕ → PowerSeries ℂ) {den₀ num₀ den₁ num₁ : Array ℤ}
    {D₀ U₀ D₁ U₁ : PowerSeries ℂ}
    (hD₀ : RepresentsSeries N den₀ D₀) (hU₀ : RepresentsSeries N num₀ U₀)
    (hD₁ : RepresentsSeries N den₁ D₁) (hU₁ : RepresentsSeries N num₁ U₁)
    (hD₀unit : D₀.coeff 0 ≠ 0) (hD₁unit : D₁.coeff 0 ≠ 0)
    (hInitial : forms 0 * D₀ = PowerSeries.X * U₀)
    (hStep : ∀ j, j + 1 < d → forms (j + 1) * D₁ = PowerSeries.X * (forms j * U₁))
    (hCheckInitial : ∀ i : Fin (N + 1),
      seriesEntry (seriesProduct N (cols 0) den₀) i.val =
        seriesEntry (seriesProduct N (seriesX N) num₀) i.val)
    (hCheckStep : ∀ j, j + 1 < d → ∀ i : Fin (N + 1),
      seriesEntry (seriesProduct N (cols (j + 1)) den₁) i.val =
        seriesEntry (seriesProduct N (seriesX N) (seriesProduct N (cols j) num₁)) i.val) :
    ∀ j < d, RepresentsSeries N (cols j) (forms j) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact representsSeriesOfCheckedProduct hD₀ (seriesProductRepresents (seriesXRepresents N) hU₀)
      hD₀unit hInitial hCheckInitial
  | succ j ih =>
    intro hj
    have hPrev := ih (Nat.lt_of_succ_lt hj)
    have hNum := seriesProductRepresents (seriesXRepresents N) (seriesProductRepresents hPrev hU₁)
    exact representsSeriesOfCheckedProduct hD₁ hNum hD₁unit (hStep j hj) (hCheckStep j hj)

#print axioms seriesPowerByHalvesRepresents
#print axioms etaFactorArrayRepresents
#print axioms representsEtaFourierColumns

end K124
