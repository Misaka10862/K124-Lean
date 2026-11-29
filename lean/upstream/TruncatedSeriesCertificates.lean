import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Push

namespace K124

def seriesEntry (a : Array ℤ) (n : ℕ) : ℤ := a[n]?.getD 0

theorem seriesEntryOfFn {N : ℕ} (f : Fin N → ℤ) (n : ℕ) (hn : n < N) :
    seriesEntry (Array.ofFn f) n = f ⟨n, hn⟩ := by
  simp [seriesEntry, hn]

/-- Only coefficients through N are stored. Out-of-range entries are zero. -/
def seriesProduct (N : ℕ) (a b : Array ℤ) : Array ℤ :=
  Array.ofFn fun n : Fin (N + 1) =>
    ∑ i ∈ Finset.range (n.val + 1), seriesEntry a i * seriesEntry b (n.val - i)

def seriesOne (N : ℕ) : Array ℤ :=
  Array.ofFn fun n : Fin (N + 1) => if n.val = 0 then 1 else 0

def seriesX (N : ℕ) : Array ℤ :=
  Array.ofFn fun n : Fin (N + 1) => if n.val = 1 then 1 else 0

def seriesPower (N : ℕ) (a : Array ℤ) : ℕ → Array ℤ
  | 0 => seriesOne N
  | n + 1 => seriesProduct N (seriesPower N a n) a

def RepresentsSeries (N : ℕ) (a : Array ℤ) (f : PowerSeries ℂ) : Prop :=
  ∀ n ≤ N, (seriesEntry a n : ℂ) = f.coeff n

theorem seriesOneRepresents (N : ℕ) : RepresentsSeries N (seriesOne N) 1 := by
  intro n hn
  rw [seriesOne, seriesEntryOfFn _ _ (Nat.lt_succ_of_le hn)]
  by_cases h : n = 0 <;> simp [h, PowerSeries.coeff_one]

theorem seriesXRepresents (N : ℕ) : RepresentsSeries N (seriesX N) PowerSeries.X := by
  intro n hn
  rw [seriesX, seriesEntryOfFn _ _ (Nat.lt_succ_of_le hn)]
  by_cases h : n = 1 <;> simp [h, PowerSeries.coeff_X]

theorem seriesProductRepresents {N : ℕ} {a b : Array ℤ} {f g : PowerSeries ℂ}
    (ha : RepresentsSeries N a f) (hb : RepresentsSeries N b g) :
    RepresentsSeries N (seriesProduct N a b) (f * g) := by
  intro n hn
  rw [seriesProduct, seriesEntryOfFn _ _ (Nat.lt_succ_of_le hn), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Nat.succ_eq_add_one, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by simpa using Finset.mem_range.mp hi
  rw [Int.cast_mul, ha _ (hi'.trans hn), hb _ ((Nat.sub_le n i).trans hn)]

theorem seriesPowerRepresents {N : ℕ} {a : Array ℤ} {f : PowerSeries ℂ}
    (ha : RepresentsSeries N a f) (n : ℕ) : RepresentsSeries N (seriesPower N a n) (f ^ n) := by
  induction n with
  | zero => exact seriesOneRepresents N
  | succ n ih =>
    rw [seriesPower, pow_succ]
    exact seriesProductRepresents ih ha

theorem powerSeriesCoefficientsCancelUnit {N : ℕ} {f g d : PowerSeries ℂ}
    (hd : d.coeff 0 ≠ 0) (h : ∀ n ≤ N, (f * d).coeff n = (g * d).coeff n) :
    ∀ n ≤ N, f.coeff n = g.coeff n := by
  have hD : d.order = 0 := le_antisymm (PowerSeries.order_le 0 hd) zero_le
  have hOrd : (↑(N + 1 : ℕ) : ℕ∞) ≤ ((f - g) * d).order := by
    apply PowerSeries.nat_le_order
    intro i hi
    rw [sub_mul, map_sub, h i (by omega), sub_self]
  rw [PowerSeries.order_mul, hD, add_zero] at hOrd
  intro n hn
  have hLt : (n : ℕ∞) < (↑(N + 1 : ℕ) : ℕ∞) := ENat.natCast_lt_natCast.mpr (by omega)
  have hZ := PowerSeries.coeff_of_lt_order n (hLt.trans_le hOrd)
  rwa [map_sub, sub_eq_zero] at hZ

#print axioms seriesProductRepresents
#print axioms powerSeriesCoefficientsCancelUnit

end K124
