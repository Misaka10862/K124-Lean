import Mathlib.Tactic

namespace K124

/-- Index a weak composition of a degree into three coordinates by its
first two coordinates. The third coordinate is determined by the sum. -/
private def compositionsOfDegree (m : ℕ) : List (ℕ × ℕ) :=
  (List.range (m + 1)).flatMap fun a =>
    (List.range (m + 1 - a)).map fun b => (a, b)

private def lexLE (a b : ℕ × ℕ) : Bool :=
  decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))

private def fixedByExchange (a b c : ℕ × ℕ) : Bool :=
  let x := a.swap
  let y := b.swap
  let z := c.swap
  decide ((x = a ∧ y = b ∧ z = c) ∨ (x = a ∧ y = c ∧ z = b) ∨
    (x = b ∧ y = a ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨
    (x = c ∧ y = a ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a))

/-- Count sorted triples of exponent pairs of bidegree `(m,m)` with
coordinate differences divisible by `r`. The second component counts
the sorted triples fixed by exchanging the two exponent vectors. -/
def unitaryOrbitCounts (r m : ℕ) : ℕ × ℕ :=
  let indices := compositionsOfDegree m
  indices.foldl (fun counts p =>
    indices.foldl (fun counts q =>
      let a := (p.1, q.1)
      let b := (p.2, q.2)
      let c := (m - p.1 - p.2, m - q.1 - q.2)
      if a.1 % r == a.2 % r && b.1 % r == b.2 % r && c.1 % r == c.2 % r &&
          lexLE a b && lexLE b c then
        (counts.1 + 1, if fixedByExchange a b c then counts.2 + 1 else counts.2)
      else counts) counts) (0, 0)

theorem eisensteinOrbits61 : unitaryOrbitCounts 6 61 = (17896, 486) := by native_decide
theorem eisensteinOrbits60 : unitaryOrbitCounts 6 60 = (16786, 476) := by native_decide
theorem gaussianOrbits61 : unitaryOrbitCounts 4 61 = (40006, 566) := by native_decide
theorem gaussianOrbits60 : unitaryOrbitCounts 4 60 = (37516, 556) := by native_decide

private def negativeOrbitCount (p : ℕ × ℕ) : ℕ := (p.1 - p.2) / 2

theorem eisensteinOrbitDimensionDifference :
    negativeOrbitCount (unitaryOrbitCounts 6 61) - negativeOrbitCount (unitaryOrbitCounts 6 60) = 550 := by
  rw [eisensteinOrbits61, eisensteinOrbits60]
  decide

theorem gaussianOrbitDimensionDifference :
    negativeOrbitCount (unitaryOrbitCounts 4 61) - negativeOrbitCount (unitaryOrbitCounts 4 60) = 1240 := by
  rw [gaussianOrbits61, gaussianOrbits60]
  decide

#print axioms eisensteinOrbitDimensionDifference
#print axioms gaussianOrbitDimensionDifference

end K124
