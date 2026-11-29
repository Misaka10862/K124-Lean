import UnitaryOrbitCounts
import Mathlib.Data.List.Nodup

/-! Relate the existing compiled orbit counts to lists of sorted orbit codes. -/

namespace K124

/-- The first two exponents in each block determine the third. -/
abbrev OrbitCode := (ℕ × ℕ) × (ℕ × ℕ)

private def weakCompositions (m : ℕ) : List (ℕ × ℕ) :=
  (List.range (m + 1)).flatMap fun a => (List.range (m + 1 - a)).map fun b => (a, b)

private theorem mem_weakCompositions (m : ℕ) (p : ℕ × ℕ) :
    p ∈ weakCompositions m ↔ p.1 + p.2 ≤ m := by
  rcases p with ⟨a, b⟩
  change (a, b) ∈ weakCompositions m ↔ a + b ≤ m
  constructor
  · intro h
    obtain ⟨a', ha, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b', hb, he⟩ := List.mem_map.mp h
    cases he
    have ha' := List.mem_range.mp ha
    have hb' := List.mem_range.mp hb
    omega
  · intro h
    exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨b, List.mem_range.mpr (by omega), rfl⟩⟩

private theorem weakCompositions_nodup (m : ℕ) : (weakCompositions m).Nodup := by
  unfold weakCompositions
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro a _
    have hinj : Function.Injective (fun b : ℕ => (a, b)) := by
      intro b c h
      exact congrArg Prod.snd h
    exact List.Nodup.map hinj List.nodup_range
  refine List.nodup_range.imp ?_
  intro a b hab
  apply List.disjoint_left.mpr
  intro z hza hzb
  obtain ⟨_, _, ha⟩ := List.mem_map.mp hza
  obtain ⟨_, _, hb⟩ := List.mem_map.mp hzb
  exact hab (congrArg Prod.fst (ha.trans hb.symm))

/-- The bounded, lexicographically ordered triples used by the certificate. -/
def orbitCodeAccepted (r m : ℕ) (p : OrbitCode) : Bool :=
  let a := (p.1.1, p.2.1)
  let b := (p.1.2, p.2.2)
  let c := (m - p.1.1 - p.1.2, m - p.2.1 - p.2.2)
  let leLex (x y : ℕ × ℕ) := decide (x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2))
  a.1 % r == a.2 % r && b.1 % r == b.2 % r && c.1 % r == c.2 % r && leLex a b && leLex b c

/-- The code passes the exchange-fixed test in the compiled computation. -/
def orbitCodeExchangeFixed (m : ℕ) (p : OrbitCode) : Bool :=
  let a := (p.1.1, p.2.1)
  let b := (p.1.2, p.2.2)
  let c := (m - p.1.1 - p.1.2, m - p.2.1 - p.2.2)
  let x := a.swap
  let y := b.swap
  let z := c.swap
  decide ((x = a ∧ y = b ∧ z = c) ∨ (x = a ∧ y = c ∧ z = b) ∨
    (x = b ∧ y = a ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨
    (x = c ∧ y = a ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a))

private def codePairs (m : ℕ) : List OrbitCode :=
  (weakCompositions m).product (weakCompositions m)

/-- The distinct row codes counted by the certificate. -/
def acceptedOrbitCodes (r m : ℕ) : List OrbitCode :=
  (codePairs m).filter (orbitCodeAccepted r m)

theorem acceptedOrbitCodes_nodup (r m : ℕ) : (acceptedOrbitCodes r m).Nodup :=
  ((weakCompositions_nodup m).product (weakCompositions_nodup m)).filter _

theorem mem_acceptedOrbitCodes (r m : ℕ) (p : OrbitCode) :
    p ∈ acceptedOrbitCodes r m ↔
      p.1.1 + p.1.2 ≤ m ∧ p.2.1 + p.2.2 ≤ m ∧ orbitCodeAccepted r m p = true := by
  rcases p with ⟨p, q⟩
  simp [acceptedOrbitCodes, codePairs, mem_weakCompositions, and_assoc]

private def countAccepted {α : Type*} (ok fixed : α → Bool) (tally : ℕ × ℕ) (p : α) : ℕ × ℕ :=
  if ok p then (tally.1 + 1, if fixed p then tally.2 + 1 else tally.2) else tally

private theorem foldCountAccepted {α : Type*} (ok fixed : α → Bool)
    (codes : List α) (start : ℕ × ℕ) :
    codes.foldl (countAccepted ok fixed) start =
      (start.1 + (codes.filter ok).length,
        start.2 + ((codes.filter ok).filter fixed).length) := by
  induction codes generalizing start with
  | nil => cases start <;> simp
  | cons p codes ih =>
    rw [List.foldl_cons, ih]
    cases ho : ok p <;> cases hf : fixed p <;>
      simp [countAccepted, List.filter_cons, ho, hf, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- The executable certificate fold computes the two list cardinalities. -/
theorem unitaryOrbitCounts_eq_code_lengths (r m : ℕ) :
    unitaryOrbitCounts r m = ((acceptedOrbitCodes r m).length,
      ((acceptedOrbitCodes r m).filter (orbitCodeExchangeFixed m)).length) := by
  let scan := countAccepted (orbitCodeAccepted r m) (orbitCodeExchangeFixed m)
  have h : unitaryOrbitCounts r m = (codePairs m).foldl scan (0, 0) := by
    unfold codePairs List.product
    simp only [List.foldl_flatMap, List.foldl_map] <;> rfl
  dsimp only [scan] at h
  rw [h, foldCountAccepted]
  simp only [zero_add, acceptedOrbitCodes]

#print axioms acceptedOrbitCodes_nodup
#print axioms mem_acceptedOrbitCodes
#print axioms unitaryOrbitCounts_eq_code_lengths

end K124
