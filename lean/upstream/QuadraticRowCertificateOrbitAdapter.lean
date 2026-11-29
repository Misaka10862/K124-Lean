import QuadraticNeighborRowCertificate

/-!
# QuadraticRowCertificateOrbitAdapter

Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Status: NOT COMPILED. No Lean executable, installer, or computation tactic was
run in preparing this source. This module and its two previously supplied
local dependencies require actual elaboration and kernel checking together.

Put this file, `QuadraticNeighborRowCertificate.lean`, and
`QuadraticOrbitTraceRows.lean` on the same Lean module search path.

Input:
* `reps : Array (OrbitRecord b)`;
* `k : Fin reps.size ≃ (Fixed ⊕ Paired)`;
* `e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor`;
* `hw : ∀ j, reps[j].weight = orbitSize (k j)` (weights 1 and 2).
  `weights_of_labels` accepts the two separate weight conditions instead.

`enumeration k e hw` constructs BOTH fields `fiber` and `all` of the OLD
`OrbitEnumeration`, rather than assuming them. Its construction has explicit
inverse maps throughout: no choice of an inverse from bijectivity is used.
The branch casts in `fiber` and `all` are inverses and cancel in `point_formula`.
The selected representative is the old `selectedRepresentative e (k j)`.

`orbitValues_of_conjugation` constructs all FOUR fields of the OLD
`OrbitValues` using index conjugation, value conjugation and selected-value
agreement. Neither the desired point formulas nor self-conjugacy of fixed
values is an extra input. No equality of representative matrices is required.
In particular, same-coset invariance can be used externally to establish the
selected-value equation. Merely being in the same coset does not prove value
invariance without a separate invariance theorem.

Only the fixed-index equations and the pair-zero-to-pair-one equations for
`conjIndex` are needed. Its square being the identity on EVERY index is not
assumed or concluded. The input covers all neighbors via the equivalence `e`.
The two finite slots remain ordered: slot 0 is selected, slot 1 is conjugate.

`computeRow_of_conjugation` returns BOTH the algebra-valued doubled full-table
identity and its integer-real-coordinate identity. Existing half-open block
checkers and `archived_matrix_eq_of_blocks` are unchanged. The latter uses the
second conclusion, with comparison `weighted trace = 2 * archived entry`.

Public API audit at the fixed Mathlib commit:
* Mathlib/Logic/Equiv/Defs.lean: `Equiv.cast` (lines 208-212),
  `Equiv.sigmaCongrRight` (lines 572-576), `Equiv.sigmaCongrLeft`
  (lines 634-639), `Equiv.trans`, `apply_symm_apply`.
* Mathlib/Data/Fin/Basic.lean and Lean's Fin API: `Fin.elim0`.
* No additional Mathlib import beyond the old row module is needed.
Pinned source:
https://raw.githubusercontent.com/leanprover-community/mathlib4/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Logic/Equiv/Defs.lean

Local dependency interfaces checked against the delivered files:
* QuadraticNeighborRowCertificate.lean: OrbitEnumeration, point, OrbitValues
  (lines 318-357); the two computeRow full-table theorems (lines 463-495).
* QuadraticOrbitTraceRows.lean: selectedRepresentative and orbitSize
  (lines 356-363). Value conjugation is proved directly below, so the adapter
  needs no Fintype instances for Fixed or Paired; summation needs only Neighbor.
-/

open scoped BigOperators
open QuadraticOrbitTraceRows QuadraticNeighborRowCertificate

namespace QuadraticRowCertificateOrbitAdapter

variable {b : ℤ} {reps : Array (OrbitRecord b)}
variable {Fixed Paired Neighbor : Type*}

/-! ## 1. Explicit one-point/two-point fibers -/

def singleCount : Fixed ⊕ Paired → ℕ
  | .inl _ => 1
  | .inr _ => 0

def pairCount : Fixed ⊕ Paired → ℕ
  | .inl _ => 0
  | .inr _ => 1

private def oneFiber : (Fin 1 ⊕ (Fin 0 × Fin 2)) ≃ Fin 1 where
  toFun := Sum.elim id (fun p => Fin.elim0 p.1)
  invFun := Sum.inl
  left_inv := by
    rintro (s | ⟨p, t⟩)
    · rfl
    · exact Fin.elim0 p
  right_inv := by intro s; rfl

private def twoFiber : (Fin 0 ⊕ (Fin 1 × Fin 2)) ≃ Fin 2 where
  toFun := Sum.elim (fun s => Fin.elim0 s) Prod.snd
  invFun := fun t => Sum.inr (0, t)
  left_inv := by
    rintro (s | ⟨p, t⟩)
    · exact Fin.elim0 s
    · have hp : p = (0 : Fin 1) := Subsingleton.elim _ _
      subst p
      rfl
  right_inv := by intro t; rfl

/-- Ordered named slots to the standard finite interval of size one or two. -/
def labelFiber : ∀ l : Fixed ⊕ Paired,
    (Fin (singleCount l) ⊕ (Fin (pairCount l) × Fin 2)) ≃ Fin (orbitSize l)
  | .inl _ => oneFiber
  | .inr _ => twoFiber

/-- Flatten the label-indexed standard intervals, with an explicit inverse. -/
def labelSlots : (Σ l : Fixed ⊕ Paired, Fin (orbitSize l)) ≃
    Fixed ⊕ (Paired × Fin 2) where
  toFun
    | ⟨.inl s, _⟩ => .inl s
    | ⟨.inr p, t⟩ => .inr (p, t)
  invFun
    | .inl s => ⟨.inl s, (0 : Fin 1)⟩
    | .inr (p, t) => ⟨.inr p, t⟩
  left_inv := by
    rintro ⟨s | p, t⟩
    · have ht : t = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) t 0
      subst t
      rfl
    · rfl
  right_inv := by rintro (s | ⟨p, t⟩) <;> rfl

/-- A selected slot is the singleton, or slot zero of the unique pair. -/
def firstSlot : ∀ l : Fixed ⊕ Paired,
    Fin (singleCount l) ⊕ (Fin (pairCount l) × Fin 2)
  | .inl _ => .inl (0 : Fin 1)
  | .inr _ => .inr ((0 : Fin 1), 0)

/-- Turn the two label-wise weight hypotheses into the common record-wise form. -/
theorem weights_of_labels (k : Fin reps.size ≃ (Fixed ⊕ Paired))
    (hfixed : ∀ s : Fixed, reps[k.symm (Sum.inl s)].weight = 1)
    (hpaired : ∀ p : Paired, reps[k.symm (Sum.inr p)].weight = 2) :
    ∀ j : Fin reps.size, reps[j].weight = orbitSize (k j) := by
  intro j
  rcases hj : k j with s | p
  · have h : k.symm (Sum.inl s) = j := by rw [← hj, k.symm_apply_apply]
    exact (congrArg (fun i : Fin reps.size => reps[i].weight) h).symm.trans (hfixed s)
  · have h : k.symm (Sum.inr p) = j := by rw [← hj, k.symm_apply_apply]
    exact (congrArg (fun i : Fin reps.size => reps[i].weight) h).symm.trans (hpaired p)

/-- Transport only the bound of a finite interval, not its element order. -/
def weightEquiv (k : Fin reps.size ≃ (Fixed ⊕ Paired))
    (hw : ∀ j : Fin reps.size, reps[j].weight = orbitSize (k j))
    (j : Fin reps.size) : Fin (reps[j].weight) ≃ Fin (orbitSize (k j)) :=
  Equiv.cast (congrArg Fin (hw j))

/-- The requested actual old-style orbit enumeration. No enumeration is an input. -/
abbrev enumeration (k : Fin reps.size ≃ (Fixed ⊕ Paired))
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor)
    (hw : ∀ j : Fin reps.size, reps[j].weight = orbitSize (k j)) :
    OrbitEnumeration reps Neighbor where
  singles j := singleCount (k j)
  pairs j := pairCount (k j)
  fiber j := (labelFiber (k j)).trans (weightEquiv k hw j).symm
  all := (((Equiv.sigmaCongrRight (weightEquiv k hw)).trans
    (Equiv.sigmaCongrLeft (β := fun l : Fixed ⊕ Paired => Fin (orbitSize l)) k)).trans
    labelSlots).trans e

/-! ## 2. Actual point and selected-representative formulas -/

/-- This identity is precisely where the two weight transports cancel. -/
theorem point_formula (k : Fin reps.size ≃ (Fixed ⊕ Paired))
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor)
    (hw : ∀ j : Fin reps.size, reps[j].weight = orbitSize (k j))
    (j : Fin reps.size)
    (t : Fin (singleCount (k j)) ⊕ (Fin (pairCount (k j)) × Fin 2)) :
    (enumeration k e hw).point j t =
      e (labelSlots ⟨k j, labelFiber (k j) t⟩) := by
  change e (labelSlots ⟨k j, (weightEquiv k hw j)
    ((weightEquiv k hw j).symm (labelFiber (k j) t))⟩) = _
  rw [Equiv.apply_symm_apply]

theorem point_fixed (k : Fin reps.size ≃ (Fixed ⊕ Paired))
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor)
    (hw : ∀ j : Fin reps.size, reps[j].weight = orbitSize (k j))
    (j : Fin reps.size) (s : Fixed) (hj : k j = Sum.inl s)
    (u : Fin (singleCount (k j))) :
    (enumeration k e hw).point j (Sum.inl u) = e (Sum.inl s) := by
  rw [point_formula k e hw]
  have hslot (l : Fixed ⊕ Paired) (hl : l = Sum.inl s) (i : Fin (singleCount l)) :
      labelSlots ⟨l, labelFiber l (Sum.inl i)⟩ = Sum.inl s := by
    subst l
    rfl
  exact congrArg e (hslot (k j) hj u)

theorem point_paired (k : Fin reps.size ≃ (Fixed ⊕ Paired))
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor)
    (hw : ∀ j : Fin reps.size, reps[j].weight = orbitSize (k j))
    (j : Fin reps.size) (p : Paired) (hj : k j = Sum.inr p)
    (u : Fin (pairCount (k j))) (t : Fin 2) :
    (enumeration k e hw).point j (Sum.inr (u, t)) = e (Sum.inr (p, t)) := by
  rw [point_formula k e hw]
  have hslot (l : Fixed ⊕ Paired) (hl : l = Sum.inr p) (i : Fin (pairCount l)) :
      labelSlots ⟨l, labelFiber l (Sum.inr (i, t))⟩ = Sum.inr (p, t) := by
    subst l
    rfl
  exact congrArg e (hslot (k j) hj u)

/-- The unique singleton index, including its dependent bound proof. -/
def fixedIndex (k : Fin reps.size ≃ (Fixed ⊕ Paired)) (s : Fixed) :
    Fin (singleCount (k (k.symm (Sum.inl s)))) :=
  ⟨0, by simp [singleCount]⟩

/-- The unique pair index, including its dependent bound proof. -/
def pairIndex (k : Fin reps.size ≃ (Fixed ⊕ Paired)) (p : Paired) :
    Fin (pairCount (k (k.symm (Sum.inr p)))) :=
  ⟨0, by simp [pairCount]⟩

@[simp] theorem fixedIndex_val (k : Fin reps.size ≃ (Fixed ⊕ Paired)) (s : Fixed) :
    (fixedIndex k s).val = 0 := rfl

@[simp] theorem pairIndex_val (k : Fin reps.size ≃ (Fixed ⊕ Paired)) (p : Paired) :
    (pairIndex k p).val = 0 := rfl

@[simp] theorem point_fixed_label (k : Fin reps.size ≃ (Fixed ⊕ Paired))
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor)
    (hw : ∀ j : Fin reps.size, reps[j].weight = orbitSize (k j)) (s : Fixed) :
    (enumeration k e hw).point (k.symm (Sum.inl s)) (Sum.inl (fixedIndex k s)) =
      e (Sum.inl s) :=
  point_fixed k e hw _ s (k.apply_symm_apply _) _

@[simp] theorem point_pair_zero (k : Fin reps.size ≃ (Fixed ⊕ Paired))
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor)
    (hw : ∀ j : Fin reps.size, reps[j].weight = orbitSize (k j)) (p : Paired) :
    (enumeration k e hw).point (k.symm (Sum.inr p)) (Sum.inr (pairIndex k p, 0)) =
      e (Sum.inr (p, 0)) :=
  point_paired k e hw _ p (k.apply_symm_apply _) _ 0

@[simp] theorem point_pair_one (k : Fin reps.size ≃ (Fixed ⊕ Paired))
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor)
    (hw : ∀ j : Fin reps.size, reps[j].weight = orbitSize (k j)) (p : Paired) :
    (enumeration k e hw).point (k.symm (Sum.inr p)) (Sum.inr (pairIndex k p, 1)) =
      e (Sum.inr (p, 1)) :=
  point_paired k e hw _ p (k.apply_symm_apply _) _ 1

/-- Reuse exactly the selected-representative convention of the trace module. -/
def selectedPoint (k : Fin reps.size ≃ (Fixed ⊕ Paired))
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor) (j : Fin reps.size) : Neighbor :=
  selectedRepresentative e (k j)

theorem selectedPoint_fixed (k : Fin reps.size ≃ (Fixed ⊕ Paired))
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor)
    (j : Fin reps.size) (s : Fixed) (hj : k j = Sum.inl s) :
    selectedPoint k e j = e (Sum.inl s) := by
  simp [selectedPoint, selectedRepresentative, hj]

theorem selectedPoint_paired (k : Fin reps.size ≃ (Fixed ⊕ Paired))
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor)
    (j : Fin reps.size) (p : Paired) (hj : k j = Sum.inr p) :
    selectedPoint k e j = e (Sum.inr (p, 0)) := by
  simp [selectedPoint, selectedRepresentative, hj]

/-- The old `point` at the actual first named slot is the selected representative. -/
theorem point_firstSlot (k : Fin reps.size ≃ (Fixed ⊕ Paired))
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor)
    (hw : ∀ j : Fin reps.size, reps[j].weight = orbitSize (k j))
    (j : Fin reps.size) :
    (enumeration k e hw).point j (firstSlot (k j)) = selectedPoint k e j := by
  rw [point_formula k e hw]
  change e (labelSlots ⟨k j, labelFiber (k j) (firstSlot (k j))⟩) =
    selectedRepresentative e (k j)
  cases k j <;> rfl

private theorem label_of_single {l : Fixed ⊕ Paired} (u : Fin (singleCount l)) :
    ∃ s : Fixed, l = Sum.inl s := by
  cases l with
  | inl s => exact ⟨s, rfl⟩
  | inr p => exact Fin.elim0 u

private theorem label_of_pair {l : Fixed ⊕ Paired} (u : Fin (pairCount l)) :
    ∃ p : Paired, l = Sum.inr p := by
  cases l with
  | inl s => exact Fin.elim0 u
  | inr p => exact ⟨p, rfl⟩

/-! ## 3. Construct all four old value-certificate fields -/

/-- All assumptions are on indices and VALUES, never on equality of matrices. -/
theorem orbitValues_of_conjugation {Col : Type*}
    (k : Fin reps.size ≃ (Fixed ⊕ Paired))
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor)
    (hw : ∀ j : Fin reps.size, reps[j].weight = orbitSize (k j))
    (conjIndex : Neighbor → Neighbor)
    (value : Neighbor → Col → Quad b) (selected : Fin reps.size → Col → Quad b)
    (hfixed : ∀ s : Fixed, conjIndex (e (Sum.inl s)) = e (Sum.inl s))
    (hpaired : ∀ p : Paired,
      conjIndex (e (Sum.inr (p, 0))) = e (Sum.inr (p, 1)))
    (hvalue : ∀ n c, value (conjIndex n) c = star (value n c))
    (hselected : ∀ j c, selected j c = value (selectedPoint k e j) c) :
    OrbitValues (enumeration k e hw) value selected := by
  have hc (c : Col) :
      (∀ s : Fixed, star (value (e (Sum.inl s)) c) = value (e (Sum.inl s)) c) ∧
      (∀ p : Paired, value (e (Sum.inr (p, 1))) c =
        star (value (e (Sum.inr (p, 0))) c)) := by
    constructor
    · intro s
      have h := hvalue (e (Sum.inl s)) c
      rw [hfixed s] at h
      exact h.symm
    · intro p
      have h := hvalue (e (Sum.inr (p, 0))) c
      rw [hpaired p] at h
      exact h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j u c
    obtain ⟨s, hj⟩ := label_of_single (l := k j) u
    rw [point_fixed k e hw j s hj u, hselected j c, selectedPoint_fixed k e j s hj]
  · intro j u c
    obtain ⟨s, hj⟩ := label_of_single (l := k j) u
    rw [hselected j c, selectedPoint_fixed k e j s hj]
    exact (hc c).1 s
  · intro j u c
    obtain ⟨p, hj⟩ := label_of_pair (l := k j) u
    rw [point_paired k e hw j p hj u 0, hselected j c, selectedPoint_paired k e j p hj]
  · intro j u c
    obtain ⟨p, hj⟩ := label_of_pair (l := k j) u
    rw [point_paired k e hw j p hj u 1, hselected j c, selectedPoint_paired k e j p hj]
    exact (hc c).2 p

/-! ## 4. Short end-to-end entry; the existing block checks need no changes -/

/-- The computed weighted trace is TWICE the full table, algebraically and in Z.
The selected-value equality may come from separately proved same-coset invariance.
There is no hypothesis identifying the paired matrices themselves. -/
theorem computeRow_of_conjugation
    (k : Fin reps.size ≃ (Fixed ⊕ Paired))
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor)
    (hw : ∀ j : Fin reps.size, reps[j].weight = orbitSize (k j))
    (dict : Array Exponent) (cols : Array SixPairs)
    (left right : Fin cols.size → Exponent)
    (hindex : IndicesCorrect dict cols left right) (x y : IntPoint)
    [Fintype Neighbor] (M : Neighbor → Mat3 b) (conjIndex : Neighbor → Neighbor)
    (hfixed : ∀ s : Fixed, conjIndex (e (Sum.inl s)) = e (Sum.inl s))
    (hpaired : ∀ p : Paired,
      conjIndex (e (Sum.inr (p, 0))) = e (Sum.inr (p, 1)))
    (hvalue : ∀ (n : Neighbor) (c : Fin cols.size),
      neighborValue (M (conjIndex n)) x y (left c) (right c) =
        star (neighborValue (M n) x y (left c) (right c)))
    (hselected : ∀ (j : Fin reps.size) (c : Fin cols.size),
      neighborValue reps[j].matrix x y (left c) (right c) =
        neighborValue (M (selectedPoint k e j)) x y (left c) (right c))
    (c : Fin cols.size) :
    (embed b (readZero (computeRow dict cols reps x y) c.val) =
      (2 : Quad b) * ∑ n : Neighbor, neighborValue (M n) x y (left c) (right c)) ∧
    (readZero (computeRow dict cols reps x y) c.val =
      2 * (∑ n : Neighbor, neighborValue (M n) x y (left c) (right c)).re) := by
  have hv := orbitValues_of_conjugation k e hw conjIndex
    (fun n c => neighborValue (M n) x y (left c) (right c))
    (fun j c => neighborValue reps[j].matrix x y (left c) (right c))
    hfixed hpaired hvalue hselected
  exact ⟨computeRow_embed_eq_two_full dict cols reps left right hindex x y M
      (enumeration k e hw) hv c,
    computeRow_eq_two_full_re dict cols reps left right hindex x y M
      (enumeration k e hw) hv c⟩

#print axioms point_formula
#print axioms orbitValues_of_conjugation
#print axioms computeRow_of_conjugation

end QuadraticRowCertificateOrbitAdapter
