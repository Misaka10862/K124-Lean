import UnitaryOrbitDimension
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Prod.Lex

/-! Turn admissible exponent multisets into sorted triples. -/

namespace K124.UnitaryPolynomial

open scoped BigOperators

noncomputable section

/-- The multiset consists of the three coordinate pairs. -/
theorem exponentKey_eq_triple (d : Exponent) : exponentKey d =
    ([exponentPairs d 0, exponentPairs d 1, exponentPairs d 2] : List (ℕ × ℕ)) := by
  change ((Finset.univ : Finset (Fin 3)).val.map (exponentPairs d)) = _
  have h : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [h] <;> rfl

/-- Fill the left and right exponent vectors from three listed pairs. -/
def exponentOfTriple (a b c : ℕ × ℕ) : Exponent :=
  Finsupp.equivFunOnFinite.symm (Sum.elim ![a.1, b.1, c.1] ![a.2, b.2, c.2])

theorem exponentKey_ofTriple (a b c : ℕ × ℕ) : exponentKey (exponentOfTriple a b c) =
    ([a, b, c] : List (ℕ × ℕ)) := by
  rw [exponentKey_eq_triple]
  simp [exponentOfTriple, exponentPairs]

/-- The weight conditions on a triple are its two sums and three congruences. -/
theorem exponentOfTriple_allowed_iff (r m : ℕ) (a b c : ℕ × ℕ) :
    Finsupp.weight (variableWeight r) (exponentOfTriple a b c) = ((m, m), 0) ↔
      a.1 + b.1 + c.1 = m ∧ a.2 + b.2 + c.2 = m ∧
        a.1 % r = a.2 % r ∧ b.1 % r = b.2 % r ∧ c.1 % r = c.2 % r := by
  rw [allowedExponent_iff]
  simp [exponentOfTriple, Fin.sum_univ_three, Fin.forall_fin_succ,
    ZMod.natCast_eq_natCast_iff', and_assoc]

private def lexSorted (s : Multiset (ℕ × ℕ)) : List (Lex (ℕ × ℕ)) :=
  (s.map toLex).sort (· ≤ ·)

private theorem lexSorted_coe (s : Multiset (ℕ × ℕ)) :
    (↑((lexSorted s).map ofLex) : Multiset (ℕ × ℕ)) = s := by
  change (↑(((s.map toLex).sort (· ≤ ·)).map ofLex) : Multiset (ℕ × ℕ)) = s
  rw [← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
  simp [Function.comp_def]

private theorem exists_triple_of_length {α : Type*} (l : List α) (h : l.length = 3) :
    ∃ a b c, l = [a, b, c] := by
  obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ := l <;> simp_all

/-- Each admissible orbit has a lexicographically sorted triple of exponent pairs. -/
theorem exists_sortedExponentTriple (r m : ℕ) (o : ExponentOrbit r m) :
    ∃ a b c : ℕ × ℕ, ([toLex a, toLex b, toLex c] : List (Lex (ℕ × ℕ))).Pairwise (· ≤ ·) ∧
      o.val = ([a, b, c] : List (ℕ × ℕ)) := by
  obtain ⟨d, hd⟩ := o.property
  have hlen : (lexSorted o.val).length = 3 := by
    rw [lexSorted, Multiset.length_sort, Multiset.card_map, ← hd]
    change (exponentKey d.val).card = 3
    rw [exponentKey_eq_triple] <;> rfl
  obtain ⟨a, b, c, habc⟩ := exists_triple_of_length _ hlen
  refine ⟨ofLex a, ofLex b, ofLex c, ?_, ?_⟩
  · simp only [toLex_ofLex, ← habc]
    exact Multiset.pairwise_sort _ _
  · simpa only [habc, List.map_cons, List.map_nil] using (lexSorted_coe o.val).symm

#print axioms exponentKey_eq_triple
#print axioms exponentOfTriple_allowed_iff
#print axioms exists_sortedExponentTriple

end

end K124.UnitaryPolynomial
