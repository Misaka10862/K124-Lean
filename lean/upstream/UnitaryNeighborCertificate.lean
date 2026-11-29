import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Sigma

/-! Exact arithmetic predicates for the stored rank-three Hecke representatives. -/

namespace K124.UnitaryNeighbors

open scoped Matrix

/-- With `b = -1` this is the Eisenstein model, and with `b = 0` it is Gaussian. -/
abbrev Coeff (b : ℤ) := QuadraticAlgebra ℤ (-1) b
abbrev Numerator (b : ℤ) := Matrix (Fin 3) (Fin 3) (Coeff b)

def conjugate {b : ℤ} (M : Numerator b) : Numerator b := M.map star

def adjoint {b : ℤ} (M : Numerator b) : Numerator b := (conjugate M)ᵀ

abbrev entriesDivisible {b : ℤ} (d : ℤ) (M : Numerator b) : Prop :=
  ∀ i j, d ∣ (M i j).re ∧ d ∣ (M i j).im

/-- Each rational representative is unitary after scaling and has a primitive numerator. -/
abbrev scaledUnitary {b : ℤ} (q : ℕ) (M : Numerator b) : Prop :=
  M * adjoint M = ((q : Coeff b) ^ 2) • (1 : Numerator b) ∧
    adjoint M * M = ((q : Coeff b) ^ 2) • (1 : Numerator b) ∧
    ¬ entriesDivisible q M

/-- The integral congruence checks `((M / q) * (N / q)⁻¹)` on the stored numerators. -/
abbrev cosetCongruence {b : ℤ} (q : ℕ) (M N : Numerator b) : Prop :=
  entriesDivisible ((q : ℤ) ^ 2) (M * adjoint N)

/-- A representative index and its partner when conjugation has a two-element orbit. -/
structure ConjugatePair (n : ℕ) where
  first : Fin n
  second : Option (Fin n)

namespace ConjugatePair

variable {n : ℕ} (p : ConjugatePair n)

def partner : Fin n := p.second.getD p.first

def weight : ℕ := if p.second.isSome then 2 else 1

def index (i : Fin p.weight) : Fin n := if i.val = 0 then p.first else p.partner

end ConjugatePair

/-- The stored numerator list and the order used by the paired evaluator. -/
structure NeighborTable (b : ℤ) (n m : ℕ) where
  numerator : Fin n → Numerator b
  pairs : Fin m → ConjugatePair n

namespace NeighborTable

variable {b : ℤ} {n m : ℕ} (T : NeighborTable b n m)

abbrev Index := Σ j : Fin m, Fin (T.pairs j).weight

def originalIndex (i : T.Index) : Fin n := (T.pairs i.1).index i.2

abbrev hasScaledUnitaryNumerators (q : ℕ) : Prop :=
  ∀ i, scaledUnitary q (T.numerator i)

abbrev noDuplicateCosets (q : ℕ) : Prop :=
  ∀ i j, i ≠ j → ¬ cosetCongruence q (T.numerator i) (T.numerator j)

abbrev conjugationMatches (q : ℕ) : Prop :=
  ∀ j, cosetCongruence q (conjugate (T.numerator (T.pairs j).first))
    (T.numerator (T.pairs j).partner)

abbrev pairingEnumerates : Prop :=
  (∀ i j : T.Index, T.originalIndex i = T.originalIndex j → i = j) ∧
    ∀ k : Fin n, ∃ i : T.Index, T.originalIndex i = k

/-- The occurrences contributed by the paired table enumerate the original list. -/
noncomputable def pairIndexEquiv (h : T.pairingEnumerates) : T.Index ≃ Fin n :=
  Equiv.ofBijective T.originalIndex h

end NeighborTable

#print axioms NeighborTable.pairIndexEquiv

end K124.UnitaryNeighbors
