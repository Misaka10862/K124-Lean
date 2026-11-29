import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# QuadraticOrbitTraceRows

Target: Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The replay log records compilation and the axiom audits at the pinned version.

## Conventions and main interfaces

* `Quad b` is the existing `QuadraticAlgebra ℤ (-1) b`: its generator satisfies
  omega^2 = -1 + b * omega. Thus b = 0 is the Gaussian convention and b = -1
  is the Eisenstein convention omega^2 + omega + 1 = 0.
* Exponents are NONNEGATIVE triples `Exponent = Fin 3 → ℕ`.
* `s : Fin 6` is a permutation slot, `n : Neighbor` is a neighbor/table slot,
  and `c : Col` is a column. These are three independent indices.
* `permuteExponent s a i = a (sixPerm s i)`. The six coordinate maps, in order,
  are 012, 021, 102, 120, 201, 210. This is pullback by the displayed map.
  No permutation-sign factor occurs: antisymmetry is in the exponent pair.
  There is no implicit conjugation of y: `traceProduct x y` computes Tr(x*y),
  not Tr(x*star y). Supply an explicitly conjugated y when that is intended.
* All SIX terms are retained even when exponent triples or their permutations
  coincide. There is no deduplication and no division by 6.
* A shared dictionary `dict : Word → Exponent` and a six-pair index table
  `index : Col → Fin 6 → Word × Word` serve every row. The dictionary need not
  be injective. `Word` and `Col` need not be finite for the pointwise row lemmas.
* `monomialCache` specifies dictionary values. Actual precomputed vectors are
  accepted by `storedCachedRow_eq_directEval`, with pointwise certificates.
  The definitions do not make a runtime memoization/performance claim.
* A complete singleton/two-point enumeration is an EQUIVALENCE
      e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor.
  Its injectivity and surjectivity certify no double counting and no omission.
  Selected representatives have type `Fixed ⊕ Paired`, with weights 1 and 2.
  A singleton VALUE must be self-conjugate; a paired value must be the star of
  its partner. These are explicit hypotheses, not consequences of a bare list.
* `two_mul_sum_eq_weightedTrace` proves the algebra-valued equality
      2 * sum_all value = embed (sum_selected orbitSize * Tr(value)).
  `two_mul_sum_re_eq_weightedTrace` gives the exact integer-coordinate equality.
  `sum_eq_embed_integerOrbitSum` additionally proves integrality of the full
  sum, without division: singletons contribute `re`; pairs contribute `Tr`.
* `two_mul_table_eq_compressedTraceRow` accepts caches ONLY for the selected
  representatives. `two_mul_directTable_eq_compressedTraceRow` connects this to
  the six-permutation antisymmetric evaluation, for every column.
* Coefficientwise conjugation is covered by `directEval_star`. Simultaneously
  conjugating AND swapping x/y instead gives MINUS the conjugated value; see
  `directEval_star_swap`. Thus the orbit-value hypotheses must be checked in a
  concrete Hecke application. No Hecke normalization or orbit identification is
  silently assumed here.

## Source audit at the fixed commit

All paths below are relative to
https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474

* Mathlib/Algebra/QuadraticAlgebra/Defs.lean:
  `re_mul`, `im_mul` (lines 183-187), `algebraMap_re`, `algebraMap_im`
  (lines 394-398), and the existing commutative ring instance.
* Mathlib/Algebra/QuadraticAlgebra/Basic.lean:
  `re_star`, `im_star`, `StarRing` (lines 158-177);
  `trace`, `trace_def`, `algebraMap_trace_eq_add_star` (lines 301-337).
  `Tr` below is THIS existing linear trace, not a newly postulated map.
* Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean:
  `Fintype.sum_bijective`, `Equiv.sum_comp` (additive declarations generated
  from lines 659-686).
* Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean:
  `Finset.sum_disjSum` (additive version of lines 181-184).
* Mathlib/Algebra/BigOperators/Group/Finset/Sigma.lean:
  `Finset.sum_product` (additive version of lines 71-73).
* Mathlib/Data/Fintype/Sum.lean, Prod.lean:
  the standard univ enumerations are definitionally disjoint sum/product.
* Mathlib/Algebra/BigOperators/Fin.lean:
  `Fin.prod_univ_three`, `Fin.sum_univ_two`, `Fin.sum_univ_six`.
* Mathlib/Algebra/Star/BigOperators.lean:
  `star_prod`, `star_sum` (lines 20-26).
* Mathlib/Data/Fintype/Perm.lean: `Fintype.card_perm` (line 143).
* Mathlib/Data/Fintype/Card.lean:
  `Fintype.card_lt_of_injective_not_surjective` (lines 242-245).

The permutation certificate uses explicit finite case splitting. No external
or native proof-by-computation mechanism is used. The proof scripts have not
been executed here. Compilation-sensitive items include the finite case
simplifications, the standard definitional finite-sum instances, and implicit
parameter inference for the quadratic trace.
-/

open scoped BigOperators

namespace QuadraticOrbitTraceRows

/-! ## 1. Explicit six permutations and dictionary-certified rows -/

abbrev Exponent := Fin 3 → ℕ
abbrev Coefficients (A : Type*) := Fin 3 → A

/-- The six permutations, in the order 012, 021, 102, 120, 201, 210. -/
def sixPerm : Fin 6 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1,
    (Equiv.swap 1 2).trans (Equiv.swap 0 1),
    (Equiv.swap 0 1).trans (Equiv.swap 1 2), Equiv.swap 0 2]

/-- An entrywise certificate for the exact permutation convention. -/
theorem sixPerm_apply (s : Fin 6) (i : Fin 3) :
    sixPerm s i =
      (![![0, 1, 2], ![0, 2, 1], ![1, 0, 2],
          ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]] : Fin 6 → Fin 3 → Fin 3) s i := by
  fin_cases s <;> fin_cases i <;> rfl

theorem sixPerm_injective : Function.Injective sixPerm := by
  change ∀ s t : Fin 6, sixPerm s = sixPerm t → s = t
  decide

/-- This is all of S_3, not merely six specified maps with possible repetitions. -/
theorem sixPerm_bijective : Function.Bijective sixPerm := by
  classical
  refine ⟨sixPerm_injective, ?_⟩
  by_contra h
  have hlt := Fintype.card_lt_of_injective_not_surjective
    sixPerm sixPerm_injective h
  norm_num [Fintype.card_perm, Nat.factorial] at hlt

/-- Pull back the exponent vector by the displayed permutation. -/
def permuteExponent (s : Fin 6) (a : Exponent) : Exponent :=
  fun i => a (sixPerm s i)

section Evaluation

variable {A : Type*} [CommRing A]

/-- A polynomial monomial; negative exponents and inverses are not used. -/
def monomial (x : Coefficients A) (a : Exponent) : A :=
  ∏ i : Fin 3, x i ^ a i

theorem monomial_coordinates (x : Coefficients A) (a : Exponent) :
    monomial x a = x 0 ^ a 0 * x 1 ^ a 1 * x 2 ^ a 2 := by
  exact Fin.prod_univ_three _

/-- No sign of a permutation: the subtraction swaps the two exponent triples. -/
def directEval (x y : Coefficients A) (a a' : Exponent) : A :=
  ∑ s : Fin 6,
    (monomial x (permuteExponent s a) * monomial y (permuteExponent s a') -
     monomial x (permuteExponent s a') * monomial y (permuteExponent s a))

/-- The explicit six-slot sum is the ordinary sum over all permutations of Fin 3. -/
theorem directEval_eq_sum_perm (x y : Coefficients A) (a a' : Exponent) :
    directEval x y a a' =
      ∑ s : Equiv.Perm (Fin 3),
        (monomial x (fun i => a (s i)) * monomial y (fun i => a' (s i)) -
         monomial x (fun i => a' (s i)) * monomial y (fun i => a (s i))) := by
  unfold directEval
  refine Fintype.sum_bijective sixPerm sixPerm_bijective _ _ ?_
  intro s
  rfl

variable {Word Col : Type*}

/-- The two coefficient vectors use the SAME exponent dictionary. -/
def monomialCache (dict : Word → Exponent) (x : Coefficients A) : Word → A :=
  fun w => monomial x (dict w)

/-- Evaluate an entire row from two stored caches and six index pairs per column. -/
def cachedRow (cacheX cacheY : Word → A)
    (index : Col → Fin 6 → Word × Word) : Col → A :=
  fun c => ∑ s : Fin 6,
    (cacheX (index c s).1 * cacheY (index c s).2 -
     cacheX (index c s).2 * cacheY (index c s).1)

/-- Main cache certificate: values and exponent indices are both explicitly checked. -/
theorem storedCachedRow_eq_directEval
    (dict : Word → Exponent) (index : Col → Fin 6 → Word × Word)
    (left right : Col → Exponent) (x y : Coefficients A)
    (cacheX cacheY : Word → A)
    (hx : ∀ w, cacheX w = monomial x (dict w))
    (hy : ∀ w, cacheY w = monomial y (dict w))
    (hleft : ∀ c s, dict (index c s).1 = permuteExponent s (left c))
    (hright : ∀ c s, dict (index c s).2 = permuteExponent s (right c))
    (c : Col) :
    cachedRow cacheX cacheY index c = directEval x y (left c) (right c) := by
  unfold cachedRow directEval
  apply Finset.sum_congr rfl
  intro s _
  simp only [hx, hy, hleft, hright]

/-- Specialization to the canonical dictionary evaluation. -/
theorem cachedRow_eq_directEval
    (dict : Word → Exponent) (index : Col → Fin 6 → Word × Word)
    (left right : Col → Exponent) (x y : Coefficients A)
    (hleft : ∀ c s, dict (index c s).1 = permuteExponent s (left c))
    (hright : ∀ c s, dict (index c s).2 = permuteExponent s (right c))
    (c : Col) :
    cachedRow (monomialCache dict x) (monomialCache dict y) index c =
      directEval x y (left c) (right c) := by
  exact storedCachedRow_eq_directEval dict index left right x y _ _
    (fun _ => rfl) (fun _ => rfl) hleft hright c

/-- Extensional, whole-row version. Columns need not form a finite type. -/
theorem cachedRow_eq_directRow
    (dict : Word → Exponent) (index : Col → Fin 6 → Word × Word)
    (left right : Col → Exponent) (x y : Coefficients A)
    (hleft : ∀ c s, dict (index c s).1 = permuteExponent s (left c))
    (hright : ∀ c s, dict (index c s).2 = permuteExponent s (right c)) :
    cachedRow (monomialCache dict x) (monomialCache dict y) index =
      fun c => directEval x y (left c) (right c) := by
  funext c
  exact cachedRow_eq_directEval dict index left right x y hleft hright c

theorem directEval_same (x y : Coefficients A) (a : Exponent) :
    directEval x y a a = 0 := by
  simp [directEval]

theorem directEval_swap_vectors (x y : Coefficients A) (a a' : Exponent) :
    directEval y x a a' = -directEval x y a a' := by
  unfold directEval
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro s _
  ring

variable [StarRing A]

/-- Coefficientwise conjugation commutes with the monomial evaluation. -/
theorem monomial_star (x : Coefficients A) (a : Exponent) :
    monomial (fun i => star (x i)) a = star (monomial x a) := by
  simp [monomial]

theorem directEval_star (x y : Coefficients A) (a a' : Exponent) :
    directEval (fun i => star (x i)) (fun i => star (y i)) a a' =
      star (directEval x y a a') := by
  simp only [directEval, star_sum, star_sub, star_mul,
    monomial_star, mul_comm]

/-- The sign changes if conjugation also exchanges the two coefficient vectors. -/
theorem directEval_star_swap (x y : Coefficients A) (a a' : Exponent) :
    directEval (fun i => star (y i)) (fun i => star (x i)) a a' =
      -star (directEval x y a a') := by
  rw [directEval_star, directEval_swap_vectors, star_neg]

end Evaluation

/-! ## 2. Existing quadratic trace and computable integer coordinates -/

abbrev Quad (b : ℤ) := QuadraticAlgebra ℤ (-1) b

/-- The actual Mathlib quadratic-algebra trace, as an integer linear map. -/
abbrev Tr {b : ℤ} : Quad b →ₗ[ℤ] ℤ := QuadraticAlgebra.trace

/-- The ordinary integral scalar embedding. -/
def embed (b : ℤ) : ℤ →+* Quad b := algebraMap ℤ (Quad b)

variable {b : ℤ}

theorem trace_coordinates (z : Quad b) : Tr z = 2 * z.re + b * z.im := by
  rfl

theorem embed_trace (z : Quad b) : embed b (Tr z) = z + star z := by
  exact QuadraticAlgebra.algebraMap_trace_eq_add_star z

/-- Expanded product trace, evaluated entirely in integers. -/
def traceProduct (x y : Quad b) : ℤ :=
  2 * x.re * y.re + b * (x.re * y.im + x.im * y.re) +
    (b * b - 2) * x.im * y.im

theorem trace_mul (x y : Quad b) : Tr (x * y) = traceProduct x y := by
  simp only [trace_coordinates, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    traceProduct]
  ring

theorem trace_mul_gaussian (x y : Quad 0) :
    Tr (x * y) = 2 * (x.re * y.re - x.im * y.im) := by
  rw [trace_mul]
  unfold traceProduct
  ring

theorem trace_mul_eisenstein (x y : Quad (-1)) :
    Tr (x * y) =
      2 * x.re * y.re - x.re * y.im - x.im * y.re - x.im * y.im := by
  rw [trace_mul]
  unfold traceProduct
  ring

/-- A fixed value has zero imaginary coordinate, for every integer parameter b. -/
theorem im_eq_zero_of_star_eq {z : Quad b} (hz : star z = z) : z.im = 0 := by
  have h := congrArg (fun u : Quad b => u.im) hz
  simp only [QuadraticAlgebra.im_star] at h
  omega

theorem eq_embed_re_of_star_eq {z : Quad b} (hz : star z = z) :
    z = embed b z.re := by
  have hi := im_eq_zero_of_star_eq hz
  apply QuadraticAlgebra.ext <;> simp [embed, hi]

theorem trace_eq_two_re_of_star_eq {z : Quad b} (hz : star z = z) :
    Tr z = 2 * z.re := by
  simp [trace_coordinates, im_eq_zero_of_star_eq hz]

theorem two_mul_fixed {z : Quad b} (hz : star z = z) :
    (2 : Quad b) * z = embed b (Tr z) := by
  rw [embed_trace, hz, two_mul]

section TraceRows

variable {Word Col : Type*}

/-- An integer-only trace row, using just coordinates of cached quadratic values. -/
def cachedTraceRow (cacheX cacheY : Word → Quad b)
    (index : Col → Fin 6 → Word × Word) : Col → ℤ :=
  fun c => ∑ s : Fin 6,
    (traceProduct (cacheX (index c s).1) (cacheY (index c s).2) -
     traceProduct (cacheX (index c s).2) (cacheY (index c s).1))

theorem trace_cachedRow (cacheX cacheY : Word → Quad b)
    (index : Col → Fin 6 → Word × Word) (c : Col) :
    Tr (cachedRow cacheX cacheY index c) = cachedTraceRow cacheX cacheY index c := by
  unfold cachedRow cachedTraceRow
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_sub, trace_mul, trace_mul]

/-- Connect a stored integer trace row directly to the polynomial finite sum. -/
theorem cachedTraceRow_eq_directTrace
    (dict : Word → Exponent) (index : Col → Fin 6 → Word × Word)
    (left right : Col → Exponent) (x y : Coefficients (Quad b))
    (cacheX cacheY : Word → Quad b)
    (hx : ∀ w, cacheX w = monomial x (dict w))
    (hy : ∀ w, cacheY w = monomial y (dict w))
    (hleft : ∀ c s, dict (index c s).1 = permuteExponent s (left c))
    (hright : ∀ c s, dict (index c s).2 = permuteExponent s (right c))
    (c : Col) :
    cachedTraceRow cacheX cacheY index c = Tr (directEval x y (left c) (right c)) := by
  rw [← trace_cachedRow]
  exact congrArg (fun z : Quad b => Tr z)
    (storedCachedRow_eq_directEval dict index left right x y cacheX cacheY
      hx hy hleft hright c)

end TraceRows

/-! ## 3. Complete singleton/two-point orbit enumerations -/

section Orbits

variable {Neighbor Fixed Paired : Type*}
variable [Fintype Neighbor] [Fintype Fixed] [Fintype Paired]

/-- The chosen member of each orbit. Distinct chosen slots remain distinct under e. -/
def selectedRepresentative (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor) :
    Fixed ⊕ Paired → Neighbor :=
  Sum.elim (fun s => e (Sum.inl s)) (fun p => e (Sum.inr (p, 0)))

/-- The cardinalities of the explicitly enumerated one- and two-point fibers. -/
def orbitSize : Fixed ⊕ Paired → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => 2)

/-- Reindex the FULL table, not a multiset of potentially repeated representatives. -/
theorem sum_over_orbitEnumeration {B : Type*} [AddCommMonoid B]
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor) (f : Neighbor → B) :
    (∑ n : Neighbor, f n) =
      (∑ s : Fixed, f (e (Sum.inl s))) +
        ∑ p : Paired, (f (e (Sum.inr (p, 0))) + f (e (Sum.inr (p, 1)))) := by
  classical
  calc
    (∑ n : Neighbor, f n) = ∑ t : Fixed ⊕ (Paired × Fin 2), f (e t) :=
      (e.sum_comp f).symm
    _ = (∑ s : Fixed, f (e (Sum.inl s))) +
          ∑ t : Paired × Fin 2, f (e (Sum.inr t)) :=
      Finset.sum_disjSum Finset.univ Finset.univ (fun t => f (e t))
    _ = (∑ s : Fixed, f (e (Sum.inl s))) +
          ∑ p : Paired, ∑ j : Fin 2, f (e (Sum.inr (p, j))) := by
      congr 1
      exact Finset.sum_product Finset.univ Finset.univ
        (fun t : Paired × Fin 2 => f (e (Sum.inr t)))
    _ = _ := by simp only [Fin.sum_univ_two]

/-- Recover the needed value conditions from an actual conjugation on indices.
No assertion that an arbitrary enumeration is a conjugation enumeration is made. -/
theorem orbit_value_conditions_of_conjugation
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor)
    (conjIndex : Neighbor → Neighbor) (value : Neighbor → Quad b)
    (hvalue : ∀ n, value (conjIndex n) = star (value n))
    (hfixedIndex : ∀ s, conjIndex (e (Sum.inl s)) = e (Sum.inl s))
    (hpairedIndex : ∀ p,
      conjIndex (e (Sum.inr (p, 0))) = e (Sum.inr (p, 1))) :
    (∀ s, star (value (e (Sum.inl s))) = value (e (Sum.inl s))) ∧
    (∀ p, value (e (Sum.inr (p, 1))) = star (value (e (Sum.inr (p, 0))))) := by
  constructor
  · intro s
    have h := hvalue (e (Sum.inl s))
    rw [hfixedIndex s] at h
    exact h.symm
  · intro p
    have h := hvalue (e (Sum.inr (p, 0)))
    rw [hpairedIndex p] at h
    exact h

/-- Orbit-size-weighted traces of only the selected members. -/
def weightedTrace (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor)
    (value : Neighbor → Quad b) : ℤ :=
  ∑ r : Fixed ⊕ Paired,
    (orbitSize r : ℤ) * Tr (value (selectedRepresentative e r))

theorem weightedTrace_eq_split
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor) (value : Neighbor → Quad b) :
    weightedTrace e value =
      (∑ s : Fixed, Tr (value (e (Sum.inl s)))) +
        ∑ p : Paired, 2 * Tr (value (e (Sum.inr (p, 0)))) := by
  classical
  unfold weightedTrace
  calc
    _ = (∑ s : Fixed,
          (orbitSize (Sum.inl s : Fixed ⊕ Paired) : ℤ) *
            Tr (value (selectedRepresentative e (Sum.inl s)))) +
        ∑ p : Paired,
          (orbitSize (Sum.inr p : Fixed ⊕ Paired) : ℤ) *
            Tr (value (selectedRepresentative e (Sum.inr p))) :=
      Finset.sum_disjSum Finset.univ Finset.univ _
    _ = _ := by simp [orbitSize, selectedRepresentative]

/-- The requested factor-two identity. Both sides are in the quadratic algebra;
the right side is the canonical embedding of a computed integer. -/
theorem two_mul_sum_eq_weightedTrace
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor) (value : Neighbor → Quad b)
    (hfixed : ∀ s, star (value (e (Sum.inl s))) = value (e (Sum.inl s)))
    (hpaired : ∀ p,
      value (e (Sum.inr (p, 1))) = star (value (e (Sum.inr (p, 0))))) :
    (2 : Quad b) * (∑ n : Neighbor, value n) = embed b (weightedTrace e value) := by
  classical
  rw [sum_over_orbitEnumeration e value, mul_add,
    Finset.mul_sum, Finset.mul_sum, weightedTrace_eq_split,
    map_add, map_sum, map_sum]
  apply congrArg₂ (fun x y : Quad b => x + y)
  · apply Finset.sum_congr rfl
    intro s _
    exact two_mul_fixed (hfixed s)
  · apply Finset.sum_congr rfl
    intro p _
    rw [hpaired p, map_mul]
    simp only [map_ofNat, embed_trace]

/-- Integer-coordinate version: no division by two is used. -/
theorem two_mul_sum_re_eq_weightedTrace
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor) (value : Neighbor → Quad b)
    (hfixed : ∀ s, star (value (e (Sum.inl s))) = value (e (Sum.inl s)))
    (hpaired : ∀ p,
      value (e (Sum.inr (p, 1))) = star (value (e (Sum.inr (p, 0))))) :
    2 * (∑ n : Neighbor, value n).re = weightedTrace e value := by
  have h := congrArg (fun z : Quad b => z.re)
    (two_mul_sum_eq_weightedTrace e value hfixed hpaired)
  simpa [two_mul, embed] using h

/-- A division-free integer value for the full sum: re on fixed slots, trace on pairs. -/
def integerOrbitSum (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor)
    (value : Neighbor → Quad b) : ℤ :=
  (∑ s : Fixed, (value (e (Sum.inl s))).re) +
    ∑ p : Paired, Tr (value (e (Sum.inr (p, 0))))

/-- Stronger integrality statement; uses self-conjugacy only on fixed slots. -/
theorem sum_eq_embed_integerOrbitSum
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor) (value : Neighbor → Quad b)
    (hfixed : ∀ s, star (value (e (Sum.inl s))) = value (e (Sum.inl s)))
    (hpaired : ∀ p,
      value (e (Sum.inr (p, 1))) = star (value (e (Sum.inr (p, 0))))) :
    (∑ n : Neighbor, value n) = embed b (integerOrbitSum e value) := by
  classical
  rw [sum_over_orbitEnumeration e value]
  unfold integerOrbitSum
  rw [map_add, map_sum, map_sum]
  apply congrArg₂ (fun x y : Quad b => x + y)
  · apply Finset.sum_congr rfl
    intro s _
    exact eq_embed_re_of_star_eq (hfixed s)
  · apply Finset.sum_congr rfl
    intro p _
    rw [hpaired p]
    exact (embed_trace _).symm

/-- The weighted trace sum is even, with an explicit integer witness. -/
theorem weightedTrace_eq_two_mul_integerOrbitSum
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor) (value : Neighbor → Quad b)
    (hfixed : ∀ s, star (value (e (Sum.inl s))) = value (e (Sum.inl s)))
    (hpaired : ∀ p,
      value (e (Sum.inr (p, 1))) = star (value (e (Sum.inr (p, 0))))) :
    weightedTrace e value = 2 * integerOrbitSum e value := by
  have h := two_mul_sum_re_eq_weightedTrace e value hfixed hpaired
  rw [sum_eq_embed_integerOrbitSum e value hfixed hpaired] at h
  simpa [embed] using h.symm

theorem two_dvd_weightedTrace
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor) (value : Neighbor → Quad b)
    (hfixed : ∀ s, star (value (e (Sum.inl s))) = value (e (Sum.inl s)))
    (hpaired : ∀ p,
      value (e (Sum.inr (p, 1))) = star (value (e (Sum.inr (p, 0))))) :
    (2 : ℤ) ∣ weightedTrace e value := by
  exact ⟨integerOrbitSum e value,
    weightedTrace_eq_two_mul_integerOrbitSum e value hfixed hpaired⟩

/-! ## 4. Selected-cache-only interface for a complete integer table row -/

variable {Word Col : Type*}

/-- Only selected representatives have caches. The result is already an integer. -/
def compressedTraceRow
    (cacheX cacheY : (Fixed ⊕ Paired) → Word → Quad b)
    (index : Col → Fin 6 → Word × Word) : Col → ℤ :=
  fun c => ∑ r : Fixed ⊕ Paired,
    (orbitSize r : ℤ) * cachedTraceRow (cacheX r) (cacheY r) index c

/-- Abstract gluing lemma: certified cached rows plus a complete conjugation
orbit enumeration imply the integer reconstruction identity for each column. -/
theorem two_mul_table_eq_compressedTraceRow
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor)
    (value : Neighbor → Col → Quad b)
    (cacheX cacheY : (Fixed ⊕ Paired) → Word → Quad b)
    (index : Col → Fin 6 → Word × Word)
    (hrow : ∀ r c, cachedRow (cacheX r) (cacheY r) index c =
      value (selectedRepresentative e r) c)
    (hfixed : ∀ s c,
      star (value (e (Sum.inl s)) c) = value (e (Sum.inl s)) c)
    (hpaired : ∀ p c,
      value (e (Sum.inr (p, 1))) c = star (value (e (Sum.inr (p, 0))) c))
    (c : Col) :
    (2 : Quad b) * (∑ n : Neighbor, value n c) =
      embed b (compressedTraceRow cacheX cacheY index c) := by
  classical
  have hw : weightedTrace e (fun n => value n c) =
      compressedTraceRow cacheX cacheY index c := by
    unfold weightedTrace compressedTraceRow
    apply Finset.sum_congr rfl
    intro r _
    simp only [← hrow r c, trace_cachedRow]
  calc
    (2 : Quad b) * (∑ n : Neighbor, value n c) =
        embed b (weightedTrace e (fun n => value n c)) :=
      two_mul_sum_eq_weightedTrace e (fun n => value n c)
        (fun s => hfixed s c) (fun p => hpaired p c)
    _ = _ := congrArg (embed b) hw

/-- Integer-valued counterpart of the abstract table identity. -/
theorem two_mul_table_re_eq_compressedTraceRow
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor)
    (value : Neighbor → Col → Quad b)
    (cacheX cacheY : (Fixed ⊕ Paired) → Word → Quad b)
    (index : Col → Fin 6 → Word × Word)
    (hrow : ∀ r c, cachedRow (cacheX r) (cacheY r) index c =
      value (selectedRepresentative e r) c)
    (hfixed : ∀ s c,
      star (value (e (Sum.inl s)) c) = value (e (Sum.inl s)) c)
    (hpaired : ∀ p c,
      value (e (Sum.inr (p, 1))) c = star (value (e (Sum.inr (p, 0))) c))
    (c : Col) :
    2 * (∑ n : Neighbor, value n c).re = compressedTraceRow cacheX cacheY index c := by
  have h := congrArg (fun z : Quad b => z.re)
    (two_mul_table_eq_compressedTraceRow e value cacheX cacheY index
      hrow hfixed hpaired c)
  simpa [two_mul, embed] using h

/-- Concrete end-to-end interface. The dictionary and index certificates are
shared by all neighbors; stored monomial certificates are required only on the
chosen singleton/pair representatives. -/
theorem two_mul_directTable_eq_compressedTraceRow
    (e : Fixed ⊕ (Paired × Fin 2) ≃ Neighbor)
    (dict : Word → Exponent) (index : Col → Fin 6 → Word × Word)
    (left right : Col → Exponent)
    (x y : Neighbor → Coefficients (Quad b))
    (cacheX cacheY : (Fixed ⊕ Paired) → Word → Quad b)
    (hx : ∀ r w, cacheX r w = monomial (x (selectedRepresentative e r)) (dict w))
    (hy : ∀ r w, cacheY r w = monomial (y (selectedRepresentative e r)) (dict w))
    (hleft : ∀ c s, dict (index c s).1 = permuteExponent s (left c))
    (hright : ∀ c s, dict (index c s).2 = permuteExponent s (right c))
    (hfixed : ∀ s c,
      star (directEval (x (e (Sum.inl s))) (y (e (Sum.inl s))) (left c) (right c)) =
        directEval (x (e (Sum.inl s))) (y (e (Sum.inl s))) (left c) (right c))
    (hpaired : ∀ p c,
      directEval (x (e (Sum.inr (p, 1)))) (y (e (Sum.inr (p, 1)))) (left c) (right c) =
        star (directEval (x (e (Sum.inr (p, 0)))) (y (e (Sum.inr (p, 0))))
          (left c) (right c)))
    (c : Col) :
    (2 : Quad b) *
        (∑ n : Neighbor, directEval (x n) (y n) (left c) (right c)) =
      embed b (compressedTraceRow cacheX cacheY index c) := by
  apply two_mul_table_eq_compressedTraceRow e
    (fun n c => directEval (x n) (y n) (left c) (right c))
    cacheX cacheY index ?_ hfixed hpaired c
  intro r d
  exact storedCachedRow_eq_directEval dict index left right
    (x (selectedRepresentative e r)) (y (selectedRepresentative e r))
    (cacheX r) (cacheY r) (hx r) (hy r) hleft hright d

end Orbits

#print axioms sixPerm_bijective
#print axioms storedCachedRow_eq_directEval
#print axioms embed_trace
#print axioms trace_mul_gaussian
#print axioms trace_mul_eisenstein
#print axioms two_mul_directTable_eq_compressedTraceRow

end QuadraticOrbitTraceRows
