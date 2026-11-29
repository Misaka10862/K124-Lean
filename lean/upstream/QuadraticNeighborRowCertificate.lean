import QuadraticOrbitTraceRows
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators

/-!
# QuadraticNeighborRowCertificate

Target: Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Status: NOT COMPILED. Neither Lean nor a Lean installer was run in preparing
this file. All declarations below have definitions/proofs. The dependency
`QuadraticOrbitTraceRows.lean` is the file previously supplied in this chat;
that dependency has also not been compiled here. Put both files on the same
Lean module search path. Actual elaboration and kernel checking remain due.

## Conventions

* `Quad b = QuadraticAlgebra ℤ (-1) b`; b=0 and b=-1 give the Gaussian and
  Eisenstein conventions of the dependency.
* Matrices act on COLUMN vectors. `barMatrix M` is ENTRYWISE conjugation,
  NOT the conjugate transpose. We evaluate at M*x and barMatrix(M)*y.
  The input x,y have INTEGER coordinates, hence are fixed by conjugation.
* `Fin 6` indexes the six coordinate permutations, `Fin reps.size` indexes
  selected orbit records, and `Fin cols.size` indexes columns. A full neighbor
  index is a fourth, independent type. No permutation signs are introduced:
  the sign is the subtraction exchanging the two exponent triples.
* `prepareOrbit` materializes both transformed 3-vectors using `Array.ofFn`,
  then computes the two dictionary caches using `Array.map`. `computeRow`
  prepares ALL orbit records BEFORE mapping over columns. The column loop
  performs cache reads, integer product-traces and additions only: no vector
  transformations or dictionary powers occur in that loop.
* Array reads are total (out-of-bounds gives zero). Correctness NEVER assumes
  a default read is meaningful. `IndicesCorrect` uses `getElem? = some ...`,
  which certifies BOTH bounds AND the required permuted exponent. An executable
  `checkIndices` is provided. Dictionary entries need not be distinct.
* Orbit weights may be arbitrary naturals. Their mathematical meaning is
  certified by an explicit equivalence with all neighbors, and a decomposition
  of EACH fiber into singletons and conjugate pairs. Within each fiber, fixed
  values and first members must equal the chosen representative's value;
  second members must equal its conjugate. A singleton also requires explicit
  self-conjugacy of that value. No group-invariance claim is inferred from a
  matrix list. When an auxiliary symmetry group compresses an orbit, its
  invariance must be used to prove precisely these value equalities.
* The comparison is `weighted trace = 2 * archived action entry` in ℤ.
  No integer division is used. Row-block checks validate sizes and half-open
  endpoint bounds; empty blocks are allowed, gaps require a separate coverage
  certificate, and overlaps do not invalidate the theorem.

## Primary source/API audit (no compilation)

Mathlib, at the commit above:
* Algebra/QuadraticAlgebra/Basic.lean: the existing `trace`, conjugation;
  the dependency proves the coordinate product-trace used below.
* Data/Matrix/Mul.lean: `Matrix.mulVec` (around lines 639-640).
* Algebra/BigOperators/Fin.lean: `Fin.sum_ofFn`.
* Data/Fintype/BigOperators.lean: `Fintype.sum_sigma`.
* Algebra/BigOperators/Group/Finset/Defs.lean: `Equiv.sum_comp`.
Lean 4.33.1 core (part of the pinned toolchain):
* Init/Data/Array/Lemmas.lean: `getElem?_eq_some_iff`, `getElem?_map`,
  `getElem_ofFn`, `getElem?_ofFn`, `foldl_map`, `all_eq_true`.
* Init/Data/Array/Basic.lean: Array map/fold and `Array.ofFn`.
* Init/Data/List/OfFn.lean: `List.ofFn_getElem`, `List.map_ofFn`.
* Init/Data/List/Nat/Range.lean: `List.mem_range'_1`.

The executable definitions use ordinary computable data, not classical choice.
Classical reasoning appears only in proof sections about arbitrary finite
neighbor types. There are no claims that the checkers have been executed.
-/

open scoped BigOperators
open QuadraticOrbitTraceRows

namespace QuadraticNeighborRowCertificate

abbrev IntPoint := Fin 3 → ℤ
abbrev Mat3 (b : ℤ) := Matrix (Fin 3) (Fin 3) (Quad b)
abbrev SixPairs := Fin 6 → ℕ × ℕ

/-! ## 1. Total array reads, matrix action, and materialized caches -/

/-- Total read; certificates below ensure the default is never used. -/
def readZero {A : Type*} [Zero A] (xs : Array A) (i : ℕ) : A :=
  xs[i]?.getD 0

theorem readZero_of_lt {A : Type*} [Zero A] (xs : Array A)
    (i : ℕ) (hi : i < xs.size) : readZero xs i = xs[i] := by
  simp [readZero, Array.getElem?_eq_getElem hi]

theorem readZero_map {A B : Type*} [Zero B] (xs : Array A) (f : A → B)
    (i : ℕ) (hi : i < xs.size) :
    readZero (xs.map f) i = f xs[i] := by
  simp [readZero, Array.getElem?_map, Array.getElem?_eq_getElem hi]

theorem readZero_ofFn {A : Type*} [Zero A] {n : ℕ}
    (f : Fin n → A) (i : Fin n) :
    readZero (Array.ofFn f) i.val = f i := by
  simp [readZero, Array.getElem?_ofFn, i.isLt]

/-- Entrywise conjugation; deliberately not `star` on a matrix ring. -/
def barMatrix {b : ℤ} (M : Mat3 b) : Mat3 b :=
  Matrix.of fun i j => star (M i j)

@[simp] theorem barMatrix_apply {b : ℤ} (M : Mat3 b) (i j : Fin 3) :
    barMatrix M i j = star (M i j) := rfl

@[simp] theorem barMatrix_barMatrix {b : ℤ} (M : Mat3 b) :
    barMatrix (barMatrix M) = M := by
  funext i j
  change star (star (M i j)) = M i j
  exact star_star _

/-- The semantic column-vector action; all three entries are materialized below. -/
def act {b : ℤ} (M : Mat3 b) (x : IntPoint) : Fin 3 → Quad b :=
  M.mulVec (fun j => (x j : Quad b))

theorem act_apply {b : ℤ} (M : Mat3 b) (x : IntPoint) (i : Fin 3) :
    act M x i = ∑ j : Fin 3, M i j * (x j : Quad b) := rfl

theorem act_barMatrix {b : ℤ} (M : Mat3 b) (x : IntPoint) :
    act (barMatrix M) x = fun i => star (act M x i) := by
  funext i
  simp only [act_apply, barMatrix_apply, star_sum, star_mul, star_intCast]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- The full six-permutation value contributed by a matrix. -/
def neighborValue {b : ℤ} (M : Mat3 b) (x y : IntPoint)
    (left right : Exponent) : Quad b :=
  directEval (act M x) (act (barMatrix M) y) left right

/-- Entrywise-conjugate matrices give conjugate values, with no x/y swap. -/
theorem neighborValue_barMatrix {b : ℤ} (M : Mat3 b) (x y : IntPoint)
    (left right : Exponent) :
    neighborValue (barMatrix M) x y left right =
      star (neighborValue M x y left right) := by
  unfold neighborValue
  rw [act_barMatrix M x, act_barMatrix (barMatrix M) y]
  exact directEval_star (act M x) (act (barMatrix M) y) left right

theorem neighborValue_self_conjugate {b : ℤ} (M : Mat3 b) (x y : IntPoint)
    (left right : Exponent) (hM : barMatrix M = M) :
    star (neighborValue M x y left right) = neighborValue M x y left right := by
  simpa only [hM] using (neighborValue_barMatrix M x y left right).symm

/-- Shared dictionary, evaluated against an ALREADY materialized 3-vector. -/
def buildCache {b : ℤ} (dict : Array Exponent) (v : Array (Quad b)) :
    Array (Quad b) :=
  dict.map (fun exponent => monomial (fun i : Fin 3 => readZero v i.val) exponent)

@[simp] theorem buildCache_size {b : ℤ} (dict : Array Exponent)
    (v : Array (Quad b)) : (buildCache dict v).size = dict.size := by
  simp [buildCache]

theorem buildCache_ofFn_read {b : ℤ} (dict : Array Exponent)
    (v : Fin 3 → Quad b) (i : ℕ) (hi : i < dict.size) :
    readZero (buildCache dict (Array.ofFn v)) i = monomial v dict[i] := by
  unfold buildCache
  rw [readZero_map dict _ i hi]
  have hv : (fun j : Fin 3 => readZero (Array.ofFn v) j.val) = v := by
    funext j
    exact readZero_ofFn v j
  rw [hv]

/-- An executable representative record. Its weight needs an orbit certificate. -/
structure OrbitRecord (b : ℤ) where
  matrix : Mat3 b
  weight : ℕ

structure PreparedOrbit (b : ℤ) where
  weight : ℕ
  cacheX : Array (Quad b)
  cacheY : Array (Quad b)

/-- Both vector products are evaluated ONCE, then both monomial arrays are built. -/
def prepareOrbit {b : ℤ} (dict : Array Exponent) (x y : IntPoint)
    (r : OrbitRecord b) : PreparedOrbit b :=
  let vx := Array.ofFn (act r.matrix x)
  let vy := Array.ofFn (act (barMatrix r.matrix) y)
  { weight := r.weight
    cacheX := buildCache dict vx
    cacheY := buildCache dict vy }

def prepareAll {b : ℤ} (dict : Array Exponent) (x y : IntPoint)
    (reps : Array (OrbitRecord b)) : Array (PreparedOrbit b) :=
  reps.map (prepareOrbit dict x y)

theorem prepareOrbit_readX {b : ℤ} (dict : Array Exponent) (x y : IntPoint)
    (r : OrbitRecord b) (i : ℕ) (hi : i < dict.size) :
    readZero (prepareOrbit dict x y r).cacheX i =
      monomial (act r.matrix x) dict[i] := by
  exact buildCache_ofFn_read dict (act r.matrix x) i hi

theorem prepareOrbit_readY {b : ℤ} (dict : Array Exponent) (x y : IntPoint)
    (r : OrbitRecord b) (i : ℕ) (hi : i < dict.size) :
    readZero (prepareOrbit dict x y r).cacheY i =
      monomial (act (barMatrix r.matrix) y) dict[i] := by
  exact buildCache_ofFn_read dict (act (barMatrix r.matrix) y) i hi

/-! ## 2. Executable rows and dictionary certificates -/

/-- Integer-only, signed, six-pair product trace. No new powers occur here. -/
def traceColumn {b : ℤ} (r : PreparedOrbit b) (index : SixPairs) : ℤ :=
  ∑ s : Fin 6,
    (traceProduct (readZero r.cacheX (index s).1) (readZero r.cacheY (index s).2) -
     traceProduct (readZero r.cacheX (index s).2) (readZero r.cacheY (index s).1))

/-- Accumulate a column over the PREPARED records, using a tail-recursive fold. -/
def totalColumn {b : ℤ} (prepared : Array (PreparedOrbit b)) (index : SixPairs) : ℤ :=
  prepared.foldl (fun acc r => acc + (r.weight : ℤ) * traceColumn r index) 0

/-- This phase can be called repeatedly on different column blocks with the same caches. -/
def evaluatePrepared {b : ℤ} (prepared : Array (PreparedOrbit b))
    (cols : Array SixPairs) : Array ℤ :=
  cols.map (totalColumn prepared)

/-- The preparation is outside the column loop. The result is an integer Array. -/
def computeRow {b : ℤ} (dict : Array Exponent) (cols : Array SixPairs)
    (reps : Array (OrbitRecord b)) (x y : IntPoint) : Array ℤ :=
  let prepared := prepareAll dict x y reps
  evaluatePrepared prepared cols

@[simp] theorem computeRow_size {b : ℤ} (dict : Array Exponent)
    (cols : Array SixPairs) (reps : Array (OrbitRecord b)) (x y : IntPoint) :
    (computeRow dict cols reps x y).size = cols.size := by
  simp [computeRow, evaluatePrepared]

/-- `some` certifies bounds as well as the stored exponent. -/
def IndicesCorrect (dict : Array Exponent) (cols : Array SixPairs)
    (left right : Fin cols.size → Exponent) : Prop :=
  ∀ (c : Fin cols.size) (s : Fin 6),
    dict[(cols[c] s).1]? = some (permuteExponent s (left c)) ∧
    dict[(cols[c] s).2]? = some (permuteExponent s (right c))

theorem index_bounds (dict : Array Exponent) (cols : Array SixPairs)
    (left right : Fin cols.size → Exponent)
    (h : IndicesCorrect dict cols left right) (c : Fin cols.size) (s : Fin 6) :
    (cols[c] s).1 < dict.size ∧ (cols[c] s).2 < dict.size := by
  obtain ⟨hl, _⟩ := Array.getElem?_eq_some_iff.mp (h c s).1
  obtain ⟨hr, _⟩ := Array.getElem?_eq_some_iff.mp (h c s).2
  exact ⟨hl, hr⟩

/-- A finite, executable check of all index bounds AND exponent equalities. -/
def checkIndices (dict : Array Exponent) (cols : Array SixPairs)
    (left right : Fin cols.size → Exponent) : Bool :=
  decide (∀ (c : Fin cols.size) (s : Fin 6),
    dict[(cols[c] s).1]? = some (permuteExponent s (left c)) ∧
    dict[(cols[c] s).2]? = some (permuteExponent s (right c)))

theorem checkIndices_eq_true_iff (dict : Array Exponent) (cols : Array SixPairs)
    (left right : Fin cols.size → Exponent) :
    checkIndices dict cols left right = true ↔ IndicesCorrect dict cols left right := by
  simp [checkIndices, IndicesCorrect]

theorem preparedColumn_eq_trace {b : ℤ} (dict : Array Exponent)
    (cols : Array SixPairs) (left right : Fin cols.size → Exponent)
    (hindex : IndicesCorrect dict cols left right) (x y : IntPoint)
    (r : OrbitRecord b) (c : Fin cols.size) :
    traceColumn (prepareOrbit dict x y r) cols[c] =
      Tr (neighborValue r.matrix x y (left c) (right c)) := by
  unfold traceColumn neighborValue directEval
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  obtain ⟨hl, hr⟩ := hindex c s
  obtain ⟨hil, hel⟩ := Array.getElem?_eq_some_iff.mp hl
  obtain ⟨hir, her⟩ := Array.getElem?_eq_some_iff.mp hr
  rw [prepareOrbit_readX dict x y r _ hil,
    prepareOrbit_readY dict x y r _ hir,
    prepareOrbit_readX dict x y r _ hir,
    prepareOrbit_readY dict x y r _ hil,
    hel, her, map_sub, trace_mul, trace_mul]

private theorem list_foldl_add (xs : List A) (f : A → ℤ) (z : ℤ) :
    xs.foldl (fun acc a => acc + f a) z = z + (xs.map f).sum := by
  induction xs generalizing z with
  | nil => simp
  | cons a xs ih =>
      simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

/-- Runtime fold-to-finite-sum bridge, with no classical computation in the fold. -/
theorem array_foldl_add (xs : Array A) (f : A → ℤ) :
    xs.foldl (fun acc a => acc + f a) 0 = ∑ i : Fin xs.size, f xs[i] := by
  have hlist : xs.toList = List.ofFn (fun i : Fin xs.size => xs[i.val]) := by
    symm
    simpa only [Array.length_toList, Array.getElem_toList] using
      (List.ofFn_getElem (xs := xs.toList))
  calc
    xs.foldl (fun acc a => acc + f a) 0 =
        xs.toList.foldl (fun acc a => acc + f a) 0 :=
      (Array.foldl_toList (fun acc a => acc + f a) (init := 0) (xs := xs)).symm
    _ = (xs.toList.map f).sum := by rw [list_foldl_add, zero_add]
    _ = ∑ i : Fin xs.size, f xs[i] := by
      change (xs.toList.map f).sum = ∑ i : Fin xs.size, f xs[i.val]
      simp only [hlist, List.map_ofFn, Fin.sum_ofFn, Function.comp_apply]

/-- Array cache correctness, before making any assumptions about orbit meaning. -/
theorem computeRow_eq_weighted_trace {b : ℤ} (dict : Array Exponent)
    (cols : Array SixPairs) (reps : Array (OrbitRecord b))
    (left right : Fin cols.size → Exponent)
    (hindex : IndicesCorrect dict cols left right) (x y : IntPoint)
    (c : Fin cols.size) :
    readZero (computeRow dict cols reps x y) c.val =
      ∑ j : Fin reps.size, (reps[j].weight : ℤ) *
        Tr (neighborValue reps[j].matrix x y (left c) (right c)) := by
  change readZero (cols.map (totalColumn (prepareAll dict x y reps))) c.val = _
  rw [readZero_map cols _ c.val c.isLt]
  unfold totalColumn prepareAll
  rw [Array.foldl_map, array_foldl_add]
  apply Finset.sum_congr rfl
  intro j _
  change (reps[j].weight : ℤ) *
    traceColumn (prepareOrbit dict x y reps[j]) cols[c] = _
  rw [preparedColumn_eq_trace dict cols left right hindex x y reps[j] c]

/-! ## 3. Certified weighted fibers, including weights greater than two -/

/-- A bijective full enumeration and an explicit singleton/pair partition of each fiber.
The weights are not assumed to have any meaning until this data is supplied. -/
structure OrbitEnumeration {b : ℤ} (reps : Array (OrbitRecord b)) (Neighbor : Type*) where
  singles : Fin reps.size → ℕ
  pairs : Fin reps.size → ℕ
  fiber : ∀ j : Fin reps.size,
    (Fin (singles j) ⊕ (Fin (pairs j) × Fin 2)) ≃ Fin (reps[j].weight)
  all : (Σ j : Fin reps.size, Fin (reps[j].weight)) ≃ Neighbor

/-- A named point of one orbit fiber. -/
def OrbitEnumeration.point {b : ℤ} {reps : Array (OrbitRecord b)} {Neighbor : Type*}
    (e : OrbitEnumeration reps Neighbor) (j : Fin reps.size)
    (t : Fin (e.singles j) ⊕ (Fin (e.pairs j) × Fin 2)) : Neighbor :=
  e.all ⟨j, e.fiber j t⟩

theorem OrbitEnumeration.weight_eq {b : ℤ} {reps : Array (OrbitRecord b)}
    {Neighbor : Type*} (e : OrbitEnumeration reps Neighbor) (j : Fin reps.size) :
    reps[j].weight = e.singles j + e.pairs j * 2 := by
  simpa using (Fintype.card_congr (e.fiber j)).symm

/-- The full-neighbor equivalence certifies the total number of slots as well. -/
theorem OrbitEnumeration.card_neighbors {b : ℤ} {reps : Array (OrbitRecord b)}
    {Neighbor : Type*} [Fintype Neighbor] (e : OrbitEnumeration reps Neighbor) :
    Fintype.card Neighbor = ∑ j : Fin reps.size, reps[j].weight := by
  calc
    Fintype.card Neighbor = Fintype.card (Σ j : Fin reps.size, Fin (reps[j].weight)) :=
      (Fintype.card_congr e.all).symm
    _ = _ := by simp only [Fintype.card_sigma, Fintype.card_fin]

/-- All invariance and conjugation assumptions are at the VALUE level.
Self-conjugacy is required only when a singleton actually occurs. -/
structure OrbitValues {b : ℤ} {reps : Array (OrbitRecord b)} {Neighbor Col : Type*}
    (e : OrbitEnumeration reps Neighbor)
    (value : Neighbor → Col → Quad b) (selected : Fin reps.size → Col → Quad b) : Prop where
  fixed_eq : ∀ j (s : Fin (e.singles j)) c,
    value (e.point j (Sum.inl s)) c = selected j c
  fixed_star : ∀ j (_s : Fin (e.singles j)) c,
    star (selected j c) = selected j c
  pair_zero : ∀ j (p : Fin (e.pairs j)) c,
    value (e.point j (Sum.inr (p, 0))) c = selected j c
  pair_one : ∀ j (p : Fin (e.pairs j)) c,
    value (e.point j (Sum.inr (p, 1))) c = star (selected j c)

/-- The per-fiber weighted trace identity. No division and no oddness assumption. -/
theorem fiber_weighted_trace {b : ℤ} {w s p : ℕ}
    (e : (Fin s ⊕ (Fin p × Fin 2)) ≃ Fin w)
    (value : Fin w → Quad b) (z : Quad b)
    (hfixed_eq : ∀ i : Fin s, value (e (Sum.inl i)) = z)
    (hfixed_star : ∀ _i : Fin s, star z = z)
    (hzero : ∀ i : Fin p, value (e (Sum.inr (i, 0))) = z)
    (hone : ∀ i : Fin p, value (e (Sum.inr (i, 1))) = star z) :
    embed b ((w : ℤ) * Tr z) = (2 : Quad b) * ∑ t : Fin w, value t := by
  have hw : s + p * 2 = w := by
    simpa using Fintype.card_congr e
  have htrace : weightedTrace e value = (w : ℤ) * Tr z := by
    rw [weightedTrace_eq_split]
    simp_rw [hfixed_eq, hzero]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hw]
    push_cast
    ring
  have h := two_mul_sum_eq_weightedTrace e value
    (fun i => by rw [hfixed_eq i]; exact hfixed_star i)
    (fun i => by rw [hone i, hzero i])
  rw [htrace] at h
  exact h.symm

/-- General weighted trace identity with a bijective full-neighbor enumeration. -/
theorem weighted_trace_eq_two_full {b : ℤ} {reps : Array (OrbitRecord b)}
    {Neighbor Col : Type*} [Fintype Neighbor]
    (e : OrbitEnumeration reps Neighbor)
    (value : Neighbor → Col → Quad b) (selected : Fin reps.size → Col → Quad b)
    (hv : OrbitValues e value selected) (c : Col) :
    embed b (∑ j : Fin reps.size, (reps[j].weight : ℤ) * Tr (selected j c)) =
      (2 : Quad b) * ∑ n : Neighbor, value n c := by
  classical
  have hsum : (∑ n : Neighbor, value n c) =
      ∑ j : Fin reps.size, ∑ t : Fin (reps[j].weight), value (e.all ⟨j, t⟩) c := by
    calc
      _ = ∑ u : (Σ j : Fin reps.size, Fin (reps[j].weight)), value (e.all u) c :=
        (e.all.sum_comp (fun n => value n c)).symm
      _ = _ := Fintype.sum_sigma _
  rw [hsum, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact fiber_weighted_trace (e.fiber j) (fun t => value (e.all ⟨j, t⟩) c)
    (selected j c) (fun s => hv.fixed_eq j s c) (fun s => hv.fixed_star j s c)
    (fun p => hv.pair_zero j p c) (fun p => hv.pair_one j p c)

theorem weighted_trace_eq_two_full_re {b : ℤ} {reps : Array (OrbitRecord b)}
    {Neighbor Col : Type*} [Fintype Neighbor]
    (e : OrbitEnumeration reps Neighbor)
    (value : Neighbor → Col → Quad b) (selected : Fin reps.size → Col → Quad b)
    (hv : OrbitValues e value selected) (c : Col) :
    (∑ j : Fin reps.size, (reps[j].weight : ℤ) * Tr (selected j c)) =
      2 * (∑ n : Neighbor, value n c).re := by
  have h := congrArg (fun z : Quad b => z.re)
    (weighted_trace_eq_two_full e value selected hv c)
  simpa only [two_mul, embed, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.re_add] using h

/-- In particular the full sum really lies in the integer copy, not just
that its real coordinate has the desired value. Integer 2 has no additive
 torsion on the two coordinates, for every parameter b. -/
theorem full_sum_eq_embed_re {b : ℤ} {reps : Array (OrbitRecord b)}
    {Neighbor Col : Type*} [Fintype Neighbor]
    (e : OrbitEnumeration reps Neighbor)
    (value : Neighbor → Col → Quad b) (selected : Fin reps.size → Col → Quad b)
    (hv : OrbitValues e value selected) (c : Col) :
    (∑ n : Neighbor, value n c) = embed b (∑ n : Neighbor, value n c).re := by
  have h := congrArg (fun z : Quad b => z.im)
    (weighted_trace_eq_two_full e value selected hv c)
  have him : (0 : ℤ) = (∑ n : Neighbor, value n c).im +
      (∑ n : Neighbor, value n c).im := by
    simpa only [two_mul, embed, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_add] using h
  have hz : (∑ n : Neighbor, value n c).im = 0 := by omega
  apply QuadraticAlgebra.ext <;> simp [embed, hz]

/-- Matrix-level sufficient conditions for the value certificate.
For larger symmetry orbits replace literal matrix equality by separately proved
value invariance, and construct `OrbitValues` directly. -/
theorem orbitValues_of_matrix_relations {b : ℤ} {reps : Array (OrbitRecord b)}
    {Neighbor Col : Type*} (e : OrbitEnumeration reps Neighbor)
    (M : Neighbor → Mat3 b) (x y : IntPoint) (left right : Col → Exponent)
    (hfixed : ∀ j (s : Fin (e.singles j)), M (e.point j (Sum.inl s)) = reps[j].matrix)
    (hfixedStar : ∀ j (_s : Fin (e.singles j)) c,
      star (neighborValue reps[j].matrix x y (left c) (right c)) =
        neighborValue reps[j].matrix x y (left c) (right c))
    (hzero : ∀ j (p : Fin (e.pairs j)),
      M (e.point j (Sum.inr (p, 0))) = reps[j].matrix)
    (hone : ∀ j (p : Fin (e.pairs j)),
      M (e.point j (Sum.inr (p, 1))) = barMatrix reps[j].matrix) :
    OrbitValues e
      (fun n c => neighborValue (M n) x y (left c) (right c))
      (fun j c => neighborValue reps[j].matrix x y (left c) (right c)) := by
  refine ⟨?_, hfixedStar, ?_, ?_⟩
  · intro j s c
    rw [hfixed j s]
  · intro j p c
    rw [hzero j p]
  · intro j p c
    rw [hone j p]
    exact neighborValue_barMatrix reps[j].matrix x y (left c) (right c)

/-! ## 4. End-to-end row semantics and archive comparisons -/

/-- Strong, algebra-valued statement: the computed integer embeds as TWICE
 the full table sum, including all six permutation terms for every neighbor. -/
theorem computeRow_embed_eq_two_full {b : ℤ} (dict : Array Exponent)
    (cols : Array SixPairs) (reps : Array (OrbitRecord b))
    (left right : Fin cols.size → Exponent)
    (hindex : IndicesCorrect dict cols left right) (x y : IntPoint)
    {Neighbor : Type*} [Fintype Neighbor] (M : Neighbor → Mat3 b)
    (e : OrbitEnumeration reps Neighbor)
    (hv : OrbitValues e
      (fun n c => neighborValue (M n) x y (left c) (right c))
      (fun j c => neighborValue reps[j].matrix x y (left c) (right c)))
    (c : Fin cols.size) :
    embed b (readZero (computeRow dict cols reps x y) c.val) =
      (2 : Quad b) *
        ∑ n : Neighbor, neighborValue (M n) x y (left c) (right c) := by
  rw [computeRow_eq_weighted_trace dict cols reps left right hindex x y c]
  exact weighted_trace_eq_two_full e _ _ hv c

/-- The INTEGER statement used by a certificate: weighted trace = twice action. -/
theorem computeRow_eq_two_full_re {b : ℤ} (dict : Array Exponent)
    (cols : Array SixPairs) (reps : Array (OrbitRecord b))
    (left right : Fin cols.size → Exponent)
    (hindex : IndicesCorrect dict cols left right) (x y : IntPoint)
    {Neighbor : Type*} [Fintype Neighbor] (M : Neighbor → Mat3 b)
    (e : OrbitEnumeration reps Neighbor)
    (hv : OrbitValues e
      (fun n c => neighborValue (M n) x y (left c) (right c))
      (fun j c => neighborValue reps[j].matrix x y (left c) (right c)))
    (c : Fin cols.size) :
    readZero (computeRow dict cols reps x y) c.val =
      2 * (∑ n : Neighbor, neighborValue (M n) x y (left c) (right c)).re := by
  rw [computeRow_eq_weighted_trace dict cols reps left right hindex x y c]
  exact weighted_trace_eq_two_full_re e _ _ hv c

/-- Computation of `row` happens before this finite comparison; no division. -/
def checkRow {nCols : ℕ} (row : Array ℤ) (archive : Fin nCols → ℤ) : Bool :=
  decide (row.size = nCols ∧
    ∀ c : Fin nCols, readZero row c.val = 2 * archive c)

theorem checkRow_eq_true_iff {nCols : ℕ} (row : Array ℤ)
    (archive : Fin nCols → ℤ) :
    checkRow row archive = true ↔
      row.size = nCols ∧ ∀ c : Fin nCols, readZero row c.val = 2 * archive c := by
  simp [checkRow]

/-- A successfully checked archived entry is the exact full-neighbor action. -/
theorem archive_entry_eq_full_re {b : ℤ} (dict : Array Exponent)
    (cols : Array SixPairs) (reps : Array (OrbitRecord b))
    (left right : Fin cols.size → Exponent)
    (hindex : IndicesCorrect dict cols left right) (x y : IntPoint)
    {Neighbor : Type*} [Fintype Neighbor] (M : Neighbor → Mat3 b)
    (e : OrbitEnumeration reps Neighbor)
    (hv : OrbitValues e
      (fun n c => neighborValue (M n) x y (left c) (right c))
      (fun j c => neighborValue reps[j].matrix x y (left c) (right c)))
    (archive : Fin cols.size → ℤ)
    (hcheck : checkRow (computeRow dict cols reps x y) archive = true)
    (c : Fin cols.size) :
    archive c = (∑ n : Neighbor, neighborValue (M n) x y (left c) (right c)).re := by
  have hc := ((checkRow_eq_true_iff _ _).mp hcheck).2 c
  have hs := computeRow_eq_two_full_re dict cols reps left right hindex x y M e hv c
  omega

/-- Strong archived-entry result: equality with the ENTIRE quadratic-algebra sum. -/
theorem full_sum_eq_embed_archive {b : ℤ} (dict : Array Exponent)
    (cols : Array SixPairs) (reps : Array (OrbitRecord b))
    (left right : Fin cols.size → Exponent)
    (hindex : IndicesCorrect dict cols left right) (x y : IntPoint)
    {Neighbor : Type*} [Fintype Neighbor] (M : Neighbor → Mat3 b)
    (e : OrbitEnumeration reps Neighbor)
    (hv : OrbitValues e
      (fun n c => neighborValue (M n) x y (left c) (right c))
      (fun j c => neighborValue reps[j].matrix x y (left c) (right c)))
    (archive : Fin cols.size → ℤ)
    (hcheck : checkRow (computeRow dict cols reps x y) archive = true)
    (c : Fin cols.size) :
    (∑ n : Neighbor, neighborValue (M n) x y (left c) (right c)) =
      embed b (archive c) := by
  have hentry := archive_entry_eq_full_re dict cols reps left right hindex x y
    M e hv archive hcheck c
  exact (full_sum_eq_embed_re e _ _ hv c).trans (congrArg (embed b) hentry.symm)

/-! ## 5. Half-open row blocks, finite coverage, and integer matrix equality -/

structure RowBlock where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq, Repr

/-- Checks `[lo, hi)` with endpoint bounds, one materialized row per iteration.
For a closed data set this Boolean equality can be certified in separate batches.
No computation has been performed in this file. -/
def checkBlock {nRows nCols : ℕ} (row : Fin nRows → Array ℤ)
    (archive : Matrix (Fin nRows) (Fin nCols) ℤ) (B : RowBlock) : Bool :=
  if B.lo ≤ B.hi ∧ B.hi ≤ nRows then
    (List.range' B.lo (B.hi - B.lo)).all fun i =>
      if hi : i < nRows then
        let computed := row ⟨i, hi⟩
        checkRow computed (archive ⟨i, hi⟩)
      else false
  else false

theorem checkBlock_sound {nRows nCols : ℕ} (row : Fin nRows → Array ℤ)
    (archive : Matrix (Fin nRows) (Fin nCols) ℤ) (B : RowBlock)
    (hcheck : checkBlock row archive B = true) :
    (B.lo ≤ B.hi ∧ B.hi ≤ nRows) ∧
    ∀ r : Fin nRows, B.lo ≤ r.val → r.val < B.hi →
      (row r).size = nCols ∧
        ∀ c : Fin nCols, readZero (row r) c.val = 2 * archive r c := by
  by_cases hb : B.lo ≤ B.hi ∧ B.hi ≤ nRows
  · refine ⟨hb, ?_⟩
    have hall : (List.range' B.lo (B.hi - B.lo)).all (fun i =>
        if hi : i < nRows then checkRow (row ⟨i, hi⟩) (archive ⟨i, hi⟩)
        else false) = true := by
      simpa only [checkBlock, if_pos hb] using hcheck
    intro r hlo hhi
    have hm : r.val ∈ List.range' B.lo (B.hi - B.lo) := by
      rw [List.mem_range'_1]
      constructor
      · exact hlo
      · omega
    have hr := List.all_eq_true.mp hall r.val hm
    have hr' : checkRow (row r) (archive r) = true := by
      simpa only [dif_pos r.isLt] using hr
    exact (checkRow_eq_true_iff _ _).mp hr'
  · simp only [checkBlock, if_neg hb, Bool.false_eq_true] at hcheck

/-- An optional executable aggregation of block checks. Separate block proofs
can instead be passed directly to `entries_of_checked_blocks`. -/
def checkBlocks {nRows nCols : ℕ} (row : Fin nRows → Array ℤ)
    (archive : Matrix (Fin nRows) (Fin nCols) ℤ) (blocks : Array RowBlock) : Bool :=
  blocks.all (checkBlock row archive)

/-- Coverage is checked separately; overlap is harmless, missing rows are not. -/
def checkCoverage (nRows : ℕ) (blocks : Array RowBlock) : Bool :=
  decide (∀ r : Fin nRows, ∃ j : Fin blocks.size,
    blocks[j].lo ≤ r.val ∧ r.val < blocks[j].hi)

theorem checkCoverage_eq_true_iff (nRows : ℕ) (blocks : Array RowBlock) :
    checkCoverage nRows blocks = true ↔
      ∀ r : Fin nRows, ∃ j : Fin blocks.size,
        blocks[j].lo ≤ r.val ∧ r.val < blocks[j].hi := by
  simp [checkCoverage]

/-- Glue already-proved, possibly separately computed block certificates. -/
theorem entries_of_checked_blocks {nRows nCols : ℕ}
    (row : Fin nRows → Array ℤ)
    (archive : Matrix (Fin nRows) (Fin nCols) ℤ) (blocks : Array RowBlock)
    (hcover : ∀ r : Fin nRows, ∃ j : Fin blocks.size,
      blocks[j].lo ≤ r.val ∧ r.val < blocks[j].hi)
    (hchecks : ∀ j : Fin blocks.size, checkBlock row archive blocks[j] = true) :
    ∀ (r : Fin nRows) (c : Fin nCols),
      readZero (row r) c.val = 2 * archive r c := by
  intro r c
  obtain ⟨j, hlo, hhi⟩ := hcover r
  exact ((checkBlock_sound row archive blocks[j] (hchecks j)).2 r hlo hhi).2 c

/-- Version accepting two closed Boolean certificates. -/
theorem entries_of_checkBlocks {nRows nCols : ℕ}
    (row : Fin nRows → Array ℤ)
    (archive : Matrix (Fin nRows) (Fin nCols) ℤ) (blocks : Array RowBlock)
    (hcover : checkCoverage nRows blocks = true)
    (hchecks : checkBlocks row archive blocks = true) :
    ∀ (r : Fin nRows) (c : Fin nCols),
      readZero (row r) c.val = 2 * archive r c := by
  apply entries_of_checked_blocks row archive blocks
    ((checkCoverage_eq_true_iff nRows blocks).mp hcover)
  intro j
  exact (Array.all_eq_true.mp hchecks) j.val j.isLt

/-- Integrate any proven doubled-row semantics with the batched checks.
No integer division: cancel the common factor two in ℤ using linear arithmetic. -/
theorem archived_matrix_eq_of_blocks {nRows nCols : ℕ}
    (row : Fin nRows → Array ℤ)
    (archive exactAction : Matrix (Fin nRows) (Fin nCols) ℤ)
    (blocks : Array RowBlock)
    (hcover : ∀ r : Fin nRows, ∃ j : Fin blocks.size,
      blocks[j].lo ≤ r.val ∧ r.val < blocks[j].hi)
    (hchecks : ∀ j : Fin blocks.size, checkBlock row archive blocks[j] = true)
    (hsemantic : ∀ (r : Fin nRows) (c : Fin nCols),
      readZero (row r) c.val = 2 * exactAction r c) :
    archive = exactAction := by
  funext r c
  have hc := entries_of_checked_blocks row archive blocks hcover hchecks r c
  have hs := hsemantic r c
  omega

/-!
## Application recipe (no example theorem has been run)

1. Supply `dict`, `cols`, `left`, `right`, and prove `checkIndices ... = true`.
   Use `checkIndices_eq_true_iff` to obtain the bound/exponent certificate.
2. Supply `reps : Array (OrbitRecord b)` and integer point rows x,y.
   Evaluate `computeRow dict cols reps x y`, or explicitly retain
   `prepareAll dict x y reps` and call `evaluatePrepared` on column subarrays.
3. Prove `OrbitEnumeration` and `OrbitValues` for the actual full table.
   `orbitValues_of_matrix_relations` is sufficient for literal conjugate
   matrices; general orbit compression uses separately proved value invariance.
4. `computeRow_eq_two_full_re` supplies the mathematical row semantics.
5. Partition row indices into half-open intervals. Closed proofs of
   `checkBlock row archive B = true` may be obtained in a verification project
   using its chosen computation tactic (including `native_decide` when that
   trust model is intended). The present file performs no such execution.
6. Use `entries_of_checked_blocks` and `archived_matrix_eq_of_blocks` to glue
   all batches. Independent coverage certification is mandatory.

The exact archive is an integer action/evaluation table. No Hecke scaling,
interpolation-basis change, denominator clearance, normalization of a stored
local matrix, or equality of representative lists is silently assumed here.
-/

#print axioms computeRow_embed_eq_two_full
#print axioms computeRow_eq_two_full_re
#print axioms archived_matrix_eq_of_blocks

end QuadraticNeighborRowCertificate
