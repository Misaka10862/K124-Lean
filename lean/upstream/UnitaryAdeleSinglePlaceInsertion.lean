import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Single-place insertion into a finite-adèle matrix unitary group

Target: Lean 4.33.1; Mathlib commit
  0df444a360eaa60ab8c11dca51a86af692955474.

The replay log records compilation and axiom audits at the pinned version.

`Mat S` means `Matrix (Fin 3) (Fin 3) S`, and `GL3 S` means units of THAT
MATRIX RING. An identity matrix is not a matrix all of whose entries are 1.

For a local matrix B, insertion is defined entrywise by
  single_v (B_ij - delta_ij) + delta_ij.
It equals B at v and I_3 at every other place. Neither B nor B^{-1} needs
to be integral at v. The inverse of an inserted unit is constructed by
inserting the local inverse, and BOTH inverse identities are proved by
componentwise extensionality.

The form is the anti-diagonal Witt matrix J. Conjugation is explicit, not
a global `Star` instance. Pairings are conjugate-linear in the first
variable: h(x,y) = sigma(x)^T J y. The unitary condition is
  (M.map sigma).transpose * J * M = J.

`ConjugationData v` makes the arithmetic boundary explicit: a global and a
fixed-place involution, a permutation of places fixing v, and coordinate
compatibility. Its fixed-place formula is supplied in cast-free form;
this avoids silently identifying two dependent completion types.

The final section restricts the fixed-place involution to its integer ring
using an explicit preservation-of-integers hypothesis. Each component of
an integral insertion has an actual matrix UNIT over its integer ring as
preimage, and the SAME unit supplies the inverse preimage.
-/

set_option autoImplicit false

noncomputable section

namespace UnitaryAdeleSinglePlaceInsertion

open IsDedekindDomain

abbrev Mat (S : Type*) := Matrix (Fin 3) (Fin 3) S
abbrev GL3 (S : Type*) [CommRing S] := Matrix.GeneralLinearGroup (Fin 3) S

/-! ## 1. Explicit Witt form and its subgroup of matrix units -/

section MatrixAlgebra

variable {S T : Type*} [CommRing S] [CommRing T]

/-- The anti-diagonal matrix with entries 1 on i+j=2. -/
def wittJ (S : Type*) [CommRing S] : Mat S :=
  Matrix.of fun i j => if (i : ℕ) + (j : ℕ) = 2 then 1 else 0

/-- Conjugate transpose, with an explicit coefficient automorphism. -/
def dagger (sigma : S ≃+* S) (M : Mat S) : Mat S :=
  (M.map sigma).transpose

/-- The Gram matrix of the transformed column basis. -/
def gram (sigma : S ≃+* S) (M : Mat S) : Mat S :=
  dagger sigma M * wittJ S * M

@[simp]
theorem map_wittJ (f : S →+* T) :
    f.mapMatrix (wittJ S) = wittJ T := by
  apply Matrix.ext
  intro i j
  change f (if (i : ℕ) + (j : ℕ) = 2 then 1 else 0) =
    (if (i : ℕ) + (j : ℕ) = 2 then 1 else 0)
  by_cases h : (i : ℕ) + (j : ℕ) = 2 <;> simp [h]

@[simp]
theorem dagger_one (sigma : S ≃+* S) : dagger sigma (1 : Mat S) = 1 := by
  simp [dagger]

theorem dagger_mul (sigma : S ≃+* S) (M N : Mat S) :
    dagger sigma (M * N) = dagger sigma N * dagger sigma M := by
  simp only [dagger, Matrix.map_mul, Matrix.transpose_mul]

@[simp]
theorem gram_one (sigma : S ≃+* S) : gram sigma (1 : Mat S) = wittJ S := by
  simp [gram]

theorem gram_mul (sigma : S ≃+* S) (M N : Mat S)
    (hM : gram sigma M = wittJ S) (hN : gram sigma N = wittJ S) :
    gram sigma (M * N) = wittJ S := by
  calc
    gram sigma (M * N) =
        dagger sigma N * (dagger sigma M * wittJ S * M) * N := by
      simp only [gram, dagger_mul, mul_assoc]
    _ = dagger sigma N * wittJ S * N := by
      rw [show dagger sigma M * wittJ S * M = wittJ S from hM]
    _ = wittJ S := hN

theorem gram_inv (sigma : S ≃+* S) (U : GL3 S)
    (hU : gram sigma (U : Mat S) = wittJ S) :
    gram sigma (↑(U⁻¹) : Mat S) = wittJ S := by
  have hInv : (U : Mat S) * (↑(U⁻¹) : Mat S) = 1 := by
    change U.val * U.inv = 1
    exact U.val_inv
  have hD : dagger sigma (↑(U⁻¹) : Mat S) * dagger sigma (U : Mat S) = 1 := by
    rw [← dagger_mul, hInv, dagger_one]
  calc
    gram sigma (↑(U⁻¹) : Mat S) =
        dagger sigma (↑(U⁻¹) : Mat S) * wittJ S * (↑(U⁻¹) : Mat S) := rfl
    _ = dagger sigma (↑(U⁻¹) : Mat S) *
        (dagger sigma (U : Mat S) * wittJ S * (U : Mat S)) *
          (↑(U⁻¹) : Mat S) := by
      rw [show dagger sigma (U : Mat S) * wittJ S * (U : Mat S) = wittJ S from hU]
    _ = (dagger sigma (↑(U⁻¹) : Mat S) * dagger sigma (U : Mat S)) *
        wittJ S * ((U : Mat S) * (↑(U⁻¹) : Mat S)) := by
      simp only [mul_assoc]
    _ = wittJ S := by rw [hD, hInv, one_mul, mul_one]

/-- This is an actual subgroup of matrix units. Its closure proof only
needs a ring automorphism; involutivity is recorded in `ConjugationData`
when the group is interpreted as a Hermitian unitary group. -/
def unitaryGroup (sigma : S ≃+* S) : Subgroup (GL3 S) where
  carrier := {U | gram sigma (U : Mat S) = wittJ S}
  one_mem' := gram_one sigma
  mul_mem' := by
    intro U V hU hV
    exact gram_mul sigma (U : Mat S) (V : Mat S) hU hV
  inv_mem' := by
    intro U hU
    exact gram_inv sigma U hU

theorem map_dagger (f : S →+* T) (sigma : S ≃+* S) (tau : T ≃+* T)
    (hcompat : ∀ x : S, f (sigma x) = tau (f x)) (M : Mat S) :
    f.mapMatrix (dagger sigma M) = dagger tau (f.mapMatrix M) := by
  apply Matrix.ext
  intro i j
  exact hcompat (M j i)

theorem map_gram (f : S →+* T) (sigma : S ≃+* S) (tau : T ≃+* T)
    (hcompat : ∀ x : S, f (sigma x) = tau (f x)) (M : Mat S) :
    f.mapMatrix (gram sigma M) = gram tau (f.mapMatrix M) := by
  unfold gram
  rw [map_mul, map_mul, map_dagger f sigma tau hcompat, map_wittJ]

/-- Base change along a coefficient homomorphism commuting with conjugation. -/
def unitaryMap (f : S →+* T) (sigma : S ≃+* S) (tau : T ≃+* T)
    (hcompat : ∀ x : S, f (sigma x) = tau (f x)) :
    unitaryGroup sigma →* unitaryGroup tau where
  toFun U := ⟨Matrix.GeneralLinearGroup.map f U.val, by
    change gram tau (f.mapMatrix (U.val : Mat S)) = wittJ T
    rw [← map_gram f sigma tau hcompat, U.property, map_wittJ]⟩
  map_one' := by
    apply Subtype.ext
    exact (Matrix.GeneralLinearGroup.map f).map_one
  map_mul' U V := by
    apply Subtype.ext
    exact (Matrix.GeneralLinearGroup.map f).map_mul U.val V.val

@[simp]
theorem unitaryMap_val (f : S →+* T) (sigma : S ≃+* S) (tau : T ≃+* T)
    (hcompat : ∀ x : S, f (sigma x) = tau (f x)) (U : unitaryGroup sigma) :
    (unitaryMap f sigma tau hcompat U).val =
      Matrix.GeneralLinearGroup.map f U.val := rfl

/-- Under an injective coefficient map, preservation of J can also be
REFLECTED from the target ring. This supplies the exact integral/field adapter. -/
theorem map_mem_unitary_iff (f : S →+* T) (hf : Function.Injective f)
    (sigma : S ≃+* S) (tau : T ≃+* T)
    (hcompat : ∀ x : S, f (sigma x) = tau (f x)) (U : GL3 S) :
    Matrix.GeneralLinearGroup.map f U ∈ unitaryGroup tau ↔ U ∈ unitaryGroup sigma := by
  constructor
  · intro hU
    change gram sigma (U : Mat S) = wittJ S
    have h : f.mapMatrix (gram sigma (U : Mat S)) = f.mapMatrix (wittJ S) := by
      rw [map_gram f sigma tau hcompat, map_wittJ]
      exact hU
    apply Matrix.ext
    intro i j
    apply hf
    exact congrArg (fun M : Mat T => M i j) h
  · intro hU
    exact (unitaryMap f sigma tau hcompat ⟨U, hU⟩).property

end MatrixAlgebra

/-! ## 2. Actual finite-adèle coefficients and component homomorphisms -/

section Adeles

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
variable [Field K] [Algebra R K] [IsFractionRing R K]

/-- The coefficient evaluation is the existing restricted-product homomorphism. -/
def eval (w : HeightOneSpectrum R) :
    FiniteAdeleRing R K →+* w.adicCompletion K :=
  RestrictedProduct.evalRingHom
    (fun w : HeightOneSpectrum R => w.adicCompletion K) w

@[simp]
theorem eval_apply (w : HeightOneSpectrum R) (x : FiniteAdeleRing R K) :
    eval w x = x w := rfl

/-- Entrywise evaluation as a homomorphism of matrix rings. -/
def matrixEval (w : HeightOneSpectrum R) :
    Mat (FiniteAdeleRing R K) →+* Mat (w.adicCompletion K) :=
  (eval (K := K) w).mapMatrix

@[simp]
theorem matrixEval_apply (w : HeightOneSpectrum R)
    (M : Mat (FiniteAdeleRing R K)) (i j : Fin 3) :
    matrixEval w M i j = eval w (M i j) := rfl

/-- Evaluation on genuine matrix units, not entrywise scalar units. -/
def unitEval (w : HeightOneSpectrum R) :
    GL3 (FiniteAdeleRing R K) →* GL3 (w.adicCompletion K) :=
  Matrix.GeneralLinearGroup.map (eval (K := K) w)

@[simp]
theorem unitEval_val (w : HeightOneSpectrum R) (U : GL3 (FiniteAdeleRing R K)) :
    (unitEval w U : Mat (w.adicCompletion K)) =
      matrixEval w (U : Mat (FiniteAdeleRing R K)) := rfl

/-- All matrix identities will be checked at all places and all entries. -/
theorem adeleMatrix_ext {M N : Mat (FiniteAdeleRing R K)}
    (h : ∀ w : HeightOneSpectrum R, matrixEval w M = matrixEval w N) : M = N := by
  apply Matrix.ext
  intro i j
  refine IsDedekindDomain.FiniteAdeleRing.ext (K := K) ?_
  intro w
  exact congrArg (fun B : Mat (w.adicCompletion K) => B i j) (h w)

theorem adeleUnit_ext {U V : GL3 (FiniteAdeleRing R K)}
    (h : ∀ w : HeightOneSpectrum R, unitEval w U = unitEval w V) : U = V := by
  apply Units.ext
  apply adeleMatrix_ext
  intro w
  exact congrArg (fun B : GL3 (w.adicCompletion K) => (B : Mat (w.adicCompletion K)))
    (h w)

/-- A scalar supported at v and ZERO elsewhere. Integrality at v is not required. -/
def scalarSingle (v : HeightOneSpectrum R) (x : v.adicCompletion K) :
    FiniteAdeleRing R K := by
  classical
  exact RestrictedProduct.single
    (fun w : HeightOneSpectrum R => w.adicCompletionIntegers K) v x

@[simp]
theorem eval_scalarSingle_at (v : HeightOneSpectrum R) (x : v.adicCompletion K) :
    eval v (scalarSingle v x) = x := by
  classical
  exact RestrictedProduct.single_eq_same
    (fun w : HeightOneSpectrum R => w.adicCompletionIntegers K) v x

theorem eval_scalarSingle_away (v w : HeightOneSpectrum R) (x : v.adicCompletion K)
    (hw : w ≠ v) : eval w (scalarSingle v x) = 0 := by
  classical
  exact RestrictedProduct.single_eq_of_ne
    (fun w : HeightOneSpectrum R => w.adicCompletionIntegers K) x hw

/-- Evaluating the ij entry of the GLOBAL IDENTITY gives the ij entry
of the LOCAL IDENTITY, including the zero off-diagonal entries. -/
theorem eval_identity_entry (w : HeightOneSpectrum R) (i j : Fin 3) :
    eval w ((1 : Mat (FiniteAdeleRing R K)) i j) =
      (1 : Mat (w.adicCompletion K)) i j :=
  congrArg (fun B : Mat (w.adicCompletion K) => B i j)
    ((matrixEval (K := K) w).map_one)

/-! ## 3. Matrix insertion and two-sided inverses -/

/-- Entrywise `single_v(B_ij-delta_ij) + delta_ij`.
This is multiplicative and unital; in general it is NOT additive. -/
def insertMatrix (v : HeightOneSpectrum R) (B : Mat (v.adicCompletion K)) :
    Mat (FiniteAdeleRing R K) :=
  Matrix.of fun i j =>
    scalarSingle v (B i j - (1 : Mat (v.adicCompletion K)) i j) +
      (1 : Mat (FiniteAdeleRing R K)) i j

@[simp]
theorem matrixEval_insert_at (v : HeightOneSpectrum R) (B : Mat (v.adicCompletion K)) :
    matrixEval v (insertMatrix v B) = B := by
  apply Matrix.ext
  intro i j
  change eval v
    (scalarSingle v (B i j - (1 : Mat (v.adicCompletion K)) i j) +
      (1 : Mat (FiniteAdeleRing R K)) i j) = B i j
  rw [map_add, eval_scalarSingle_at, eval_identity_entry, sub_add_cancel]

theorem matrixEval_insert_away (v : HeightOneSpectrum R)
    (B : Mat (v.adicCompletion K)) (w : HeightOneSpectrum R) (hw : w ≠ v) :
    matrixEval w (insertMatrix v B) = 1 := by
  apply Matrix.ext
  intro i j
  change eval w
    (scalarSingle v (B i j - (1 : Mat (v.adicCompletion K)) i j) +
      (1 : Mat (FiniteAdeleRing R K)) i j) =
        (1 : Mat (w.adicCompletion K)) i j
  rw [map_add, eval_scalarSingle_away v w _ hw, eval_identity_entry, zero_add]

@[simp]
theorem insertMatrix_one (v : HeightOneSpectrum R) :
    insertMatrix v (1 : Mat (v.adicCompletion K)) = 1 := by
  apply adeleMatrix_ext
  intro w
  by_cases hw : w = v
  · subst w
    rw [matrixEval_insert_at, map_one]
  · rw [matrixEval_insert_away v _ w hw, map_one]

theorem insertMatrix_mul (v : HeightOneSpectrum R) (B C : Mat (v.adicCompletion K)) :
    insertMatrix v (B * C) = insertMatrix v B * insertMatrix v C := by
  apply adeleMatrix_ext
  intro w
  by_cases hw : w = v
  · subst w
    simp only [map_mul, matrixEval_insert_at]
  · rw [map_mul, matrixEval_insert_away v _ w hw,
      matrixEval_insert_away v _ w hw, matrixEval_insert_away v _ w hw, one_mul]

/-- Explicit matrix unit. Its inverse field is insertion of the LOCAL INVERSE.
Both inverse equations are verified separately at every place. -/
def insertUnit (v : HeightOneSpectrum R) (U : GL3 (v.adicCompletion K)) :
    GL3 (FiniteAdeleRing R K) where
  val := insertMatrix v (U : Mat (v.adicCompletion K))
  inv := insertMatrix v (↑(U⁻¹) : Mat (v.adicCompletion K))
  val_inv := by
    apply adeleMatrix_ext
    intro w
    by_cases hw : w = v
    · subst w
      rw [map_mul, matrixEval_insert_at, matrixEval_insert_at, map_one]
      change U.val * U.inv = 1
      exact U.val_inv
    · rw [map_mul, matrixEval_insert_away v _ w hw,
        matrixEval_insert_away v _ w hw, map_one, one_mul]
  inv_val := by
    apply adeleMatrix_ext
    intro w
    by_cases hw : w = v
    · subst w
      rw [map_mul, matrixEval_insert_at, matrixEval_insert_at, map_one]
      change U.inv * U.val = 1
      exact U.inv_val
    · rw [map_mul, matrixEval_insert_away v _ w hw,
        matrixEval_insert_away v _ w hw, map_one, one_mul]

@[simp]
theorem insertUnit_val (v : HeightOneSpectrum R) (U : GL3 (v.adicCompletion K)) :
    (insertUnit v U : Mat (FiniteAdeleRing R K)) =
      insertMatrix v (U : Mat (v.adicCompletion K)) := rfl

@[simp]
theorem insertUnit_inverse_val (v : HeightOneSpectrum R) (U : GL3 (v.adicCompletion K)) :
    (↑((insertUnit v U)⁻¹) : Mat (FiniteAdeleRing R K)) =
      insertMatrix v (↑(U⁻¹) : Mat (v.adicCompletion K)) := rfl

@[simp]
theorem insertUnit_inv (v : HeightOneSpectrum R) (U : GL3 (v.adicCompletion K)) :
    insertUnit v (U⁻¹) = (insertUnit v U)⁻¹ := Units.ext rfl

@[simp]
theorem unitEval_insert_at (v : HeightOneSpectrum R) (U : GL3 (v.adicCompletion K)) :
    unitEval v (insertUnit v U) = U := by
  apply Units.ext
  exact matrixEval_insert_at v (U : Mat (v.adicCompletion K))

theorem unitEval_insert_away (v : HeightOneSpectrum R)
    (U : GL3 (v.adicCompletion K)) (w : HeightOneSpectrum R) (hw : w ≠ v) :
    unitEval w (insertUnit v U) = 1 := by
  apply Units.ext
  exact matrixEval_insert_away v (U : Mat (v.adicCompletion K)) w hw

/-- Single-place insertion is a group homomorphism. -/
def insertUnitHom (v : HeightOneSpectrum R) :
    GL3 (v.adicCompletion K) →* GL3 (FiniteAdeleRing R K) where
  toFun := insertUnit v
  map_one' := Units.ext (insertMatrix_one v)
  map_mul' U V := Units.ext
    (insertMatrix_mul v (U : Mat (v.adicCompletion K)) (V : Mat (v.adicCompletion K)))

theorem insertUnit_injective (v : HeightOneSpectrum R) :
    Function.Injective (insertUnit (K := K) v) := by
  intro U V h
  have h' := congrArg (unitEval (K := K) v) h
  simpa only [unitEval_insert_at] using h'

/-! ## 4. Integral matrix UNIT preimages at every place -/

/-- The actual integer ring inside the completion, not its residue field. -/
abbrev Integers (w : HeightOneSpectrum R) := ↥(w.adicCompletionIntegers K)

def integerInclusion (w : HeightOneSpectrum R) :
    Integers (K := K) w →+* w.adicCompletion K :=
  (w.adicCompletionIntegers K).toSubring.subtype

@[simp]
theorem integerInclusion_apply (w : HeightOneSpectrum R) (x : Integers (K := K) w) :
    integerInclusion w x = (x : w.adicCompletion K) := rfl

def integralUnitMap (w : HeightOneSpectrum R) :
    GL3 (Integers (K := K) w) →* GL3 (w.adicCompletion K) :=
  Matrix.GeneralLinearGroup.map (integerInclusion (K := K) w)

/-- The stronger, unit-level notion of integrality: both matrix and inverse
come from one matrix unit over the local integer ring. -/
def EverywhereIntegral (U : GL3 (FiniteAdeleRing R K)) : Prop :=
  ∀ w : HeightOneSpectrum R,
    ∃ B : GL3 (Integers (K := K) w), integralUnitMap w B = unitEval w U

def insertIntegralUnit (v : HeightOneSpectrum R) (U : GL3 (Integers (K := K) v)) :
    GL3 (FiniteAdeleRing R K) :=
  insertUnit v (integralUnitMap v U)

/-- A concrete dependent family: U at v, the identity unit elsewhere.
The equality transport is explicit because the integer-ring types depend on w. -/
def localIntegralLift (v : HeightOneSpectrum R) (U : GL3 (Integers (K := K) v))
    (w : HeightOneSpectrum R) : GL3 (Integers (K := K) w) := by
  classical
  exact if h : w = v then h.symm ▸ U else 1

@[simp]
theorem localIntegralLift_at (v : HeightOneSpectrum R)
    (U : GL3 (Integers (K := K) v)) : localIntegralLift v U v = U := by
  classical
  simp [localIntegralLift]

theorem localIntegralLift_away (v : HeightOneSpectrum R)
    (U : GL3 (Integers (K := K) v)) (w : HeightOneSpectrum R) (hw : w ≠ v) :
    localIntegralLift v U w = 1 := by
  classical
  simp [localIntegralLift, hw]

theorem localIntegralLift_image (v : HeightOneSpectrum R)
    (U : GL3 (Integers (K := K) v)) (w : HeightOneSpectrum R) :
    integralUnitMap w (localIntegralLift v U w) =
      unitEval w (insertIntegralUnit v U) := by
  by_cases hw : w = v
  · subst w
    simp only [localIntegralLift_at, insertIntegralUnit, unitEval_insert_at]
  · rw [localIntegralLift_away v U w hw, map_one, insertIntegralUnit,
      unitEval_insert_away v _ w hw]

/-- The inverse preimage is the inverse of the SAME integral unit. -/
theorem localIntegralLift_inverse_image (v : HeightOneSpectrum R)
    (U : GL3 (Integers (K := K) v)) (w : HeightOneSpectrum R) :
    integralUnitMap w ((localIntegralLift v U w)⁻¹) =
      unitEval w ((insertIntegralUnit v U)⁻¹) := by
  rw [map_inv, map_inv, localIntegralLift_image]

theorem insertIntegralUnit_everywhereIntegral (v : HeightOneSpectrum R)
    (U : GL3 (Integers (K := K) v)) : EverywhereIntegral (insertIntegralUnit v U) := by
  intro w
  exact ⟨localIntegralLift v U w, localIntegralLift_image v U w⟩

/-! ## 5. The exact boundary for an adèlic conjugation fixing v -/

/-- Arithmetic conjugation data. `coordinate` has the dependent source at
`placePerm w`. `at_formula` is the same fixed-place compatibility supplied
in a cast-free form for the separately named automorphism `tau`.
Ring equivalences already preserve 0 and 1; no extra such axiom is requested. -/
structure ConjugationData (v : HeightOneSpectrum R) where
  sigma : FiniteAdeleRing R K ≃+* FiniteAdeleRing R K
  sigma_involutive : Function.Involutive sigma
  tau : v.adicCompletion K ≃+* v.adicCompletion K
  tau_involutive : Function.Involutive tau
  placePerm : Equiv.Perm (HeightOneSpectrum R)
  place_fixed : placePerm v = v
  coordinate : ∀ w : HeightOneSpectrum R,
    (placePerm w).adicCompletion K ≃+* w.adicCompletion K
  coordinate_formula : ∀ (w : HeightOneSpectrum R) (x : FiniteAdeleRing R K),
    eval w (sigma x) = coordinate w (eval (placePerm w) x)
  at_formula : ∀ x : FiniteAdeleRing R K,
    eval v (sigma x) = tau (eval v x)

theorem ConjugationData.perm_ne (v : HeightOneSpectrum R)
    (C : ConjugationData (K := K) v) (w : HeightOneSpectrum R) (hw : w ≠ v) :
    C.placePerm w ≠ v := by
  intro h
  apply hw
  exact C.placePerm.injective (h.trans C.place_fixed.symm)

theorem eval_dagger_at (v : HeightOneSpectrum R) (C : ConjugationData (K := K) v)
    (M : Mat (FiniteAdeleRing R K)) :
    matrixEval v (dagger C.sigma M) = dagger C.tau (matrixEval v M) :=
  map_dagger (eval v) C.sigma C.tau C.at_formula M

theorem eval_gram_at (v : HeightOneSpectrum R) (C : ConjugationData (K := K) v)
    (M : Mat (FiniteAdeleRing R K)) :
    matrixEval v (gram C.sigma M) = gram C.tau (matrixEval v M) :=
  map_gram (eval v) C.sigma C.tau C.at_formula M

/-- Fixing v prevents conjugation from moving its exceptional component
into any w different from v. This is where the place-permutation hypothesis
is used in the global unitary proof. -/
theorem eval_dagger_insert_away (v : HeightOneSpectrum R)
    (C : ConjugationData (K := K) v) (B : Mat (v.adicCompletion K))
    (w : HeightOneSpectrum R) (hw : w ≠ v) :
    matrixEval w (dagger C.sigma (insertMatrix v B)) = 1 := by
  have hp : C.placePerm w ≠ v := ConjugationData.perm_ne v C w hw
  apply Matrix.ext
  intro i j
  change eval w (C.sigma (insertMatrix v B j i)) =
    (1 : Mat (w.adicCompletion K)) i j
  rw [C.coordinate_formula]
  have hij : eval (C.placePerm w) (insertMatrix v B j i) =
      (1 : Mat ((C.placePerm w).adicCompletion K)) j i :=
    congrArg (fun M : Mat ((C.placePerm w).adicCompletion K) => M j i)
      (matrixEval_insert_away v B (C.placePerm w) hp)
  rw [hij]
  by_cases h : i = j
  · subst j
    simp
  · simp [Matrix.one_apply, h, Ne.symm h]

/-- A local unitary matrix gives a global unitary matrix by single insertion. -/
theorem insertUnit_mem_unitary (v : HeightOneSpectrum R)
    (C : ConjugationData (K := K) v) (U : unitaryGroup C.tau) :
    insertUnit v U.val ∈ unitaryGroup C.sigma := by
  change gram C.sigma (insertMatrix v (U.val : Mat (v.adicCompletion K))) =
    wittJ (FiniteAdeleRing R K)
  apply adeleMatrix_ext
  intro w
  by_cases hw : w = v
  · subst w
    rw [eval_gram_at v C, matrixEval_insert_at]
    change gram C.tau (U.val : Mat (v.adicCompletion K)) =
      (eval (K := K) v).mapMatrix (wittJ (FiniteAdeleRing R K))
    rw [map_wittJ]
    exact U.property
  · change matrixEval w
        (dagger C.sigma (insertMatrix v (U.val : Mat (v.adicCompletion K))) *
          wittJ (FiniteAdeleRing R K) *
            insertMatrix v (U.val : Mat (v.adicCompletion K))) =
        matrixEval w (wittJ (FiniteAdeleRing R K))
    rw [map_mul, map_mul, eval_dagger_insert_away v C _ w hw,
      matrixEval_insert_away v _ w hw, one_mul, mul_one]

/-- The actual homomorphism into the global matrix unitary subgroup. -/
def insertUnitary (v : HeightOneSpectrum R) (C : ConjugationData (K := K) v) :
    unitaryGroup C.tau →* unitaryGroup C.sigma where
  toFun U := ⟨insertUnit v U.val, insertUnit_mem_unitary v C U⟩
  map_one' := by
    apply Subtype.ext
    exact (insertUnitHom (K := K) v).map_one
  map_mul' U V := by
    apply Subtype.ext
    exact (insertUnitHom (K := K) v).map_mul U.val V.val

/-- Fixed-place evaluation restricted to the unitary subgroups. -/
def unitaryEval (v : HeightOneSpectrum R) (C : ConjugationData (K := K) v) :
    unitaryGroup C.sigma →* unitaryGroup C.tau :=
  unitaryMap (eval v) C.sigma C.tau C.at_formula

@[simp]
theorem unitaryEval_insertUnitary (v : HeightOneSpectrum R)
    (C : ConjugationData (K := K) v) (U : unitaryGroup C.tau) :
    unitaryEval v C (insertUnitary v C U) = U := by
  apply Subtype.ext
  exact unitEval_insert_at v U.val

theorem unitEval_insertUnitary_away (v : HeightOneSpectrum R)
    (C : ConjugationData (K := K) v) (U : unitaryGroup C.tau)
    (w : HeightOneSpectrum R) (hw : w ≠ v) :
    unitEval w (insertUnitary v C U).val = 1 :=
  unitEval_insert_away v U.val w hw

/-! ## 6. Restriction to the local integer ring and integral unitary insertion -/

/-- Restrict the fixed-place involution to its actual integer ring.
Forward preservation plus involutivity supplies both directions. -/
def integerConjugation (v : HeightOneSpectrum R) (C : ConjugationData (K := K) v)
    (hO : ∀ x : v.adicCompletion K,
      x ∈ v.adicCompletionIntegers K → C.tau x ∈ v.adicCompletionIntegers K) :
    Integers (K := K) v ≃+* Integers (K := K) v where
  toFun x := ⟨C.tau (x : v.adicCompletion K), hO _ x.property⟩
  invFun x := ⟨C.tau (x : v.adicCompletion K), hO _ x.property⟩
  left_inv x := Subtype.ext (C.tau_involutive (x : v.adicCompletion K))
  right_inv x := Subtype.ext (C.tau_involutive (x : v.adicCompletion K))
  map_add' x y := Subtype.ext (C.tau.map_add (x : v.adicCompletion K) (y : v.adicCompletion K))
  map_mul' x y := Subtype.ext (C.tau.map_mul (x : v.adicCompletion K) (y : v.adicCompletion K))

@[simp]
theorem integerConjugation_compat (v : HeightOneSpectrum R)
    (C : ConjugationData (K := K) v)
    (hO : ∀ x : v.adicCompletion K,
      x ∈ v.adicCompletionIntegers K → C.tau x ∈ v.adicCompletionIntegers K)
    (x : Integers (K := K) v) :
    integerInclusion v (integerConjugation v C hO x) =
      C.tau (integerInclusion v x) := rfl

/-- A matrix UNIT over the integer ring is unitary there if and only if
its image is unitary over the completed field. No determinant or residue
criterion is substituted for the exact Gram equation. -/
theorem integralUnit_mem_unitary_iff (v : HeightOneSpectrum R)
    (C : ConjugationData (K := K) v)
    (hO : ∀ x : v.adicCompletion K,
      x ∈ v.adicCompletionIntegers K → C.tau x ∈ v.adicCompletionIntegers K)
    (U : GL3 (Integers (K := K) v)) :
    integralUnitMap v U ∈ unitaryGroup C.tau ↔
      U ∈ unitaryGroup (integerConjugation v C hO) := by
  exact map_mem_unitary_iff (integerInclusion v) (fun _ _ h => Subtype.ext h)
    (integerConjugation v C hO) C.tau (integerConjugation_compat v C hO) U

/-- The concrete local integral unitary group maps to the local field group. -/
def integralUnitaryMap (v : HeightOneSpectrum R) (C : ConjugationData (K := K) v)
    (hO : ∀ x : v.adicCompletion K,
      x ∈ v.adicCompletionIntegers K → C.tau x ∈ v.adicCompletionIntegers K) :
    unitaryGroup (integerConjugation v C hO) →* unitaryGroup C.tau :=
  unitaryMap (integerInclusion v) (integerConjugation v C hO) C.tau
    (integerConjugation_compat v C hO)

/-- Integral local unitary matrices inserted into the global unitary group. -/
def insertIntegralUnitary (v : HeightOneSpectrum R) (C : ConjugationData (K := K) v)
    (hO : ∀ x : v.adicCompletion K,
      x ∈ v.adicCompletionIntegers K → C.tau x ∈ v.adicCompletionIntegers K) :
    unitaryGroup (integerConjugation v C hO) →* unitaryGroup C.sigma :=
  (insertUnitary v C).comp (integralUnitaryMap v C hO)

@[simp]
theorem insertIntegralUnitary_val (v : HeightOneSpectrum R)
    (C : ConjugationData (K := K) v)
    (hO : ∀ x : v.adicCompletion K,
      x ∈ v.adicCompletionIntegers K → C.tau x ∈ v.adicCompletionIntegers K)
    (U : unitaryGroup (integerConjugation v C hO)) :
    (insertIntegralUnitary v C hO U).val = insertIntegralUnit v U.val := rfl

@[simp]
theorem unitaryEval_insertIntegralUnitary (v : HeightOneSpectrum R)
    (C : ConjugationData (K := K) v)
    (hO : ∀ x : v.adicCompletion K,
      x ∈ v.adicCompletionIntegers K → C.tau x ∈ v.adicCompletionIntegers K)
    (U : unitaryGroup (integerConjugation v C hO)) :
    unitaryEval v C (insertIntegralUnitary v C hO U) = integralUnitaryMap v C hO U :=
  unitaryEval_insertUnitary v C (integralUnitaryMap v C hO U)

/-- Every component has a SPECIFIED integral matrix unit preimage. -/
theorem integralUnitary_component_lift (v : HeightOneSpectrum R)
    (C : ConjugationData (K := K) v)
    (hO : ∀ x : v.adicCompletion K,
      x ∈ v.adicCompletionIntegers K → C.tau x ∈ v.adicCompletionIntegers K)
    (U : unitaryGroup (integerConjugation v C hO)) (w : HeightOneSpectrum R) :
    integralUnitMap w (localIntegralLift v U.val w) =
      unitEval w (insertIntegralUnitary v C hO U).val :=
  localIntegralLift_image v U.val w

theorem insertIntegralUnitary_everywhereIntegral (v : HeightOneSpectrum R)
    (C : ConjugationData (K := K) v)
    (hO : ∀ x : v.adicCompletion K,
      x ∈ v.adicCompletionIntegers K → C.tau x ∈ v.adicCompletionIntegers K)
    (U : unitaryGroup (integerConjugation v C hO)) :
    EverywhereIntegral (insertIntegralUnitary v C hO U).val :=
  insertIntegralUnit_everywhereIntegral v U.val

/-- Ready-to-use lifting witnesses for a single-probe coset comparison:
exact local value, identity away, and unit-level integrality everywhere.
No approximation or density statement is involved. -/
theorem exists_integral_unitary_singlePlace (v : HeightOneSpectrum R)
    (C : ConjugationData (K := K) v)
    (hO : ∀ x : v.adicCompletion K,
      x ∈ v.adicCompletionIntegers K → C.tau x ∈ v.adicCompletionIntegers K)
    (U : unitaryGroup (integerConjugation v C hO)) :
    ∃ g : unitaryGroup C.sigma,
      unitaryEval v C g = integralUnitaryMap v C hO U ∧
      (∀ w : HeightOneSpectrum R, w ≠ v → unitEval w g.val = 1) ∧
      EverywhereIntegral g.val := by
  refine ⟨insertIntegralUnitary v C hO U,
    unitaryEval_insertIntegralUnitary v C hO U, ?_,
    insertIntegralUnitary_everywhereIntegral v C hO U⟩
  intro w hw
  exact unitEval_insertUnitary_away v C (integralUnitaryMap v C hO U) w hw

end Adeles

#print axioms unitEval_insert_at
#print axioms unitEval_insert_away
#print axioms insertIntegralUnit_everywhereIntegral
#print axioms insertUnit_mem_unitary
#print axioms exists_integral_unitary_singlePlace

end UnitaryAdeleSinglePlaceInsertion
