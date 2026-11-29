import Mathlib

/-!
# Primitive isotropic columns of integral rank-three Witt unitary matrices

Target: Lean 4.33.1, Mathlib commit
  0df444a360eaa60ab8c11dca51a86af692955474.

The column normalization is based on the proof supplied by the 6 Pro
temporary session. Its replay log records the Lean verification.

Vectors are columns indexed by `Fin 3`, starting at zero.  `herm sigma x y`
is conjugate-linear in the FIRST variable and linear in the SECOND.
`WittUnitary sigma` consists of units in the matrix ring satisfying
  (A.map sigma).transpose * J * A = J.

The residue field is Mathlib's actual `IsLocalRing.ResidueField O`.
The residue matrix is a `Matrix.GeneralLinearGroup`, not just a matrix with an
assumed nonzero column.  Projective points use `Projectivization`.

A pivot is chosen ONCE PER PROJECTIVE POINT, not once per integral column.
References are chosen only for REALIZED residue lines.  No transitivity or
lifting theorem for every residue-isotropic line is assumed.

The chosen correction gives the reference-plus-uniformizer expression
used by WittNeighborCosetCount. Uniqueness uses cancellation of a
nonzero uniformizer.
-/

set_option autoImplicit false

noncomputable section

namespace WittPrimitiveIsotropicColumns

universe u v

abbrev Vec (R : Type u) := Fin 3 → R
abbrev Mat (R : Type u) := Matrix (Fin 3) (Fin 3) R

/-! ## 1. The form, the Gram matrix, and units in the matrix ring -/

section RingAlgebra

variable {R : Type u} [CommRing R]

/-- The standard anti-diagonal Gram matrix. -/
def J : Mat R :=
  Matrix.of fun i j => if (i : ℕ) + (j : ℕ) = 2 then 1 else 0

/-- Conjugate-linear in the first variable, linear in the second. -/
def herm (sigma : R ≃+* R) (x y : Vec R) : R :=
  sigma (x 0) * y 2 + sigma (x 1) * y 1 + sigma (x 2) * y 0

/-- No global `Star` instance is installed: conjugation is an explicit map. -/
def gram (sigma : R ≃+* R) (A : Mat R) : Mat R :=
  (A.map sigma).transpose * J * A

/-- A small, entrywise adapter from matrix preservation to the pairing. -/
theorem gram_apply (sigma : R ≃+* R) (A : Mat R) (i j : Fin 3) :
    gram sigma A i j = herm sigma (fun t => A t i) (fun t => A t j) := by
  simp [gram, J, herm, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Actual invertible integral matrices preserving `J`. -/
def WittUnitary (sigma : R ≃+* R) :=
  {A : Matrix.GeneralLinearGroup (Fin 3) R // gram sigma (A : Mat R) = J}

variable {sigma : R ≃+* R}

/-- The underlying integral matrix. -/
def matrix (A : WittUnitary sigma) : Mat R := (A.1 : Mat R)

/-- Column zero, not row zero. -/
def column (A : WittUnitary sigma) : Vec R := fun i => matrix A i 0

/-- Exact integral isotropy follows from the (0,0) Gram entry. -/
theorem column_isotropic (A : WittUnitary sigma) :
    herm sigma (column A) (column A) = 0 := by
  have h := congrArg (fun B : Mat R => B 0 0) A.2
  rw [gram_apply] at h
  change herm sigma (fun t : Fin 3 => (A.1 : Mat R) t 0)
    (fun t : Fin 3 => (A.1 : Mat R) t 0) = 0
  simpa [J] using h

theorem herm_scale (sigma : R ≃+* R) (a b : R) (x y : Vec R) :
    herm sigma (fun i => a * x i) (fun i => b * y i) =
      (sigma a * b) * herm sigma x y := by
  simp only [herm, map_mul]
  ring

theorem herm_conj (sigma : R ≃+* R)
    (hinv : Function.Involutive sigma) (x y : Vec R) :
    sigma (herm sigma x y) = herm sigma y x := by
  have hs (t : R) : sigma (sigma t) = t := hinv t
  simp only [herm, map_add, map_mul, hs]
  ring

/-- Coordinatewise reduction along an actual ring homomorphism. -/
def reduceVec {S : Type v} [CommRing S] (f : R →+* S) (x : Vec R) : Vec S :=
  fun i => f (x i)

theorem map_herm {S : Type v} [CommRing S]
    (f : R →+* S) (sigma : R ≃+* R) (tau : S ≃+* S)
    (hcompat : ∀ a : R, f (sigma a) = tau (f a)) (x y : Vec R) :
    f (herm sigma x y) = herm tau (reduceVec f x) (reduceVec f y) := by
  simp only [herm, reduceVec, map_add, map_mul, hcompat]

/-- Normalize by an ACTUAL UNIT; no division operation on the local ring is used. -/
def normalizeAt (x : Vec R) (j : Fin 3) (hx : IsUnit (x j)) : Vec R :=
  fun i => (↑(hx.unit⁻¹) : R) * x i

@[simp]
theorem normalizeAt_coordinate (x : Vec R) (j : Fin 3) (hx : IsUnit (x j)) :
    normalizeAt x j hx j = 1 := by
  exact hx.val_inv_mul

theorem normalizeAt_isotropic (sigma : R ≃+* R)
    (x : Vec R) (j : Fin 3) (hx : IsUnit (x j))
    (hiso : herm sigma x x = 0) :
    herm sigma (normalizeAt x j hx) (normalizeAt x j hx) = 0 := by
  unfold normalizeAt
  rw [herm_scale, hiso, mul_zero]

/-- Normalization is unchanged by any unit rescaling of the input. -/
theorem normalizeAt_unit_rescale (c : Rˣ) (x : Vec R) (j : Fin 3)
    (hx : IsUnit (x j)) :
    normalizeAt (fun i => (c : R) * x i) j (c.isUnit.mul hx) =
      normalizeAt x j hx := by
  have hu : (c.isUnit.mul hx).unit = c * hx.unit := Units.ext rfl
  funext i
  change (↑((c.isUnit.mul hx).unit⁻¹) : R) * ((c : R) * x i) =
    (↑(hx.unit⁻¹) : R) * x i
  rw [hu, mul_inv_rev]
  simp [mul_assoc]

/-- A column of a matrix UNIT cannot be zero.  This will be applied AFTER reduction. -/
theorem gl_column_ne_zero [Nontrivial R]
    (A : Matrix.GeneralLinearGroup (Fin 3) R) (j : Fin 3) :
    (fun i => A i j) ≠ (0 : Vec R) := by
  intro hz
  have hz' : ∀ i : Fin 3, A i j = 0 := fun i => congrFun hz i
  have hinv : (↑(A⁻¹) : Mat R) * (↑A : Mat R) = 1 := A.inv_val
  have hentry : ((↑(A⁻¹) : Mat R) * (↑A : Mat R)) j j = 1 := by
    simpa using congrArg (fun B : Mat R => B j j) hinv
  have hzero : ((↑(A⁻¹) : Mat R) * (↑A : Mat R)) j j = 0 := by
    simp [Matrix.mul_apply, hz']
  exact zero_ne_one (hzero.symm.trans hentry)

end RingAlgebra

/-! ## 2. A coordinate selected by the projective LINE -/

section ProjectiveGeometry

variable {k : Type u} [Field k]

theorem exists_nonzero_coordinate (x : Vec k) (hx : x ≠ 0) :
    ∃ j : Fin 3, x j ≠ 0 := by
  classical
  by_contra h
  push_neg at h
  exact hx (funext h)

/-- A single pivot for each projective point. This is not a column-dependent choice. -/
def pivot (L : Projectivization k (Vec k)) : Fin 3 :=
  Classical.choose (exists_nonzero_coordinate L.rep L.rep_nonzero)

theorem pivot_rep_ne_zero (L : Projectivization k (Vec k)) :
    L.rep (pivot L) ≠ 0 :=
  Classical.choose_spec (exists_nonzero_coordinate L.rep L.rep_nonzero)

/-- Every representative of a fixed line is nonzero in that line's selected coordinate. -/
theorem pivot_ne_zero_of_mk_eq (x : Vec k) (hx : x ≠ 0)
    (L : Projectivization k (Vec k)) (hL : Projectivization.mk k x hx = L) :
    x (pivot L) ≠ 0 := by
  have hm : Projectivization.mk k L.rep L.rep_nonzero =
      Projectivization.mk k x hx := (Projectivization.mk_rep L).trans hL.symm
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).mp hm
  intro hz
  apply pivot_rep_ne_zero L
  have hi := congrFun hc (pivot L)
  simpa only [Pi.smul_apply, smul_eq_mul, hz, mul_zero] using hi.symm

/-- Equality of projective points becomes equality of vectors once the same
coordinate of both vectors is 1. -/
theorem eq_of_projective_eq_of_coordinate_one
    (x y : Vec k) (hx : x ≠ 0) (hy : y ≠ 0) (j : Fin 3)
    (hxj : x j = 1) (hyj : y j = 1)
    (hL : Projectivization.mk k x hx = Projectivization.mk k y hy) :
    x = y := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).mp hL
  have hc1 : c = 1 := by
    simpa only [Pi.smul_apply, smul_eq_mul, hxj, hyj, mul_one] using congrFun hc j
  have hyx : y = x := by simpa only [hc1, one_smul] using hc
  exact hyx.symm

/-- The existential presentation makes the isotropy property independent of
which representative the projectivization implementation happens to choose. -/
def IsotropicPoint (tau : k ≃+* k) :=
  {L : Projectivization k (Vec k) //
    ∃ (x : Vec k) (hx : x ≠ 0),
      Projectivization.mk k x hx = L ∧ herm tau x x = 0}

end ProjectiveGeometry

/-! ## 3. Reduction, primitive columns, and linewise normalization -/

section LocalColumns

variable {O : Type u} [CommRing O] [IsDomain O] [IsLocalRing O]

abbrev Residue (O : Type u) [CommRing O] [IsLocalRing O] :=
  IsLocalRing.ResidueField O

/-- The canonical conjugation on the actual residue field. -/
def residueConjugation (sigma : O ≃+* O) : Residue O ≃+* Residue O :=
  IsLocalRing.ResidueField.mapEquiv sigma

@[simp]
theorem residueConjugation_residue (sigma : O ≃+* O) (a : O) :
    residueConjugation sigma (IsLocalRing.residue O a) =
      IsLocalRing.residue O (sigma a) := by
  exact IsLocalRing.ResidueField.map_residue (sigma : O →+* O) a

theorem residueConjugation_involutive (sigma : O ≃+* O)
    (hinv : Function.Involutive sigma) :
    Function.Involutive (residueConjugation sigma) := by
  intro a
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective (R := O) a
  simp only [residueConjugation_residue]
  exact congrArg (IsLocalRing.residue O) (hinv r)

/-- An explicitly supplied residue automorphism is automatically the canonical one
as soon as it intertwines reduction. -/
theorem residueConjugation_eq_of_compatible (sigma : O ≃+* O)
    (tau : Residue O ≃+* Residue O)
    (hcompat : ∀ r : O,
      IsLocalRing.residue O (sigma r) = tau (IsLocalRing.residue O r)) :
    residueConjugation sigma = tau := by
  apply RingEquiv.ext
  intro a
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective (R := O) a
  exact (residueConjugation_residue sigma r).trans (hcompat r)

variable {sigma : O ≃+* O}

/-- Reduction preserves invertibility: this is a unit in the residue matrix ring. -/
def reducedMatrix (A : WittUnitary sigma) :
    Matrix.GeneralLinearGroup (Fin 3) (Residue O) :=
  Matrix.GeneralLinearGroup.map (IsLocalRing.residue O) A.1

def reducedColumn (A : WittUnitary sigma) : Vec (Residue O) :=
  reduceVec (IsLocalRing.residue O) (column A)

@[simp]
theorem reducedMatrix_column (A : WittUnitary sigma) (i : Fin 3) :
    reducedMatrix A i 0 = reducedColumn A i := rfl

/-- NONZERO IS PROVED, not supplied as an extra input. -/
theorem reducedColumn_ne_zero (A : WittUnitary sigma) :
    reducedColumn A ≠ 0 := by
  simpa only [reducedMatrix_column] using gl_column_ne_zero (reducedMatrix A) 0

/-- In particular the integral column itself is nonzero. -/
theorem column_ne_zero (A : WittUnitary sigma) :
    column A ≠ 0 := by
  intro h
  apply reducedColumn_ne_zero A
  funext i
  simp only [reducedColumn, reduceVec, h, Pi.zero_apply, map_zero]

theorem reducedColumn_isotropic (A : WittUnitary sigma) :
    herm (residueConjugation sigma) (reducedColumn A) (reducedColumn A) = 0 := by
  calc
    _ = IsLocalRing.residue O (herm sigma (column A) (column A)) :=
      (map_herm (IsLocalRing.residue O) sigma (residueConjugation sigma)
        (fun r => (residueConjugation_residue sigma r).symm) (column A) (column A)).symm
    _ = 0 := by rw [column_isotropic, map_zero]

/-- The genuine projective point associated to the residue column. -/
def line (A : WittUnitary sigma) : Projectivization (Residue O) (Vec (Residue O)) :=
  Projectivization.mk (Residue O) (reducedColumn A) (reducedColumn_ne_zero A)

def isotropicPoint (A : WittUnitary sigma) :
    IsotropicPoint (residueConjugation sigma) :=
  ⟨line A, reducedColumn A, reducedColumn_ne_zero A, rfl, reducedColumn_isotropic A⟩

/-- The same field-theoretic pivot is valid for every integral lift of its line. -/
theorem column_pivot_isUnit (A : WittUnitary sigma) :
    IsUnit (column A (pivot (line A))) := by
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  exact pivot_ne_zero_of_mk_eq (reducedColumn A) (reducedColumn_ne_zero A) (line A) rfl

/-- Primitive means at least one coordinate is a unit in this local-ring interface. -/
theorem column_primitive (A : WittUnitary sigma) :
    ∃ j : Fin 3, IsUnit (column A j) :=
  ⟨pivot (line A), column_pivot_isUnit A⟩

/-- The normalization factor is the inverse of the chosen unit coordinate. -/
def normalizedColumn (A : WittUnitary sigma) : Vec O :=
  normalizeAt (column A) (pivot (line A)) (column_pivot_isUnit A)

@[simp]
theorem normalizedColumn_coordinate (A : WittUnitary sigma) :
    normalizedColumn A (pivot (line A)) = 1 :=
  normalizeAt_coordinate _ _ _

theorem normalizedColumn_isotropic (A : WittUnitary sigma) :
    herm sigma (normalizedColumn A) (normalizedColumn A) = 0 :=
  normalizeAt_isotropic sigma _ _ _ (column_isotropic A)

theorem normalizedColumn_primitive (A : WittUnitary sigma) :
    ∃ j : Fin 3, IsUnit (normalizedColumn A j) := by
  refine ⟨pivot (line A), ?_⟩
  rw [normalizedColumn_coordinate]
  exact isUnit_one

theorem normalizedColumn_ne_zero (A : WittUnitary sigma) :
    normalizedColumn A ≠ 0 := by
  intro h
  have hi := congrFun h (pivot (line A))
  simpa only [normalizedColumn_coordinate, Pi.zero_apply, one_ne_zero] using hi

def reducedNormalizedColumn (A : WittUnitary sigma) : Vec (Residue O) :=
  reduceVec (IsLocalRing.residue O) (normalizedColumn A)

@[simp]
theorem reducedNormalizedColumn_coordinate (A : WittUnitary sigma) :
    reducedNormalizedColumn A (pivot (line A)) = 1 := by
  simp only [reducedNormalizedColumn, reduceVec, normalizedColumn_coordinate, map_one]

theorem reducedNormalizedColumn_ne_zero (A : WittUnitary sigma) :
    reducedNormalizedColumn A ≠ 0 := by
  intro h
  have hi := congrFun h (pivot (line A))
  simpa only [reducedNormalizedColumn_coordinate, Pi.zero_apply, one_ne_zero] using hi

/-- Normalization changes the residue representative by a nonzero scalar only. -/
theorem normalizedColumn_line (A : WittUnitary sigma) :
    Projectivization.mk (Residue O) (reducedNormalizedColumn A)
      (reducedNormalizedColumn_ne_zero A) = line A := by
  apply (Projectivization.mk_eq_mk_iff' (Residue O) _ _ _ _).mpr
  refine ⟨IsLocalRing.residue O
    (↑((column_pivot_isUnit A).unit⁻¹) : O), ?_⟩
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, reducedColumn,
    reducedNormalizedColumn, reduceVec, normalizedColumn, normalizeAt, map_mul]

/-- The central normalization theorem: same residue line implies the SAME
coordinatewise residue vector after normalization. -/
theorem normalizedColumn_reduction_eq (A B : WittUnitary sigma)
    (hline : line A = line B) :
    reducedNormalizedColumn A = reducedNormalizedColumn B := by
  apply eq_of_projective_eq_of_coordinate_one
    (reducedNormalizedColumn A) (reducedNormalizedColumn B)
    (reducedNormalizedColumn_ne_zero A) (reducedNormalizedColumn_ne_zero B)
    (pivot (line A))
  · exact reducedNormalizedColumn_coordinate A
  · rw [hline]
    exact reducedNormalizedColumn_coordinate B
  · exact (normalizedColumn_line A).trans
      (hline.trans (normalizedColumn_line B).symm)

theorem normalizedColumn_residue_eq (A B : WittUnitary sigma)
    (hline : line A = line B) (i : Fin 3) :
    IsLocalRing.residue O (normalizedColumn A i) =
      IsLocalRing.residue O (normalizedColumn B i) :=
  congrFun (normalizedColumn_reduction_eq A B hline) i

/-- Conversely, equality of normalized residue vectors implies equality of lines. -/
theorem line_eq_of_normalizedColumn_reduction_eq (A B : WittUnitary sigma)
    (h : reducedNormalizedColumn A = reducedNormalizedColumn B) :
    line A = line B := by
  have hm : Projectivization.mk (Residue O) (reducedNormalizedColumn A)
      (reducedNormalizedColumn_ne_zero A) =
      Projectivization.mk (Residue O) (reducedNormalizedColumn B)
        (reducedNormalizedColumn_ne_zero B) := by
    apply (Projectivization.mk_eq_mk_iff' (Residue O) _ _ _ _).mpr
    exact ⟨1, by simpa only [one_smul] using h.symm⟩
  exact (normalizedColumn_line A).symm.trans (hm.trans (normalizedColumn_line B))

/-- Comparison with the usual `x*z^q + y*y^q + z*x^q` convention.  The
Frobenius identification is explicit input, not inferred from the local ring. -/
theorem reducedColumn_frobenius_isotropic (q : ℕ)
    (hfrob : ∀ t : Residue O, residueConjugation sigma t = t ^ q)
    (A : WittUnitary sigma) :
    reducedColumn A 0 * (reducedColumn A 2) ^ q +
      reducedColumn A 1 * (reducedColumn A 1) ^ q +
      reducedColumn A 2 * (reducedColumn A 0) ^ q = 0 := by
  calc
    _ = herm (residueConjugation sigma) (reducedColumn A) (reducedColumn A) := by
      simp only [herm, hfrob]
      ring
    _ = 0 := reducedColumn_isotropic A

/-! ## 4. References for realized lines; exact integral corrections -/

/-- A line together with the FACT that it is realized by an integral unitary matrix.
This subtype does not claim that every residue-isotropic line is realized. -/
def RealizedLine (sigma : O ≃+* O) :=
  {L : Projectivization (Residue O) (Vec (Residue O)) //
    ∃ A : WittUnitary sigma, line A = L}

def realizedLine (A : WittUnitary sigma) : RealizedLine sigma :=
  ⟨line A, A, rfl⟩

def referenceMatrix (L : RealizedLine sigma) : WittUnitary sigma :=
  Classical.choose L.2

theorem referenceMatrix_line (L : RealizedLine sigma) :
    line (referenceMatrix L) = L.1 := Classical.choose_spec L.2

/-- Realized lines embed into the genuine isotropic projective-point type. -/
def realizedIsotropicPoint (L : RealizedLine sigma) :
    IsotropicPoint (residueConjugation sigma) :=
  ⟨L.1, reducedColumn (referenceMatrix L), reducedColumn_ne_zero (referenceMatrix L),
    referenceMatrix_line L, reducedColumn_isotropic (referenceMatrix L)⟩

theorem realizedIsotropicPoint_injective :
    Function.Injective (realizedIsotropicPoint (sigma := sigma)) := by
  intro L M h
  apply Subtype.ext
  exact congrArg (fun P : IsotropicPoint (residueConjugation sigma) => P.val) h

/-- The actual first column of the selected integral unitary matrix. -/
def rawReference (L : RealizedLine sigma) : Vec O := column (referenceMatrix L)

/-- The normalized reference used in the label calculation.  This is a UNIT
multiple of `rawReference`, so it remains primitive and exactly isotropic. -/
def reference (L : RealizedLine sigma) : Vec O := normalizedColumn (referenceMatrix L)

theorem rawReference_primitive (L : RealizedLine sigma) :
    ∃ j : Fin 3, IsUnit (rawReference L j) := column_primitive (referenceMatrix L)

theorem rawReference_isotropic (L : RealizedLine sigma) :
    herm sigma (rawReference L) (rawReference L) = 0 :=
  column_isotropic (referenceMatrix L)

@[simp]
theorem reference_coordinate (L : RealizedLine sigma) :
    reference L (pivot L.1) = 1 := by
  have h := normalizedColumn_coordinate (referenceMatrix L)
  simpa only [reference, referenceMatrix_line] using h

theorem reference_primitive (L : RealizedLine sigma) :
    ∃ j : Fin 3, IsUnit (reference L j) := by
  refine ⟨pivot L.1, ?_⟩
  rw [reference_coordinate]
  exact isUnit_one

theorem reference_isotropic (L : RealizedLine sigma) :
    herm sigma (reference L) (reference L) = 0 :=
  normalizedColumn_isotropic (referenceMatrix L)

theorem reference_residue_ne_zero (L : RealizedLine sigma) :
    reduceVec (IsLocalRing.residue O) (reference L) ≠ 0 :=
  reducedNormalizedColumn_ne_zero (referenceMatrix L)

theorem reference_projectiveLine (L : RealizedLine sigma) :
    Projectivization.mk (Residue O)
      (reduceVec (IsLocalRing.residue O) (reference L))
      (reference_residue_ne_zero L) = L.1 :=
  (normalizedColumn_line (referenceMatrix L)).trans (referenceMatrix_line L)

theorem normalizedColumn_residue_eq_reference
    (L : RealizedLine sigma) (A : WittUnitary sigma)
    (hline : line A = L.1) (i : Fin 3) :
    IsLocalRing.residue O (normalizedColumn A i) =
      IsLocalRing.residue O (reference L i) :=
  normalizedColumn_residue_eq A (referenceMatrix L)
    (hline.trans (referenceMatrix_line L).symm) i

/-- The generator hypothesis is used precisely here. -/
theorem residue_eq_zero_iff_pi_dvd (pi : O)
    (hmax : IsLocalRing.maximalIdeal O = Ideal.span ({pi} : Set O)) (a : O) :
    IsLocalRing.residue O a = 0 ↔ pi ∣ a := by
  rw [IsLocalRing.residue_eq_zero_iff, hmax, Ideal.mem_span_singleton]

theorem residue_eq_iff_pi_dvd_sub (pi : O)
    (hmax : IsLocalRing.maximalIdeal O = Ideal.span ({pi} : Set O)) (a b : O) :
    IsLocalRing.residue O a = IsLocalRing.residue O b ↔ pi ∣ a - b := by
  calc
    _ ↔ IsLocalRing.residue O (a - b) = 0 := by rw [map_sub, sub_eq_zero]
    _ ↔ pi ∣ a - b := residue_eq_zero_iff_pi_dvd pi hmax (a - b)

theorem normalizedColumn_congruent (pi : O)
    (hmax : IsLocalRing.maximalIdeal O = Ideal.span ({pi} : Set O))
    (A B : WittUnitary sigma) (hline : line A = line B) (i : Fin 3) :
    pi ∣ normalizedColumn A i - normalizedColumn B i :=
  (residue_eq_iff_pi_dvd_sub pi hmax _ _).mp
    (normalizedColumn_residue_eq A B hline i)

/-- Existence is proved coordinatewise from membership in the principal maximal ideal. -/
theorem exists_correction (pi : O)
    (hmax : IsLocalRing.maximalIdeal O = Ideal.span ({pi} : Set O))
    (L : RealizedLine sigma) (A : WittUnitary sigma) (hline : line A = L.1) :
    ∃ c : Vec O, normalizedColumn A = fun i => reference L i + pi * c i := by
  classical
  have hd : ∀ i : Fin 3, ∃ t : O,
      normalizedColumn A i - reference L i = pi * t := by
    intro i
    exact (residue_eq_iff_pi_dvd_sub pi hmax _ _).mp
      (normalizedColumn_residue_eq_reference L A hline i)
  choose c hc using hd
  refine ⟨c, ?_⟩
  funext i
  have hi := hc i
  linear_combination hi

/-- Chosen corrections; the theorem above, rather than a new assumption,
supplies the existence proof. -/
def correction (pi : O)
    (hmax : IsLocalRing.maximalIdeal O = Ideal.span ({pi} : Set O))
    (A : WittUnitary sigma) : Vec O :=
  Classical.choose (exists_correction pi hmax (realizedLine A) A rfl)

theorem normalizedColumn_eq_reference_add_pi_correction (pi : O)
    (hmax : IsLocalRing.maximalIdeal O = Ideal.span ({pi} : Set O))
    (A : WittUnitary sigma) :
    normalizedColumn A =
      fun i => reference (realizedLine A) i + pi * correction pi hmax A i :=
  Classical.choose_spec (exists_correction pi hmax (realizedLine A) A rfl)

/-- Exact isotropy of `reference + pi * correction`, not merely isotropy modulo pi. -/
theorem reference_add_pi_correction_isotropic (pi : O)
    (hmax : IsLocalRing.maximalIdeal O = Ideal.span ({pi} : Set O))
    (A : WittUnitary sigma) :
    herm sigma
      (fun i => reference (realizedLine A) i + pi * correction pi hmax A i)
      (fun i => reference (realizedLine A) i + pi * correction pi hmax A i) = 0 := by
  rw [← normalizedColumn_eq_reference_add_pi_correction]
  exact normalizedColumn_isotropic A

/-- Uniqueness uses cancellation in the domain and therefore explicitly requires pi != 0. -/
theorem correction_unique (pi : O)
    (hmax : IsLocalRing.maximalIdeal O = Ideal.span ({pi} : Set O))
    (hpi0 : pi ≠ 0) (A : WittUnitary sigma) (c : Vec O)
    (hc : normalizedColumn A = fun i => reference (realizedLine A) i + pi * c i) :
    correction pi hmax A = c := by
  funext i
  have h := congrFun
    ((normalizedColumn_eq_reference_add_pi_correction pi hmax A).symm.trans hc) i
  exact mul_left_cancel₀ hpi0 (add_left_cancel h)

theorem correction_pivot_zero (pi : O)
    (hmax : IsLocalRing.maximalIdeal O = Ideal.span ({pi} : Set O))
    (hpi0 : pi ≠ 0) (A : WittUnitary sigma) :
    correction pi hmax A (pivot (line A)) = 0 := by
  have hi := congrFun (normalizedColumn_eq_reference_add_pi_correction pi hmax A)
    (pivot (line A))
  have hr : reference (realizedLine A) (pivot (line A)) = 1 :=
    reference_coordinate (realizedLine A)
  have hz : pi * correction pi hmax A (pivot (line A)) = 0 := by
    rw [normalizedColumn_coordinate, hr] at hi
    linear_combination -hi
  exact (mul_eq_zero.mp hz).resolve_left hpi0

/-- Unit normalization preserves every scalar divisibility test of the pairing. -/
theorem dvd_normalized_pair_iff (d : O) (A B : WittUnitary sigma) :
    d ∣ herm sigma (normalizedColumn A) (normalizedColumn B) ↔
      d ∣ herm sigma (column A) (column B) := by
  unfold normalizedColumn normalizeAt
  rw [herm_scale]
  apply IsUnit.dvd_mul_left
  exact (((column_pivot_isUnit A).unit⁻¹).isUnit.map sigma.toRingHom).mul
    ((column_pivot_isUnit B).unit⁻¹).isUnit

end LocalColumns

end WittPrimitiveIsotropicColumns

end

#print axioms WittPrimitiveIsotropicColumns.reducedColumn_ne_zero
#print axioms WittPrimitiveIsotropicColumns.reducedColumn_isotropic
#print axioms WittPrimitiveIsotropicColumns.normalizedColumn_reduction_eq
#print axioms WittPrimitiveIsotropicColumns.realizedIsotropicPoint_injective
#print axioms WittPrimitiveIsotropicColumns.normalizedColumn_eq_reference_add_pi_correction
#print axioms WittPrimitiveIsotropicColumns.reference_add_pi_correction_isotropic
#print axioms WittPrimitiveIsotropicColumns.dvd_normalized_pair_iff
