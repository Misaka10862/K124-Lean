import Mathlib

/-!
# Witt-neighbor labels: algebraic core and finite-quotient bound

Target: Lean 4.33.1, Mathlib
  0df444a360eaa60ab8c11dca51a86af692955474.

This module is based on the local counting argument supplied by 6 Pro.
Its replay log records the Lean verification and its exact scope.

This module is self-contained relative to `import Mathlib`: it does not import
any earlier generated file. It proves the ring-algebra core, the missing matrix
entry implication, a diagonal-conjugation formula, and a finite-quotient bound.
It does NOT instantiate the complete DVR unitary-group / coset construction.
Those application data are explicit parameters, not global declarations.

Convention: `herm sigma x y` is conjugate-linear in x and linear in y.
The index set is `Fin 3`, numbered 0, 1, 2.
-/

set_option autoImplicit false

namespace WittNeighborCosetCount

universe u v w

abbrev Vec (R : Type u) := Fin 3 → R

section HermitianAlgebra

variable {R : Type u} [CommRing R]

/-- The anti-diagonal Witt Hermitian pairing. -/
def herm (sigma : R ≃+* R) (x y : Vec R) : R :=
  sigma (x 0) * y 2 + sigma (x 1) * y 1 + sigma (x 2) * y 0

/-- An integral vector written relative to a fixed reference modulo pi. -/
def shift (r : Vec R) (pi : R) (u : Vec R) : Vec R :=
  fun i => r i + pi * u i

/-- Scaling in the two variables; this fixes the convention once and for all. -/
theorem herm_scale (sigma : R ≃+* R) (a b : R) (x y : Vec R) :
    herm sigma (fun i => a * x i) (fun i => b * y i) =
      (sigma a * b) * herm sigma x y := by
  simp only [herm, map_mul]
  ring

theorem herm_conj (sigma : R ≃+* R)
    (hinv : ∀ a : R, sigma (sigma a) = a) (x y : Vec R) :
    sigma (herm sigma x y) = herm sigma y x := by
  simp only [herm, map_add, map_mul, hinv]
  ring

/-- This expansion does not require division by 2 or invertibility of 2. -/
theorem herm_shift (sigma : R ≃+* R) (pi : R)
    (hpi : sigma pi = pi) (r u v : Vec R) :
    herm sigma (shift r pi u) (shift r pi v) =
      herm sigma r r + pi * herm sigma r v +
        pi * herm sigma u r + pi ^ 2 * herm sigma u v := by
  simp only [herm, shift, map_add, map_mul, hpi]
  ring

/-- Normalization by the chosen unit coordinate. -/
def normalizeUnit (a : Rˣ) (x : Vec R) : Vec R :=
  fun i => (↑(a⁻¹) : R) * x i

theorem normalizeUnit_coordinate (a : Rˣ) (x : Vec R) (j : Fin 3)
    (hx : x j = (a : R)) :
    normalizeUnit a x j = 1 := by
  simp [normalizeUnit, hx]

/-- Scaling the input by a unit does not change its normalized vector. -/
theorem normalizeUnit_rescale (c a : Rˣ) (x : Vec R) :
    normalizeUnit (c * a) (fun i => (c : R) * x i) =
      normalizeUnit a x := by
  funext i
  simp [normalizeUnit, mul_inv_rev, mul_assoc]

end HermitianAlgebra

section Cancellation

variable {R : Type u} [CommRing R] [IsDomain R]

/-- The linear term forced by exact isotropy of the reference and the lift. -/
theorem isotropic_linear_term (sigma : R ≃+* R) (pi : R)
    (hpi0 : pi ≠ 0) (hpi : sigma pi = pi) (r u : Vec R)
    (hr : herm sigma r r = 0)
    (hx : herm sigma (shift r pi u) (shift r pi u) = 0) :
    herm sigma r u + herm sigma u r + pi * herm sigma u u = 0 := by
  have hz : pi *
      (herm sigma r u + herm sigma u r + pi * herm sigma u u) = 0 := by
    calc
      _ = herm sigma (shift r pi u) (shift r pi u) := by
        rw [herm_shift sigma pi hpi, hr]
        ring
      _ = 0 := hx
  exact (mul_eq_zero.mp hz).resolve_left hpi0

/-- Exact identity underlying the label criterion. Only the first lift must
be isotropic for this identity. -/
theorem pair_difference_identity (sigma : R ≃+* R) (pi : R)
    (hpi0 : pi ≠ 0) (hpi : sigma pi = pi) (r u v : Vec R)
    (hr : herm sigma r r = 0)
    (hx : herm sigma (shift r pi u) (shift r pi u) = 0) :
    herm sigma (shift r pi u) (shift r pi v) =
      pi * (herm sigma r v - herm sigma r u) +
        pi ^ 2 * (herm sigma u v - herm sigma u u) := by
  have hl := isotropic_linear_term sigma pi hpi0 hpi r u hr hx
  rw [herm_shift sigma pi hpi, hr]
  linear_combination pi * hl

/-- The elementary cancellation needed to pass from mod pi^2 to mod pi. -/
theorem sq_dvd_linear_iff (pi : R) (hpi0 : pi ≠ 0) (s t : R) :
    pi ^ 2 ∣ pi * s + pi ^ 2 * t ↔ pi ∣ s := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w - t, ?_⟩
    apply mul_left_cancel₀ hpi0
    calc
      pi * s = (pi * s + pi ^ 2 * t) - pi ^ 2 * t := by ring
      _ = pi ^ 2 * w - pi ^ 2 * t := by rw [hw]
      _ = pi * (pi * (w - t)) := by ring
  · rintro ⟨w, hw⟩
    refine ⟨w + t, ?_⟩
    rw [hw]
    ring

/-- Quotients in `X = r + pi*u` are unique in a domain. -/
theorem shift_injective (r : Vec R) (pi : R) (hpi0 : pi ≠ 0) :
    Function.Injective (shift r pi) := by
  intro u v h
  funext i
  have hi : r i + pi * u i = r i + pi * v i := congrFun h i
  exact mul_left_cancel₀ hpi0 (add_left_cancel hi)

end Cancellation

section ResidueLabels

variable {R : Type u} [CommRing R] [IsDomain R]
variable {k : Type v} [CommRing k]

abbrev TraceZero (tau : k ≃+* k) := {t : k // t + tau t = 0}

/-- A normalized exact isotropic lift has a trace-zero residue label. -/
theorem residue_label_trace_zero (sigma : R ≃+* R)
    (hinv : ∀ a : R, sigma (sigma a) = a)
    (pi : R) (hpi0 : pi ≠ 0) (hpi : sigma pi = pi)
    (red : R →+* k) (tau : k ≃+* k)
    (hcompat : ∀ a : R, red (sigma a) = tau (red a))
    (hredpi : red pi = 0) (r u : Vec R)
    (hr : herm sigma r r = 0)
    (hx : herm sigma (shift r pi u) (shift r pi u) = 0) :
    red (herm sigma r u) + tau (red (herm sigma r u)) = 0 := by
  have hl := isotropic_linear_term sigma pi hpi0 hpi r u hr hx
  have hrho := congrArg red hl
  have hs : red (herm sigma r u) + red (herm sigma u r) = 0 := by
    simpa only [map_add, map_mul, map_zero, hredpi, zero_mul, add_zero] using hrho
  calc
    _ = red (herm sigma r u) + red (herm sigma u r) := by
      rw [← hcompat (herm sigma r u), herm_conj sigma hinv]
    _ = 0 := hs

/-- `ker(red) = (pi)` is exposed directly as an elementwise input.
This is the exact equivalence, not just the forward implication. -/
theorem pair_sq_dvd_iff_labels (sigma : R ≃+* R)
    (pi : R) (hpi0 : pi ≠ 0) (hpi : sigma pi = pi)
    (red : R →+* k) (hker : ∀ a : R, red a = 0 ↔ pi ∣ a)
    (r u v : Vec R) (hr : herm sigma r r = 0)
    (hx : herm sigma (shift r pi u) (shift r pi u) = 0) :
    pi ^ 2 ∣ herm sigma (shift r pi u) (shift r pi v) ↔
      red (herm sigma r u) = red (herm sigma r v) := by
  rw [pair_difference_identity sigma pi hpi0 hpi r u v hr hx,
    sq_dvd_linear_iff pi hpi0,
    ← hker (herm sigma r v - herm sigma r u), map_sub, sub_eq_zero]
  exact eq_comm

/-- Choose corrections after normalizing each column relative to its line.
This theorem assembles line equality and the scalar residue label. -/
theorem line_and_label_iff {A : Type w} {L : Type*}
    (sigma : R ≃+* R) (pi : R) (hpi0 : pi ≠ 0)
    (hpi : sigma pi = pi) (red : R →+* k)
    (hker : ∀ a : R, red a = 0 ↔ pi ∣ a)
    (line : A → L) (reference : L → Vec R) (correction : A → Vec R)
    (hr : ∀ l, herm sigma (reference l) (reference l) = 0)
    (hx : ∀ x, herm sigma (shift (reference (line x)) pi (correction x))
      (shift (reference (line x)) pi (correction x)) = 0)
    (x y : A) :
    (line x = line y ∧
      pi ^ 2 ∣ herm sigma
        (shift (reference (line x)) pi (correction x))
        (shift (reference (line y)) pi (correction y))) ↔
    (line x = line y ∧
      red (herm sigma (reference (line x)) (correction x)) =
      red (herm sigma (reference (line y)) (correction y))) := by
  constructor
  · rintro ⟨hline, hp⟩
    refine ⟨hline, ?_⟩
    have hp' : pi ^ 2 ∣ herm sigma
        (shift (reference (line x)) pi (correction x))
        (shift (reference (line x)) pi (correction y)) := by
      simpa only [hline] using hp
    have ht := (pair_sq_dvd_iff_labels sigma pi hpi0 hpi red hker
      (reference (line x)) (correction x) (correction y)
      (hr (line x)) (hx x)).mp hp'
    simpa only [hline] using ht
  · rintro ⟨hline, ht⟩
    refine ⟨hline, ?_⟩
    have ht' : red (herm sigma (reference (line x)) (correction x)) =
        red (herm sigma (reference (line x)) (correction y)) := by
      simpa only [hline] using ht
    have hp := (pair_sq_dvd_iff_labels sigma pi hpi0 hpi red hker
      (reference (line x)) (correction x) (correction y)
      (hr (line x)) (hx x)).mpr ht'
    simpa only [hline] using hp

end ResidueLabels

section MatrixEntry

variable {R : Type u} [CommRing R]

/-- The three potentially nonintegral entries after conjugation. -/
def ThreeDivisibilities (pi : R) (g : Matrix (Fin 3) (Fin 3) R) : Prop :=
  pi ∣ g 1 0 ∧ pi ^ 2 ∣ g 2 0 ∧ pi ∣ g 2 1

/-- Orthogonality of columns 0 and 1 supplies the missing (2,1) divisibility.
`hu` is supplied by equality of the nonzero residue lines and the local-ring
unit criterion. -/
theorem missing_divisibility (sigma : R ≃+* R) (pi : R)
    (hpi : sigma pi = pi) (g : Matrix (Fin 3) (Fin 3) R)
    (hu : IsUnit (sigma (g 0 0)))
    (horth : sigma (g 0 0) * g 2 1 + sigma (g 1 0) * g 1 1 +
      sigma (g 2 0) * g 0 1 = 0)
    (h10 : pi ∣ g 1 0) (h20 : pi ∣ g 2 0) :
    pi ∣ g 2 1 := by
  rcases h10 with ⟨b, hb⟩
  rcases h20 with ⟨c, hc⟩
  have heq : sigma (g 0 0) * g 2 1 =
      pi * (-(sigma b * g 1 1 + sigma c * g 0 1)) := by
    simp only [hb, hc, map_mul, hpi] at horth
    linear_combination horth
  exact hu.dvd_mul_left.mp ⟨-(sigma b * g 1 1 + sigma c * g 0 1), heq⟩

theorem threeDivisibilities_iff (sigma : R ≃+* R) (pi : R)
    (hpi : sigma pi = pi) (g : Matrix (Fin 3) (Fin 3) R)
    (hu : IsUnit (sigma (g 0 0)))
    (horth : sigma (g 0 0) * g 2 1 + sigma (g 1 0) * g 1 1 +
      sigma (g 2 0) * g 0 1 = 0) :
    ThreeDivisibilities pi g ↔ (pi ∣ g 1 0 ∧ pi ^ 2 ∣ g 2 0) := by
  constructor
  · intro h
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨h10, h20⟩
    have h20' : pi ∣ g 2 0 := by
      rcases h20 with ⟨c, hc⟩
      refine ⟨pi * c, ?_⟩
      rw [hc]
      ring
    exact ⟨h10, h20, missing_divisibility sigma pi hpi g hu horth h10 h20'⟩

end MatrixEntry

section ResidueMatrixCriterion

variable {R : Type u} [CommRing R]
variable {k : Type v} [CommRing k]

/-- The first reduced column is a nonzero multiple of e_0. -/
def ResidueAxis (red : R →+* k) (g : Matrix (Fin 3) (Fin 3) R) : Prop :=
  red (g 0 0) ≠ 0 ∧ red (g 1 0) = 0 ∧ red (g 2 0) = 0

/-- Both directions of the matrix criterion, including the nonzero-axis condition.
The primitive-column input comes from invertibility of the reduced matrix;
the unit input comes from the local-ring residue-unit equivalence. -/
theorem threeDivisibilities_iff_residueAxis
    (sigma : R ≃+* R) (pi : R) (hpi : sigma pi = pi)
    (red : R →+* k) (hker : ∀ c : R, red c = 0 ↔ pi ∣ c)
    (g : Matrix (Fin 3) (Fin 3) R)
    (hprimitive : ∃ i : Fin 3, red (g i 0) ≠ 0)
    (hunit : red (g 0 0) ≠ 0 → IsUnit (sigma (g 0 0)))
    (horth : sigma (g 0 0) * g 2 1 + sigma (g 1 0) * g 1 1 +
      sigma (g 2 0) * g 0 1 = 0) :
    ThreeDivisibilities pi g ↔
      (ResidueAxis red g ∧ pi ^ 2 ∣ g 2 0) := by
  constructor
  · intro h
    have hz10 : red (g 1 0) = 0 := (hker _).mpr h.1
    have hd20 : pi ∣ g 2 0 := by
      rcases h.2.1 with ⟨c, hc⟩
      refine ⟨pi * c, ?_⟩
      rw [hc]
      ring
    have hz20 : red (g 2 0) = 0 := (hker _).mpr hd20
    have hn00 : red (g 0 0) ≠ 0 := by
      rcases hprimitive with ⟨i, hi⟩
      fin_cases i
      · exact hi
      · exact False.elim (hi hz10)
      · exact False.elim (hi hz20)
    exact ⟨⟨hn00, hz10, hz20⟩, h.2.1⟩
  · rintro ⟨⟨hn00, hz10, hz20⟩, hd20⟩
    have hd10 : pi ∣ g 1 0 := (hker _).mp hz10
    exact ⟨hd10, hd20,
      missing_divisibility sigma pi hpi g (hunit hn00) horth
        hd10 ((hker _).mp hz20)⟩

end ResidueMatrixCriterion

section DiagonalConjugation

variable {F : Type u} [Field F]

/-- This is a^(-1) * g * a for a = diag(pi^(-1), 1, pi). -/
def conjugateA (pi : F) (g : Matrix (Fin 3) (Fin 3) F) :
    Matrix (Fin 3) (Fin 3) F :=
  Matrix.diagonal ![pi, 1, pi⁻¹] * g * Matrix.diagonal ![pi⁻¹, 1, pi]

theorem conjugateA_apply (pi : F) (g : Matrix (Fin 3) (Fin 3) F)
    (i j : Fin 3) :
    conjugateA pi g i j = ![pi, 1, pi⁻¹] i * g i j * ![pi⁻¹, 1, pi] j := by
  simp only [conjugateA, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem conjugateA_entries (pi : F) (hpi0 : pi ≠ 0)
    (g : Matrix (Fin 3) (Fin 3) F) :
    conjugateA pi g =
      !![g 0 0, pi * g 0 1, pi ^ 2 * g 0 2;
         g 1 0 / pi, g 1 1, pi * g 1 2;
         g 2 0 / pi ^ 2, g 2 1 / pi, g 2 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjugateA_apply, div_eq_mul_inv, pow_two] <;>
    field_simp [hpi0] <;> ring

end DiagonalConjugation

section DVRAdapter

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Discharges the scalar kernel interface for Mathlib's actual residue field. -/
theorem residue_eq_zero_iff_dvd (pi : R) (hpi : Irreducible pi) (x : R) :
    IsLocalRing.residue R x = 0 ↔ pi ∣ x := by
  rw [IsLocalRing.residue_eq_zero_iff, hpi.maximalIdeal_eq,
    Ideal.mem_span_singleton]

end DVRAdapter

section FractionFieldAdapter

variable {R : Type u} [CommRing R]
variable {F : Type v} [Field F]

/-- Integrality of a scalar quotient is exactly divisibility in the source ring.
No special fraction-field API is needed for this elementary step. -/
theorem image_div_iff_dvd (f : R →+* F) (hf : Function.Injective f)
    (pi x : R) (hpi : f pi ≠ 0) :
    (∃ c : R, f c = f x / f pi) ↔ pi ∣ x := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, hf ?_⟩
    rw [map_mul, hc]
    field_simp [hpi] <;> ring
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [hc, map_mul]
    field_simp [hpi] <;> ring

end FractionFieldAdapter

section GroupCosetAdapter

variable {G : Type u} [Group G]

/-- The right-K quotient of the double coset, parametrized on K.
Mathlib calls g*K a left coset, even though K is acting on the right. -/
def rightKCosetRel (K : Subgroup G) (a : G) : Setoid K :=
  Setoid.comap (fun k : K => (k : G) * a) (QuotientGroup.leftRel K)

theorem rightKCosetRel_iff (K : Subgroup G) (a : G) (k1 k2 : K) :
    rightKCosetRel K a k1 k2 ↔
      a⁻¹ * ((k1 : G)⁻¹ * (k2 : G)) * a ∈ K := by
  change QuotientGroup.leftRel K ((k1 : G) * a) ((k2 : G) * a) ↔ _
  rw [QuotientGroup.leftRel_apply]
  simp only [mul_inv_rev, mul_assoc]

end GroupCosetAdapter

section QuotientCounting

/-- A label constant on equivalence classes descends without choosing representatives. -/
def quotientLabel {A : Type u} {B : Type v} (s : Setoid A) (label : A → B)
    (hrespect : ∀ x y, s x y → label x = label y) : Quotient s → B :=
  Quotient.lift label hrespect

theorem quotientLabel_injective {A : Type u} {B : Type v}
    (s : Setoid A) (label : A → B)
    (hrespect : ∀ x y, s x y → label x = label y)
    (hseparate : ∀ x y, label x = label y → s x y) :
    Function.Injective (quotientLabel s label hrespect) := by
  intro u v
  refine Quotient.inductionOn₂ u v ?_
  intro x y h
  exact Quotient.sound (hseparate x y h)

/-- The finite target proves finiteness as well as the numerical bound.
This avoids an unproved use of `Nat.card` on a possibly infinite quotient. -/
theorem finite_quotient_bound {A : Type u} {L : Type v} {T : Type w}
    [Finite L] [Finite T] (s : Setoid A) (label : A → L × T)
    (hrespect : ∀ x y, s x y → label x = label y)
    (hseparate : ∀ x y, label x = label y → s x y)
    (q : ℕ) (hL : Nat.card L = q ^ 3 + 1) (hT : Nat.card T = q) :
    Finite (Quotient s) ∧ Nat.card (Quotient s) ≤ q * (q ^ 3 + 1) := by
  have hinj := quotientLabel_injective s label hrespect hseparate
  refine ⟨Finite.of_injective (quotientLabel s label hrespect) hinj, ?_⟩
  have hb := Nat.card_le_card_of_injective (quotientLabel s label hrespect) hinj
  rw [Nat.card_prod, hL, hT] at hb
  simpa only [Nat.mul_comm] using hb

end QuotientCounting

section AssembledInterface

variable {R : Type u} [CommRing R] [IsDomain R]
variable {k : Type v} [CommRing k] [Finite k]

/-- Complete conditional counting interface.

The application adapter supplies ONLY the matrix/coset criterion and normalized
column data. The trace-zero property, label descent, label separation,
finiteness and the upper bound are derived here.

The two finite-field cardinalities are deliberately visible assumptions; they
are proved mathematically in the companion note and are independent of the
DVR/matrix argument. -/
theorem finite_normalized_column_quotient
    {A : Type w} {L : Type*} [Finite L]
    (sigma : R ≃+* R) (hinv : ∀ a : R, sigma (sigma a) = a)
    (pi : R) (hpi0 : pi ≠ 0) (hpi : sigma pi = pi)
    (red : R →+* k) (tau : k ≃+* k)
    (hcompat : ∀ a : R, red (sigma a) = tau (red a))
    (hredpi : red pi = 0)
    (hker : ∀ a : R, red a = 0 ↔ pi ∣ a)
    (s : Setoid A) (line : A → L)
    (reference : L → Vec R) (correction : A → Vec R)
    (hr : ∀ l, herm sigma (reference l) (reference l) = 0)
    (hx : ∀ x, herm sigma (shift (reference (line x)) pi (correction x))
      (shift (reference (line x)) pi (correction x)) = 0)
    (hcriterion : ∀ x y, s x y ↔
      (line x = line y ∧ pi ^ 2 ∣ herm sigma
        (shift (reference (line x)) pi (correction x))
        (shift (reference (line y)) pi (correction y))))
    (q : ℕ) (hL : Nat.card L = q ^ 3 + 1)
    (hT : Nat.card (TraceZero tau) = q) :
    Finite (Quotient s) ∧ Nat.card (Quotient s) ≤ q * (q ^ 3 + 1) := by
  let tag : A → TraceZero tau := fun x =>
    ⟨red (herm sigma (reference (line x)) (correction x)),
      residue_label_trace_zero sigma hinv pi hpi0 hpi red tau hcompat hredpi
        (reference (line x)) (correction x) (hr (line x)) (hx x)⟩
  let label : A → L × TraceZero tau := fun x => (line x, tag x)
  have hiff : ∀ x y, s x y ↔ label x = label y := by
    intro x y
    rw [hcriterion x y,
      line_and_label_iff sigma pi hpi0 hpi red hker line reference correction hr hx]
    constructor
    · rintro ⟨hl, ht⟩
      apply Prod.ext
      · exact hl
      · apply Subtype.ext
        exact ht
    · intro h
      refine ⟨congrArg Prod.fst h, ?_⟩
      exact congrArg (fun z : L × TraceZero tau => (z.2 : k)) h
  exact finite_quotient_bound s label
    (fun x y h => (hiff x y).mp h)
    (fun x y h => (hiff x y).mpr h) q hL hT

end AssembledInterface

end WittNeighborCosetCount

#print axioms WittNeighborCosetCount.herm_shift
#print axioms WittNeighborCosetCount.pair_sq_dvd_iff_labels
#print axioms WittNeighborCosetCount.residue_label_trace_zero
#print axioms WittNeighborCosetCount.threeDivisibilities_iff_residueAxis
#print axioms WittNeighborCosetCount.conjugateA_entries
#print axioms WittNeighborCosetCount.residue_eq_zero_iff_dvd
#print axioms WittNeighborCosetCount.rightKCosetRel_iff
#print axioms WittNeighborCosetCount.finite_normalized_column_quotient
