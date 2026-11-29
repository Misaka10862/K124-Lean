import Mathlib

/-!
# Two charts for the Hermitian isotropic lines in dimension three

Target: Lean 4.33.1, Mathlib
  0df444a360eaa60ab8c11dca51a86af692955474.

This file is based on the two-chart Lean proof supplied by the 6 Pro
temporary session. Its replay and axiom report record the validation at
the pinned Mathlib version.

The projective space is Mathlib's `Projectivization`, not a new quotient.
Coordinates are functions `Fin 3 -> E`, written `![x, y, z]`.
The affine chart stores `(v, u)` as a dependent pair, and represents `[u:v:1]`.

The geometric core needs only a field and a positive prime exponent.
`card_isotropicLine_of_fibers` exposes the exact finite-fiber input.
`card_isotropicLine` discharges that input for a degree-two extension of
`ZMod p`, using the library's field trace, norm, and rank-nullity theorem.
No assumption excluding characteristic two is made.
-/

set_option autoImplicit false

noncomputable section

namespace HermitianIsotropicLineCharts

universe u

abbrev Vec (E : Type u) := Fin 3 → E

section Geometry

variable {E : Type u} [Field E]

/-- The diagonal value of the standard Witt Hermitian form. -/
def form (p : ℕ) (w : Vec E) : E :=
  w 0 * (w 2) ^ p + w 1 * (w 1) ^ p + w 2 * (w 0) ^ p

/-- The normalized vector on the chart with nonzero last coordinate. -/
def affineVec (u v : E) : Vec E := ![u, v, 1]

/-- The unique point at infinity. -/
def infinityVec : Vec E := ![1, 0, 0]

/-- A projective point admitting a nonzero isotropic representative. -/
def IsotropicLine (p : ℕ) (E : Type u) [Field E] :=
  {L : Projectivization E (Vec E) //
    ∃ (w : Vec E) (hw : w ≠ 0),
      Projectivization.mk E w hw = L ∧ form p w = 0}

/-- The order of the fields is deliberately `(v, u)`, to count a fiber over `v`. -/
abbrev AffineChart (p : ℕ) (E : Type u) [Field E] :=
  Σ v : E, {u : E // u + u ^ p = -(v * v ^ p)}

/-- Affine chart, disjoint union with one point at infinity. -/
abbrev Chart (p : ℕ) (E : Type u) [Field E] :=
  AffineChart p E ⊕ Unit

theorem affineVec_ne_zero (u v : E) : affineVec u v ≠ 0 := by
  intro h
  have h2 := congrFun h (2 : Fin 3)
  simpa [affineVec] using h2

theorem infinityVec_ne_zero : (infinityVec : Vec E) ≠ 0 := by
  intro h
  have h0 := congrFun h (0 : Fin 3)
  simpa [infinityVec] using h0

/-- Homogeneity is the reason isotropy is a property of a line. -/
theorem form_smul (p : ℕ) (c : E) (w : Vec E) :
    form p (c • w) = (c * c ^ p) * form p w := by
  simp only [form, Pi.smul_apply, smul_eq_mul, mul_pow]
  ring

/-- Explicit independence of the chosen nonzero representative. -/
theorem form_eq_zero_of_projective_eq (p : ℕ)
    {v w : Vec E} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : Projectivization.mk E v hv = Projectivization.mk E w hw)
    (hiso : form p v = 0) : form p w = 0 := by
  rcases (Projectivization.mk_eq_mk_iff' E v w hv hw).mp h with ⟨c, hc⟩
  have hc0 : c ≠ 0 := by
    intro h0
    apply hv
    calc
      v = c • w := hc.symm
      _ = 0 := by rw [h0, zero_smul]
  have hmul : (c * c ^ p) * form p w = 0 := by
    rw [← form_smul p c w, hc]
    exact hiso
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hc0 (pow_ne_zero p hc0))

theorem form_affineVec (p : ℕ) (u v : E) :
    form p (affineVec u v) = u + v * v ^ p + u ^ p := by
  simp [form, affineVec]

theorem affine_isotropic_iff (p : ℕ) (u v : E) :
    form p (affineVec u v) = 0 ↔ u + u ^ p = -(v * v ^ p) := by
  rw [form_affineVec]
  constructor <;> intro h <;> linear_combination h

theorem form_infinityVec (p : ℕ) [Fact p.Prime] :
    form p (infinityVec : Vec E) = 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  simp [form, infinityVec, hp]

/-- Actual normalization, not just existence of some projective representative. -/
theorem normalize_vector (w : Vec E) (hz : w 2 ≠ 0) :
    (w 2)⁻¹ • w = affineVec (w 0 / w 2) (w 1 / w 2) := by
  funext i
  fin_cases i <;>
    simp [affineVec, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm, hz]

/-- The normalized vector is on the same projective line. -/
theorem normalize_projective (w : Vec E) (hw : w ≠ 0) (hz : w 2 ≠ 0) :
    Projectivization.mk E w hw =
      Projectivization.mk E (affineVec (w 0 / w 2) (w 1 / w 2))
        (affineVec_ne_zero _ _) := by
  symm
  apply (Projectivization.mk_eq_mk_iff' E _ _ _ _).mpr
  exact ⟨(w 2)⁻¹, normalize_vector w hz⟩

/-- The equation in the nonzero-last-coordinate chart. -/
theorem normalized_equation (p : ℕ) (w : Vec E) (hz : w 2 ≠ 0)
    (hiso : form p w = 0) :
    w 0 / w 2 + (w 0 / w 2) ^ p =
      -((w 1 / w 2) * (w 1 / w 2) ^ p) := by
  apply (affine_isotropic_iff p _ _).mp
  rw [← normalize_vector w hz, form_smul, hiso, mul_zero]

/-- Two normalized affine representatives determine the same line exactly
when both their coordinates agree. -/
theorem affine_mk_eq_iff (u v u' v' : E) :
    Projectivization.mk E (affineVec u v) (affineVec_ne_zero u v) =
      Projectivization.mk E (affineVec u' v') (affineVec_ne_zero u' v') ↔
      u = u' ∧ v = v' := by
  constructor
  · intro h
    rcases (Projectivization.mk_eq_mk_iff' E _ _ _ _).mp h with ⟨c, hc⟩
    have hc1 : c = 1 := by
      simpa [affineVec, Pi.smul_apply, smul_eq_mul] using
        congrFun hc (2 : Fin 3)
    have hu : u' = u := by
      simpa [affineVec, Pi.smul_apply, smul_eq_mul, hc1] using
        congrFun hc (0 : Fin 3)
    have hv : v' = v := by
      simpa [affineVec, Pi.smul_apply, smul_eq_mul, hc1] using
        congrFun hc (1 : Fin 3)
    exact ⟨hu.symm, hv.symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Explicit uniqueness formula for normalizing an arbitrary vector. -/
theorem normalized_coordinates_unique (w : Vec E) (hw : w ≠ 0)
    (hz : w 2 ≠ 0) (u v : E) :
    Projectivization.mk E w hw =
      Projectivization.mk E (affineVec u v) (affineVec_ne_zero u v) ↔
      u = w 0 / w 2 ∧ v = w 1 / w 2 := by
  rw [normalize_projective w hw hz, affine_mk_eq_iff]
  constructor
  · rintro ⟨hu, hv⟩
    exact ⟨hu.symm, hv.symm⟩
  · rintro ⟨hu, hv⟩
    exact ⟨hu.symm, hv.symm⟩

/-- At infinity, isotropy forces the middle coordinate to vanish. -/
theorem zero_last_coordinates (p : ℕ) [Fact p.Prime]
    (w : Vec E) (hw : w ≠ 0) (hiso : form p w = 0) (hz : w 2 = 0) :
    w 1 = 0 ∧ w 0 ≠ 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hyprod : w 1 * (w 1) ^ p = 0 := by
    simpa [form, hz, hp] using hiso
  have hy : w 1 = 0 := by
    by_contra hy
    exact (mul_ne_zero hy (pow_ne_zero p hy)) hyprod
  refine ⟨hy, ?_⟩
  intro hx
  apply hw
  funext i
  fin_cases i <;> simp [hx, hy, hz]

/-- The entire zero-last-coordinate chart is the single point `[1:0:0]`. -/
theorem projective_eq_infinity_of_last_zero (p : ℕ) [Fact p.Prime]
    (w : Vec E) (hw : w ≠ 0) (hiso : form p w = 0) (hz : w 2 = 0) :
    Projectivization.mk E w hw =
      Projectivization.mk E (infinityVec : Vec E) infinityVec_ne_zero := by
  obtain ⟨hy, hx⟩ := zero_last_coordinates p w hw hiso hz
  apply (Projectivization.mk_eq_mk_iff' E _ _ _ _).mpr
  refine ⟨w 0, ?_⟩
  funext i
  fin_cases i <;> simp [infinityVec, Pi.smul_apply, smul_eq_mul, hy, hz]

theorem projective_eq_infinity_iff (p : ℕ) [Fact p.Prime]
    (w : Vec E) (hw : w ≠ 0) (hiso : form p w = 0) :
    Projectivization.mk E w hw =
      Projectivization.mk E (infinityVec : Vec E) infinityVec_ne_zero ↔
      w 2 = 0 := by
  constructor
  · intro h
    rcases (Projectivization.mk_eq_mk_iff' E _ _ _ _).mp h with ⟨c, hc⟩
    simpa [infinityVec, Pi.smul_apply, smul_eq_mul] using
      (congrFun hc (2 : Fin 3)).symm
  · exact projective_eq_infinity_of_last_zero p w hw hiso

/-- An affine solution gives an actual isotropic projective line. -/
def affinePoint (p : ℕ) (c : AffineChart p E) : IsotropicLine p E :=
  ⟨Projectivization.mk E (affineVec c.2.1 c.1) (affineVec_ne_zero _ _),
    ⟨affineVec c.2.1 c.1, affineVec_ne_zero _ _, rfl,
      (affine_isotropic_iff p _ _).mpr c.2.2⟩⟩

def infinityPoint (p : ℕ) [Fact p.Prime] : IsotropicLine p E :=
  ⟨Projectivization.mk E (infinityVec : Vec E) infinityVec_ne_zero,
    ⟨infinityVec, infinityVec_ne_zero, rfl, form_infinityVec p⟩⟩

theorem affinePoint_injective (p : ℕ) :
    Function.Injective (affinePoint (E := E) p) := by
  rintro ⟨v, ⟨u, hu⟩⟩ ⟨v', ⟨u', hu'⟩⟩ h
  have hmk := congrArg Subtype.val h
  change Projectivization.mk E (affineVec u v) (affineVec_ne_zero u v) =
    Projectivization.mk E (affineVec u' v') (affineVec_ne_zero u' v') at hmk
  obtain ⟨huu, hvv⟩ := (affine_mk_eq_iff u v u' v').mp hmk
  cases huu
  cases hvv
  rfl

theorem affinePoint_ne_infinity (p : ℕ) [Fact p.Prime]
    (c : AffineChart p E) : affinePoint p c ≠ infinityPoint (E := E) p := by
  intro h
  have hmk := congrArg Subtype.val h
  change Projectivization.mk E (affineVec c.2.1 c.1) (affineVec_ne_zero _ _) =
    Projectivization.mk E (infinityVec : Vec E) infinityVec_ne_zero at hmk
  rcases (Projectivization.mk_eq_mk_iff' E _ _ _ _).mp hmk with ⟨a, ha⟩
  simpa [affineVec, infinityVec, Pi.smul_apply, smul_eq_mul] using
    congrFun ha (2 : Fin 3)

def chartToLine (p : ℕ) [Fact p.Prime] : Chart p E → IsotropicLine p E
  | Sum.inl c => affinePoint p c
  | Sum.inr _ => infinityPoint p

theorem chartToLine_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (chartToLine (E := E) p) := by
  intro c d h
  cases c with
  | inl c =>
    cases d with
    | inl d =>
      exact congrArg Sum.inl (affinePoint_injective p h)
    | inr d =>
      exact False.elim (affinePoint_ne_infinity p c h)
  | inr c =>
    cases d with
    | inl d =>
      exact False.elim (affinePoint_ne_infinity p d h.symm)
    | inr d =>
      cases c
      cases d
      rfl

theorem chartToLine_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (chartToLine (E := E) p) := by
  classical
  intro L
  rcases L.property with ⟨w, hw, hL, hiso⟩
  by_cases hz : w 2 = 0
  · refine ⟨Sum.inr (), ?_⟩
    apply Subtype.ext
    change Projectivization.mk E (infinityVec : Vec E) infinityVec_ne_zero = L.val
    exact (projective_eq_infinity_of_last_zero p w hw hiso hz).symm.trans hL
  · let c : AffineChart p E :=
      ⟨w 1 / w 2, ⟨w 0 / w 2, normalized_equation p w hz hiso⟩⟩
    refine ⟨Sum.inl c, ?_⟩
    apply Subtype.ext
    change Projectivization.mk E
      (affineVec (w 0 / w 2) (w 1 / w 2)) (affineVec_ne_zero _ _) = L.val
    exact (normalize_projective w hw hz).symm.trans hL

/-- The requested two-chart classification as an equivalence of actual types. -/
def chartsEquiv (p : ℕ) (E : Type u) [Field E] [Fact p.Prime] :
    Chart p E ≃ IsotropicLine p E :=
  Equiv.ofBijective (chartToLine p)
    ⟨chartToLine_injective p, chartToLine_surjective p⟩

/-- The standard submodule interface has dimension exactly one. -/
theorem line_finrank (p : ℕ) (L : IsotropicLine p E) :
    Module.finrank E L.val.submodule = 1 :=
  Projectivization.finrank_submodule L.val

/-- Every vector on the line, including zero, is isotropic. -/
theorem form_eq_zero_on_submodule (p : ℕ) (L : IsotropicLine p E)
    (w : Vec E) (hw : w ∈ L.val.submodule) : form p w = 0 := by
  rcases L.property with ⟨v, hv, hL, hiso⟩
  rw [← hL, Projectivization.submodule_mk, Submodule.mem_span_singleton] at hw
  rcases hw with ⟨c, rfl⟩
  rw [form_smul, hiso, mul_zero]

end Geometry

section CountingCore

variable (p : ℕ) (E : Type u) [Field E] [Fintype E] [Fact p.Prime]

/-- An enumeration interface; the inverse equivalence uses classical choice. -/
noncomputable instance isotropicLineFintype : Fintype (IsotropicLine p E) := by
  classical
  exact Fintype.ofEquiv (Chart p E) (chartsEquiv p E)

/-- Counting core with the trace-fiber cardinalities exposed as inputs. -/
theorem card_affineChart_of_fibers
    (hfiber : ∀ v : E,
      Nat.card {u : E // u + u ^ p = -(v * v ^ p)} = p) :
    Nat.card (AffineChart p E) = Nat.card E * p := by
  classical
  change Nat.card (Σ v : E, {u : E // u + u ^ p = -(v * v ^ p)}) = _
  rw [Nat.card_sigma]
  simp_rw [hfiber]
  simp [Nat.card_eq_fintype_card, nsmul_eq_mul]

/-- A reusable theorem requiring only the field size and the relevant fiber sizes. -/
theorem card_isotropicLine_of_fibers
    (hcard : Nat.card E = p ^ 2)
    (hfiber : ∀ v : E,
      Nat.card {u : E // u + u ^ p = -(v * v ^ p)} = p) :
    Nat.card (IsotropicLine p E) = p ^ 3 + 1 := by
  calc
    Nat.card (IsotropicLine p E) = Nat.card (Chart p E) :=
      Nat.card_congr (chartsEquiv p E).symm
    _ = Nat.card (AffineChart p E) + 1 := by
      change Nat.card (AffineChart p E ⊕ Unit) = _
      rw [Nat.card_sum, Nat.card_unique (α := Unit)]
    _ = p ^ 3 + 1 := by
      rw [card_affineChart_of_fibers p E hfiber, hcard]
      ring

end CountingCore

section QuadraticFiniteField

variable (p : ℕ) (E : Type u) [Fact p.Prime] [Field E] [Fintype E]
  [Algebra (ZMod p) E]

/-- Finite fields are perfect, so this also applies when `p = 2`. -/
theorem trace_surjective :
    Function.Surjective (Algebra.trace (ZMod p) E) :=
  Algebra.trace_surjective (ZMod p) E

/-- Translating by one point identifies a trace fiber with the trace kernel. -/
def traceFiberEquivKer (a : ZMod p) (x₀ : E)
    (hx₀ : Algebra.trace (ZMod p) E x₀ = a) :
    {x : E // Algebra.trace (ZMod p) E x = a} ≃
      LinearMap.ker (Algebra.trace (ZMod p) E) where
  toFun x := ⟨x.val - x₀, by
    change Algebra.trace (ZMod p) E (x.val - x₀) = 0
    rw [map_sub, x.property, hx₀, sub_self]⟩
  invFun x := ⟨x.val + x₀, by
    have hx : Algebra.trace (ZMod p) E x.val = 0 :=
      LinearMap.mem_ker.mp x.property
    rw [map_add, hx, hx₀, zero_add]⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv x := by
    apply Subtype.ext
    simp

/-- The trace has a one-dimensional kernel in a quadratic extension. -/
theorem trace_kernel_finrank (hdim : Module.finrank (ZMod p) E = 2) :
    Module.finrank (ZMod p) (LinearMap.ker (Algebra.trace (ZMod p) E)) = 1 := by
  have hrange : LinearMap.range (Algebra.trace (ZMod p) E) = ⊤ :=
    LinearMap.range_eq_top.mpr (trace_surjective p E)
  have h := LinearMap.finrank_range_add_finrank_ker (Algebra.trace (ZMod p) E)
  rw [hrange] at h
  have h' : 1 +
      Module.finrank (ZMod p) (LinearMap.ker (Algebra.trace (ZMod p) E)) = 2 := by
    simpa [hdim] using h
  omega

/-- Every fiber of the actual field trace has exactly `p` elements. -/
theorem trace_fiber_card (hdim : Module.finrank (ZMod p) E = 2) (a : ZMod p) :
    Nat.card {x : E // Algebra.trace (ZMod p) E x = a} = p := by
  obtain ⟨x₀, hx₀⟩ := trace_surjective p E a
  calc
    Nat.card {x : E // Algebra.trace (ZMod p) E x = a} =
        Nat.card (LinearMap.ker (Algebra.trace (ZMod p) E)) :=
      Nat.card_congr (traceFiberEquivKer p E a x₀ hx₀)
    _ = Nat.card (ZMod p) ^
        Module.finrank (ZMod p) (LinearMap.ker (Algebra.trace (ZMod p) E)) :=
      Module.natCard_eq_pow_finrank
    _ = p := by
      rw [trace_kernel_finrank p E hdim, Nat.card_zmod, pow_one]

/-- In degree two, the field trace is `u + u^p` after applying the algebra map. -/
theorem algebraMap_trace (hdim : Module.finrank (ZMod p) E = 2) (u : E) :
    algebraMap (ZMod p) E (Algebra.trace (ZMod p) E u) = u + u ^ p := by
  simpa [hdim, Finset.sum_range_succ] using
    (FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) E u)

/-- The right side of the affine equation is the negative of a field norm. -/
theorem algebraMap_norm (hdim : Module.finrank (ZMod p) E = 2) (v : E) :
    algebraMap (ZMod p) E (Algebra.norm (ZMod p) v) = v * v ^ p := by
  simpa [hdim, Finset.prod_range_succ] using
    (FiniteField.algebraMap_norm_eq_prod_pow (ZMod p) E v)

theorem affine_equation_iff_trace (hdim : Module.finrank (ZMod p) E = 2)
    (u v : E) :
    u + u ^ p = -(v * v ^ p) ↔
      Algebra.trace (ZMod p) E u = -Algebra.norm (ZMod p) v := by
  rw [← algebraMap_trace p E hdim u, ← algebraMap_norm p E hdim v, ← map_neg]
  exact (algebraMap (ZMod p) E).injective.eq_iff

/-- The affine fiber condition used by `card_isotropicLine_of_fibers` is a theorem. -/
theorem affine_fiber_card (hdim : Module.finrank (ZMod p) E = 2) (v : E) :
    Nat.card {u : E // u + u ^ p = -(v * v ^ p)} = p := by
  let e : {u : E // u + u ^ p = -(v * v ^ p)} ≃
      {u : E // Algebra.trace (ZMod p) E u = -Algebra.norm (ZMod p) v} :=
    { toFun := fun u =>
        ⟨u.val, (affine_equation_iff_trace p E hdim u.val v).mp u.property⟩
      invFun := fun u =>
        ⟨u.val, (affine_equation_iff_trace p E hdim u.val v).mpr u.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (trace_fiber_card p E hdim _)

theorem card_field (hdim : Module.finrank (ZMod p) E = 2) : Nat.card E = p ^ 2 := by
  calc
    Nat.card E = Nat.card (ZMod p) ^ Module.finrank (ZMod p) E :=
      Module.natCard_eq_pow_finrank
    _ = p ^ 2 := by rw [hdim, Nat.card_zmod]

/-- Frobenius really is an involution under the degree-two hypothesis. -/
theorem frobenius_twice (hdim : Module.finrank (ZMod p) E = 2) (x : E) :
    (x ^ p) ^ p = x := by
  have hcard : Fintype.card E = p ^ 2 := by
    simpa only [Nat.card_eq_fintype_card] using card_field p E hdim
  calc
    (x ^ p) ^ p = x ^ (p * p) := (pow_mul x p p).symm
    _ = x ^ (p ^ 2) := by rw [pow_two]
    _ = x ^ Fintype.card E := by rw [hcard]
    _ = x := FiniteField.pow_card x

theorem card_affineChart (hdim : Module.finrank (ZMod p) E = 2) :
    Nat.card (AffineChart p E) = p ^ 3 := by
  rw [card_affineChart_of_fibers p E (affine_fiber_card p E hdim),
    card_field p E hdim]
  ring

/-- Main theorem: all trace-fiber assumptions have been discharged. -/
theorem card_isotropicLine (hdim : Module.finrank (ZMod p) E = 2) :
    Nat.card (IsotropicLine p E) = p ^ 3 + 1 :=
  card_isotropicLine_of_fibers p E (card_field p E hdim)
    (affine_fiber_card p E hdim)

/-- The same result through the exported `Fintype` interface. -/
theorem fintype_card_isotropicLine (hdim : Module.finrank (ZMod p) E = 2) :
    Fintype.card (IsotropicLine p E) = p ^ 3 + 1 := by
  simpa only [Nat.card_eq_fintype_card] using card_isotropicLine p E hdim

end QuadraticFiniteField

/-- Explicit characteristic-two specialization; no separate argument or division by two. -/
theorem card_isotropicLine_two (E : Type u) [Field E] [Fintype E]
    [Algebra (ZMod 2) E] (hdim : Module.finrank (ZMod 2) E = 2) :
    Nat.card (IsotropicLine 2 E) = 9 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (card_isotropicLine 2 E hdim).trans (by decide)

end HermitianIsotropicLineCharts

#print axioms HermitianIsotropicLineCharts.chartsEquiv
#print axioms HermitianIsotropicLineCharts.trace_fiber_card
#print axioms HermitianIsotropicLineCharts.card_isotropicLine
#print axioms HermitianIsotropicLineCharts.card_isotropicLine_two
