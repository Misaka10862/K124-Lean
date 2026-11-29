import Mathlib

/-!
# A single local probe detects an integral double coset

Target: Lean 4.33.1, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.

The replay log records the source fingerprint and the axiom audits.

Conventions:
* `G ⧸ H` means the set of cosets `g H`; `H` need not be normal.
* Mathlib calls these *left cosets* and uses `QuotientGroup.leftRel`.
  They are the quotient on the right in `(H a H) / H`.
* All groups may be noncommutative. Local groups form a dependent family.
* The global integral subgroup is exactly the infimum of the local comaps.

The main hypotheses are:
1. the restriction of `pr v` to the global integral subgroup surjects onto `Kloc v`;
2. `pr w a` belongs to `Kloc w` whenever `w != v`.

No joint injectivity of the projections, normality, topology, approximation
principle, or arithmetic hypothesis is used in the group-theoretic proof.

The last section constructs the required surjectivity in a genuine Mathlib
restricted product using `RestrictedProduct.mulSingle`. Identifying a concrete
adelic unitary fixed-point model with that local-group model is a separate
arithmetic adapter, described in the accompanying Markdown file.
-/

namespace AdelicSingleProbeCosetComparison

universe uW uG uL uI

/-! ## 1. The quotient inside a double coset -/

section QuotientCarrier

variable {A : Type*} [Group A]

/-- The cosets `g H` having a representative in `H a H`.
This is a subtype of the existing quotient `A ⧸ H`, not a new quotient relation. -/
def DoubleCosetRightQuotient (H : Subgroup A) (a : A) : Type _ :=
  {c : A ⧸ H //
    ∃ g : A, g ∈ DoubleCoset.doubleCoset a (H : Set A) (H : Set A) ∧
      (QuotientGroup.mk g : A ⧸ H) = c}

/-- The class of a specified representative of a double coset. -/
def classOf (H : Subgroup A) (a g : A)
    (hg : g ∈ DoubleCoset.doubleCoset a (H : Set A) (H : Set A)) :
    DoubleCosetRightQuotient H a :=
  ⟨QuotientGroup.mk g, g, hg, rfl⟩

@[simp]
theorem classOf_val (H : Subgroup A) (a g : A)
    (hg : g ∈ DoubleCoset.doubleCoset a (H : Set A) (H : Set A)) :
    (classOf H a g hg).val = (QuotientGroup.mk g : A ⧸ H) := rfl

/-- Precisely the `g H = h H` relation, with its order of multiplication. -/
theorem classOf_eq_iff (H : Subgroup A) (a g h : A)
    (hg : g ∈ DoubleCoset.doubleCoset a (H : Set A) (H : Set A))
    (hh : h ∈ DoubleCoset.doubleCoset a (H : Set A) (H : Set A)) :
    classOf H a g hg = classOf H a h hh ↔ g⁻¹ * h ∈ H := by
  constructor
  · intro hEq
    exact QuotientGroup.eq.mp (congrArg (fun c : DoubleCosetRightQuotient H a => c.val) hEq)
  · intro hRel
    exact Subtype.ext (QuotientGroup.eq.mpr hRel)

end QuotientCarrier

/-! ## 2. The global integral subgroup and its probe map -/

section GeneralGroups

variable {W : Type uW} {G : Type uG} [Group G]
variable {Glocal : W → Type uL} [∀ w, Group (Glocal w)]
variable (pr : ∀ w, G →* Glocal w) (Kloc : ∀ w, Subgroup (Glocal w))

/-- Exactly the elements integral at every local factor. -/
def integralSubgroup : Subgroup G :=
  ⨅ w, (Kloc w).comap (pr w)

@[simp]
theorem mem_integralSubgroup {g : G} :
    g ∈ integralSubgroup pr Kloc ↔ ∀ w, pr w g ∈ Kloc w := by
  simp only [integralSubgroup, Subgroup.mem_iInf, Subgroup.mem_comap]

/-- Integrality at all indices other than the distinguished one. -/
def IntegralAway (v : W) (g : G) : Prop :=
  ∀ w, w ≠ v → pr w g ∈ Kloc w

/-- Restriction of the probe to integral elements, with integral codomain. -/
def integralProjection (v : W) : integralSubgroup pr Kloc →* Kloc v where
  toFun k := ⟨pr v (k : G), (mem_integralSubgroup pr Kloc).mp k.property v⟩
  map_one' := by
    apply Subtype.ext
    exact (pr v).map_one
  map_mul' k l := by
    apply Subtype.ext
    exact (pr v).map_mul (k : G) (l : G)

@[simp]
theorem integralProjection_coe (v : W) (k : integralSubgroup pr Kloc) :
    (integralProjection pr Kloc v k : Glocal v) = pr v (k : G) := rfl

/-- An explicit witness formulation of the sole lifting hypothesis. -/
theorem integralProjection_surjective_iff (v : W) :
    Function.Surjective (integralProjection pr Kloc v) ↔
      ∀ b : Glocal v, b ∈ Kloc v →
        ∃ k : G, k ∈ integralSubgroup pr Kloc ∧ pr v k = b := by
  constructor
  · intro hs b hb
    obtain ⟨k, hk⟩ := hs ⟨b, hb⟩
    refine ⟨(k : G), k.property, ?_⟩
    exact congrArg (fun t : Kloc v => (t : Glocal v)) hk
  · intro hs b
    obtain ⟨k, hk, hkv⟩ := hs (b : Glocal v) b.property
    refine ⟨⟨k, hk⟩, ?_⟩
    apply Subtype.ext
    exact hkv

/-! ## 3. Double-coset membership, by explicit multiplication -/

/-- Projection sends global double-coset membership to local membership.
Neither the support condition on `a` nor surjectivity is needed here. -/
theorem project_mem_doubleCoset (v : W) (a : G) {g : G}
    (hg : g ∈ DoubleCoset.doubleCoset a
      (integralSubgroup pr Kloc : Set G) (integralSubgroup pr Kloc : Set G)) :
    pr v g ∈ DoubleCoset.doubleCoset (pr v a)
      (Kloc v : Set (Glocal v)) (Kloc v : Set (Glocal v)) := by
  obtain ⟨l, hl, r, hr, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
  refine DoubleCoset.mem_doubleCoset.mpr
    ⟨pr v l, (mem_integralSubgroup pr Kloc).mp hl v,
      pr v r, (mem_integralSubgroup pr Kloc).mp hr v, ?_⟩
  simp only [map_mul]

/-- The support hypothesis implies all elements of the double coset are integral away. -/
theorem integralAway_of_mem_doubleCoset (v : W) (a : G)
    (ha : IntegralAway pr Kloc v a) {g : G}
    (hg : g ∈ DoubleCoset.doubleCoset a
      (integralSubgroup pr Kloc : Set G) (integralSubgroup pr Kloc : Set G)) :
    IntegralAway pr Kloc v g := by
  obtain ⟨l, hl, r, hr, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
  intro w hw
  simpa only [map_mul] using
    (Kloc w).mul_mem
      ((Kloc w).mul_mem ((mem_integralSubgroup pr Kloc).mp hl w) (ha w hw))
      ((mem_integralSubgroup pr Kloc).mp hr w)

/-- Global membership is detected at one probe, together with integrality elsewhere.

In the reverse direction, if `pr v g = l * pr v a * r`, lift only `l` to `L`.
Then `R = a⁻¹ * L⁻¹ * g` is integral at every index and `g = L * a * R`. -/
theorem mem_doubleCoset_iff (v : W) (a : G)
    (hs : Function.Surjective (integralProjection pr Kloc v))
    (ha : IntegralAway pr Kloc v a) (g : G) :
    g ∈ DoubleCoset.doubleCoset a
        (integralSubgroup pr Kloc : Set G) (integralSubgroup pr Kloc : Set G) ↔
      IntegralAway pr Kloc v g ∧
        pr v g ∈ DoubleCoset.doubleCoset (pr v a)
          (Kloc v : Set (Glocal v)) (Kloc v : Set (Glocal v)) := by
  classical
  constructor
  · intro hg
    exact ⟨integralAway_of_mem_doubleCoset pr Kloc v a ha hg,
      project_mem_doubleCoset pr Kloc v a hg⟩
  · rintro ⟨hgAway, hgv⟩
    obtain ⟨l, hl, r, hr, hgr⟩ := DoubleCoset.mem_doubleCoset.mp hgv
    obtain ⟨L, hL, hLv⟩ :=
      (integralProjection_surjective_iff pr Kloc v).mp hs l hl
    let R : G := a⁻¹ * L⁻¹ * g
    have hR : R ∈ integralSubgroup pr Kloc := by
      apply (mem_integralSubgroup pr Kloc).mpr
      intro w
      by_cases hw : w = v
      · subst w
        have hRv : pr v R = r := by
          dsimp [R]
          rw [map_mul, map_mul, map_inv, map_inv, hLv, hgr]
          group
        rw [hRv]
        exact hr
      · change pr w (a⁻¹ * L⁻¹ * g) ∈ Kloc w
        simpa only [map_mul, map_inv] using
          (Kloc w).mul_mem
            ((Kloc w).mul_mem ((Kloc w).inv_mem (ha w hw))
              ((Kloc w).inv_mem ((mem_integralSubgroup pr Kloc).mp hL w)))
            (hgAway w hw)
    refine DoubleCoset.mem_doubleCoset.mpr ⟨L, hL, R, hR, ?_⟩
    dsimp [R]
    group

/-- Every local representative, not merely its coset, has a global representative.
Here both local integral factors are lifted. No support hypothesis on `a` is needed. -/
theorem lift_doubleCoset_representative (v : W) (a : G)
    (hs : Function.Surjective (integralProjection pr Kloc v))
    (b : Glocal v)
    (hb : b ∈ DoubleCoset.doubleCoset (pr v a)
      (Kloc v : Set (Glocal v)) (Kloc v : Set (Glocal v))) :
    ∃ g : G,
      g ∈ DoubleCoset.doubleCoset a
        (integralSubgroup pr Kloc : Set G) (integralSubgroup pr Kloc : Set G) ∧
      pr v g = b := by
  obtain ⟨l, hl, r, hr, hbr⟩ := DoubleCoset.mem_doubleCoset.mp hb
  obtain ⟨L, hL, hLv⟩ :=
    (integralProjection_surjective_iff pr Kloc v).mp hs l hl
  obtain ⟨R, hR, hRv⟩ :=
    (integralProjection_surjective_iff pr Kloc v).mp hs r hr
  refine ⟨L * a * R, DoubleCoset.mem_doubleCoset.mpr ⟨L, hL, R, hR, rfl⟩, ?_⟩
  rw [map_mul, map_mul, hLv, hRv]
  exact hbr.symm

/-! ## 4. Exact reflection of the right-quotient relation -/

/-- On elements integral away from `v`, the probe reflects the coset relation.
This result does not use any lifting hypothesis or any double-coset membership. -/
theorem inv_mul_mem_iff_of_integralAway (v : W) {g h : G}
    (hg : IntegralAway pr Kloc v g) (hh : IntegralAway pr Kloc v h) :
    g⁻¹ * h ∈ integralSubgroup pr Kloc ↔ (pr v g)⁻¹ * pr v h ∈ Kloc v := by
  classical
  constructor
  · intro hgh
    simpa only [map_mul, map_inv] using
      (mem_integralSubgroup pr Kloc).mp hgh v
  · intro hgh
    apply (mem_integralSubgroup pr Kloc).mpr
    intro w
    by_cases hw : w = v
    · subst w
      simpa only [map_mul, map_inv] using hgh
    · simpa only [map_mul, map_inv] using
        (Kloc w).mul_mem ((Kloc w).inv_mem (hg w hw)) (hh w hw)

/-- Equality of quotient classes is preserved AND reflected, with the correct side. -/
theorem quotient_mk_eq_iff_of_integralAway (v : W) {g h : G}
    (hg : IntegralAway pr Kloc v g) (hh : IntegralAway pr Kloc v h) :
    (QuotientGroup.mk g : G ⧸ integralSubgroup pr Kloc) = QuotientGroup.mk h ↔
      (QuotientGroup.mk (pr v g) : Glocal v ⧸ Kloc v) =
        QuotientGroup.mk (pr v h) := by
  rw [QuotientGroup.eq, QuotientGroup.eq]
  exact inv_mul_mem_iff_of_integralAway pr Kloc v hg hh

/-- A direct relation-level interface on representatives of the double coset. -/
theorem doubleCoset_rightRel_iff (v : W) (a : G)
    (ha : IntegralAway pr Kloc v a) {g h : G}
    (hg : g ∈ DoubleCoset.doubleCoset a
      (integralSubgroup pr Kloc : Set G) (integralSubgroup pr Kloc : Set G))
    (hh : h ∈ DoubleCoset.doubleCoset a
      (integralSubgroup pr Kloc : Set G) (integralSubgroup pr Kloc : Set G)) :
    g⁻¹ * h ∈ integralSubgroup pr Kloc ↔ (pr v g)⁻¹ * pr v h ∈ Kloc v :=
  inv_mul_mem_iff_of_integralAway pr Kloc v
    (integralAway_of_mem_doubleCoset pr Kloc v a ha hg)
    (integralAway_of_mem_doubleCoset pr Kloc v a ha hh)

/-- The induced map on the ambient quotient sets. No normality is assumed. -/
def quotientProjection (v : W) :
    (G ⧸ integralSubgroup pr Kloc) → (Glocal v ⧸ Kloc v) :=
  Quotient.map' (pr v) (by
    intro g h hgh
    apply QuotientGroup.leftRel_apply.mpr
    have hint : g⁻¹ * h ∈ integralSubgroup pr Kloc :=
      QuotientGroup.leftRel_apply.mp hgh
    simpa only [map_mul, map_inv] using
      (mem_integralSubgroup pr Kloc).mp hint v)

@[simp]
theorem quotientProjection_mk (v : W) (g : G) :
    quotientProjection pr Kloc v (QuotientGroup.mk g) =
      (QuotientGroup.mk (pr v g) : Glocal v ⧸ Kloc v) := rfl

/-- Restriction of the canonical quotient map to the two double cosets. -/
def rightCosetProjection (v : W) (a : G) :
    DoubleCosetRightQuotient (integralSubgroup pr Kloc) a →
      DoubleCosetRightQuotient (Kloc v) (pr v a) := fun q =>
  ⟨quotientProjection pr Kloc v q.val, by
    obtain ⟨g, hg, hgq⟩ := q.property
    refine ⟨pr v g, project_mem_doubleCoset pr Kloc v a hg, ?_⟩
    rw [← hgq]
    rfl⟩

@[simp]
theorem rightCosetProjection_classOf (v : W) (a g : G)
    (hg : g ∈ DoubleCoset.doubleCoset a
      (integralSubgroup pr Kloc : Set G) (integralSubgroup pr Kloc : Set G)) :
    rightCosetProjection pr Kloc v a
        (classOf (integralSubgroup pr Kloc) a g hg) =
      classOf (Kloc v) (pr v a) (pr v g)
        (project_mem_doubleCoset pr Kloc v a hg) := by
  apply Subtype.ext
  rfl

/-- The support condition gives injectivity; surjectivity of `K → K_v` is not used. -/
theorem rightCosetProjection_injective (v : W) (a : G)
    (ha : IntegralAway pr Kloc v a) :
    Function.Injective (rightCosetProjection pr Kloc v a) := by
  intro q₁ q₂ heq
  obtain ⟨g, hg, hgq⟩ := q₁.property
  obtain ⟨h, hh, hhq⟩ := q₂.property
  have hv : quotientProjection pr Kloc v q₁.val =
      quotientProjection pr Kloc v q₂.val := congrArg Subtype.val heq
  apply Subtype.ext
  rw [← hgq, ← hhq] at hv ⊢
  exact (quotient_mk_eq_iff_of_integralAway pr Kloc v
    (integralAway_of_mem_doubleCoset pr Kloc v a ha hg)
    (integralAway_of_mem_doubleCoset pr Kloc v a ha hh)).mpr hv

/-- Lifting integral factors gives surjectivity; the support condition is not used. -/
theorem rightCosetProjection_surjective (v : W) (a : G)
    (hs : Function.Surjective (integralProjection pr Kloc v)) :
    Function.Surjective (rightCosetProjection pr Kloc v a) := by
  intro q
  obtain ⟨b, hb, hbq⟩ := q.property
  obtain ⟨g, hg, hgv⟩ := lift_doubleCoset_representative pr Kloc v a hs b hb
  refine ⟨classOf (integralSubgroup pr Kloc) a g hg, ?_⟩
  apply Subtype.ext
  change (QuotientGroup.mk (pr v g) : Glocal v ⧸ Kloc v) = q.val
  rw [hgv]
  exact hbq

/-- The forward map is uniquely specified by its value on every representative. -/
theorem rightCosetProjection_unique (v : W) (a : G)
    (f : DoubleCosetRightQuotient (integralSubgroup pr Kloc) a →
      DoubleCosetRightQuotient (Kloc v) (pr v a))
    (hf : ∀ (g : G) (hg : g ∈ DoubleCoset.doubleCoset a
        (integralSubgroup pr Kloc : Set G) (integralSubgroup pr Kloc : Set G)),
      f (classOf (integralSubgroup pr Kloc) a g hg) =
        classOf (Kloc v) (pr v a) (pr v g)
          (project_mem_doubleCoset pr Kloc v a hg)) :
    f = rightCosetProjection pr Kloc v a := by
  funext q
  obtain ⟨g, hg, hgq⟩ := q.property
  have hq : classOf (integralSubgroup pr Kloc) a g hg = q := Subtype.ext hgq
  rw [← hq, hf, rightCosetProjection_classOf]

/-- The canonical equivalence. Only its inverse uses classical choice. -/
noncomputable def cosetComparison (v : W) (a : G)
    (hs : Function.Surjective (integralProjection pr Kloc v))
    (ha : IntegralAway pr Kloc v a) :
    DoubleCosetRightQuotient (integralSubgroup pr Kloc) a ≃
      DoubleCosetRightQuotient (Kloc v) (pr v a) :=
  Equiv.ofBijective (rightCosetProjection pr Kloc v a)
    ⟨rightCosetProjection_injective pr Kloc v a ha,
      rightCosetProjection_surjective pr Kloc v a hs⟩

@[simp]
theorem cosetComparison_classOf (v : W) (a : G)
    (hs : Function.Surjective (integralProjection pr Kloc v))
    (ha : IntegralAway pr Kloc v a) (g : G)
    (hg : g ∈ DoubleCoset.doubleCoset a
      (integralSubgroup pr Kloc : Set G) (integralSubgroup pr Kloc : Set G)) :
    cosetComparison pr Kloc v a hs ha
        (classOf (integralSubgroup pr Kloc) a g hg) =
      classOf (Kloc v) (pr v a) (pr v g)
        (project_mem_doubleCoset pr Kloc v a hg) := by
  apply Subtype.ext
  rfl

/-- A lifted local representative recovers exactly its global quotient class. -/
theorem cosetComparison_symm_classOf (v : W) (a : G)
    (hs : Function.Surjective (integralProjection pr Kloc v))
    (ha : IntegralAway pr Kloc v a) (g : G)
    (hg : g ∈ DoubleCoset.doubleCoset a
      (integralSubgroup pr Kloc : Set G) (integralSubgroup pr Kloc : Set G)) :
    (cosetComparison pr Kloc v a hs ha).symm
        (classOf (Kloc v) (pr v a) (pr v g)
          (project_mem_doubleCoset pr Kloc v a hg)) =
      classOf (integralSubgroup pr Kloc) a g hg := by
  simpa only [cosetComparison_classOf] using
    (cosetComparison pr Kloc v a hs ha).symm_apply_apply
      (classOf (integralSubgroup pr Kloc) a g hg)

/-- An indexed list is complete and duplicate-free globally iff it is so at the probe. -/
theorem representativeFamily_bijective_iff (v : W) (a : G)
    (hs : Function.Surjective (integralProjection pr Kloc v))
    (ha : IntegralAway pr Kloc v a)
    {I : Type uI} (r : I → G)
    (hr : ∀ i, r i ∈ DoubleCoset.doubleCoset a
      (integralSubgroup pr Kloc : Set G) (integralSubgroup pr Kloc : Set G)) :
    Function.Bijective (fun i => classOf (integralSubgroup pr Kloc) a (r i) (hr i)) ↔
      Function.Bijective (fun i => classOf (Kloc v) (pr v a) (pr v (r i))
        (project_mem_doubleCoset pr Kloc v a (hr i))) := by
  simpa only [Function.comp_def, cosetComparison_classOf] using
    (Equiv.comp_bijective
      (fun i => classOf (integralSubgroup pr Kloc) a (r i) (hr i))
      (cosetComparison pr Kloc v a hs ha)).symm

/-- Finiteness is transferred separately from `Nat.card`, which is zero on infinite types. -/
theorem finite_global_rightCosets (v : W) (a : G)
    (ha : IntegralAway pr Kloc v a)
    [Finite (DoubleCosetRightQuotient (Kloc v) (pr v a))] :
    Finite (DoubleCosetRightQuotient (integralSubgroup pr Kloc) a) :=
  Finite.of_injective (rightCosetProjection pr Kloc v a)
    (rightCosetProjection_injective pr Kloc v a ha)

/-- Cardinal equality; combine with `finite_global_rightCosets` for a finite enumeration. -/
theorem natCard_rightCosets (v : W) (a : G)
    (hs : Function.Surjective (integralProjection pr Kloc v))
    (ha : IntegralAway pr Kloc v a) :
    Nat.card (DoubleCosetRightQuotient (integralSubgroup pr Kloc) a) =
      Nat.card (DoubleCosetRightQuotient (Kloc v) (pr v a)) :=
  Nat.card_congr (cosetComparison pr Kloc v a hs ha)

/-! ## 5. A minimal single-place insertion interface -/

/-- A value integral at `v` and equal to `1` elsewhere is globally integral.
The insertion need not be a homomorphism for this statement. -/
theorem singlePlace_mem_integralSubgroup (v : W)
    (insert : Kloc v → G)
    (h_at : ∀ k, pr v (insert k) = (k : Glocal v))
    (h_away : ∀ k w, w ≠ v → pr w (insert k) = 1) (k : Kloc v) :
    insert k ∈ integralSubgroup pr Kloc := by
  classical
  apply (mem_integralSubgroup pr Kloc).mpr
  intro w
  by_cases hw : w = v
  · subst w
    rw [h_at]
    exact k.property
  · rw [h_away k w hw]
    exact (Kloc w).one_mem

/-- Single-place insertion supplies the surjectivity hypothesis used above. -/
theorem integralProjection_surjective_of_singlePlace (v : W)
    (insert : Kloc v → G)
    (h_at : ∀ k, pr v (insert k) = (k : Glocal v))
    (h_away : ∀ k w, w ≠ v → pr w (insert k) = 1) :
    Function.Surjective (integralProjection pr Kloc v) := by
  intro k
  refine ⟨⟨insert k, singlePlace_mem_integralSubgroup pr Kloc v
    insert h_at h_away k⟩, ?_⟩
  apply Subtype.ext
  exact h_at k

end GeneralGroups

/-! ## 6. A concrete Mathlib restricted product supplies the insertion -/

section RestrictedProductModel

open scoped RestrictedProduct

variable {W : Type uW} {Glocal : W → Type uL} [∀ w, Group (Glocal w)]
variable (Kloc : ∀ w, Subgroup (Glocal w))

/-- The actual Mathlib restricted product, not a custom replacement. -/
abbrev RestrictedGroup : Type _ := Πʳ w, [Glocal w, Kloc w]

/-- The dependent evaluation homomorphism. -/
def restrictedProjection (w : W) : RestrictedGroup Kloc →* Glocal w :=
  RestrictedProduct.evalMonoidHom Glocal (B := Kloc) w

@[simp]
theorem restrictedProjection_apply (w : W) (g : RestrictedGroup Kloc) :
    restrictedProjection Kloc w g = g w := rfl

/-- A local integral group element at one index, the group identity elsewhere. -/
def restrictedSingle [DecidableEq W] (v : W) (k : Kloc v) : RestrictedGroup Kloc :=
  RestrictedProduct.mulSingle Kloc v (k : Glocal v)

@[simp]
theorem restrictedSingle_at [DecidableEq W] (v : W) (k : Kloc v) :
    restrictedProjection Kloc v (restrictedSingle Kloc v k) = (k : Glocal v) :=
  RestrictedProduct.mulSingle_eq_same Kloc v (k : Glocal v)

theorem restrictedSingle_away [DecidableEq W] (v : W) (k : Kloc v)
    (w : W) (hw : w ≠ v) :
    restrictedProjection Kloc w (restrictedSingle Kloc v k) = 1 :=
  RestrictedProduct.mulSingle_eq_of_ne Kloc (k : Glocal v) hw

/-- In the restricted-product model the required local projection is surjective. -/
theorem integralProjection_surjective_restrictedProduct (v : W) :
    Function.Surjective (integralProjection (restrictedProjection Kloc) Kloc v) := by
  classical
  exact integralProjection_surjective_of_singlePlace
    (restrictedProjection Kloc) Kloc v (restrictedSingle Kloc v)
    (restrictedSingle_at Kloc v) (restrictedSingle_away Kloc v)

/-- The same one-place construction also supplies an allowed Hecke element `a`.
Unlike `restrictedSingle`, the value at the probe need not be integral. -/
theorem restrictedMulSingle_integralAway [DecidableEq W] (v : W) (a_v : Glocal v) :
    IntegralAway (restrictedProjection Kloc) Kloc v
      (RestrictedProduct.mulSingle Kloc v a_v) := by
  intro w hw
  change RestrictedProduct.mulSingle Kloc v a_v w ∈ Kloc w
  rw [RestrictedProduct.mulSingle_eq_of_ne Kloc a_v hw]
  exact (Kloc w).one_mem

end RestrictedProductModel

#print axioms mem_doubleCoset_iff
#print axioms doubleCoset_rightRel_iff
#print axioms cosetComparison_classOf
#print axioms representativeFamily_bijective_iff
#print axioms integralProjection_surjective_restrictedProduct

end AdelicSingleProbeCosetComparison
