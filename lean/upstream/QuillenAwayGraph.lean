import QuillenFreeOver
import QuillenAwayDenominators
import SimplicialRealizationFunctorial

/-! Localization of a roof using common denominators in its graph. -/

namespace K124.QuillenFreeOver

open CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
variable (t : R) [IsLocalization.Away t S]

local notation "j" => (algebraMap R S)

private def Clears {ι : Type} (n : ℕ) (x : ι → S) (a : ι → R) : Prop :=
  ∀ i, (j t)^n * x i = j (a i)

private theorem clears_addPower {ι : Type} {n : ℕ} {x : ι → S} {a : ι → R}
    (h : Clears t n x a) (k : ℕ) : Clears t (n + k) x (t^k • a) := by
  intro i
  change (j t)^(n + k) * x i = j (t^k * a i)
  rw [pow_add, mul_comm ((j t)^n), mul_assoc, h i, map_mul, map_pow]

private theorem clears_add {ι : Type} {n : ℕ} {x y : ι → S} {a b : ι → R}
    (hx : Clears t n x a) (hy : Clears t n y b) : Clears t n (x + y) (a + b) := by
  intro i
  change (j t)^n * (x i + y i) = j (a i + b i)
  rw [mul_add, hx i, hy i, map_add]

private theorem clears_smul {ι : Type} {n : ℕ} {x : ι → S} {a : ι → R}
    (h : Clears t n x a) {k : ℕ} {s : S} {b : R} (hs : s * (j t)^k = j b) :
    Clears t (n + k) (s • x) (b • a) := by
  intro i
  change (j t)^(n + k) * (s * x i) = j (b * a i)
  calc
    _ = (s * (j t)^k) * ((j t)^n * x i) := by rw [pow_add]; ring
    _ = _ := by rw [hs, h i, map_mul]

private theorem clears_unique {ι : Type} {n : ℕ} {x : ι → S} {a b : ι → R}
    (ht : t ≠ 0) (ha : Clears t n x a) (hb : Clears t n x b) : a = b := by
  have hInjective := IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  funext i
  exact hInjective ((ha i).symm.trans (hb i))

private theorem clears_reflects {ι : Type} {n : ℕ} {x y : ι → S} {a : ι → R}
    (hx : Clears t n x a) (hy : Clears t n y a) : x = y := by
  let u := (IsLocalization.Away.algebraMap_pow_isUnit (S := S) t n).unit
  funext i
  have h := (hx i).trans (hy i).symm
  rw [← (IsLocalization.Away.algebraMap_pow_isUnit t n).unit_spec] at h
  change (u : S) * x i = (u : S) * y i at h
  have h' := congrArg ((↑u⁻¹ : S) * ·) h
  simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using h'

private theorem exists_clearedVector {ι : Type} (n : ℕ) (a : ι → R) :
    ∃ x : ι → S, Clears t n x a := by
  let u := (IsLocalization.Away.algebraMap_pow_isUnit (S := S) t n).unit
  refine ⟨fun i => (↑u⁻¹ : S) * j (a i), fun i => ?_⟩
  change (j t)^n * (↑u⁻¹ * j (a i)) = j (a i)
  rw [← (IsLocalization.Away.algebraMap_pow_isUnit t n).unit_spec, ← mul_assoc,
    ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

private def awayObj (X : QuillenFreeOver R) : QuillenFreeOver S := ⟨X.rank⟩

private def ClearedRoof {X Y : QuillenFreeOver R} (f : Roof X Y)
    (y : ModuleAt (awayObj (S := S) Y)) (x : ModuleAt (awayObj (S := S) X)) : Prop :=
  ∃ (n : ℕ) (b : ModuleAt Y) (a : ModuleAt X), (b, a) ∈ f.graph ∧ Clears t n y b ∧ Clears t n x a

private def awayGraph {X Y : QuillenFreeOver R} (f : Roof X Y) :
    Submodule S (ModuleAt (awayObj (S := S) Y) × ModuleAt (awayObj (S := S) X)) where
  carrier := {p | ClearedRoof t f p.1 p.2}
  zero_mem' := ⟨0, 0, 0, f.graph.zero_mem, fun _ => by simp, fun _ => by simp⟩
  add_mem' := by
    rintro p q ⟨n, b, a, h, hy, hx⟩ ⟨m, d, c, h', hy', hx'⟩
    refine ⟨n + m, t^m • b + t^n • d, t^m • a + t^n • c, ?_, ?_, ?_⟩
    · exact f.graph.add_mem (f.graph.smul_mem (t^m) h) (f.graph.smul_mem (t^n) h')
    · exact clears_add t (clears_addPower t hy m) (by simpa only [Nat.add_comm m n] using clears_addPower t hy' n)
    · exact clears_add t (clears_addPower t hx m) (by simpa only [Nat.add_comm m n] using clears_addPower t hx' n)
  smul_mem' := by
    rintro s p ⟨n, b, a, h, hy, hx⟩
    obtain ⟨k, r, hr⟩ := IsLocalization.Away.surj t s
    exact ⟨n + k, r • b, r • a, f.graph.smul_mem r h,
      clears_smul t hy hr, clears_smul t hx hr⟩

private def awayRoof (ht : t ≠ 0) {X Y : QuillenFreeOver R} (f : Roof X Y) :
    Roof (awayObj (S := S) X) (awayObj (S := S) Y) where
  graph := awayGraph t f
  singleValued := by
    rintro y x x' ⟨n, b, a, h, hy, hx⟩ ⟨m, d, c, h', hy', hx'⟩
    have hEqual : t^m • b = t^n • d := clears_unique t ht (clears_addPower t hy m)
      (by simpa only [Nat.add_comm m n] using clears_addPower t hy' n)
    have ha : t^m • a = t^n • c := by
      apply f.singleValued (y := t^m • b) (f.graph.smul_mem (t^m) h)
      rw [hEqual]
      exact f.graph.smul_mem (t^n) h'
    apply clears_reflects t (clears_addPower t hx m)
    simpa only [ha, Nat.add_comm m n] using clears_addPower t hx' n
  saturated := by
    rintro s hs y ⟨x, n, b, a, h, hy, _⟩
    obtain ⟨k, r, hr⟩ := IsLocalization.Away.surj t s
    have hr₀ : r ≠ 0 := by
      rintro rfl
      apply hs
      have hunit : IsUnit ((j t)^k) := IsLocalization.Away.algebraMap_pow_isUnit t k
      obtain ⟨u, hu⟩ := hunit
      rw [← hu, map_zero] at hr
      have hc := congrArg (· * (↑u⁻¹ : S)) hr
      simpa only [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, zero_mul] using hc
    obtain ⟨m, y₀, hy₀⟩ := awayCommonDenominator t y
    have hLeft : t^(k + m) • b = r • (t^n • y₀) := by
      apply clears_unique t ht (clears_addPower t hy (k + m))
      have h := clears_smul t (clears_addPower t (show Clears t m y y₀ from hy₀) n) hr
      simpa only [show m + n + k = n + (k + m) by omega] using h
    have hGraph : (r • (t^n • y₀), t^(k + m) • a) ∈ f.graph := by
      rw [← hLeft]
      exact f.graph.smul_mem (t^(k + m)) h
    obtain ⟨a₀, ha₀⟩ := f.saturated r hr₀ _ ⟨_, hGraph⟩
    obtain ⟨x₀, hx₀⟩ := exists_clearedVector (S := S) t (m + n) a₀
    exact ⟨x₀, m + n, t^n • y₀, a₀, ha₀, clears_addPower t hy₀ n, hx₀⟩
  surjective := by
    intro x
    obtain ⟨n, a, ha⟩ := awayCommonDenominator t x
    obtain ⟨b, hb⟩ := f.surjective a
    obtain ⟨y, hy⟩ := exists_clearedVector (S := S) t n b
    exact ⟨y, n, b, a, hb, hy, ha⟩

/-- Localization on Quillen roofs, given by extending coordinate graphs. -/
def awayFunctor (ht : t ≠ 0) : QuillenFreeOver R ⥤ QuillenFreeOver S where
  obj := awayObj
  map f := awayRoof t ht f
  map_id X := by
    apply Roof.ext_graph
    apply Submodule.ext
    rintro ⟨y, x⟩
    change ClearedRoof t (𝟙 X : Roof X X) y x ↔ y - x = 0
    rw [sub_eq_zero]
    constructor
    · rintro ⟨n, b, a, h, hy, hx⟩
      rw [mem_id_graph] at h
      exact clears_reflects t (h ▸ hy) hx
    · intro he
      subst x
      obtain ⟨n, a, ha⟩ := awayCommonDenominator t y
      exact ⟨n, a, a, (mem_id_graph _ _ _).2 rfl, ha, ha⟩
  map_comp f g := by
    apply Roof.ext_graph
    apply Submodule.ext
    rintro ⟨z, x⟩
    change ClearedRoof t (f ≫ g) z x ↔
      ∃ y, ClearedRoof t g z y ∧ ClearedRoof t f y x
    constructor
    · rintro ⟨n, c, a, h, hz, hx⟩
      obtain ⟨b, hg, hf⟩ := (mem_comp_graph f g c a).1 h
      obtain ⟨y, hy⟩ := exists_clearedVector (S := S) t n b
      exact ⟨y, ⟨n, c, b, hg, hz, hy⟩, ⟨n, b, a, hf, hy, hx⟩⟩
    · rintro ⟨y, ⟨n, c, b, hg, hz, hy⟩, ⟨m, b', a, hf, hy', hx⟩⟩
      have hEqual : t^m • b = t^n • b' := clears_unique t ht (clears_addPower t hy m)
        (by simpa only [Nat.add_comm m n] using clears_addPower t hy' n)
      refine ⟨n + m, t^m • c, t^n • a, (mem_comp_graph f g _ _).2 ⟨t^m • b, ?_, ?_⟩,
        clears_addPower t hz m, by simpa only [Nat.add_comm m n] using clears_addPower t hx n⟩
      · exact (show Roof _ _ from g).graph.smul_mem (t^m) hg
      · rw [hEqual]
        exact (show Roof _ _ from f).graph.smul_mem (t^n) hf

/-- The functor on graphs induces the pointed map on the corresponding positive K-groups. -/
def awayKMap (ht : t ≠ 0) (n : ℕ) : FreeQuillenK R n →* FreeQuillenK S n :=
  SimplicialRealization.classifyingHomotopyMap (awayFunctor t ht) zeroObject n

#print axioms awayFunctor
#print axioms awayKMap

end

end K124.QuillenFreeOver
