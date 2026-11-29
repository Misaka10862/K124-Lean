import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-! The Serre class and finite filtration underlying localization at one element. -/

namespace K124

open CategoryTheory

section

variable {R : Type} [CommRing R]

/-- The modules whose elements are killed by powers of the specified element. -/
def powerTorsionModules (p : R) : ObjectProperty (ModuleCat.{0} R) :=
  fun M ↦ ∀ x : M, ∃ n : ℕ, p ^ n • x = 0

instance powerTorsionModules_isSerreClass (p : R) : (powerTorsionModules p).IsSerreClass where
  exists_zero := by
    let Z := ModuleCat.of R PUnit
    refine ⟨Z, ModuleCat.isZero_of_subsingleton Z, fun x ↦ ⟨0, ?_⟩⟩
    exact Subsingleton.elim _ _
  prop_of_mono f hf hY := by
    intro x
    obtain ⟨n, hn⟩ := hY (f x)
    refine ⟨n, (ModuleCat.mono_iff_injective f).1 hf ?_⟩
    simpa only [map_smul, map_zero] using hn
  prop_of_epi f hf hX := by
    intro y
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective f).1 hf y
    obtain ⟨n, hn⟩ := hX x
    exact ⟨n, by rw [← map_smul, hn, map_zero]⟩
  prop_X₂_of_shortExact hS h₁ h₃ := by
    rename_i S
    intro y
    obtain ⟨n, hn⟩ := h₃ (S.g y)
    obtain ⟨x, hx⟩ := (S.moduleCat_exact_iff.1 hS.exact) (p ^ n • y) (by
      simpa only [map_smul] using hn)
    obtain ⟨m, hm⟩ := h₁ x
    refine ⟨m + n, ?_⟩
    rw [pow_add, mul_smul, ← hx, ← map_smul, hm, map_zero]

variable (p : R) (M : Type) [AddCommGroup M] [Module R M]

/-- This is the kernel class of the actual module localization. -/
theorem localizedPowerModule_subsingleton_iff :
    Subsingleton (LocalizedModule (Submonoid.powers p) M) ↔
      powerTorsionModules p (ModuleCat.of R M) := by
  let S := Submonoid.powers p
  change Subsingleton (LocalizedModule S M) ↔ ∀ x : M, ∃ n : ℕ, p ^ n • x = 0
  constructor
  · intro h x
    have he : LocalizedModule.mk x (1 : S) = LocalizedModule.mk (0 : M) (1 : S) :=
      h.elim _ _
    obtain ⟨⟨u, hu⟩, heq⟩ := LocalizedModule.mk_eq.1 he
    obtain ⟨n, rfl⟩ := hu
    exact ⟨n, by simpa only [one_smul, Submonoid.smul_def, smul_zero] using heq⟩
  · intro h
    refine ⟨fun a b ↦ ?_⟩
    have hz (z : LocalizedModule S M) : z = 0 := by
      refine z.induction_on fun x s => ?_
      obtain ⟨n, hn⟩ := h x
      rw [← (LocalizedModule.mkLinearMap S M).map_zero, LocalizedModule.mkLinearMap_apply,
        LocalizedModule.mk_eq]
      exact ⟨⟨p ^ n, ⟨n, rfl⟩⟩, by
        simpa only [one_smul, Submonoid.smul_def, smul_zero] using hn⟩
    exact (hz a).trans (hz b).symm

/-- The image of multiplication by the indicated power. -/
def powerTorsionImage (n : ℕ) : Submodule R M :=
  LinearMap.range (p ^ n • LinearMap.id)

theorem powerTorsionImage_succ_le (n : ℕ) : powerTorsionImage p M (n + 1) ≤ powerTorsionImage p M n := by
  rintro y ⟨x, hx⟩
  refine ⟨p • x, ?_⟩
  change (p ^ n) • (p • x) = y
  rw [← mul_smul, ← pow_succ]
  exact hx

/-- If the module is finitely generated, a single power kills the whole module. -/
theorem powerTorsion_finite_exponent [Module.Finite R M]
    (h : powerTorsionModules p (ModuleCat.of R M)) :
    ∃ n : ℕ, ∀ x : M, p ^ n • x = 0 := by
  classical
  let e (x : M) := (h x).choose
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite R M).fg_top
  let n := s.sup e
  let P : Submodule R M := LinearMap.ker (p ^ n • LinearMap.id)
  have hsp : Submodule.span R (s : Set M) ≤ P := by
    apply Submodule.span_le.2
    intro x hx
    have hxn : e x ≤ n := Finset.le_sup (f := e) hx
    change p ^ n • x = 0
    rw [← Nat.sub_add_cancel hxn, pow_add, mul_smul, (h x).choose_spec, smul_zero]
  rw [hs] at hsp
  exact ⟨n, fun x ↦ hsp (Submodule.mem_top : x ∈ (⊤ : Submodule R M))⟩

/-- The filtration of a finite power-torsion module reaches the zero submodule. -/
theorem powerTorsion_filtration_terminates [Module.Finite R M]
    (h : powerTorsionModules p (ModuleCat.of R M)) :
    ∃ n, powerTorsionImage p M n = ⊥ := by
  obtain ⟨n, hn⟩ := powerTorsion_finite_exponent p M h
  refine ⟨n, le_antisymm ?_ bot_le⟩
  rintro _ ⟨x, rfl⟩
  simpa only [Submodule.mem_bot, LinearMap.smul_apply, LinearMap.id_apply] using hn x

/-- The successive quotient of the images of two adjacent powers. -/
abbrev powerTorsionLayer (n : ℕ) :=
  powerTorsionImage p M n ⧸ (powerTorsionImage p M (n + 1)).comap (powerTorsionImage p M n).subtype

/-- Every layer is annihilated by the original element, as required for dévissage. -/
theorem powerTorsionLayer_smul_eq_zero (n : ℕ) (x : powerTorsionLayer p M n) :
    p • x = 0 := by
  let N := (powerTorsionImage p M (n + 1)).comap (powerTorsionImage p M n).subtype
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N x
  change p • N.mkQ y = 0
  rw [← map_smul (Submodule.mkQ N)]
  apply (Submodule.Quotient.mk_eq_zero N).2
  change p • (y : M) ∈ powerTorsionImage p M (n + 1)
  obtain ⟨v, hv⟩ := y.property
  change p ^ n • v = (y : M) at hv
  refine ⟨v, ?_⟩
  change p ^ (n + 1) • v = p • (y : M)
  rw [pow_succ', mul_smul, hv]

#print axioms powerTorsionModules_isSerreClass
#print axioms localizedPowerModule_subsingleton_iff
#print axioms powerTorsion_filtration_terminates
#print axioms powerTorsionLayer_smul_eq_zero

end

end K124
