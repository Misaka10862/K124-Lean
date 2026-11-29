import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

namespace K124

open scoped BigOperators

noncomputable section

variable {G Q F : Type*} [Group G] [Group Q] [Fintype Q] [Field F]

private def quotientDefect (π : G →* Q) (s : Q → G) (hs : ∀ x, π (s x) = x)
    (g : G) (x : Q) : π.ker :=
  ⟨(s (π g * x))⁻¹ * g * s x, by
    apply MonoidHom.mem_ker.mpr
    simp only [map_mul, map_inv, hs]
    group⟩

omit [Fintype Q] in
private theorem quotientDefectMul (π : G →* Q) (s : Q → G) (hs : ∀ x, π (s x) = x)
    (g h : G) (x : Q) :
    quotientDefect π s hs (g * h) x =
      quotientDefect π s hs g (π h * x) * quotientDefect π s hs h x := by
  apply Subtype.ext
  change (s (π (g * h) * x))⁻¹ * (g * h) * s x =
    ((s (π g * (π h * x)))⁻¹ * g * s (π h * x)) * ((s (π h * x))⁻¹ * h * s x)
  rw [map_mul, mul_assoc]
  group

def conjugateInKernel (π : G →* Q) (g : G) (h : π.ker) : π.ker :=
  ⟨g * h.val * g⁻¹, by
    apply MonoidHom.mem_ker.mpr
    rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp h.property, mul_one, mul_inv_cancel]⟩

/-- Extend an equivariant kernel homomorphism by averaging the explicit
coset cocycle. The character acts through the finite quotient. -/
def descendKernelHom (π : G →* Q) (s : Q → G) (hs : ∀ x, π (s x) = x)
    (χ : Q →* F) (f : π.ker →* Multiplicative F) (g : G) : F :=
  (Fintype.card Q : F)⁻¹ * ∑ x : Q, χ (π g * x) * (f (quotientDefect π s hs g x)).toAdd

theorem descendKernelHomContinuous
    [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace Q] [DiscreteTopology Q]
    [TopologicalSpace F] [IsTopologicalRing F]
    (π : G →* Q) (s : Q → G) (hs : ∀ x, π (s x) = x)
    (χ : Q →* F) (f : π.ker →* Multiplicative F)
    (hπ : Continuous π) (hf : Continuous fun h : π.ker => (f h).toAdd) :
    Continuous (descendKernelHom π s hs χ f) := by
  have hSection : Continuous s := continuous_of_discreteTopology
  have hχ : Continuous χ := continuous_of_discreteTopology
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun x _ => ?_)
  have hCoset : Continuous (fun g : G => π g * x) :=
    (continuous_of_discreteTopology : Continuous fun q : Q => q * x).comp hπ
  have hDefect : Continuous (quotientDefect π s hs · x) := by
    exact (((hSection.comp hCoset).inv.mul continuous_id).mul continuous_const).subtype_mk _
  exact (hχ.comp hCoset).mul (hf.comp hDefect)

theorem descendKernelHomCocycle (π : G →* Q) (s : Q → G) (hs : ∀ x, π (s x) = x)
    (χ : Q →* F) (f : π.ker →* Multiplicative F) (g h : G) :
    descendKernelHom π s hs χ f (g * h) =
      descendKernelHom π s hs χ f g + χ (π g) * descendKernelHom π s hs χ f h := by
  classical
  have hf (y z : π.ker) : (f (y * z)).toAdd = (f y).toAdd + (f z).toAdd := by
    rw [map_mul]
    rfl
  have hTerm (x : Q) :
      χ (π (g * h) * x) * (f (quotientDefect π s hs (g * h) x)).toAdd =
        χ (π g * (π h * x)) * (f (quotientDefect π s hs g (π h * x))).toAdd +
        χ (π g) * (χ (π h * x) * (f (quotientDefect π s hs h x)).toAdd) := by
    rw [quotientDefectMul, hf, map_mul π, mul_assoc, mul_add,
      map_mul χ (π g) (π h * x), mul_assoc]
    ring
  have hSum :
      (∑ x : Q, χ (π g * (π h * x)) * (f (quotientDefect π s hs g (π h * x))).toAdd) =
        ∑ x : Q, χ (π g * x) * (f (quotientDefect π s hs g x)).toAdd :=
    Equiv.sum_comp (Equiv.mulLeft (π h))
      (fun x => χ (π g * x) * (f (quotientDefect π s hs g x)).toAdd)
  unfold descendKernelHom
  simp_rw [hTerm]
  rw [Finset.sum_add_distrib, hSum, ← Finset.mul_sum]
  ring

theorem descendKernelHomRestricts (π : G →* Q) (s : Q → G) (hs : ∀ x, π (s x) = x)
    (χ : Q →* F) (f : π.ker →* Multiplicative F) (hCard : (Fintype.card Q : F) ≠ 0)
    (hEquivariant : ∀ (g : G) (h : π.ker),
      (f (conjugateInKernel π g h)).toAdd = χ (π g) * (f h).toAdd)
    (h : π.ker) : descendKernelHom π s hs χ f h.val = (f h).toAdd := by
  classical
  have hh := MonoidHom.mem_ker.mp h.property
  have hDefect (x : Q) : quotientDefect π s hs h.val x = conjugateInKernel π (s x)⁻¹ h := by
    apply Subtype.ext
    change (s (π h.val * x))⁻¹ * h.val * s x = (s x)⁻¹ * h.val * ((s x)⁻¹)⁻¹
    rw [hh, one_mul, inv_inv]
  have hConst (x : Q) :
      χ (π h.val * x) * (f (quotientDefect π s hs h.val x)).toAdd = (f h).toAdd := by
    rw [hh, one_mul, hDefect, hEquivariant, map_inv π, hs, ← mul_assoc, ← map_mul χ,
      mul_inv_cancel, map_one, one_mul]
  rw [descendKernelHom]
  simp_rw [hConst]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hCard, one_mul]

/-- Over a field in which the finite group order is invertible, averaging
makes each crossed homomorphism a coboundary. -/
theorem coboundaryOfFiniteCocycle (χ : Q →* F) (z : Q → F)
    (hz : ∀ g h, z (g * h) = z g + χ g * z h)
    (hCard : (Fintype.card Q : F) ≠ 0) :
    ∃ m : F, ∀ g, z g = χ g * m - m := by
  classical
  let t := ∑ x : Q, z x
  refine ⟨-((Fintype.card Q : F)⁻¹ * t), fun g => ?_⟩
  have hsum : (∑ x : Q, z (g * x)) = t := Equiv.sum_comp (Equiv.mulLeft g) z
  simp_rw [hz] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  calc
    z g = (Fintype.card Q : F)⁻¹ * ((Fintype.card Q : F) * z g) := by
      rw [← mul_assoc, inv_mul_cancel₀ hCard, one_mul]
    _ = _ := by
      rw [eq_sub_of_add_eq hsum]
      ring

/-- A cocycle trivial on a kernel has a coboundary expression when its
quotient is finite of invertible order. This is applied to decomposition
and inertia subgroups. -/
theorem coboundaryOfCocycleTrivialOnKernel (π : G →* Q) (s : Q → G)
    (hs : ∀ x, π (s x) = x) (χ : Q →* F) (z : G → F)
    (hz : ∀ g h, z (g * h) = z g + χ (π g) * z h)
    (hzero : ∀ h : π.ker, z h.val = 0) (hCard : (Fintype.card Q : F) ≠ 0) :
    ∃ m : F, ∀ g, z g = χ (π g) * m - m := by
  have hFactor (g : G) : z g = z (s (π g)) := by
    let h : π.ker := ⟨(s (π g))⁻¹ * g, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hs, inv_mul_cancel]⟩
    have hh := hz (s (π g)) h.val
    rw [hzero h, mul_zero, add_zero] at hh
    have hg : s (π g) * h.val = g := by change _ * (_⁻¹ * g) = g; group
    rwa [hg] at hh
  let zQ : Q → F := z ∘ s
  have hzQ (g h : Q) : zQ (g * h) = zQ g + χ g * zQ h := by
    have hπ : π (s g * s h) = g * h := by rw [map_mul, hs, hs]
    have hh := hFactor (s g * s h)
    rw [hπ, hz, hs] at hh
    exact hh.symm
  obtain ⟨m, hm⟩ := coboundaryOfFiniteCocycle χ zQ hzQ hCard
  exact ⟨m, fun g => (hFactor g).trans (hm (π g))⟩

#print axioms descendKernelHomCocycle
#print axioms descendKernelHomRestricts
#print axioms descendKernelHomContinuous
#print axioms coboundaryOfCocycleTrivialOnKernel

end

end K124
