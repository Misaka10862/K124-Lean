import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
open Convexity
noncomputable section
namespace K124.NativeSimplex
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def coeOld (w : StdSimplex ℝ ι) : stdSimplex ℝ ι :=
  ⟨w.weights, w.nonneg, by
    have h := w.total
    rw [Finsupp.sum_fintype] at h <;> first | exact h | simp⟩

def coeNew (w : stdSimplex ℝ ι) : StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm w.1
  nonneg i := w.2.1 i
  total := by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; exact w.2.2

def weightsHomeo (ι : Type*) [Fintype ι] : StdSimplex ℝ ι ≃ₜ stdSimplex ℝ ι where
  toEquiv := ⟨coeOld, coeNew, fun w => by ext i; rfl, fun _ => rfl⟩
  continuous_toFun := (continuous_pi fun i => StdSimplex.continuous_weights_apply _ i).subtype_mk _
  continuous_invFun := (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous_iff.2
    (continuous_pi (fun i => (continuous_apply i).comp continuous_subtype_val))

theorem coeOld_map (f : ι → κ) (w : StdSimplex ℝ ι) :
    coeOld (w.map f) = stdSimplex.map f (coeOld w) := by
  classical
  ext k
  change (w.weights.mapDomain f) k = FunOnFinite.linearMap ℝ ℝ f w.weights k
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp), FunOnFinite.linearMap_apply_apply]
  simp [Finsupp.single_apply, Finset.sum_filter]

theorem coeNew_map (f : ι → κ) (w : stdSimplex ℝ ι) :
    coeNew (stdSimplex.map f w) = (coeNew w).map f :=
  (weightsHomeo κ).injective (coeOld_map f (coeNew w)).symm

end K124.NativeSimplex
end
