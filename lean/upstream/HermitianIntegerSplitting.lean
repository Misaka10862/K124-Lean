import HermitianIntegerUnitVector
import SplitUnitFunctional

namespace K124

open NumberField InfinitePlace Module Matrix MeasureTheory
open scoped Classical ComplexOrder

noncomputable section

variable (K : Type*) [Field K] [NumberField K] [IsCMField K]

/-- The pairing with a fixed vector is an integral linear functional in the second slot. -/
def hermitianIntegerFunctional {ι : Type*} [Fintype ι]
    (H : Matrix ι ι (𝓞 K)) (v : ι → 𝓞 K) : (ι → 𝓞 K) →ₗ[𝓞 K] 𝓞 K where
  toFun := hermitianIntegerPairing K H v
  map_add' x y := by simp [hermitianIntegerPairing, Matrix.mulVec_add, dotProduct_add]
  map_smul' a x := by simp [hermitianIntegerPairing, Matrix.mulVec_smul, dotProduct_smul]

/-- In ranks one through three, split the integral line of a unit vector
from its orthogonal complement for a positive determinant-one form. -/
theorem quadraticHermitianIntegerSplit
    (hTwo : finrank ℚ K = 2) (w : {v : InfinitePlace K // IsComplex v})
    (hPlane : ZLattice.covolume (complexPlaceIntegerLattice K w) volume ≤ 1)
    (r : ℕ) (hr : 1 ≤ r) (hr' : r ≤ 3) (H : Matrix (Fin r) (Fin r) (𝓞 K))
    (hPos : ((complexPlaceIntegerHom K w).mapMatrix H).PosDef) (hDet : H.det = 1) :
    ∃ v : Fin r → 𝓞 K, v ≠ 0 ∧ hermitianIntegerPairing K H v v = 1 ∧
      ∃ e : (Fin r → 𝓞 K) ≃ₗ[𝓞 K] (𝓞 K) × (hermitianIntegerFunctional K H v).ker,
        e v = (1, 0) ∧ ∀ x, (e x).1 = hermitianIntegerPairing K H v x := by
  obtain ⟨v, hv, hReal⟩ := quadraticHermitianIntegerUnitVector K hTwo w hPlane r hr hr' H hPos hDet
  let ρ := complexPlaceIntegerHom K w
  let f := hermitianIntegerFunctional K H v
  have hUnit : f v = 1 := by
    have hinj : Function.Injective ρ := (w.val.embedding).injective.comp
      (FaithfulSMul.algebraMap_injective (𝓞 K) K)
    apply hinj
    change complexPlaceIntegerHom K w (hermitianIntegerPairing K H v v) = ρ 1
    rw [map_one, complexPlaceHermitianIntegerPairing]
    have hn := RCLike.nonneg_iff.mp (hPos.posSemidef.dotProduct_mulVec_nonneg (ρ ∘ v))
    apply Complex.ext
    · exact hReal
    · exact hn.2
  let e := splitUnitFunctional f v hUnit
  refine ⟨v, hv, hUnit, e, ?_, fun _ => rfl⟩
  apply Prod.ext
  · exact hUnit
  · apply Subtype.ext
    change v - f v • v = 0
    rw [hUnit, one_smul, sub_self]

#print axioms quadraticHermitianIntegerSplit

end

end K124
