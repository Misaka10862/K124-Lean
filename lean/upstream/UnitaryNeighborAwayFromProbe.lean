import UnitaryNeighborRealization

/-! A rational neighbor is in the standard local level away from the probe. -/

namespace K124.UnitaryNeighbors

open Matrix NumberField IsDedekindDomain HeightOneSpectrum
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000

variable {b : ℤ} {K : Type} [Field K] [NumberField K] [IsCMField K]

/-- At every place not over `q`, the finite adelic inverse representative lifts
to a matrix unit over the completed integers. -/
theorem inverseRepresentative_integralAway (e : Coeff b ≃+* 𝓞 K)
    (he : ∀ x, coefficientEmbedding e (star x) = IsCMField.complexConj K (coefficientEmbedding e x))
    (q : ℕ) (hq : q ≠ 0) (M : Numerator b) (hM : scaledUnitary q M)
    (v : HeightOneSpectrum (𝓞 K)) (hv : (q : 𝓞 K) ∉ v.asIdeal) :
    ∃ u : (Matrix (Fin 3) (Fin 3) (v.adicCompletionIntegers K))ˣ,
      (v.adicCompletionIntegers K).subtype.mapMatrix u.val =
        finiteAdeleMatrixAt K (Fin 3) v (finiteUnitaryMatrix K 3
          (finPtHom ((rationalRepresentative (coefficientEmbedding e) he q hq M hM)⁻¹))).val := by
  let L := v.adicCompletion K
  let S := v.adicCompletionIntegers K
  let loc := algebraMap K L
  let ρ := S.subtype
  let φ := coefficientEmbedding e
  let ψ := (algebraMap (𝓞 K) S).comp e.toRingHom
  let g := rationalRepresentative φ he q hq M hM
  have hqcast : loc (q : K) = algebraMap (𝓞 K) L (q : 𝓞 K) := by simp
  have hComp : Valued.v (loc (algebraMap (𝓞 K) K (q : 𝓞 K))) =
      v.valuation K (algebraMap (𝓞 K) K (q : 𝓞 K)) := valuedAdicCompletion_eq_valuation' v _
  have hIntVal : Valued.v (loc (q : K)) = v.intValuation (q : 𝓞 K) := by
    rw [show loc (q : K) = loc (algebraMap (𝓞 K) K (q : 𝓞 K)) from by simp,
      hComp, valuation_of_algebraMap]
  have hVal : Valued.v (loc (q : K)) = 1 := by
    refine le_antisymm ?_ (le_of_not_gt ?_)
    · rw [hqcast]
      exact coe_mem_adicCompletionIntegers v (q : 𝓞 K)
    · rw [hIntVal]
      exact fun h => hv ((v.intValuation_lt_one_iff_mem _).mp h)
  let d : S := ⟨(loc (q : K))⁻¹, by
    change Valued.v ((loc (q : K))⁻¹) ≤ 1
    rw [map_inv₀, hVal, inv_one]⟩
  let lift (N : Numerator b) : Matrix (Fin 3) (Fin 3) S := d • ψ.mapMatrix N
  have hLift (N : Numerator b) : ρ.mapMatrix (lift N) = loc.mapMatrix (unscale φ q N) := by
    ext i j : 1
    change (loc (q : K))⁻¹ * ρ (ψ (N i j)) = loc ((q : K)⁻¹ * φ (N i j))
    rw [map_mul, map_inv₀] <;> rfl
  let P := lift (adjoint M)
  let Q := lift M
  have hP : ρ.mapMatrix P = loc.mapMatrix ((g⁻¹).val.val) := by
    rw [show ((g⁻¹).val.val) = unscale φ q (adjoint M) from rfl]
    exact hLift (adjoint M)
  have hQ : ρ.mapMatrix Q = loc.mapMatrix g.val.val := by
    rw [show g.val.val = unscale φ q M from rfl]
    exact hLift M
  have hinj : Function.Injective (ρ.mapMatrix : Matrix (Fin 3) (Fin 3) S →+* _) := by
    intro A B h
    exact Matrix.ext (fun i j => Subtype.ext (congrFun (congrFun h i) j))
  have hPQ : P * Q = 1 := by
    apply hinj
    rw [map_mul, hP, hQ, ← map_mul, show (g⁻¹).val.val * g.val.val = 1 from g.val.inv_val,
      map_one, map_one]
  have hQP : Q * P = 1 := by
    apply hinj
    rw [map_mul, hP, hQ, ← map_mul, show g.val.val * (g⁻¹).val.val = 1 from g.val.val_inv,
      map_one, map_one]
  refine ⟨⟨P, Q, hPQ, hQP⟩, ?_⟩
  change ρ.mapMatrix P = finiteAdeleMatrixAt K (Fin 3) v (finiteUnitaryMatrix K 3 (finPtHom (g⁻¹))).val
  rw [finiteUnitaryMatrix_finPtHom K 3 (g⁻¹)]
  exact hP

#print axioms inverseRepresentative_integralAway

end

end K124.UnitaryNeighbors
