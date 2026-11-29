import CyclotomicIntegralAlgebra
import Mathlib.RingTheory.Localization.BaseChange

/-! Identify the cyclotomic affine cover after inverting the coefficient prime. -/

namespace K124

open NumberField Polynomial Algebra
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Adjoining the cyclotomic root commutes with extension of the base ring. -/
def primeCyclotomicAlgebraBaseChange (R : Type) [CommRing R] :
    R ⊗[ℤ] AdjoinRoot (cyclotomic ℓ ℤ) ≃ₐ[R] AdjoinRoot (cyclotomic ℓ R) := by
  let P := cyclotomic ℓ (R ⊗[ℤ] ℤ)
  let F : ℤ →ₐ[ℤ] R ⊗[ℤ] ℤ := Algebra.TensorProduct.includeRight
  have hF : (cyclotomic ℓ ℤ).map F.toRingHom = P := Polynomial.map_cyclotomic ℓ F.toRingHom
  let e : R ⊗[ℤ] ℤ ≃ₐ[R] R := Algebra.TensorProduct.rid ℤ R R
  have he : P.map e.toRingHom = cyclotomic ℓ R := Polynomial.map_cyclotomic ℓ e.toRingHom
  exact (AdjoinRoot.tensorAlgEquiv (cyclotomic ℓ ℤ) P hF).trans
    (AdjoinRoot.mapAlgEquiv e P (cyclotomic ℓ R) (by
      change Associated (P.map e.toRingHom) (cyclotomic ℓ R)
      rw [he]))

private abbrev integerAway := Localization.Away (ℓ : ℤ)

variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {ℓ} ℚ K]

/-- The affine finite étale cover of the prime-inverted integer scheme has
coordinate ring the cyclotomic integer ring with that same prime inverted. -/
def primeCyclotomicAlgebraLocalizedEquiv {ζ : K} (hζ : IsPrimitiveRoot ζ ℓ) :
    AdjoinRoot (cyclotomic ℓ (integerAway ℓ)) ≃+*
      Localization.Away (ℓ : 𝓞 K) := by
  let R := integerAway ℓ
  let A := Localization.Away (ℓ : 𝓞 K)
  let P := cyclotomic ℓ ℤ
  let Q := cyclotomic ℓ R
  let E := integerCyclotomicAlgebraEquiv ℓ hζ
  let j := algebraMap (𝓞 K) A
  let u := j.comp E.toRingHom
  have hMap : P.map (algebraMap ℤ R) = Q :=
    Polynomial.map_cyclotomic ℓ (algebraMap ℤ R)
  have hDiv : Q ∣ P.map (algebraMap ℤ R) := by rw [hMap]
  let b₀ := AdjoinRoot.map (algebraMap ℤ R) P Q hDiv
  let b : 𝓞 K →+* AdjoinRoot Q := b₀.comp E.symm.toRingHom
  have hℓR : IsUnit (ℓ : R) := by
    simpa only [map_natCast] using
      (IsLocalization.Away.algebraMap_isUnit (S := R) (ℓ : ℤ))
  have hb : IsUnit (b (ℓ : 𝓞 K)) := by
    have hu : IsUnit (AdjoinRoot.of Q (ℓ : R)) := hℓR.map (AdjoinRoot.of Q)
    rw [map_natCast (AdjoinRoot.of Q)] at hu
    rwa [map_natCast b]
  have hℓA : IsUnit ((Int.castRingHom A) (ℓ : ℤ)) := by
    simpa only [map_natCast] using
      (IsLocalization.Away.algebraMap_isUnit (S := A) (ℓ : 𝓞 K))
  let a : R →+* A := IsLocalization.Away.lift (ℓ : ℤ) hℓA
  have hRoot : Q.eval₂ a (u (AdjoinRoot.root P)) = 0 := by
    rw [← hMap, Polynomial.eval₂_map]
    have hCoeff : a.comp (algebraMap ℤ R) = u.comp (AdjoinRoot.of P) :=
      Subsingleton.elim _ _
    rw [hCoeff, ← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
  let f : AdjoinRoot Q →+* A := AdjoinRoot.lift a _ hRoot
  let g : A →+* AdjoinRoot Q := IsLocalization.Away.lift (ℓ : 𝓞 K) hb
  have hf : f (AdjoinRoot.root Q) = u (AdjoinRoot.root P) := AdjoinRoot.lift_root hRoot
  have hg (x : 𝓞 K) : g (j x) = b x := IsLocalization.Away.lift_eq _ _ _
  have hb₀ : b₀ (AdjoinRoot.root P) = AdjoinRoot.root Q := AdjoinRoot.map_root _ _ _ _
  refine RingEquiv.ofRingHom f g ?_ ?_
  · apply IsLocalization.ringHom_ext (Submonoid.powers (ℓ : 𝓞 K))
    have hor : ((f.comp g).comp j).comp E.toRingHom =
        ((RingHom.id A).comp j).comp E.toRingHom := by
      apply AdjoinRoot.ringHom_ext
      · exact Subsingleton.elim _ _
      · change f (g (j (E (AdjoinRoot.root P)))) = j (E (AdjoinRoot.root P))
        rw [hg]
        change f (b₀ (E.symm (E (AdjoinRoot.root P)))) = _
        rw [E.symm_apply_apply, hb₀, hf]
        rfl
    ext x
    obtain ⟨y, rfl⟩ := E.surjective x
    exact DFunLike.congr_fun hor y
  · apply AdjoinRoot.ringHom_ext
    · apply IsLocalization.ringHom_ext (Submonoid.powers (ℓ : ℤ))
      exact Subsingleton.elim _ _
    · change g (f (AdjoinRoot.root Q)) = AdjoinRoot.root Q
      rw [hf]
      change g (j (E (AdjoinRoot.root P))) = _
      rw [hg]
      change b₀ (E.symm (E (AdjoinRoot.root P))) = _
      rw [E.symm_apply_apply, hb₀]

#print axioms primeCyclotomicAlgebraBaseChange
#print axioms primeCyclotomicAlgebraLocalizedEquiv

end

end K124
