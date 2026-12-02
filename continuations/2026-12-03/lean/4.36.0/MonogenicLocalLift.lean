import ValuationFiniteEtaleEquivalence436
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Algebra.Polynomial.Lifts
import StacksCore.Tactic.EgaSgaAttribute

noncomputable section
universe u w
open Polynomial IsLocalRing

namespace AdjoinRoot

variable {A : Type*} [CommRing A] [IsLocalRing A] {p : A[X]}

/-- **The extension of the maximal ideal to a monogenic algebra with irreducible reduction is
maximal.** If the reduction of `p` in `κ(A)[X]` is irreducible then `𝔪 · AdjoinRoot p` is a maximal
ideal of `AdjoinRoot p`, because `AdjoinRoot p ⧸ 𝔪 · AdjoinRoot p ≃ κ(A)[X] ⧸ (p̄)` is a field. -/
theorem isMaximal_map_maximalIdeal (hirr : Irreducible (p.map (residue A))) :
    ((maximalIdeal A).map (AdjoinRoot.of p)).IsMaximal := by
  have h1 : IsField (Polynomial (ResidueField A) ⧸ Ideal.span {p.map (residue A)}) :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
      (PrincipalIdealRing.isMaximal_of_irreducible hirr)
  have hfield : IsField ((AdjoinRoot p) ⧸ (maximalIdeal A).map (AdjoinRoot.of p)) :=
    MulEquiv.isField h1 (AdjoinRoot.quotEquivQuotMap p (maximalIdeal A)).toRingEquiv.toMulEquiv
  exact Ideal.Quotient.maximal_of_isField _ hfield

/-- A maximal ideal of `AdjoinRoot p` for monic `p` contracts to the maximal ideal of `A`. -/
private theorem comap_of_isMaximal_eq_maximalIdeal (hp : p.Monic) (Q : Ideal (AdjoinRoot p))
    [Q.IsMaximal] :
    Q.comap (AdjoinRoot.of p) = maximalIdeal A := by
  have : Module.Finite A (AdjoinRoot p) := hp.finite_adjoinRoot
  have : Algebra.IsIntegral A (AdjoinRoot p) := Algebra.IsIntegral.of_finite A (AdjoinRoot p)
  rw [← AdjoinRoot.algebraMap_eq]
  exact (IsLocalRing.isMaximal_iff A).mp
    (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := A) Q)

/-- **A monogenic algebra with monic irreducible reduction over a local ring is local.** Every
maximal ideal of `AdjoinRoot p` contracts to `𝔪` (the algebra is integral over `A`), hence contains
the maximal ideal `𝔪 · AdjoinRoot p`, hence equals it. -/
theorem isLocalRing_of_irreducible_map_residue (hp : p.Monic)
    (hirr : Irreducible (p.map (residue A))) : IsLocalRing (AdjoinRoot p) := by
  have hmax := isMaximal_map_maximalIdeal hirr
  apply IsLocalRing.of_unique_max_ideal
  refine ⟨(maximalIdeal A).map (AdjoinRoot.of p), hmax, fun Q hQ => ?_⟩
  have hsub : (maximalIdeal A).map (AdjoinRoot.of p) ≤ Q := by
    rw [Ideal.map_le_iff_le_comap, comap_of_isMaximal_eq_maximalIdeal hp Q]
  exact (hmax.eq_of_le hQ.ne_top hsub).symm

/-- **The maximal ideal of a monogenic algebra with irreducible reduction is the extension of the
maximal ideal of the base.** -/
theorem maximalIdeal_eq_map_maximalIdeal (hirr : Irreducible (p.map (residue A)))
    [IsLocalRing (AdjoinRoot p)] :
    maximalIdeal (AdjoinRoot p) = (maximalIdeal A).map (AdjoinRoot.of p) :=
  ((IsLocalRing.isMaximal_iff (AdjoinRoot p)).mp (isMaximal_map_maximalIdeal hirr)).symm

/-- **A monogenic algebra of a monic polynomial is a local extension.** For `p` monic with
`AdjoinRoot p` local, `AdjoinRoot.of p` is a local ring map: `AdjoinRoot p` is integral over `A`,
so the contraction of its maximal ideal is maximal, hence is `𝔪`. -/
@[ega "0 10.3.1.4" "algebraic successor"]
theorem isLocalHom_of_monic (hp : p.Monic) [IsLocalRing (AdjoinRoot p)] :
    IsLocalHom (AdjoinRoot.of p) := by
  have h := (IsLocalRing.local_hom_tfae (AdjoinRoot.of p)).out 1 5
  rw [h]
  exact comap_of_isMaximal_eq_maximalIdeal hp _

/-- The residue of the image of an element of the maximal ideal of `A` vanishes in
`AdjoinRoot p`. -/
theorem residue_algebraMap_eq_zero_of_mem_maximalIdeal
    (hirr : Irreducible (p.map (residue A))) [IsLocalRing (AdjoinRoot p)] {x : A}
    (hx : x ∈ maximalIdeal A) :
    residue (AdjoinRoot p) (algebraMap A (AdjoinRoot p) x) = 0 := by
  rw [IsLocalRing.residue_eq_zero_iff, maximalIdeal_eq_map_maximalIdeal hirr,
    AdjoinRoot.algebraMap_eq]
  exact Ideal.mem_map_of_mem _ hx


end AdjoinRoot
open IsLocalRing Polynomial
namespace Stacks.Etale.ResidueFieldColimit
theorem etale_adjoinRoot {A : Type*} [CommRing A] {p : A[X]} (hp : p.Monic)
    (hu : IsUnit (AdjoinRoot.mk p (derivative p))) : Algebra.Etale A (AdjoinRoot p) :=
  let P : StandardEtalePair A := ⟨p, hp, derivative p, ⟨1, 0, 1, by ring⟩⟩
  Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnit (AdjoinRoot p)
      (Localization.Away (AdjoinRoot.mk p (derivative p))) _ hu).restrictScalars A).symm)

section Monogenic

variable {A : Type u} [CommRing A] [IsLocalRing A] {p : A[X]}

/-- **The derivative is invertible in a monogenic algebra with separable irreducible reduction.**
If `AdjoinRoot p` is local and the reduction `p̄` of `p` is irreducible and separable, then
`derivative p` is a unit in `AdjoinRoot p`: otherwise it lies in the maximal ideal
`𝔪 · AdjoinRoot p`, so `p̄ ∣ derivative p̄` in `κ(A)[X]`, and coprimality of `p̄` with
`derivative p̄` would make `p̄` a unit. -/
private theorem isUnit_mk_derivative (hirr : Irreducible (p.map (residue A)))
    (hsep : (p.map (residue A)).Separable) [IsLocalRing (AdjoinRoot p)] :
    IsUnit (AdjoinRoot.mk p (derivative p)) := by
  by_contra hu
  have hmem : AdjoinRoot.mk p (derivative p) ∈ (maximalIdeal A).map (AdjoinRoot.of p) := by
    rw [← AdjoinRoot.maximalIdeal_eq_map_maximalIdeal hirr]
    exact (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hu)
  have h0 : (Ideal.Quotient.mk ((maximalIdeal A).map (AdjoinRoot.of p)))
      (AdjoinRoot.mk p (derivative p)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have key := AdjoinRoot.quotEquivQuotMap_apply_mk p (derivative p) (maximalIdeal A)
  rw [h0, map_zero] at key
  have hdvd : p.map (residue A) ∣ (derivative p).map (residue A) := by
    rw [← Ideal.mem_span_singleton]
    exact Ideal.Quotient.eq_zero_iff_mem.mp key.symm
  have hc : IsCoprime (p.map (residue A)) (derivative (p.map (residue A))) := hsep
  rw [Polynomial.derivative_map] at hc
  exact hirr.not_isUnit (hc.isUnit_of_dvd' dvd_rfl hdvd)

/-- **A monogenic algebra with separable irreducible reduction over a local ring is étale.** -/
theorem etale_adjoinRoot_of_separable (hp : p.Monic)
    (hirr : Irreducible (p.map (residue A))) (hsep : (p.map (residue A)).Separable)
    [IsLocalRing (AdjoinRoot p)] : Algebra.Etale A (AdjoinRoot p) :=
  etale_adjoinRoot hp (isUnit_mk_derivative hirr hsep)

end Monogenic
end Stacks.Etale.ResidueFieldColimit
namespace IsLocalRing.FiniteEtaleLocalResidueLift
theorem exists_residueField_algEquiv (A : Type u) [CommRing A] [IsLocalRing A] (K : Type w)
    [Field K] [Algebra (ResidueField A) K] [FiniteDimensional (ResidueField A) K]
    [Algebra.IsSeparable (ResidueField A) K] :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsLocalRing B) (_ : Algebra A B)
      (_ : IsLocalHom (algebraMap A B)) (_ : Module.Finite A B) (_ : Algebra.Etale A B),
      Nonempty (ResidueField B ≃ₐ[ResidueField A] K) := by
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element (ResidueField A) K
  have hi := Algebra.IsSeparable.isIntegral (ResidueField A) β
  obtain ⟨p, hpmap, -, hp⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun _ => residue_surjective _) (minpoly.monic hi)
  have hirr : Irreducible (p.map (residue A)) := hpmap ▸ minpoly.irreducible hi
  have hsep : (p.map (residue A)).Separable := hpmap ▸ Algebra.IsSeparable.isSeparable _ β
  have := AdjoinRoot.isLocalRing_of_irreducible_map_residue hp hirr
  have : Module.Finite A (AdjoinRoot p) := hp.finite_adjoinRoot
  have := Stacks.Etale.ResidueFieldColimit.etale_adjoinRoot_of_separable hp hirr hsep
  have : IsLocalHom (algebraMap A (AdjoinRoot p)) := by
    rw [AdjoinRoot.algebraMap_eq]; exact AdjoinRoot.isLocalHom_of_monic hp
  let θ : AdjoinRoot p →+* K := AdjoinRoot.lift
    ((algebraMap (ResidueField A) K).comp (residue A)) β (by
      rw [← Polynomial.eval₂_map, hpmap, ← Polynomial.aeval_def, minpoly.aeval])
  have hker : maximalIdeal (AdjoinRoot p) ≤ RingHom.ker θ := by
    rw [AdjoinRoot.maximalIdeal_eq_map_maximalIdeal hirr, Ideal.map_le_iff_le_comap]
    intro a ha
    simp [θ, (residue_eq_zero_iff _).mpr ha]
  have : IsLocalHom θ := ⟨fun a ha => by
    by_contra h
    exact ha.ne_zero (RingHom.mem_ker.mp (hker ((mem_maximalIdeal a).mpr h)))⟩
  let ψ : ResidueField (AdjoinRoot p) →ₐ[ResidueField A] K :=
    { toRingHom := ResidueField.lift θ
      commutes' := fun x => by
        obtain ⟨a, rfl⟩ := residue_surjective x
        simp [θ, AdjoinRoot.algebraMap_eq] }
  have hψβ : ψ (residue (AdjoinRoot p) (AdjoinRoot.root p)) = β := by simp [ψ, θ]
  have hadj : Algebra.adjoin (ResidueField A) {β} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic, hβ,
      IntermediateField.top_toSubalgebra]
  have hsurj : Function.Surjective ψ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← hadj]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨_, hψβ⟩)
  exact ⟨AdjoinRoot p, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨AlgEquiv.ofBijective ψ ⟨ψ.injective, hsurj⟩⟩⟩

end IsLocalRing.FiniteEtaleLocalResidueLift
#print axioms IsLocalRing.FiniteEtaleLocalResidueLift.exists_residueField_algEquiv
