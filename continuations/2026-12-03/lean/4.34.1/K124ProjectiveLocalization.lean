import K124PIDResolution
import Mathlib.Algebra.Field.ZMod
import Quillen.AlgebraicGeometry.Scheme.Coherent.Affine.ClosedDevissage
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Localization.Ideal

open CategoryTheory
open scoped nonZeroDivisors
open Quillen.FiniteModuleLocalization
namespace K124NativeResolution
noncomputable section

abbrev Residue (p : ℕ) := ClosedRing (p : ℤ)
abbrev Away (p : ℕ) := Localization.Away (p : ℤ)
local instance (p : ℕ) [Fact p.Prime] : IsDomain (Residue p) :=
  MulEquiv.isDomain (ZMod p) (Int.quotientSpanNatEquivZMod p).toMulEquiv
local instance (p : ℕ) : IsPrincipalIdealRing (Residue p) :=
  IsPrincipalIdealRing.of_surjective (Ideal.Quotient.mk (Ideal.span {(p : ℤ)}))
    Ideal.Quotient.mk_surjective
local instance (p : ℕ) [Fact p.Prime] : IsDomain (Away p) := by
  apply IsLocalization.isDomain_localization
  rintro _ ⟨n,rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
local instance (p : ℕ) : IsPrincipalIdealRing (Away p) where
  principal I := by
    have h := Submodule.IsPrincipal.map_ringHom (algebraMap ℤ (Away p))
      (IsPrincipalIdealRing.principal (I.under ℤ))
    rwa [IsLocalization.map_under (Submonoid.powers (p : ℤ))] at h

private def transportHom {A B C D : Type*} [Group A] [Group B] [Group C] [Group D]
    (eA : A ≃* C) (eB : B ≃* D) (f : C →* D) : A →* B :=
  eB.symm.toMonoidHom.comp (f.comp eA.toMonoidHom)

private theorem transportExact {A B C D E F : Type*}
    [Group A] [Group B] [Group C] [Group D] [Group E] [Group F]
    (i : A ≃* D) (j : B ≃* E) (k : C ≃* F) (f : D →* E) (g : E →* F)
    (h : f.range = g.ker) : (transportHom i j f).range = (transportHom j k g).ker := by
  ext b
  change (∃ a, j.symm (f (i a)) = b) ↔ k.symm (g (j b)) = 1
  constructor
  · rintro ⟨a,rfl⟩
    rw [j.apply_symm_apply]
    have hm : f (i a) ∈ g.ker := h ▸ (show f (i a) ∈ f.range from ⟨_,rfl⟩)
    rw [show g (f (i a)) = 1 from hm, map_one]
  · intro hb
    have hm : j b ∈ g.ker :=
      k.symm.injective (hb.trans k.symm.map_one.symm)
    obtain ⟨d,hd⟩ := (show j b ∈ f.range from h.symm ▸ hm)
    exact ⟨i.symm d, by rw [i.apply_symm_apply,hd,j.symm_apply_apply]⟩

variable (p : ℕ) [Fact p.Prime]

def residueTransfer (n : ℕ) : (PE (Residue p)).K n →* (PE ℤ).K n :=
  transportHom (projectiveKToG (Residue p) n) (projectiveKToG ℤ n) (closedPushforwardKMap (p : ℤ) n)

def openMap (n : ℕ) : (PE ℤ).K n →* (PE (Away p)).K n :=
  transportHom (projectiveKToG ℤ n) (projectiveKToG (Away p) n)
    (localizationKMap (Submonoid.powers (p : ℤ)) n)

def closedBoundary (n : ℕ) : (PE (Away p)).K (n+1) →* (PE (Residue p)).K n :=
  transportHom (projectiveKToG (Away p) (n+1)) (projectiveKToG (Residue p) n)
    (closedConnectingHom (p : ℤ) n)

/-- Exactness for the actual projective K-groups at the two middle terms of
K124(Z/(p)) → K124(Z) → K124(Z[1/p]) → K123(Z/(p)).
The homomorphisms are the indicated G-theory operations transported by the
resolution comparisons. -/
theorem projectiveIntegerK124LocalizationExact :
    (residueTransfer p 124).range = (openMap p 124).ker ∧
    (openMap p 124).range = (closedBoundary p 123).ker :=
  ⟨transportExact _ _ _ _ _ (closedPushforward_range_eq_localization_ker (p : ℤ) 124),
   transportExact _ _ _ _ _ (localization_range_eq_closedConnecting_ker (p : ℤ) 123)⟩

#print axioms projectiveIntegerK124LocalizationExact
end
end K124NativeResolution
