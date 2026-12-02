import EisensteinIntegralLevel21
import ActualRamifiedPsUConstituentLocal5

/-! The actual anti-diagonal spherical constituent over the Eisenstein prime
above three transports to a representation with a nonzero vector fixed by
the original identity-Gram full level. This result uses the actual smooth
induction and an integral change of coordinates over the completion. -/

noncomputable section
namespace K124.UnitaryNeighbors
open NumberField IsDedekindDomain Matrix Formalism.UG UpperTheory.V GlobalTheory.PRep
  GlobalTheory.LGrp GlobalTheory.SmGL

private theorem irrSmooth_pullback21 {G H Y : Type} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [AddCommGroup Y] [Module ℂ Y]
    (e : H ≃* G) (hc : Continuous e) (τ : Representation ℂ G Y)
    (hτ : IsIrrSmooth τ) : IsIrrSmooth (τ.comp e.toMonoidHom) := by
  have iso : Subrepresentation τ ≃o Subrepresentation (τ.comp e.toMonoidHom) := {
    toFun := fun S => ⟨S.toSubmodule, fun g => S.apply_mem_toSubmodule (e g)⟩
    invFun := fun S => ⟨S.toSubmodule, fun g v hv => by
      obtain ⟨h, rfl⟩ := e.surjective g
      exact S.apply_mem_toSubmodule h hv⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }
  exact ⟨fun v => (hτ.1 v).preimage hc, iso.isSimpleOrder_iff.mp hτ.2⟩

variable (w : HeightOneSpectrum (𝓞 (Kstar 3)))
  [w.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})]
set_option quotPrecheck false
local notation "L3" => w.adicCompletion (Kstar 3)
local notation "σ3" => cmConjAtFixedCompletion w (eisensteinRamifiedConjugationFixed62 w)
local notation "G3" => UJ σ3 (1 : Matrix (Fin 3) (Fin 3) L3)
local notation "K3" => (bc (n := Fin 3) (intL L3).subtype).range.comap (G3).subtype
local instance : LocallyCompactSpace (GU σ3 3) :=
  locallyCompact_GU σ3 (cmConjAtFixedCompletion_continuous w (eisensteinRamifiedConjugationFixed62 w)) 3

/-- For any unramified torus parameter at this place, one and the same vector
survives both the irreducible anti-diagonal constituent and the full standard
lattice stabilizer under the produced topological group equivalence. -/
theorem eisensteinRamified_standardSphere21 (z : ℂˣ) :
    ∃ (e : GU σ3 3 ≃* G3), Continuous e ∧ Continuous e.symm ∧ (K3).comap e.toMonoidHom = KU σ3 3 ∧
      ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (τ : Representation ℂ (GU σ3 3) Y)
        (y : Y), HasSatakeU τ (fun _ : Fin 1 => z) ∧ y ≠ 0 ∧ IsIrrSmooth (τ.comp e.symm.toMonoidHom) ∧
        (∀ k ∈ K3, τ (e.symm k) y = y) ∧ IsSpherical (τ.comp e.symm.toMonoidHom) K3 := by
  obtain ⟨e, hc, hci, hK⟩ := eisensteinRamifiedIntegralLevel21 w
  obtain ⟨Y, iY, mY, τ, y, hτ, hy, hyK⟩ := completed_psUHasSatakeConstituent
    w (eisensteinRamifiedConjugationFixed62 w) z
  have hFix : ∀ k ∈ K3, τ (e.symm k) y = y := by
    intro k hk
    apply hyK
    rw [← hK]
    change e (e.symm k) ∈ K3
    simpa only [e.apply_symm_apply] using hk
  refine ⟨e, hc, hci, hK, Y, iY, mY, τ, y, hτ, hy, irrSmooth_pullback21 e.symm hci τ hτ.1.1, hFix, ?_⟩
  intro hbot
  have hmem : y ∈ fixed (τ.comp e.symm.toMonoidHom) K3 := mem_fixed.2 hFix
  rw [hbot, Submodule.mem_bot] at hmem
  exact hy hmem

#print axioms eisensteinRamified_standardSphere21
end K124.UnitaryNeighbors
end
