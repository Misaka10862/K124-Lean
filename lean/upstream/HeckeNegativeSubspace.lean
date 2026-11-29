import HeckeAntisymmetry
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! Restriction to the negative space, adapted from the supplied separation argument. -/

namespace K124

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- The negative space of a linear conjugation operator. -/
def negativeHeckeSpace (J : V →ₗ[F] V) : Submodule F V :=
  LinearMap.ker (J + LinearMap.id)

theorem mem_negativeHeckeSpace (J : V →ₗ[F] V) (v : V) :
    v ∈ negativeHeckeSpace J ↔ J v = -v := by
  change J v + v = 0 ↔ J v = -v
  exact add_eq_zero_iff_eq_neg

/-- A commuting Hecke operator preserves the negative space. -/
def restrictNegativeHecke (J T : V →ₗ[F] V) (hComm : ∀ v, T (J v) = J (T v)) :
    negativeHeckeSpace J →ₗ[F] negativeHeckeSpace J where
  toFun v := ⟨T v.val, by
    apply (mem_negativeHeckeSpace J _).2
    rw [← hComm, (mem_negativeHeckeSpace J _).1 v.property, map_neg]⟩
  map_add' v w := by apply Subtype.ext; exact map_add T v.val w.val
  map_smul' r v := by apply Subtype.ext; exact map_smul T r v.val

private theorem existsNegativeHeckeEigenvectorOfDistinct
    (J T : V →ₗ[F] V) (hJ : ∀ v, J (J v) = v) (hComm : ∀ v, T (J v) = J (T v))
    {v : V} {a : F} (hDistinct : v ≠ J v) (heig : T v = a • v) :
    ∃ w : negativeHeckeSpace J, w ≠ 0 ∧ restrictNegativeHecke J T hComm w = a • w := by
  obtain ⟨w, hw, hNegative, hEig⟩ := negativeHeckeEigenvector J T hJ hComm v a hDistinct heig
  refine ⟨⟨w, (mem_negativeHeckeSpace J w).2 hNegative⟩, ?_, Subtype.ext hEig⟩
  intro hz
  exact hw (congrArg Subtype.val hz)

/-- A nonzero vector in a disjoint conjugate pair gives a negative eigenvector. -/
theorem negativeHeckeEigenvectorOfDisjoint
    (J T : V →ₗ[F] V) (hJ : ∀ v, J (J v) = v) (hComm : ∀ v, T (J v) = J (T v))
    (U U' : Submodule F V) (hDisjoint : Disjoint U U')
    {v : V} {a : F} (hv : v ∈ U) (hJv : J v ∈ U') (hnonzero : v ≠ 0)
    (heig : T v = a • v) :
    ∃ w : negativeHeckeSpace J, w ≠ 0 ∧ restrictNegativeHecke J T hComm w = a • w := by
  apply existsNegativeHeckeEigenvectorOfDistinct J T hJ hComm _ heig
  intro h
  have hv' : v ∈ U' := by rw [h]; exact hJv
  have hinf : v ∈ U ⊓ U' := ⟨hv, hv'⟩
  apply hnonzero
  simpa only [hDisjoint.eq_bot, Submodule.mem_bot] using hinf

/-- A separating operator provides the distinct vector needed for the
negative eigenvector of the tested Hecke operator. -/
theorem negativeHeckeEigenvectorOfSeparator
    (J T S : V →ₗ[F] V) (hJ : ∀ v, J (J v) = v) (hComm : ∀ v, T (J v) = J (T v))
    {v : V} {a β γ : F} (hnonzero : v ≠ 0) (heig : T v = a • v)
    (hSv : S v = β • v) (hSJv : S (J v) = γ • J v) (hsep : β ≠ γ) :
    ∃ w : negativeHeckeSpace J, w ≠ 0 ∧ restrictNegativeHecke J T hComm w = a • w := by
  apply existsNegativeHeckeEigenvectorOfDistinct J T hJ hComm _ heig
  intro h
  have hJv : S v = γ • v := by simpa only [← h] using hSJv
  have hzero : (β - γ) • v = 0 := by rw [sub_smul, ← hSv, ← hJv, sub_self]
  exact hsep (sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hnonzero))

#print axioms negativeHeckeEigenvectorOfDisjoint
#print axioms negativeHeckeEigenvectorOfSeparator

end K124
