import EllipticCurves.Mathlib.SIntegers

open IsDedekindDomain
namespace K124
namespace PrimeInvertedPlaces
noncomputable section
open scoped nonZeroDivisors
variable {R : Type*} [CommRing R] [IsDedekindDomain R] (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K]

def removed (a : R) : Set (HeightOneSpectrum R) := {v | a ∈ v.asIdeal}
abbrev regularAway (a : R) := (removed a).integer K

private theorem a_unit (a : R) (ha : a ≠ 0) : IsUnit (algebraMap R (regularAway K a) a) := by
  let O := regularAway K a
  let f := algebraMap R O
  have hne : f a ≠ 0 := by
    intro h
    have eq : algebraMap R K a = 0 := congrArg (fun z : regularAway K a => z.val) h
    exact ha (IsFractionRing.injective R K (eq.trans (map_zero _).symm))
  by_contra hn
  have hspan : Ideal.span {f a} ≠ ⊤ := fun h => hn (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨M,hmax,hle⟩ := Ideal.exists_le_maximal _ hspan
  have hm : f a ∈ M := hle (Ideal.subset_span (Set.mem_singleton _))
  have hM : M ≠ ⊥ := fun he => hne (show f a ∈ (⊥ : Ideal O) from he ▸ hm)
  let v : HeightOneSpectrum O := ⟨M,hmax.isPrime,hM⟩
  exact (SInteger.primeBelow_notMem K (removed a) v) hm

/-- Stoll's ring of S-integers for places dividing a nonzero element is the
ordinary localization at that one element. -/
theorem localizationOnStollIntegers (a : R) (ha : a ≠ 0) :
    IsLocalization.Away a (regularAway K a) := by
  apply IsLocalization.Away.mk a (a_unit K a ha)
  · intro x
    let D := SInteger.denomIdeal (R := R) K x.val
    have h : a ∈ D.radical := by
      rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
      intro P hP
      obtain ⟨hDP,hprime⟩ := hP
      have hp : P ≠ ⊥ := fun he => SInteger.denomIdeal_ne_bot (R := R) K x.val
        (le_bot_iff.mp (he ▸ hDP))
      let v : HeightOneSpectrum R := ⟨P,hprime,hp⟩
      by_contra hx
      exact SInteger.denomIdeal_not_le K (removed a) x.property (w := v) hx hDP
    obtain ⟨n,hn⟩ := h
    obtain ⟨r,hr⟩ := (SInteger.mem_denomIdeal_iff (K := K)).1 hn
    refine ⟨n,r,Subtype.ext ?_⟩
    change x.val * (algebraMap R K a)^n = algebraMap R K r
    rw [mul_comm,← map_pow,hr]
  · intro b c h
    exact ⟨0,by rw [pow_zero,one_mul,one_mul]; exact IsFractionRing.injective R K (congrArg Subtype.val h)⟩

def stollAwayAlgEquiv (a : R) (ha : a ≠ 0) : regularAway K a ≃ₐ[R] Localization.Away a := by
  let : IsLocalization.Away a (regularAway K a) := localizationOnStollIntegers K a ha
  exact IsLocalization.algEquiv (Submonoid.powers a) _ _

/-- The height-one primes of the principal localization are exactly the finite
places of the original Dedekind domain away from the inverted element. -/
def awayPlaces (a : R) (ha : a ≠ 0) :
    {v : HeightOneSpectrum R // a ∉ v.asIdeal} ≃ HeightOneSpectrum (Localization.Away a) :=
  (SInteger.heightOneSpectrumEquiv K (removed a)).trans
    (HeightOneSpectrum.equivOfRingEquiv (stollAwayAlgEquiv K a ha).toRingEquiv)

theorem awayPlace_under (a : R) (ha : a ≠ 0)
    (v : {v : HeightOneSpectrum R // a ∉ v.asIdeal}) :
    ((awayPlaces K a ha v).asIdeal).comap (algebraMap R (Localization.Away a)) = v.val.asIdeal := by
  ext x
  let e := stollAwayAlgEquiv K a ha
  change e.symm (algebraMap R (Localization.Away a) x) ∈
    (SInteger.primeOfNotMem K (removed a) v.property).asIdeal ↔ x ∈ v.val.asIdeal
  rw [e.symm.commutes]
  change x ∈ (Ideal.map (algebraMap R (regularAway K a)) v.val.asIdeal).comap
    (algebraMap R (regularAway K a)) ↔ _
  rw [SInteger.comap_map_asIdeal K (removed a) v.property]

theorem awayPlace_asIdeal (a : R) (ha : a ≠ 0)
    (v : {v : HeightOneSpectrum R // a ∉ v.asIdeal}) :
    (awayPlaces K a ha v).asIdeal = Ideal.map (algebraMap R (Localization.Away a)) v.val.asIdeal := by
  let P := (awayPlaces K a ha v).asIdeal
  have h := IsLocalization.map_under (Submonoid.powers a) (Localization.Away a) P
  change (Ideal.map _ (P.comap (algebraMap R (Localization.Away a)))) = P at h
  rw [show P.comap _ = v.val.asIdeal from awayPlace_under K a ha v] at h
  exact h.symm

#print axioms awayPlace_under
#print axioms awayPlace_asIdeal
#print axioms localizationOnStollIntegers
#print axioms awayPlaces
end
end PrimeInvertedPlaces
end K124
