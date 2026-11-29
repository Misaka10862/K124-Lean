import UnitaryWittOrbitBound
import UnitaryProbeResidueFields
import UnitaryProbeLocalDistinct

/-! The stored neighbors exhaust the three completed local double cosets. -/

namespace K124.UnitaryNeighbors

open NumberField IsDedekindDomain HeightOneSpectrum Matrix Formalism.UG
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Af.Bc
open AdicCompletionResidueComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def heckeCosetCongr {G H : Type*} [Group G] [Group H] (f : G ≃* H)
    (A : Subgroup G) (B : Subgroup H) (level : ∀ g, f g ∈ B ↔ g ∈ A) (a : G) :
    HeckeCosets A a ≃ HeckeCosets B (f a) := by
  let fQ : G ⧸ A ≃ H ⧸ B := Quotient.congr f.toEquiv (by
    intro g h
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    change g⁻¹ * h ∈ A ↔ (f g)⁻¹ * f h ∈ B
    simpa only [map_mul, map_inv] using (level (g⁻¹ * h)).symm)
  have hDouble (g : G) :
      g ∈ DoubleCoset.doubleCoset a A A ↔ f g ∈ DoubleCoset.doubleCoset (f a) B B := by
    constructor
    · intro hg
      obtain ⟨l, hl, r, hr, heq⟩ := DoubleCoset.mem_doubleCoset.mp hg
      exact DoubleCoset.mem_doubleCoset.mpr ⟨f l, (level l).mpr hl, f r, (level r).mpr hr,
        by simpa only [map_mul] using congrArg f heq⟩
    · intro hg
      obtain ⟨l, hl, r, hr, heq⟩ := DoubleCoset.mem_doubleCoset.mp hg
      refine DoubleCoset.mem_doubleCoset.mpr ⟨f.symm l, (level _).mp (by simpa using hl),
        f.symm r, (level _).mp (by simpa using hr), ?_⟩
      apply f.injective
      simpa only [map_mul, f.apply_symm_apply] using heq
  refine Equiv.subtypeEquiv fQ fun x => ?_
  constructor
  · rintro ⟨g, hg, hx⟩
    exact ⟨f g, (hDouble g).mp hg, congrArg fQ hx⟩
  · rintro ⟨g, hg, hx⟩
    refine ⟨f.symm g, (hDouble _).mpr (by simpa using hg), fQ.injective ?_⟩
    change QuotientGroup.mk (f (f.symm g)) = fQ x
    rwa [f.apply_symm_apply]

private theorem entriesIntegral_mul {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
    {M N : Matrix (Fin 3) (Fin 3) L}
    (hM : ∀ i j, M i j ∈ intL L) (hN : ∀ i j, N i j ∈ intL L) :
    ∀ i j, (M * N) i j ∈ intL L := by
  intro i j
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun k _ => mul_mem (hM i k) (hN k j)

private theorem standardWitt_mem_level {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
    {s : L →+* L} (hs : ∀ x, Valued.v (s x) = Valued.v x) (T : GL (Fin 3) (intL L))
    (hT : cT (integralConjugation s hs) T.val * T.val = -antiHermitianGram3 (intL L))
    (g : GU s 3) :
    standardUnitaryWittEquiv3 s hs T hT g ∈ standardCompletionLevel3 s ↔ g ∈ KU s 3 := by
  let f := standardUnitaryWittEquiv3 s hs T hT
  let S := bc (intL L).subtype T
  have hS (i j : Fin 3) : S.val i j ∈ intL L := (T.val i j).property
  have hSinv : ∀ i j, (S⁻¹).val i j ∈ intL L := by
    change ∀ i j, ((bc (intL L).subtype T)⁻¹).val i j ∈ intL L
    rw [← map_inv]
    exact fun i j => ((T⁻¹).val i j).property
  rw [standardCompletionLevel3_mem_iff hs, GlobalTheory.SatakeWeyl.mem_KU_iff hs]
  constructor
  · intro h
    change ∀ i j, g.val.val i j ∈ intL L
    have hg : g.val = S⁻¹ * (f g).val * S := by
      have heq : (f.symm (f g)).val = S⁻¹ * (f g).val * S :=
        standardUnitaryWittEquiv3_symm_val s hs T hT (f g)
      rw [f.symm_apply_apply] at heq
      exact heq
    rw [hg]
    exact entriesIntegral_mul (entriesIntegral_mul hSinv h) hS
  · intro h
    rw [standardUnitaryWittEquiv3_val s hs T hT g]
    exact entriesIntegral_mul (entriesIntegral_mul hS h) hSinv

variable {K : Type} [Field K] [NumberField K] [IsCMField K]
variable (q : ℕ) (pq : q.Prime) (hp : (Ideal.span ({(q : 𝓞 K)} : Set (𝓞 K))).IsPrime)

local notation "v" => principalProbePlace K q pq.ne_zero hp
local notation "hv" => principalProbePlace_conjugation q pq.ne_zero hp
local notation "L" => HeightOneSpectrum.adicCompletion K v
local notation "O" => Integers K v
local notation "F" => CompletedResidue K v
local notation "s" => cmConjAtFixedCompletion v hv
local notation "σO" => probeIntegerConj q pq hp

theorem probeLocalHeckeCosets_le (hBasis : HasIntegralWittBasisAt v hv)
    (hFrob : ∀ x : F, probeResidueConj q pq hp x = x ^ q)
    (hLine : Nat.card (HermitianIsotropicLineCharts.IsotropicLine q F) = q ^ 3 + 1)
    (hTrace : Nat.card (WittNeighborCosetCount.TraceZero (probeResidueConj q pq hp)) = q) :
    let P := HeckeCosets (standardCompletionLevel3 s) (probeLocalStep q pq.ne_zero hp hBasis)
    Finite P ∧ Nat.card P ≤ q * (q ^ 3 + 1) := by
  let hs := valued_cmConjAtFixedCompletion v hv
  let π : O := q
  have hCast : (π : L) = (q : L) :=
    map_natCast (HeightOneSpectrum.adicCompletionIntegers K v).subtype q
  have hVal : Valued.v (π : L) = WithZero.exp (-1 : ℤ) := by
    rw [hCast]
    exact probePrime_valuation q pq.ne_zero hp
  have hπ : (π : L) ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hVal
    exact (ne_of_gt (WithZero.zero_lt_coe _)) hVal.symm
  have hFixed : s (π : L) = π := by
    rw [hCast, map_natCast]
  let a := Witt.wittNeighborStep (π : L) hπ hFixed
  have hConj (x : O) : (σO x : L) = s (x : L) := rfl
  have hInvol : Function.Involutive σO := fun x =>
    Subtype.ext (cmConjAtFixedCompletion_involutive v hv (x : L))
  have hMax := probeUniformizer_maximalIdeal (K := K) q pq.ne_zero hp
  have ⟨hFinite, hBound⟩ :=
    wittNeighborHeckeCosets_le hs σO hConj hInvol π hπ hFixed hMax q pq.ne_zero hFrob hLine hTrace
  let f := standardUnitaryWittEquiv3 s hs hBasis.choose hBasis.choose_spec
  let e := heckeCosetCongr f (KU s 3) (standardCompletionLevel3 s)
    (standardWitt_mem_level hs hBasis.choose hBasis.choose_spec) a
  letI : Finite (HeckeCosets (KU s 3) a) := hFinite
  refine ⟨Finite.of_equiv _ e, ?_⟩
  change Nat.card (HeckeCosets (standardCompletionLevel3 s) (f a)) ≤ _
  rwa [← Nat.card_congr e]

private theorem embedding_surjective_of_bound {P : Type*} [Finite P] {n : ℕ}
    (f : Fin n ↪ P) (hle : Nat.card P ≤ n) : Function.Surjective f := by
  letI : Fintype P := Fintype.ofFinite _
  have hlo : Fintype.card (Fin n) ≤ Fintype.card P := Fintype.card_le_of_injective f f.injective
  have hhi : Fintype.card P ≤ Fintype.card (Fin n) := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hle
  exact ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective, Nat.le_antisymm hlo hhi⟩).2

theorem Probe2.localHecke_exhaustive : Function.Surjective Probe2.localHeckeEmbedding := by
  obtain ⟨hF, hL, hT⟩ := eisensteinProbe_residue_card_and_frobenius 2 (.inl rfl)
  obtain ⟨hFinite, hBound⟩ := probeLocalHeckeCosets_le 2 Nat.prime_two
    (eisensteinProbeIdeal_prime 2 (.inl rfl)) (eisensteinProbe_hasWittBasis 2 (.inl rfl)) hF hL hT
  letI := hFinite
  exact embedding_surjective_of_bound Probe2.localHeckeEmbedding hBound

theorem Probe3.localHecke_exhaustive : Function.Surjective Probe3.localHeckeEmbedding := by
  obtain ⟨hF, hL, hT⟩ := gaussianProbe_residue_card_and_frobenius
  obtain ⟨hFinite, hBound⟩ := probeLocalHeckeCosets_le 3 Nat.prime_three gaussianProbeIdeal_prime
    gaussianProbe_hasWittBasis hF hL hT
  letI := hFinite
  exact embedding_surjective_of_bound Probe3.localHeckeEmbedding hBound

theorem Probe5.localHecke_exhaustive : Function.Surjective Probe5.localHeckeEmbedding := by
  obtain ⟨hF, hL, hT⟩ := eisensteinProbe_residue_card_and_frobenius 5 (.inr rfl)
  obtain ⟨hFinite, hBound⟩ := probeLocalHeckeCosets_le 5 Nat.prime_five
    (eisensteinProbeIdeal_prime 5 (.inr rfl)) (eisensteinProbe_hasWittBasis 5 (.inr rfl)) hF hL hT
  letI := hFinite
  exact embedding_surjective_of_bound Probe5.localHeckeEmbedding hBound

#print axioms probeLocalHeckeCosets_le
#print axioms Probe2.localHecke_exhaustive
#print axioms Probe3.localHecke_exhaustive
#print axioms Probe5.localHecke_exhaustive

end

end K124.UnitaryNeighbors
