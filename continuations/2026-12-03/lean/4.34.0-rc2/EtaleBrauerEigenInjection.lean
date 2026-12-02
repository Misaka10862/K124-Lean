import Integer124ArithmeticEndpoint

open CategoryTheory AlgebraicGeometry Stacks.Kummer Stacks.EtaleCohomology NumberField
noncomputable section
namespace K124

local instance (X : Scheme.{0}) : HasExt.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  Stacks.EtaleCohomology.ConstantTransport.hasExt_sheaf_smallEtaleTopology X

/-- The canonical map from weight 63 into the cohomological Brauer group of the
cyclotomic cover, via restriction and the inclusion of roots of unity. -/
def etale63ToCoverBrauer (p : ℕ) [Fact p.Prime] :
    integerEtaleH2Twist63 p →+ (multiplicativeSheaf.{0,0} (integralRootCover p)).H 2 :=
  (Sheaf.H.map (rootsOfUnityι.{0,0} (integralRootCover p) p) 2).comp (integerTate63RestrictionToKummer p)

theorem etale63ToCoverBrauer_p_torsion (p : ℕ) [Fact p.Prime] (x : integerEtaleH2Twist63 p) :
    p • etale63ToCoverBrauer p x = 0 := by
  let Y := integralRootCover p
  let z := etale63ToCoverBrauer p x
  have hz := (mem_range_sheafH_map_rootsOfUnityι_iff Y (Fact.out : p.Prime).ne_zero
    (primeCover_isUnit_in_sections p) 2 z).1 ⟨integerTate63RestrictionToKummer p x, rfl⟩
  exact (sheafH_map_powMap Y p 2 z).symm.trans hz

private theorem picardLift_of_brauer_zero (p : ℕ) [Fact p.Prime] (x : integerEtaleH2Twist63 p)
    (hx : etale63ToCoverBrauer p x = 0) :
    ∃ t, picardModKummerMap (integralRootCover p) (Fact.out : p.Prime).ne_zero
      (primeCover_isUnit_in_sections p) t = integerTate63RestrictionToKummer p x := by
  let Y := integralRootCover p
  let e := etaleH1MultiplicativeAddEquivPicard.{1,0,0} Y
  obtain ⟨z, hz⟩ := (mem_range_kummerδ_iff Y (Fact.out : p.Prime).ne_zero
    (primeCover_isUnit_in_sections p) 1 _).2 hx
  refine ⟨QuotientAddGroup.mk (e z), ?_⟩
  change kummerδ.{1,0,0} Y (Fact.out : p.Prime).ne_zero (primeCover_isUnit_in_sections p) 1 (e.symm (e z)) = _
  simpa only [e.symm_apply_apply] using hz

private theorem picardLift_eigen (p : ℕ) [Fact p.Prime] (x : integerEtaleH2Twist63 p)
    (t : NsmulQuotient p (Stacks.Picard.ofScheme (integralRootCover p)))
    (ht : picardModKummerMap _ (Fact.out : p.Prime).ne_zero (primeCover_isUnit_in_sections p) t =
      integerTate63RestrictionToKummer p x) (u : (ZMod p)ˣ) :
    nsmulQuotientMap p (Stacks.Picard.schemePullbackClassHom (primeCyclotomicDeck p u).hom) t =
      (((u⁻¹)^62 : (ZMod p)ˣ) : ZMod p).val • t := by
  let Y := integralRootCover p
  let f := (primeCyclotomicDeck p u).hom
  let hn := (Fact.out : p.Prime).ne_zero
  let hu := primeCover_isUnit_in_sections p
  apply picardModKummerMap_injective Y hn hu
  rw [← picardModKummerMap_naturality f hn hu, map_nsmul, ht]
  exact integerTate63RestrictionToKummer_standardEigen p u x

/-- For every odd prime below 100 the canonical map to the cover's Brauer
group is injective without any premise about the Brauer group. -/
theorem etale63ToCoverBrauer_injective_below100 (p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (hlt : p < 100) : Function.Injective (etale63ToCoverBrauer p) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨t,ht⟩ := picardLift_of_brauer_zero p x hx
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  have ht0 : t = 0 := by
    apply integralRootCoverPicardMod_eq_zero_below100_of_pow62_fixed p hp hlt
    intro u hu
    have he := picardLift_eigen p x t ht u
    rwa [inv_pow, hu, inv_one, Units.val_one, ZMod.val_one, one_nsmul] at he
  apply integerTate63RestrictionToKummer_injective p
  simpa only [ht0, map_zero] using ht.symm

/-- Vanishing of the ordinary ideal class eigenspace detects the kernel of the
Brauer map at every prime, independently of any geometric Brauer hypothesis. -/
theorem etale63ToCoverBrauer_injective_of_classWeight (p : ℕ) [Fact p.Prime]
    (hclass : canonicalClassWeight63Vanishes p) : Function.Injective (etale63ToCoverBrauer p) := by
  let K := CyclotomicField p ℚ
  let : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : IsCyclotomicExtension {p} ℚ K := CyclotomicField.isCyclotomicExtension p ℚ
  let hζ := IsCyclotomicExtension.zeta_spec p ℚ K
  let B := integralRootCoverPicardModEquiv p hζ
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨t,ht⟩ := picardLift_of_brauer_zero p x hx
  have ht0 : B t = 0 := by
    apply hclass
    intro σ
    let u := IsCyclotomicExtension.Rat.galEquivZMod p K σ
    exact (integralRootCoverPicardModEquiv_deck p hζ σ t).symm.trans
      ((congrArg B (picardLift_eigen p x t ht u)).trans (map_nsmul B _ t))
  have hz : t = 0 := B.injective (ht0.trans B.map_zero.symm)
  apply integerTate63RestrictionToKummer_injective p
  simpa only [hz, map_zero] using ht.symm

#print axioms etale63ToCoverBrauer_p_torsion
#print axioms etale63ToCoverBrauer_injective_below100
#print axioms etale63ToCoverBrauer_injective_of_classWeight
end K124
