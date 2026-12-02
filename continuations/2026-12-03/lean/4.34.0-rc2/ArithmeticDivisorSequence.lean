import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.ClosedPointDivisorMiddleExactness

/-! The order-of-vanishing divisor sequence on an integral, normal, locally Noetherian
scheme of dimension one. The local lifting and finite-support proofs are adapted from
AxiomMath/Stacks (Apache-2.0), Curves/ClosedPointDivisor{Epi,MiddleExactness}, commit
012108f61d7f92a6ffc35ec3f263b6da5d438125. Only codimension bounds and closedness
come from the dimension hypothesis. A base field is not required. -/

open CategoryTheory CategoryTheory.Limits Opposite Order TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology
noncomputable section
universe u v
namespace K124.Purity
attribute [local instance 10000] hasCoproduct_closedPointSkyscraper
attribute [local instance] isGrothendieckAbelian_sheaf_smallEtale_objectUniverse
attribute [local instance] isLocallyNoetherian_etale_left noetherianSpace_affineEtale_left
open private base_eq_of_etale_hom from StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.ClosedPointDivisorEpi

theorem closed_codim_one {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [IsNormal X] [IsLocallyNoetherian X]
    (hdim : topologicalKrullDim X = 1) {x : X} (hx : coheight x = 1) :
    IsClosed ({x} : Set X) := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  by_contra hzx
  have hsp : x ⤳ z := specializes_iff_mem_closure.mpr hz
  have hlt : z < x := by
    refine lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hsp, fun hge => ?_⟩
    exact hzx (Set.mem_singleton_iff.mpr
      (hsp.antisymm (Scheme.le_iff_specializes.mp hge)).eq.symm)
  have h2 : (2 : ℕ∞) ≤ coheight z := by
    have h := Order.coheight_add_one_le hlt
    rwa [hx, one_add_one_eq_two] at h
  have hle : (coheight z : WithBot ℕ∞) ≤ 1 :=
    (coheight_le_topologicalKrullDim z).trans_eq
      (hdim)
  have hle' : coheight z ≤ (1 : ℕ∞) := by exact_mod_cast hle
  exact absurd (le_trans h2 hle') (by decide)

theorem closed_ne_generic {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [IsNormal X] [IsLocallyNoetherian X]
    (hdim : topologicalKrullDim X = 1) (x : closedPoints X) : x.1 ≠ genericPoint X := by
  intro hx
  have hsub : ∀ z : X, z = x.1 := fun z => by
    have hsp : genericPoint X ⤳ z := genericPoint_specializes z
    rw [← hx] at hsp
    have hmem : z ∈ closure ({x.1} : Set X) := hsp.mem_closure
    rwa [(x.2 : IsClosed ({x.1} : Set X)).closure_eq, Set.mem_singleton_iff] at hmem
  have : Subsingleton ↥X := ⟨fun a b => (hsub a).trans (hsub b).symm⟩
  have h0 : topologicalKrullDim X = 0 := by
    rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso
      (irreducibleSetEquivPoints (α := (X : Type u)))]
    exact Order.krullDim_eq_zero
  rw [hdim] at h0
  exact absurd h0 (by decide)

private theorem etale_codim_one {X Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (hdim : topologicalKrullDim X = 1) (q : Y ⟶ X) [Etale q] {y : Y}
    (hy : q.base y ≠ genericPoint X) : coheight y = 1 := by
  rw [← coheight_eq_of_etale q y]
  refine le_antisymm ?_ ?_
  · have h := (coheight_le_topologicalKrullDim (q.base y)).trans_eq hdim
    exact_mod_cast h
  · rw [Order.one_le_iff_ne_zero, ← Nat.cast_zero, ← Nat.cast_zero]
    intro h
    exact absurd (Order.coheight_le_coe_iff.1 h.le _ (lt_genericPoint hy)) (by simp)

private theorem ord_zero_of_divisor_zero
    {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [IsNormal X] [IsLocallyNoetherian X]
    (hdim : topologicalKrullDim X = 1)
    (V : X.Etale) [IsLocallyNoetherian V.left] [NoetherianSpace V.left]
    (b : (Γ(pullback V.hom (genericPointInclusion X), ⊤))ˣ)
    (h : closedPointDivisorSheafSection.{u, v} V (Additive.ofMul b) = 0) (y : V.left)
    (hy : coheight y = 1) : etaleGenericFibreOrdOfPoint V y (Additive.ofMul b) = 0 := by
  have : Etale V.hom := V.prop
  have hcl : IsClosed ({V.hom.base y} : Set X) :=
    closed_codim_one hdim ((coheight_eq_of_etale V.hom y).trans hy)
  obtain ⟨p, hp⟩ := exists_pullback_fst_fromSpecResidueField_eq (X := X) V.hom (z := y) rfl
  have hcomp : closedPointDivisorSections.{u, v} V (Additive.ofMul b) ⟨V.hom.base y, hcl⟩ = 0 :=
    closedPointDivisorSheaf.eq_zero_of_sheafSectionOfDirectSum_eq_zero.{u, v} X V _
      ((closedPointDivisorSheafSection_apply.{u, v} V (Additive.ofMul b)).symm.trans h) _
  have hcomp' : integerSkyscraperDivisorOfPoint.{u, v} V (V.hom.base y) (Additive.ofMul b) = 0 :=
    (closedPointDivisorSections_apply.{u, v} V (Additive.ofMul b) ⟨_, hcl⟩).symm.trans hcomp
  have := forall_etaleGenericFibreOrdOfPoint_eq_zero_of_eq_zero.{u, v} V _ (Additive.ofMul b)
    hcomp' p
  rwa [hp] at this


theorem imageSieve_units {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [IsNormal X] [IsLocallyNoetherian X]
    (hdim : topologicalKrullDim X = 1) (U : X.Etale)
    (a : ToType (((genericPointDirectImage.{u, v} X).obj
      (Stacks.Kummer.multiplicativeSheaf.{u, v} (Spec X.functionField))).obj.obj (op U)))
    (hd : (divisorSequenceSecondMap.{u, v} X).hom.app (op U) a = 0) :
    Presheaf.imageSieve
        (multiplicativeDirectImageComparison.{u, v} (genericPointInclusion X)).hom a ∈
      X.smallEtaleTopology U := by
  have : Etale U.hom := U.prop
  have key : ∀ w : U.left, ∃ (W : X.AffineEtale)
      (ψ : (Scheme.AffineEtale.Spec X).obj W ⟶ U),
      Presheaf.imageSieve
          (multiplicativeDirectImageComparison.{u, v} (genericPointInclusion X)).hom a ψ ∧
        w ∈ Set.range ψ.left.base := by
    intro w
    obtain ⟨W, φ, hint, -, hw, -⟩ :=
      exists_affineEtale_isIntegral U (⊤ : U.left.Opens) (show w ∈ (⊤ : U.left.Opens) from trivial)
    have := hint
    have hEt : Etale ((Scheme.AffineEtale.Spec X).obj W).hom :=
      ((Scheme.AffineEtale.Spec X).obj W).prop
    obtain ⟨b, hb⟩ := Stacks.Kummer.ofUnit_surjective.{u, v}
      (X := Spec X.functionField)
      (U := (smallEtaleBaseChange (genericPointInclusion X)).obj
        ((Scheme.AffineEtale.Spec X).obj W))
      (((genericPointDirectImage.{u, v} X).obj
        (Stacks.Kummer.multiplicativeSheaf.{u, v} (Spec X.functionField))).obj.map φ.op a)
    have hdW : (divisorSequenceSecondMap.{u, v} X).hom.app
        (op ((Scheme.AffineEtale.Spec X).obj W))
        (Stacks.Kummer.ofUnit.{u, v} b) = 0 := by
      rw [hb, NatTrans.naturality_apply
        (divisorSequenceSecondMap.{u, v} X).hom φ.op a, hd, map_zero]
    have hsec : closedPointDivisorSheafSection.{u, v}
        ((Scheme.AffineEtale.Spec X).obj W) (Additive.ofMul b) = 0 := by
      refine Eq.trans ?_ hdW
      refine Eq.symm (Eq.trans (congrArg
        (fun ψ : ((genericPointDirectImage.{u, v} X).obj
            (Stacks.Kummer.multiplicativeSheaf.{u, v} (Spec X.functionField))).obj.obj
              (op ((Scheme.AffineEtale.Spec X).obj W)) ⟶
            (closedPointDivisorSheaf.{u, v} X).obj.obj
              (op ((Scheme.AffineEtale.Spec X).obj W)) => ψ.hom (ULift.up (Additive.ofMul b)))
        (divisorSequenceSecondMap_hom_app.{u, v} X W))
        (affineEtaleDivisorApp_apply.{u, v} X W (ULift.up (Additive.ofMul b))))
    have hord0 := ord_zero_of_divisor_zero
      hdim ((Scheme.AffineEtale.Spec X).obj W) b hsec
    have hI : AlgebraicGeometry.IsIntegral
        ((𝟭 Scheme).obj ((Scheme.AffineEtale.Spec X).obj W).left) :=
      inferInstanceAs (AlgebraicGeometry.IsIntegral ((Scheme.AffineEtale.Spec X).obj W).left)
    have hN : IsLocallyNoetherian
        ((𝟭 Scheme).obj ((Scheme.AffineEtale.Spec X).obj W).left) :=
      inferInstanceAs (IsLocallyNoetherian ((Scheme.AffineEtale.Spec X).obj W).left)
    obtain ⟨s, hs⟩ := exists_units_appTop_eq_of_forall_genericFibreOrd_eq_zero
      (X := X) ((Scheme.AffineEtale.Spec X).obj W).hom b
      (fun y hy => (etaleGenericFibreOrdOfPoint_eq_etaleGenericFibreOrd
        ((Scheme.AffineEtale.Spec X).obj W) y (Additive.ofMul b)).symm.trans (hord0 y hy))
    refine ⟨W, φ, ⟨Stacks.Kummer.ofUnit.{u, v} s, ?_⟩, hw⟩
    rw [multiplicativeDirectImageComparison_app_ofUnit, hs, ← hb]
  choose W ψ hS hmem using key
  refine X.smallEtaleTopology.superset_covering ?_
    ((Scheme.ofArrows_mem_smallEtaleTopology_iff ψ).mpr ?_)
  · intro T f hf
    obtain ⟨i, c, rfl⟩ := (Sieve.mem_ofArrows_iff
      (fun i : U.left => (Scheme.AffineEtale.Spec X).obj (W i)) ψ f).mp hf
    exact Sieve.downward_closed _ (hS i) c
  · exact Set.iUnion_eq_univ_iff.mpr fun y => ⟨y, hmem y⟩


theorem imageSieve_closed_generator {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [IsNormal X] [IsLocallyNoetherian X]
    (hdim : topologicalKrullDim X = 1) (x : closedPoints X) (U : X.Etale)
    (t : ToType ((closedPointSkyscraper.{u, v} X x).obj.obj (op U))) :
    Presheaf.imageSieve (divisorSequenceSecondMap.{u, v} X).hom
        ((closedPointDivisorSheaf.ι.{u, v} X x).hom.app (op U) t) ∈
      X.smallEtaleTopology U := by
  have : Etale U.hom := U.prop
  have hxgen : x.1 ≠ genericPoint X := closed_ne_generic hdim x
  have key : ∀ w : U.left, ∃ (W : X.AffineEtale)
      (ψ : (Scheme.AffineEtale.Spec X).obj W ⟶ U),
      Presheaf.imageSieve (divisorSequenceSecondMap.{u, v} X).hom
          ((closedPointDivisorSheaf.ι.{u, v} X x).hom.app (op U) t) ψ ∧
        w ∈ Set.range ψ.left.base := by
    intro w
    obtain ⟨D, hwD, hD⟩ := exists_opens_eq_of_etale_of_isClosed U.hom x.2 w
    obtain ⟨W₁, φ₁, hint₁, hoi₁, ⟨p₁, hp₁⟩, hrange₁⟩ := exists_affineEtale_isIntegral U D hwD
    have := hint₁
    have := hoi₁
    have hbase₁ := base_eq_of_etale_hom φ₁
    have hsing₁ : ∀ q : ((Scheme.AffineEtale.Spec X).obj W₁).left,
        ((Scheme.AffineEtale.Spec X).obj W₁).hom.base q = x.1 → φ₁.left.base q = w := fun q hq =>
      hD _ (hrange₁ ⟨q, rfl⟩) ((hbase₁ q).symm.trans hq)
    by_cases hwx : U.hom.base w = x.1
    · have hp₁x : ((Scheme.AffineEtale.Spec X).obj W₁).hom.base p₁ = x.1 :=
        (hbase₁ p₁).trans ((congrArg U.hom.base hp₁).trans hwx)
      have : Etale ((Scheme.AffineEtale.Spec X).obj W₁).hom :=
        ((Scheme.AffineEtale.Spec X).obj W₁).prop
      have hco : Order.coheight p₁ = 1 :=
        etale_codim_one hdim ((Scheme.AffineEtale.Spec X).obj W₁).hom
          (by rw [hp₁x]; exact hxgen)
      obtain ⟨V, a₀, hp₁V, hord₁, hordz⟩ :=
        exists_etaleGenericFibreOrdOfPoint_eq_and_forall_eq_zero
          ((Scheme.AffineEtale.Spec X).obj W₁) hco 1
      obtain ⟨W₂, φ₂, hint₂, hoi₂, ⟨p₂, hp₂⟩, hrange₂⟩ :=
        exists_affineEtale_isIntegral ((Scheme.AffineEtale.Spec X).obj W₁) V hp₁V
      have := hint₂
      have := hoi₂
      have hbase₂ := base_eq_of_etale_hom φ₂
      have hp₂x : ((Scheme.AffineEtale.Spec X).obj W₂).hom.base p₂ = x.1 :=
        (hbase₂ p₂).trans ((congrArg ((Scheme.AffineEtale.Spec X).obj W₁).hom.base hp₂).trans hp₁x)
      have hfib₂ : ∀ q : ((Scheme.AffineEtale.Spec X).obj W₂).left,
          ((Scheme.AffineEtale.Spec X).obj W₂).hom.base q = x.1 → q = p₂ := fun q hq =>
        (Scheme.Hom.isEmbedding φ₂.left).injective
          (((Scheme.Hom.isEmbedding φ₁.left).injective
            ((hsing₁ _ ((hbase₂ q).symm.trans hq)).trans hp₁.symm)).trans hp₂.symm)
      have hsubsing : Set.Subsingleton
          (((Scheme.AffineEtale.Spec X).obj W₂).hom.base ⁻¹' {x.1}) := fun q hq r hr =>
        (hfib₂ q hq).trans (hfib₂ r hr).symm
      have : Subsingleton ↥((smallEtaleBaseChange (X.fromSpecResidueField x.1)).obj
          ((Scheme.AffineEtale.Spec X).obj W₂)).left :=
        subsingleton_pullback_fromSpecResidueField _ x.1 hsubsing
      have hnonempty : Nonempty ↥((smallEtaleBaseChange (X.fromSpecResidueField x.1)).obj
          ((Scheme.AffineEtale.Spec X).obj W₂)).left :=
        nonempty_pullback_fromSpecResidueField
          ((Scheme.AffineEtale.Spec X).obj W₂).hom hp₂x
      obtain ⟨p₀⟩ := hnonempty
      have hordQ : ∀ z : ((Scheme.AffineEtale.Spec X).obj W₂).left,
          etaleGenericFibreOrdOfPoint ((Scheme.AffineEtale.Spec X).obj W₂) z
              (Additive.ofMul (Units.map (etaleGenericFibreMap φ₂).appTop.hom.toMonoidHom a₀)) =
            etaleGenericFibreOrdOfPoint ((Scheme.AffineEtale.Spec X).obj W₁)
              (φ₂.left.base z) (Additive.ofMul a₀) := fun z =>
        etaleGenericFibreOrdOfPoint_appTop φ₂ z a₀
      refine ⟨W₂, φ₂ ≫ φ₁, imageSieve_ι_of_affineEtale.{u, v} x t W₂ (φ₂ ≫ φ₁)
        (((integerSkyscraperSectionsIsoLocallyConstantMaps.{u, v} X x.1
            ((Scheme.AffineEtale.Spec X).obj W₂)).hom.hom
              (((closedPointSkyscraper.{u, v} X x).obj.map (φ₂ ≫ φ₁).op).hom t) p₀).down •
          Additive.ofMul (Units.map (etaleGenericFibreMap φ₂).appTop.hom.toMonoidHom a₀))
        (fun y hy => ?_) ?_, ⟨p₂, ?_⟩⟩
      · refine integerSkyscraperDivisorOfPoint_eq_zero_of_forall.{u, v} _ y.1 _ (fun p => ?_)
        have hfst := base_pullback_fst_fromSpecResidueField (X := X)
          ((Scheme.AffineEtale.Spec X).obj W₂).hom y.1 p
        have hne : φ₂.left.base ((pullback.fst ((Scheme.AffineEtale.Spec X).obj W₂).hom
            (X.fromSpecResidueField y.1)) p) ≠ p₁ := fun hcontra =>
          hy (Subtype.ext (hfst.symm.trans
            ((hbase₂ _).trans ((congrArg
              ((Scheme.AffineEtale.Spec X).obj W₁).hom.base hcontra).trans hp₁x))))
        rw [map_zsmul, hordQ, hordz _ (hrange₂ ⟨_, rfl⟩) hne, smul_zero]
      · refine integerSkyscraperDivisorOfPoint_eq_of_forall.{u, v} _ x.1 _ _ (fun p => ?_)
        obtain rfl : p = p₀ := Subsingleton.elim p p₀
        have hfst := base_pullback_fst_fromSpecResidueField (X := X)
          ((Scheme.AffineEtale.Spec X).obj W₂).hom x.1 p
        rw [map_zsmul, hfib₂ _ hfst, hordQ, hp₂, hord₁, smul_eq_mul, mul_one]
      · exact (Scheme.Hom.comp_apply φ₂.left φ₁.left p₂).trans
          ((congrArg φ₁.left.base hp₂).trans hp₁)
    · have hempty : IsEmpty ↥(pullback ((Scheme.AffineEtale.Spec X).obj W₁).hom
          (X.fromSpecResidueField x.1)) := by
        refine ⟨fun p => hwx ?_⟩
        have h1 := base_pullback_fst_fromSpecResidueField (X := X)
          ((Scheme.AffineEtale.Spec X).obj W₁).hom x.1 p
        exact (congrArg U.hom.base (hsing₁ _ h1)).symm.trans ((hbase₁ _).symm.trans h1)
      exact ⟨W₁, φ₁, imageSieve_ι_of_affineEtale.{u, v} x t W₁ φ₁ 0 (fun y _ => map_zero _)
        (integerSkyscraperDivisorOfPoint_eq_of_forall.{u, v} _ x.1 0 _ fun p => hempty.elim p),
        ⟨p₁, hp₁⟩⟩
  choose W ψ hS hmem using key
  refine X.smallEtaleTopology.superset_covering ?_
    ((Scheme.ofArrows_mem_smallEtaleTopology_iff ψ).mpr ?_)
  · intro T f hf
    obtain ⟨i, c, rfl⟩ := (Sieve.mem_ofArrows_iff
      (fun i : U.left => (Scheme.AffineEtale.Spec X).obj (W i)) ψ f).mp hf
    exact Sieve.downward_closed _ (hS i) c
  · ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨y, hmem y⟩

/-- Short exactness for general normal Noetherian arithmetic curves. -/
theorem divisorSequence_shortExact {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    [IsNormal X] [IsLocallyNoetherian X] (hdim : topologicalKrullDim X = 1) :
    (ShortComplex.mk (multiplicativeDirectImageComparison.{u, u+1} (genericPointInclusion X))
      (divisorSequenceSecondMap.{u, u+1} X)
      (multiplicativeDirectImageComparison_comp_divisorSequenceSecondMap.{u, u+1} X)).ShortExact := by
  apply ShortComplex.ShortExact.mk'
  · exact Stacks.Injectives.exact_of_forall_exists_local_lift X.smallEtaleTopology fun V av hav =>
      ⟨_, imageSieve_units.{u, u+1} hdim V av hav, fun _ _ h => h⟩
  · exact mono_multiplicativeDirectImageComparison_genericPointInclusion.{u, u+1} X
  · exact epi_divisorSequenceSecondMap_of_forall_imageSieve_ι_mem.{u, u+1} X (imageSieve_closed_generator hdim)

#print axioms divisorSequence_shortExact
end K124.Purity
end
