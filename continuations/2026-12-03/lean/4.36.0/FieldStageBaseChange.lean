import FieldUnitPullback
import Nyll.EtaleCohomology.Sites.PullbackSectionFactors

noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry EtaleCohomology
open Field.absoluteGaloisGroup
namespace K124
variable {K L : Type u} [Field K] [Field L] [PerfectField L]

private abbrev Stage (F : Type u) [Field F] :=
  FiniteGaloisIntermediateField F (AlgebraicClosure F)

/-- The least finite Galois stage over L containing the chosen images of E.
A single primitive element suffices to construct the stage. -/
def fieldBaseChangeStage (f : K →+* L) (E : Stage K) : Stage L :=
  FiniteGaloisIntermediateField.adjoin L
    ({closureLift f ((Field.exists_primitive_element K E).choose : AlgebraicClosure K)} :
      Set (AlgebraicClosure L))

private def stageMapToClosure (f : K →+* L) (E : Stage K) : E →+* AlgebraicClosure L :=
  (closureLift f).comp E.toIntermediateField.val.toRingHom

omit [PerfectField L] in
private theorem stageBaseChange_algebraMap (f : K →+* L) (E : Stage K) (x : K) :
    stageMapToClosure f E (algebraMap K E x) = algebraMap L (AlgebraicClosure L) (f x) :=
  closureLift_algebraMap f x

/-- The finite target stage is characterized independently of its primitive element. -/
theorem fieldBaseChangeStage_le_iff (f : K →+* L) (E : Stage K) (D : Stage L) :
    fieldBaseChangeStage f E ≤ D ↔ ∀ x : E, closureLift f (x : AlgebraicClosure K) ∈ D.toIntermediateField := by
  let a : E := (Field.exists_primitive_element K E).choose
  have ha := (Field.exists_primitive_element K E).choose_spec
  change FiniteGaloisIntermediateField.adjoin L {closureLift f (a : AlgebraicClosure K)} ≤ D ↔ _
  rw [FiniteGaloisIntermediateField.adjoin_simple_le_iff]
  refine ⟨fun h => ?_, fun h => h a⟩
  let P : IntermediateField K E :=
    (D.toIntermediateField.toSubfield.comap (stageMapToClosure f E)).toIntermediateField (fun x => by
      change stageMapToClosure f E (algebraMap K E x) ∈ D.toIntermediateField
      rw [stageBaseChange_algebraMap]
      exact D.toIntermediateField.algebraMap_mem (f x))
  have hP : IntermediateField.adjoin K {a} ≤ P := IntermediateField.adjoin_simple_le_iff.mpr h
  rw [ha] at hP
  exact fun x => hP (IntermediateField.mem_top)

/-- Covariant passage of the finite Galois stages along a specified field embedding. -/
abbrev fieldBaseChangeStageFunctor (f : K →+* L) : Stage K ⥤ Stage L :=
  (show Monotone (fieldBaseChangeStage f) from fun E D h =>
    (fieldBaseChangeStage_le_iff f E _).mpr (fun x =>
      (fieldBaseChangeStage_le_iff f D _).mp le_rfl (IntermediateField.inclusion h x))).functor

/-- Actual ring map of the stage, extending the same algebraic closure embedding
as the absolute Galois restriction used in Brauer localization. -/
def fieldBaseChangeStageHom (f : K →+* L) (E : Stage K) : E →+* fieldBaseChangeStage f E :=
  (stageMapToClosure f E).codRestrict (fieldBaseChangeStage f E).toIntermediateField
    ((fieldBaseChangeStage_le_iff f E _).mp le_rfl)

theorem fieldBaseChangeStageHom_spec (f : K →+* L) (E : Stage K) (x : E) :
    (fieldBaseChangeStageHom f E x : AlgebraicClosure L) = closureLift f (x : AlgebraicClosure K) :=
  rfl

theorem fieldBaseChangeStage_square (f : K →+* L) (E : Stage K) :
    Spec.map (CommRingCat.ofHom (fieldBaseChangeStageHom f E)) ≫ (finiteGaloisEtaleObject K E).hom =
      (finiteGaloisEtaleObject L (fieldBaseChangeStage f E)).hom ≫ Spec.map (CommRingCat.ofHom f) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  apply Subtype.ext
  exact stageBaseChange_algebraMap f E x

/-- Local inverse image of any abelian coefficient commutes with a simultaneous
change of the source and target neighborhoods in a commuting diagram. -/
theorem localSectionMap_square {X Y : Scheme.{u}} (q : Y ⟶ X)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    {U U' : Y.Etale} {V V' : X.Etale} (a : U' ⟶ U) (b : V' ⟶ V)
    (l : U.left ⟶ V.left) (l' : U'.left ⟶ V'.left)
    (h : l ≫ V.hom = U.hom ≫ q) (h' : l' ≫ V'.hom = U'.hom ≫ q)
    (hs : l' ≫ b.left = a.left ≫ l) :
    F.obj.map b.op ≫ etaleAbelianPullbackLocalSectionMap q F l' h' =
      etaleAbelianPullbackLocalSectionMap q F l h ≫ ((etaleAbelianPullback q).obj F).obj.map a.op := by
  let G := (etaleAbelianPullback q).obj F
  let η := ((etaleAbelianPullbackPushforwardAdjunction q).unit.app F).hom
  let v := etaleBaseChangeLift q l h
  let v' := etaleBaseChangeLift q l' h'
  let b' := (etaleBaseChange q).map b
  have bw : b.left ≫ V.hom = V'.hom := b.w
  have hs' : (l' ≫ b.left) ≫ V.hom = U'.hom ≫ q := by rw [Category.assoc, bw]; exact h'
  have hs'' : (a.left ≫ l) ≫ V.hom = U'.hom ≫ q := by rw [← hs]; exact hs'
  have hv : v' ≫ b' = a ≫ v := by
    refine (etaleBaseChangeLift_comp q b l' h' hs').trans ?_
    rw [etaleBaseChangeLift_precomp q a l h hs'']
    congr 1
  let uV : F.obj.obj (op V) ⟶ G.obj.obj (op ((etaleBaseChange q).obj V)) := η.app (op V)
  let uV' : F.obj.obj (op V') ⟶ G.obj.obj (op ((etaleBaseChange q).obj V')) := η.app (op V')
  have hn : F.obj.map b.op ≫ uV' = uV ≫ G.obj.map b'.op := η.naturality b.op
  have hh : G.obj.map b'.op ≫ G.obj.map v'.op = G.obj.map v.op ≫ G.obj.map a.op :=
    (G.obj.map_comp b'.op v'.op).symm.trans
      ((congrArg (fun m : U' ⟶ (etaleBaseChange q).obj V => G.obj.map m.op) hv).trans
        (G.obj.map_comp v.op a.op))
  change F.obj.map b.op ≫ (uV' ≫ G.obj.map v'.op) = (uV ≫ G.obj.map v.op) ≫ G.obj.map a.op
  rw [← Category.assoc, hn, Category.assoc, hh, ← Category.assoc]

private abbrev fieldSpec (f : K →+* L) := Spec.map (CommRingCat.ofHom f)
private abbrev stageSpec (f : K →+* L) (E : Stage K) :=
  Spec.map (CommRingCat.ofHom (fieldBaseChangeStageHom f E))

/-- Geometric inverse image on the diagrams of actual finite Galois sections. -/
def fieldSectionBaseChangeDiagram (f : K →+* L)
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) :
    finiteGaloisSectionDiagram K F ⟶ fieldBaseChangeStageFunctor f ⋙
      finiteGaloisSectionDiagram L ((etaleAbelianPullback (fieldSpec f)).obj F) where
  app E := etaleAbelianPullbackLocalSectionMap (fieldSpec f) F
    (V := finiteGaloisEtaleObject K E) (W := finiteGaloisEtaleObject L (fieldBaseChangeStage f E))
    (stageSpec f E) (fieldBaseChangeStage_square f E)
  naturality {E D} g := by
    apply localSectionMap_square (fieldSpec f) F
      ((finiteGaloisEtaleDiagram L).map ((fieldBaseChangeStageFunctor f).map g).op)
      ((finiteGaloisEtaleDiagram K).map g.op)
      (stageSpec f E) (stageSpec f D)
    let j : fieldBaseChangeStage f E →ₐ[L] fieldBaseChangeStage f D :=
      IntermediateField.inclusion ((fieldBaseChangeStageFunctor f).map g).le
    change Spec.map (CommRingCat.ofHom (fieldBaseChangeStageHom f D)) ≫
        Spec.map (CommRingCat.ofHom (IntermediateField.inclusion g.le).toRingHom) =
      Spec.map (CommRingCat.ofHom j.toRingHom) ≫ Spec.map (CommRingCat.ofHom (fieldBaseChangeStageHom f E))
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    rfl

/-- Change of field on the actual geometric section colimits, induced by the
site inverse image at every finite Galois stage. -/
def fieldSectionColimitBaseChange (f : K →+* L)
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) :
    finiteGaloisSectionColimit K F ⟶
      finiteGaloisSectionColimit L ((etaleAbelianPullback (fieldSpec f)).obj F) :=
  Limits.colim.map (fieldSectionBaseChangeDiagram f F) ≫
    Limits.colimit.pre _ (fieldBaseChangeStageFunctor f)

theorem fieldSectionColimitBaseChange_ι (f : K →+* L)
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u}) (E : Stage K) :
    finiteGaloisSectionColimitι K F E ≫ fieldSectionColimitBaseChange f F =
      (fieldSectionBaseChangeDiagram f F).app E ≫
        finiteGaloisSectionColimitι L ((etaleAbelianPullback (fieldSpec f)).obj F) (fieldBaseChangeStage f E) := by
  let A := fieldSectionBaseChangeDiagram f F
  let D := finiteGaloisSectionDiagram L ((etaleAbelianPullback (fieldSpec f)).obj F)
  let B := fieldBaseChangeStageFunctor f
  exact (Limits.colimit.ι_map_assoc A E (Limits.colimit.pre D B)).trans
    (congrArg (fun h => A.app E ≫ h) (Limits.colimit.ι_pre D B E))

private def stageDeck {k : Type u} [Field k] (E : Stage k) (σ : Gal(AlgebraicClosure k/k)) :
    finiteGaloisEtaleObject k E ⟶ finiteGaloisEtaleObject k E :=
  (finiteEtaleInclusion (Spec (.of k))).map (MulOpposite.unop
    (EtaleFundamentalGroups.fieldGaloisToFiniteEtaleAutOpMulEquiv k E
      (AlgEquiv.restrictNormalHom E σ))).asIso.hom

private theorem stageDeck_square (f : K →+* L) (E : Stage K) (σ : Gal(AlgebraicClosure L/L)) :
    stageSpec f E ≫ (stageDeck E (Field.absoluteGaloisGroup.map f σ)).left =
      (stageDeck (fieldBaseChangeStage f E) σ).left ≫ stageSpec f E := by
  let D := fieldBaseChangeStage f E
  let ρ := Field.absoluteGaloisGroup.map f σ
  let τ := AlgEquiv.restrictNormalHom E ρ
  let υ := AlgEquiv.restrictNormalHom D σ
  change Spec.map (CommRingCat.ofHom (fieldBaseChangeStageHom f E)) ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) =
    Spec.map (CommRingCat.ofHom υ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (fieldBaseChangeStageHom f E))
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  apply Subtype.ext
  change closureLift f ((τ x : E) : AlgebraicClosure K) = ((υ (fieldBaseChangeStageHom f E x) : D) : AlgebraicClosure L)
  exact (congrArg (closureLift f) (ρ.restrictNormal_commutes E x)).trans
    ((map_closureLift f σ x).trans (σ.restrictNormal_commutes D (fieldBaseChangeStageHom f E x)).symm)

theorem fieldSectionBaseChangeDiagram_equivariant (f : K →+* L)
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u})
    (E : Stage K) (σ : Gal(AlgebraicClosure L/L)) :
    (fieldGaloisSheafAction K E F (AlgEquiv.restrictNormalHom E
        (Field.absoluteGaloisGroup.map f σ))).asIso.hom ≫ (fieldSectionBaseChangeDiagram f F).app E =
      (fieldSectionBaseChangeDiagram f F).app E ≫
        (fieldGaloisSheafAction L (fieldBaseChangeStage f E) ((etaleAbelianPullback (fieldSpec f)).obj F)
          (AlgEquiv.restrictNormalHom (fieldBaseChangeStage f E) σ)).asIso.hom :=
  localSectionMap_square (fieldSpec f) F (stageDeck _ σ) (stageDeck E (Field.absoluteGaloisGroup.map f σ))
    (stageSpec f E) (stageSpec f E) _ _ (stageDeck_square f E σ)

theorem fieldSectionColimitBaseChange_equivariant (f : K →+* L)
    (F : Sheaf (Spec (.of K)).smallEtaleTopology AddCommGrpCat.{u})
    (σ : Gal(AlgebraicClosure L/L)) (x : finiteGaloisSectionColimit K F) :
    fieldSectionColimitBaseChange f F
      ((finiteGaloisSectionColimitTopRep K F).ρ (Field.absoluteGaloisGroup.map f σ) x) =
      (finiteGaloisSectionColimitTopRep L ((etaleAbelianPullback (fieldSpec f)).obj F)).ρ σ
        (fieldSectionColimitBaseChange f F x) := by
  obtain ⟨E,s,rfl⟩ := finiteGaloisSectionColimit_exists_stage K F x
  let G := (etaleAbelianPullback (fieldSpec f)).obj F
  let D := fieldBaseChangeStage f E
  let α := (fieldSectionBaseChangeDiagram f F).app E
  let b := fieldSectionColimitBaseChange f F
  let ρ := Field.absoluteGaloisGroup.map f σ
  let t := (fieldGaloisSheafAction K E F (AlgEquiv.restrictNormalHom E ρ)).asIso.hom s
  have hK : (finiteGaloisSectionColimitTopRep K F).ρ ρ (finiteGaloisSectionColimitι K F E s) =
      finiteGaloisSectionColimitι K F E t :=
    ConcreteCategory.congr_hom (finiteGaloisSectionColimitAction_ι K F ρ E) s
  have hL : (finiteGaloisSectionColimitTopRep L G).ρ σ (finiteGaloisSectionColimitι L G D (α s)) =
      finiteGaloisSectionColimitι L G D
       ((fieldGaloisSheafAction L D G (AlgEquiv.restrictNormalHom D σ)).asIso.hom (α s)) :=
    ConcreteCategory.congr_hom (finiteGaloisSectionColimitAction_ι L G σ D) (α s)
  have hι (z : F.obj.obj (op (finiteGaloisEtaleObject K E))) :
      b (finiteGaloisSectionColimitι K F E z) = finiteGaloisSectionColimitι L G D (α z) :=
    ConcreteCategory.congr_hom (fieldSectionColimitBaseChange_ι f F E) z
  exact (congrArg b hK).trans ((hι t).trans
    ((congrArg (finiteGaloisSectionColimitι L G D)
      (ConcreteCategory.congr_hom (fieldSectionBaseChangeDiagram_equivariant f F E σ) s)).trans
        (hL.symm.trans (congrArg ((finiteGaloisSectionColimitTopRep L G).ρ σ) (hι s).symm))))

end K124
