import QuillenRationalLayers

/-! The rank attachment category is the poset of proper rational layers.
This is the category used in Quillen, Finite generation, §3, before the
topological identification with the suspended Tits building. -/

namespace K124.QuillenFreeZ.IntegralLayer
open CategoryTheory
noncomputable section

/-- Removing the top layer is exactly the restriction to lower-rank sources. -/
theorem image_eq_top_iff_rank_eq {P : QuillenFreeZ} (a : Over P) :
    (rationalOverEquivalence P).functor.obj a = ⊤ ↔ a.left.rank = P.rank := by
  let F := (rationalOverEquivalence P).functor
  let e : Over P := Over.mk (𝟙 P)
  have htop : F.obj e = ⊤ := by
    apply top_unique
    let b := F.objPreimage (⊤ : RationalLayer P)
    let i := F.objObjPreimageIso (⊤ : RationalLayer P)
    have arr : b ⟶ e := Over.homMk b.hom (Category.comp_id _)
    exact (leOfHom i.inv).trans (leOfHom (F.map arr))
  change F.obj a = ⊤ ↔ _
  constructor
  · intro ha
    let h : F.obj e ⟶ F.obj a := homOfLE (by rw [ha]; exact le_top)
    exact Nat.le_antisymm (rank_mono a.hom) (rank_mono (F.preimage h).left)
  · intro hr
    let : IsIso a.hom := (isIso_iff_rank_eq _).2 hr
    let t : e ⟶ a := Over.homMk (inv a.hom) (IsIso.inv_hom_id _)
    exact top_unique (htop ▸ leOfHom (F.map t))

def LowerRank (P : QuillenFreeZ) : ObjectProperty (Over P) := fun a => a.left.rank < P.rank

def ProperLayer (P : QuillenFreeZ) : ObjectProperty (RationalLayer P) := fun I => I ≠ ⊤

instance (P : QuillenFreeZ) : (ProperLayer P).IsClosedUnderIsomorphisms where
  of_iso e h := by
    exact (le_antisymm (leOfHom e.hom) (leOfHom e.inv)) ▸ h

/-- Quillen's layer category on objects of rank strictly below the target. -/
def rankAttachmentEquivalence (P : QuillenFreeZ) :
    (LowerRank P).FullSubcategory ≌ (ProperLayer P).FullSubcategory :=
  (rationalOverEquivalence P).congrFullSubcategory (by
    funext a
    apply propext
    change ((rationalOverEquivalence P).functor.obj a ≠ ⊤) ↔ a.left.rank < P.rank
    rw [ne_eq, image_eq_top_iff_rank_eq]
    have h := rank_mono a.hom
    omega)

#print axioms image_eq_top_iff_rank_eq
#print axioms rankAttachmentEquivalence
end
end K124.QuillenFreeZ.IntegralLayer
