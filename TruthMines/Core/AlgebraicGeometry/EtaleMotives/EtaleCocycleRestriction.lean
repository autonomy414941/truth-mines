module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleCocycleExtension

/-! # Restriction and descent of multiplicative cocycle classes
A coboundary on the extended choices restricts to a coboundary on the
Zariski choices. For a genuine étale torsor with Zariski-local sections,
extension of its restricted cocycle recovers the original torsor class. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} (P : X.Opensᵒᵖ ⥤ Type u)

abbrev restrictedChoices := (opensEtale X).op ⋙ extendedChoices P

theorem chosenOpen_le {U : X.Opens} (p : (restrictedChoices P).obj (op U)) : U ≤ p.1 :=
  fun x hx => p.2.2 ⟨x,hx⟩

/-- Restriction of a choice on a containing open gives the original
presheaf section on the open itself. -/
def restrictedChoiceMap : restrictedChoices P ⟶ P where
  app U := ↾fun p => P.map (homOfLE (chosenOpen_le P p)).op p.2.1
  naturality U V f := by
    apply ConcreteCategory.hom_ext
    intro p
    change P.map (homOfLE _).op p.2.1 = P.map f (P.map (homOfLE _).op p.2.1)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl

theorem restrictedChoices_locallyInhabited (h : LocallyInhabited P (Opens.grothendieckTopology X)) :
    LocallyInhabited (restrictedChoices P) (Opens.grothendieckTopology X) := by
  intro U
  refine GrothendieckTopology.superset_covering _ ?_ (h U)
  intro V f hf
  obtain ⟨p⟩ := hf
  exact ⟨⟨V,⟨p,fun x => x.prop⟩⟩⟩

theorem coefficientPull_self (U : X.Opens) (r : (Zgm X).obj.obj (op U)) :
    (openGmIso X).hom.app (op U) (coefficientPull ((opensEtale X).obj U) U (fun x => x.prop) r) =
      r := by
  have e := openArrow_unique (openFactor ((opensEtale X).obj U) U (fun x => x.prop)) (𝟙 _)
  change (openGmIso X).hom.app (op U) ((gmSheaf X).obj.map
    (openFactor ((opensEtale X).obj U) U (fun x => x.prop)).op ((openGmIso X).inv.app (op U) r)) = _
  rw [e, op_id, CategoryTheory.Functor.map_id (gmSheaf X).obj]
  exact ((openGmIso X).app (op U)).addCommGroupIsoToAddEquiv.apply_symm_apply r

variable {P} (c : Cocycle P (Zgm X).obj)

theorem extendedCocycle_restrict_value (U : X.Opens) (p q : (restrictedChoices P).obj (op U)) :
    (openGmIso X).hom.app (op U) ((extendedCocycle c).val
      (op ((opensEtale X).obj U)) p q) = (c.refine (restrictedChoiceMap P)).val (op U) p q := by
  have H := extendedValue_smaller c ((opensEtale X).obj U) p q U
    (chosenOpen_le P p) (chosenOpen_le P q) (fun x => x.prop)
  change (openGmIso X).hom.app (op U) (extendedValue c ((opensEtale X).obj U) p q) = _
  rw [← H, coefficientPull_self]
  rfl

/-- Restriction of an actual étale cochain through the coefficient comparison. -/
def restrictedCochain (b : extendedChoices P ⟶ (gmSheaf X).obj ⋙ forget Ab.{u}) :
    restrictedChoices P ⟶ (Zgm X).obj ⋙ forget Ab.{u} where
  app U := ↾fun p => (openGmIso X).hom.app U (b.app ((opensEtale X).op.obj U) p)
  naturality U V f := by
    apply ConcreteCategory.hom_ext
    intro p
    symm
    change (Zgm X).obj.map f ((openGmIso X).hom.app U (b.app ((opensEtale X).op.obj U) p)) = _
    rw [← NatTrans.naturality_apply (openGmIso X).hom]
    exact congrArg (fun z : (gmSheaf X).obj.obj ((opensEtale X).op.obj V) =>
      (openGmIso X).hom.app V z) (NatTrans.naturality_apply b ((opensEtale X).op.map f) p).symm

theorem extendedClass_reflects_zero (h : LocallyInhabited P (Opens.grothendieckTopology X))
    (hz : extendedClass c h = 0) :
    (cocycleClass P (Opens.grothendieckTopology X) (Zgm X) h c : (Zgm X).H 1) = 0 := by
  obtain ⟨b,hb⟩ := (cocycleClass_zero_iff_coboundary _ _ _ (extendedChoices_locallyInhabited P h)
    (extendedCocycle c)).1 hz
  have H : cocycleCoboundary (restrictedCochain b) = c.refine (restrictedChoiceMap P) := by
    apply Cocycle.ext
    funext U p q
    have eq := congrArg (fun t => t.val ((opensEtale X).op.obj U) p q) hb
    have eq' := congrArg (fun r => (openGmIso X).hom.app U r) eq
    change (openGmIso X).hom.app U (b.app ((opensEtale X).op.obj U) q -
      b.app ((opensEtale X).op.obj U) p) =
      (openGmIso X).hom.app U ((extendedCocycle c).val ((opensEtale X).op.obj U) p q) at eq'
    rw [map_sub] at eq'
    exact eq'.trans (extendedCocycle_restrict_value c U.unop p q)
  have hR := restrictedChoices_locallyInhabited P h
  rw [← cocycleClass_refine _ _ _ h hR c (restrictedChoiceMap P), ← H]
  exact cocycleClass_coboundary _ _ _ hR _

section ActualTorsor
variable (T : AdditiveSheafTorsor X.smallEtaleTopology (gmSheaf X))
variable (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (T.carrier.obj.obj (op ((opensEtale X).obj U))))

abbrev Z := restrictedTorsor T h

theorem restrictedTorsor_delta (U : X.Opens) (p q : (Z T h).carrier.obj.obj (op U)) :
    (openGmIso X).inv.app (op U) ((Z T h).delta (op U) p q) =
      T.delta (op ((opensEtale X).obj U)) p q := by
  apply T.delta_unique
  exact (Z T h).delta_spec (op U) p q

def restrictedChoiceToTorsor :
    extendedChoices (Z T h).carrier.obj ⟶ T.carrier.obj where
  app Q := ↾fun p => T.carrier.obj.map (openFactor Q.unop p.1 p.2.2).op p.2.1
  naturality U V f := by
    apply ConcreteCategory.hom_ext
    intro p
    symm
    change T.carrier.obj.map f (T.carrier.obj.map (openFactor U.unop p.1 p.2.2).op p.2.1) =
      T.carrier.obj.map (openFactor V.unop p.1 _).op p.2.1
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    change T.carrier.obj.map ((openFactor U.unop p.1 p.2.2).op ≫ f.unop.op) p.2.1 = _
    rw [← op_comp]
    exact congrArg (fun k : V.unop ⟶ (opensEtale X).obj p.1 => T.carrier.obj.map k.op p.2.1)
      (openArrow_unique _ _)

theorem restrictedTorsor_extendedCocycle :
    extendedCocycle (Z T h).cocycle = T.cocycle.refine (restrictedChoiceToTorsor T h) := by
  apply Cocycle.ext
  funext Q p q
  let U := p.1 ⊓ q.1
  let f := openFactor Q.unop U (fun x => ⟨p.2.2 x,q.2.2 x⟩)
  let g₁ := (opensEtale X).map (homOfLE (inf_le_left : U ≤ p.1))
  let g₂ := (opensEtale X).map (homOfLE (inf_le_right : U ≤ q.1))
  change (gmSheaf X).obj.map f.op ((openGmIso X).inv.app (op U)
    ((Z T h).delta (op U) (T.carrier.obj.map g₁.op p.2.1)
      (T.carrier.obj.map g₂.op q.2.1))) =
    T.delta Q (T.carrier.obj.map (openFactor Q.unop p.1 p.2.2).op p.2.1)
      (T.carrier.obj.map (openFactor Q.unop q.1 q.2.2).op q.2.1)
  rw [restrictedTorsor_delta,T.delta_map,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
  rw [openArrow_unique (f ≫ g₁) (openFactor Q.unop p.1 p.2.2),
    openArrow_unique (f ≫ g₂) (openFactor Q.unop q.1 q.2.2)]

theorem restrictedTorsor_extendedClass :
    extendedClass (Z T h).cocycle (Z T h).locallyInhabited = (T.classH : (gmSheaf X).H 1) := by
  unfold extendedClass
  rw [restrictedTorsor_extendedCocycle]
  exact cocycleClass_refine _ _ _ T.locallyInhabited
    (extendedChoices_locallyInhabited _ (Z T h).locallyInhabited) T.cocycle
    (restrictedChoiceToTorsor T h)

end ActualTorsor
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
