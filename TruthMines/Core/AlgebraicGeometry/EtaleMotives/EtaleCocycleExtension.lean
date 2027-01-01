module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleZariskiTorsors

/-! # Extension of Zariski multiplicative Čech cocycles
A choice over an étale test scheme is a genuine Zariski choice on an
open containing its image. A pair of choices is restricted to the
intersection of their opens, and the actual coefficient is then
pulled back along the unique factorization through that open.
The operation respects refinement, sums and restriction back to
the Zariski site. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} (P : X.Opensᵒᵖ ⥤ Type u)

abbrev openChoices (Q : X.Etale) :=
  Σ V : X.Opens, {p : P.obj (op V) // ∀ x : Q.left, Q.hom x ∈ V }

/-- Zariski choices, pulled to the image of any small étale object. -/
def extendedChoices : X.Etaleᵒᵖ ⥤ Type u where
  obj Q := openChoices P Q.unop
  map {A B} f := ↾fun p => ⟨p.1,⟨p.2.1,fun x => by
    have H : A.unop.hom (f.unop.left x) = B.unop.hom x :=
      congrArg (fun k : B.unop.left ⟶ X => k x) (MorphismProperty.Over.w f.unop)
    exact Eq.mp (congrArg (fun y : X => y ∈ p.1) H) (p.2.2 (f.unop.left x))⟩⟩
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro p
    rcases p with ⟨V,⟨t,h⟩⟩
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    rfl

def extendedChoicesMap {P Q : X.Opensᵒᵖ ⥤ Type u} (f : P ⟶ Q) :
    extendedChoices P ⟶ extendedChoices Q where
  app U := ↾fun p => ⟨p.1,⟨f.app (op p.1) p.2.1,p.2.2⟩⟩
  naturality _ _ _ := rfl

theorem extendedChoices_locallyInhabited (h : LocallyInhabited P (Opens.grothendieckTopology X)) :
    LocallyInhabited (extendedChoices P) X.smallEtaleTopology := by
  intro Q
  let I := Σ V : X.Opens, P.obj (op V)
  let U : I → Q.left.Opens := fun i => Q.hom ⁻¹ᵁ i.1
  have hU : IsOpenCover U := by
    apply top_unique
    intro x hx
    obtain ⟨V,f,⟨p⟩,hV⟩ := (Opens.mem_grothendieckTopology X).1 (h ⊤) (Q.hom x) (by trivial)
    exact Opens.mem_iSup.mpr ⟨⟨V,p⟩,hV⟩
  let Y (i : I) : X.Etale := Scheme.Etale.mk ((U i).ι ≫ Q.hom)
  let f (i : I) : Y i ⟶ Q := MorphismProperty.Over.homMk (U i).ι rfl
  have hc : Sieve.ofArrows Y f ∈ X.smallEtaleTopology Q := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    ext y
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (show y ∈ ⨆ i, U i by
      rw [hU]; trivial)
    exact ⟨i,⟨y,hi⟩,rfl⟩
  refine GrothendieckTopology.superset_covering _ ?_ hc
  rintro Z k ⟨W,g,_,⟨i⟩,rfl⟩
  apply Sieve.downward_closed _ _ g
  exact ⟨⟨i.1,⟨i.2,fun x => x.prop⟩⟩⟩

variable {P}
abbrev Zgm (X : Scheme.{u}) := unitSheaf X.sheaf

/-- Pullback of an actual structure-ring unit on a containing open. -/
def coefficientPull (Q : X.Etale) (U : X.Opens) (h : ∀ x : Q.left, Q.hom x ∈ U) :
    (Zgm X).obj.obj (op U) →+ (gmSheaf X).obj.obj (op Q) :=
  ((gmSheaf X).obj.map (openFactor Q U h).op).hom.comp ((openGmIso X).inv.app (op U)).hom

theorem coefficientPull_natural {Q Q' : X.Etale} (f : Q' ⟶ Q)
    (U : X.Opens) (h : ∀ x : Q.left, Q.hom x ∈ U) (h' : ∀ x : Q'.left, Q'.hom x ∈ U)
    (r : (Zgm X).obj.obj (op U)) :
    (gmSheaf X).obj.map f.op (coefficientPull Q U h r) = coefficientPull Q' U h' r := by
  have H := openArrow_unique (f ≫ openFactor Q U h) (openFactor Q' U h')
  change (gmSheaf X).obj.map f.op ((gmSheaf X).obj.map (openFactor Q U h).op
    ((openGmIso X).inv.app (op U) r)) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, H]
  rfl

theorem coefficientPull_restrict (Q : X.Etale) {U V : X.Opens} (e : V ≤ U)
    (hV : ∀ x : Q.left, Q.hom x ∈ V) (hU : ∀ x : Q.left, Q.hom x ∈ U)
    (r : (Zgm X).obj.obj (op U)) :
    coefficientPull Q V hV ((Zgm X).obj.map (homOfLE e).op r) = coefficientPull Q U hU r := by
  have H := openArrow_unique (openFactor Q V hV ≫ (opensEtale X).map (homOfLE e))
    (openFactor Q U hU)
  change (gmSheaf X).obj.map (openFactor Q V hV).op
    ((openGmIso X).inv.app (op V) ((Zgm X).obj.map (homOfLE e).op r)) = _
  rw [NatTrans.naturality_apply (openGmIso X).inv]
  change (gmSheaf X).obj.map (openFactor Q V hV).op
    ((gmSheaf X).obj.map ((opensEtale X).map (homOfLE e)).op
      ((openGmIso X).inv.app (op U) r)) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, H]
  rfl

variable (c : Cocycle P (Zgm X).obj)

/-- A pair of actual Zariski choices over an étale object gives the
coefficient difference on their intersection, pulled to the object. -/
def extendedValue (Q : X.Etale) (p q : openChoices P Q) : (gmSheaf X).obj.obj (op Q) :=
  coefficientPull Q (p.1 ⊓ q.1) (fun x => ⟨p.2.2 x,q.2.2 x⟩)
    (c.val (op (p.1 ⊓ q.1))
      (P.map (homOfLE inf_le_left).op p.2.1) (P.map (homOfLE inf_le_right).op q.2.1))

theorem extendedValue_smaller (Q : X.Etale) (p q : openChoices P Q) (U : X.Opens)
    (hp : U ≤ p.1) (hq : U ≤ q.1) (hU : ∀ x : Q.left, Q.hom x ∈ U) :
    coefficientPull Q U hU (c.val (op U) (P.map (homOfLE hp).op p.2.1)
      (P.map (homOfLE hq).op q.2.1)) = extendedValue c Q p q := by
  have h := coefficientPull_restrict Q (le_inf hp hq) hU
    (fun x => ⟨p.2.2 x,q.2.2 x⟩)
    (c.val (op (p.1 ⊓ q.1)) (P.map (homOfLE inf_le_left).op p.2.1)
      (P.map (homOfLE inf_le_right).op q.2.1))
  rw [c.naturality, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp] at h
  exact h

theorem extendedValue_cocycle (Q : X.Etale) (p q r : openChoices P Q) :
    extendedValue c Q p q + extendedValue c Q q r = extendedValue c Q p r := by
  let U := p.1 ⊓ q.1 ⊓ r.1
  have hp : U ≤ p.1 := inf_le_left.trans inf_le_left
  have hq : U ≤ q.1 := inf_le_left.trans inf_le_right
  have hr : U ≤ r.1 := inf_le_right
  have hU : ∀ x : Q.left, Q.hom x ∈ U := fun x => ⟨⟨p.2.2 x,q.2.2 x⟩,r.2.2 x⟩
  rw [← extendedValue_smaller c Q p q U hp hq hU,
      ← extendedValue_smaller c Q q r U hq hr hU,
      ← extendedValue_smaller c Q p r U hp hr hU, ← map_add, c.cocycle]

def extendedCocycle : Cocycle (extendedChoices P) (gmSheaf X).obj where
  val Q p q := extendedValue c Q.unop p q
  cocycle Q := extendedValue_cocycle c Q.unop
  naturality f p q := coefficientPull_natural f.unop _ _ _ _

theorem extendedCocycle_add (d : Cocycle P (Zgm X).obj) :
    extendedCocycle (c.add d) = (extendedCocycle c).add (extendedCocycle d) := by
  apply Cocycle.ext
  funext Q p q
  exact map_add (coefficientPull Q.unop _ _) _ _

theorem extendedCocycle_refine {Q : X.Opensᵒᵖ ⥤ Type u} (f : Q ⟶ P) :
    extendedCocycle (c.refine f) = (extendedCocycle c).refine (extendedChoicesMap f) := by
  apply Cocycle.ext
  funext U p q
  change coefficientPull U.unop _ _ (c.val _ (f.app _ (Q.map _ p.2.1))
    (f.app _ (Q.map _ q.2.1))) = _
  rw [NatTrans.naturality_apply f, NatTrans.naturality_apply f]
  rfl

/-- The canonical étale class of a multiplicative cocycle on actual
Zariski choices. -/
def extendedClass (h : LocallyInhabited P (Opens.grothendieckTopology X)) :
    (gmSheaf X).H 1 :=
  cocycleClass (extendedChoices P) X.smallEtaleTopology (gmSheaf X)
    (extendedChoices_locallyInhabited P h) (extendedCocycle c)

theorem extendedClass_add (d : Cocycle P (Zgm X).obj)
    (h : LocallyInhabited P (Opens.grothendieckTopology X)) :
    extendedClass (c.add d) h = extendedClass c h + extendedClass d h := by
  unfold extendedClass
  rw [extendedCocycle_add,cocycleClass_add]

theorem extendedClass_refine {Q : X.Opensᵒᵖ ⥤ Type u} (f : Q ⟶ P)
    (hP : LocallyInhabited P (Opens.grothendieckTopology X))
    (hQ : LocallyInhabited Q (Opens.grothendieckTopology X)) :
    extendedClass (c.refine f) hQ = extendedClass c hP := by
  unfold extendedClass
  rw [extendedCocycle_refine]
  exact cocycleClass_refine _ _ _ (extendedChoices_locallyInhabited P hP)
    (extendedChoices_locallyInhabited Q hQ) (extendedCocycle c) (extendedChoicesMap f)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
