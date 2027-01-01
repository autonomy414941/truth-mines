module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.KummerSheaf
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.RingedSitePicardTensor
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! # Restriction of multiplicative torsors to the ordinary Zariski site
The inclusion of opens uses the actual open subschemes. The coefficient
comparison is induced by Mathlib's comparison of their global sections with
the structure sheaf. An étale multiplicative torsor which has sections on
Zariski neighborhoods of every point consequently restricts to a genuine
Zariski multiplicative torsor. -/
@[expose] public section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{u})

/-- The ordinary open subschemes, viewed in the small étale site. -/
def opensEtale : X.Opens ⥤ X.Etale :=
  MorphismProperty.Comma.lift X.restrictFunctor (fun U => inferInstanceAs (Etale U.ι))
    (fun _ => trivial) (fun _ => trivial)

variable {X}

theorem image_mem_of_openArrow {Q : X.Etale} {U : X.Opens} (f : Q ⟶ (opensEtale X).obj U)
    (x : Q.left) : Q.hom x ∈ U := by
  have e : f.left ≫ U.ι = Q.hom := MorphismProperty.Over.w f
  rw [← e, Scheme.Hom.comp_apply]
  exact (f.left x).prop

def openFactor (Q : X.Etale) (U : X.Opens) (h : ∀ x : Q.left, Q.hom x ∈ U) :
    Q ⟶ (opensEtale X).obj U :=
  MorphismProperty.Over.homMk (IsOpenImmersion.lift U.ι Q.hom (by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨Q.hom x,h x⟩,rfl⟩)) (IsOpenImmersion.lift_fac _ _ _)

theorem openArrow_unique {Q : X.Etale} {U : X.Opens}
    (f g : Q ⟶ (opensEtale X).obj U) : f = g := by
  apply (Scheme.Etale.forget X ⋙ Over.forget X).map_injective
  apply (cancel_mono U.ι).1
  exact (MorphismProperty.Over.w f).trans (MorphismProperty.Over.w g).symm

variable (X)
theorem opensEtale_compatible : CompatiblePreserving X.smallEtaleTopology (opensEtale X) := by
  constructor
  intro F U S x hx V W Q f g a b ha hb eq
  let k := openFactor Q (V ⊓ W) (fun y => ⟨image_mem_of_openArrow f y,image_mem_of_openArrow g y⟩)
  let r : V ⊓ W ⟶ V := homOfLE inf_le_left
  let s : V ⊓ W ⟶ W := homOfLE inf_le_right
  have H := hx r s ha hb (Subsingleton.elim _ _)
  have H' := congrArg (fun z => F.obj.map k.op z) H
  change F.obj.map k.op (F.obj.map ((opensEtale X).map r).op (x a ha)) =
    F.obj.map k.op (F.obj.map ((opensEtale X).map s).op (x b hb)) at H'
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp] at H'
  rw [openArrow_unique (k ≫ (opensEtale X).map r) f,
    openArrow_unique (k ≫ (opensEtale X).map s) g] at H'
  exact H'

theorem opensEtale_coverPreserving : CoverPreserving (Opens.grothendieckTopology X)
    X.smallEtaleTopology (opensEtale X) := by
  constructor
  intro U S hS
  let I := Σ V : X.Opens, { f : V ⟶ U // S f }
  let Y (i : I) := (opensEtale X).obj i.1
  let q (i : I) : Y i ⟶ (opensEtale X).obj U := (opensEtale X).map i.2.val
  have hc : Sieve.ofArrows Y q ∈ X.smallEtaleTopology ((opensEtale X).obj U) := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨V,f,hf,hx⟩ := (Opens.mem_grothendieckTopology X).1 hS x.val x.prop
    refine ⟨⟨V,⟨f,hf⟩⟩,⟨x.val,hx⟩,?_⟩
    apply Subtype.ext
    exact congrArg Subtype.val (X.homOfLE_apply' f.le x.val hx)
  refine GrothendieckTopology.superset_covering _ ?_ hc
  rintro Q k ⟨Y',g,f,⟨idx⟩,rfl⟩
  exact ⟨idx.1,idx.2.val,g,idx.2.prop,rfl⟩

instance opensEtale_isContinuous : (opensEtale X).IsContinuous
    (Opens.grothendieckTopology X) X.smallEtaleTopology :=
  Functor.isContinuous_of_coverPreserving (opensEtale_compatible X) (opensEtale_coverPreserving X)

/-- The coefficient comparison is precisely the global sections of the
actual open subscheme, followed by the units functor. -/
def openGmIso : ((opensEtale X).op ⋙ (gmSheaf X).obj) ≅ (unitSheaf X.sheaf).obj :=
  Functor.isoWhiskerRight X.restrictFunctorΓ unitsAbFunctor

variable {X}
variable (T : AdditiveSheafTorsor X.smallEtaleTopology (gmSheaf X))

abbrev restrictedTorsorCarrier : Sheaf (Opens.grothendieckTopology X) (Type u) :=
  ((opensEtale X).sheafPushforwardContinuous (Type u) (Opens.grothendieckTopology X)
    X.smallEtaleTopology).obj T.carrier

/-- Pointwise existence of sections on actual open subschemes implies
local inhabitation of the restricted Zariski sheaf at every open. -/
theorem restrictedTorsorLocallyInhabited
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (T.carrier.obj.obj (op ((opensEtale X).obj U)))) :
    LocallyInhabited (restrictedTorsorCarrier T).obj (Opens.grothendieckTopology X) := by
  intro U
  apply (Opens.mem_grothendieckTopology X).2
  intro x hx
  obtain ⟨V,hV,⟨p⟩⟩ := h x
  exact ⟨V ⊓ U,homOfLE inf_le_right,
    ⟨T.carrier.obj.map ((opensEtale X).map (homOfLE inf_le_left : V ⊓ U ⟶ V)).op p⟩,
    hV,hx⟩

def restrictedTorsor
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (T.carrier.obj.obj (op ((opensEtale X).obj U)))) :
    AdditiveSheafTorsor (Opens.grothendieckTopology X) (unitSheaf X.sheaf) where
  carrier := restrictedTorsorCarrier T
  act U b p := T.act ((opensEtale X).op.obj U) ((openGmIso X).inv.app U b) p
  act_zero U p := by
    rw [map_zero]
    exact T.act_zero _ _
  act_add U r s p := by
    rw [map_add,T.act_add]
  map_act {U V} f b p := by
    change T.carrier.obj.map ((opensEtale X).op.map f)
      (T.act _ ((openGmIso X).inv.app _ b) p) = _
    rw [T.map_act]
    exact congrArg (fun z : (gmSheaf X).obj.obj ((opensEtale X).op.obj V) =>
      T.act _ z (T.carrier.obj.map ((opensEtale X).op.map f) p))
      (NatTrans.naturality_apply (openGmIso X).inv f b).symm
  simplyTransitive U p q := by
    obtain ⟨b,hb,hu⟩ := T.simplyTransitive ((opensEtale X).op.obj U) p q
    let E := ((openGmIso X).app U).addCommGroupIsoToAddEquiv
    refine ⟨E b, ?_,?_⟩
    · change T.act _ (E.symm (E b)) p = q
      rw [E.symm_apply_apply]
      exact hb
    · intro c hc
      apply E.symm.injective
      rw [E.symm_apply_apply]
      exact hu _ hc
  locallyInhabited := restrictedTorsorLocallyInhabited T h

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
