module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CechExt
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleFrames
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtaleRoots

/-!
# Trivializing choices on the genuine small pro-étale site

The choices over an object are precisely Zariski frame charts containing
its image. Their local inhabitation uses the pullback of the actual
trivializing open cover. The transition functions are genuine structure
ring units pulled back along the object morphism.
-/

@[expose] public section

open CategoryTheory Limits Opposite _root_.AlgebraicGeometry TopologicalSpace

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} (M : X.Modules)

/-- All actual Zariski frame charts for the scheme module. -/
abbrev ModuleFrameChart := Σ V : X.Opens, OpenModuleFrame M V

/-- A choice of frame over a pro-étale object consists of an actual
Zariski frame on an open containing the whole image of the object. -/
abbrev ProEtaleFrameChoice (U : X.ProEt) : Type (u+1) :=
  ULift.{u+1} {i : ModuleFrameChart M // ∀ x : U.left, U.hom x ∈ i.1}

def proEtaleFrameChoices : X.ProEtᵒᵖ ⥤ Type (u+1) where
  obj U := ProEtaleFrameChoice M U.unop
  map f := ↾fun i => ULift.up ⟨i.down.val, by
    intro x
    rw [← MorphismProperty.Over.w f.unop, Scheme.Hom.comp_apply]
    exact i.down.prop (f.unop.left x)⟩
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro i
    apply ULift.ext
    apply Subtype.ext
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro i
    apply ULift.ext
    apply Subtype.ext
    rfl

/-- The pro-étale choice presheaf is locally inhabited when the actual
scheme module is Zariski locally free of rank one. -/
theorem proEtaleFrameChoices_locallyInhabited (hM : IsRankOneSchemeModule M) :
    CechExt.LocallyInhabited (proEtaleFrameChoices M) (Scheme.ProEt.topology X) := by
  intro U
  let W : ModuleFrameChart M → U.left.Opens := fun i => U.hom ⁻¹ᵁ i.1
  have hW : IsOpenCover W := by
    apply top_unique
    intro x hx
    obtain ⟨V,hV,⟨e⟩⟩ := hM (U.hom x)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V,e⟩, hV⟩
  let C : U.left.OpenCover := U.left.openCoverOfIsOpenCover W hW
  let E : Scheme.Cover Scheme.proetalePrecoverage U.left :=
    C.weaken (Scheme.zariskiPrecoverage_le_propQCPrecoverage (P := @WeaklyEtale))
  let _ : ∀ i : E.I₀, WeaklyEtale (E.f i) := fun i =>
    inferInstanceAs (WeaklyEtale (C.f i))
  let _ : WeaklyEtale U.hom := U.prop
  let Z (i : E.I₀) : X.ProEt := MorphismProperty.Over.mk ⊤ (E.f i ≫ U.hom) (by infer_instance)
  let g (i : E.I₀) : Z i ⟶ U := MorphismProperty.Over.homMk (E.f i) rfl
  have hcov : Sieve.ofArrows Z g ∈ Scheme.ProEt.topology X U := by
    apply Precoverage.generate_mem_toGrothendieck
    rw [Scheme.ProEt.precoverage, Precoverage.mem_comap_iff, Presieve.map_ofArrows]
    change E.presieve₀ ∈ Scheme.proetalePrecoverage U.left
    exact E.mem₀
  refine GrothendieckTopology.superset_covering _ ?_ hcov
  rintro V f ⟨_, a, _, ⟨i⟩, rfl⟩
  apply Sieve.downward_closed _ _ a
  change Nonempty (ProEtaleFrameChoice M (Z i))
  refine ⟨ULift.up ⟨i, ?_⟩⟩
  intro x
  change (E.f i ≫ U.hom) x ∈ i.1
  rw [Scheme.Hom.comp_apply]
  exact x.prop

section PullbackUnits

variable {Y Z : Scheme.{u}} (f : Y ⟶ X)

/-- Restriction of actual structure-sheaf units to a scheme whose
morphism has image in the indicated open. -/
def pullFrameUnit (V : X.Opens) (h : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ V) :
    Γ(X,V)ˣ →* Γ(Y,⊤)ˣ :=
  Units.map (f.appLE V ⊤ h).hom.toMonoidHom

/-- The actual pullback of a unit is compatible with restriction to
a smaller open containing the image. -/
theorem pullFrameUnit_restrict {V W : X.Opens} (hle : W ≤ V)
    (h : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ W) (a : Γ(X,V)ˣ) :
    pullFrameUnit f W h (Units.map (X.presheaf.map (homOfLE hle).op).hom.toMonoidHom a) =
      pullFrameUnit f V (h.trans ((TopologicalSpace.Opens.map f.base).map (homOfLE hle)).le) a := by
  apply Units.ext
  exact congrArg (fun k : Γ(X,V) ⟶ Γ(Y,⊤) => k a.val)
    (Scheme.Hom.map_appLE f h (homOfLE hle).op)

/-- Units pull back functorially along actual morphisms of schemes. -/
theorem pullFrameUnit_comp (g : Z ⟶ Y) (V : X.Opens) (h : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ V)
    (a : Γ(X,V)ˣ) :
    Units.map g.appTop.hom.toMonoidHom (pullFrameUnit f V h a) =
      pullFrameUnit (g ≫ f) V (by exact ((TopologicalSpace.Opens.map g.base).map (homOfLE h)).le) a := by
  apply Units.ext
  have e := Scheme.Hom.appLE_comp_appLE g f V ⊤ ⊤ h (by simp)
  have eg : g.appLE ⊤ ⊤ (by simp) = g.appTop := by
    change g.appTop ≫ Z.presheaf.map (𝟙 (op (⊤ : Z.Opens))) = g.appTop
    simp
  rw [eg] at e
  exact congrArg (fun k : Γ(X,V) ⟶ Γ(Z,⊤) => k a.val) e

theorem pullFrameUnit_congr {f g : Y ⟶ X} (e : f = g) (V : X.Opens)
    (h : (⊤ : Y.Opens) ≤ f ⁻¹ᵁ V) (h' : (⊤ : Y.Opens) ≤ g ⁻¹ᵁ V) :
    pullFrameUnit f V h = pullFrameUnit g V h' := by
  subst g
  rfl

end PullbackUnits

section Transition

variable {M} {U : X.ProEt}

abbrev chartOf (p : ProEtaleFrameChoice M U) : ModuleFrameChart M := p.down.val

theorem choice_le_preimage (p : ProEtaleFrameChoice M U) :
    (⊤ : U.left.Opens) ≤ U.hom ⁻¹ᵁ (chartOf p).1 := fun x _ => p.down.prop x

/-- The actual transition unit of two choices on a pro-étale object.
The frame ratio is taken on their intersection and pulled back to the
object's global structure ring. -/
def proEtaleFrameRatio (p q : ProEtaleFrameChoice M U) : Γ(U.left,⊤)ˣ :=
  pullFrameUnit U.hom ((chartOf p).1 ⊓ (chartOf q).1)
    (by rw [Scheme.Hom.preimage_inf]; exact le_inf (choice_le_preimage p) (choice_le_preimage q))
    (openFrameTransition (chartOf p).2 (chartOf q).2 inf_le_left inf_le_right)

/-- The ratio can be evaluated on any smaller common open still
containing the image of the pro-étale object. -/
theorem proEtaleFrameRatio_smaller (p q : ProEtaleFrameChoice M U) (W : X.Opens)
    (hp : W ≤ (chartOf p).1) (hq : W ≤ (chartOf q).1)
    (hW : (⊤ : U.left.Opens) ≤ U.hom ⁻¹ᵁ W) :
    pullFrameUnit U.hom W hW (openFrameTransition (chartOf p).2 (chartOf q).2 hp hq) =
      proEtaleFrameRatio p q := by
  have e := pullFrameUnit_restrict U.hom (le_inf hp hq) hW
    (openFrameTransition (chartOf p).2 (chartOf q).2 inf_le_left inf_le_right)
  rw [openFrameTransition_restrict] at e
  exact e

theorem proEtaleFrameRatio_mul (p q r : ProEtaleFrameChoice M U) :
    proEtaleFrameRatio p q * proEtaleFrameRatio q r = proEtaleFrameRatio p r := by
  let W := (chartOf p).1 ⊓ (chartOf q).1 ⊓ (chartOf r).1
  have hp : W ≤ (chartOf p).1 := inf_le_left.trans inf_le_left
  have hq : W ≤ (chartOf q).1 := inf_le_left.trans inf_le_right
  have hr : W ≤ (chartOf r).1 := inf_le_right
  have hw : (⊤ : U.left.Opens) ≤ U.hom ⁻¹ᵁ W := by
    dsimp only [W]
    rw [Scheme.Hom.preimage_inf, Scheme.Hom.preimage_inf]
    exact le_inf (le_inf (choice_le_preimage p) (choice_le_preimage q)) (choice_le_preimage r)
  let μ := pullFrameUnit U.hom W hw
  calc
    _ = μ (openFrameTransition (chartOf p).2 (chartOf q).2 hp hq) *
        μ (openFrameTransition (chartOf q).2 (chartOf r).2 hq hr) :=
      congrArg₂ (· * ·) (proEtaleFrameRatio_smaller p q W hp hq hw).symm
        (proEtaleFrameRatio_smaller q r W hq hr hw).symm
    _ = μ (openFrameTransition (chartOf p).2 (chartOf q).2 hp hq *
        openFrameTransition (chartOf q).2 (chartOf r).2 hq hr) := (map_mul μ _ _).symm
    _ = μ (openFrameTransition (chartOf p).2 (chartOf r).2 hp hr) :=
      congrArg μ (openFrameTransition_mul (chartOf p).2 (chartOf q).2 (chartOf r).2 hp hq hr)
    _ = _ := proEtaleFrameRatio_smaller p r W hp hr hw

/-- Restriction along any morphism of actual pro-étale objects takes
the transition unit to the transition unit of the restricted choices. -/
theorem proEtaleFrameRatio_natural {S T : X.ProEtᵒᵖ} (f : S ⟶ T)
    (p q : (proEtaleFrameChoices M).obj S) :
    Units.map f.unop.left.appTop.hom.toMonoidHom (proEtaleFrameRatio p q) =
      proEtaleFrameRatio ((proEtaleFrameChoices M).map f p) ((proEtaleFrameChoices M).map f q) := by
  let W := (chartOf p).1 ⊓ (chartOf q).1
  let a : Γ(X,W)ˣ := openFrameTransition (chartOf p).2 (chartOf q).2
    (inf_le_left : W ≤ (chartOf p).1) (inf_le_right : W ≤ (chartOf q).1)
  have hS : (⊤ : S.unop.left.Opens) ≤ S.unop.hom ⁻¹ᵁ W := by
    change (⊤ : S.unop.left.Opens) ≤ S.unop.hom ⁻¹ᵁ ((chartOf p).1 ⊓ (chartOf q).1)
    rw [Scheme.Hom.preimage_inf]
    exact le_inf (choice_le_preimage p) (choice_le_preimage q)
  have hT : (⊤ : T.unop.left.Opens) ≤ T.unop.hom ⁻¹ᵁ W := by
    change (⊤ : T.unop.left.Opens) ≤ T.unop.hom ⁻¹ᵁ
      ((chartOf ((proEtaleFrameChoices M).map f p)).1 ⊓
        (chartOf ((proEtaleFrameChoices M).map f q)).1)
    rw [Scheme.Hom.preimage_inf]
    exact le_inf (choice_le_preimage _) (choice_le_preimage _)
  change Units.map f.unop.left.appTop.hom.toMonoidHom (pullFrameUnit S.unop.hom W hS a) =
    pullFrameUnit T.unop.hom W hT a
  have hComp : (⊤ : T.unop.left.Opens) ≤ (f.unop.left ≫ S.unop.hom) ⁻¹ᵁ W :=
    ((TopologicalSpace.Opens.map f.unop.left.base).map (homOfLE hS)).le
  calc
    _ = pullFrameUnit (f.unop.left ≫ S.unop.hom) W hComp a :=
      pullFrameUnit_comp S.unop.hom f.unop.left W hS a
    _ = _ := congrArg (fun m => m a) (pullFrameUnit_congr (MorphismProperty.Over.w f.unop) W hComp hT)

/-- The classical transition-unit cocycle in the genuine
multiplicative-group coefficient sheaf on the small pro-étale site. -/
def proEtaleFrameCocycle (M : X.Modules) :
    CechExt.Cocycle (proEtaleFrameChoices M) (gmProEtaleSheaf X).obj where
  val U p q := ULift.up (Additive.ofMul (proEtaleFrameRatio p q))
  cocycle U p q r := by
    change ULift.up (Additive.ofMul (proEtaleFrameRatio p q * proEtaleFrameRatio q r)) =
      ULift.up (Additive.ofMul (proEtaleFrameRatio p r))
    rw [proEtaleFrameRatio_mul]
  naturality f p q := by
    change ULift.up (Additive.ofMul (Units.map f.unop.left.appTop.hom.toMonoidHom (proEtaleFrameRatio p q))) =
      ULift.up (Additive.ofMul (proEtaleFrameRatio ((proEtaleFrameChoices M).map f p)
        ((proEtaleFrameChoices M).map f q)))
    exact congrArg (fun a => ULift.up (Additive.ofMul a)) (proEtaleFrameRatio_natural f p q)


end Transition

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
