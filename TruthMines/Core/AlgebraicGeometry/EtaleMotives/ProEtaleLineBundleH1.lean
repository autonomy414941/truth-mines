module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProEtaleFrameChoices

/-!
# The multiplicative-group class of a rank-one scheme module

Actual frame charts give a transition-unit cocycle in the genuine
pro-étale multiplicative-group sheaf. Its native degree-one class is
independent of presentation and isomorphism invariant. The native
class is built by the actual short-exact augmentation construction
and its natural refinement comparison.
-/

@[expose] public section

open CategoryTheory Limits Opposite _root_.AlgebraicGeometry

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} (M : X.Modules)

/-- The actual multiplicative-group cohomology class of a rank-one
scheme module, defined through its genuine frame-unit cocycle.
The kernel difference `[q] - [p]` maps to the unit comparing the
first frame with the second, in the convention (e_q(1) = g e_p(1)). -/
def lineBundleProEtaleClass (hM : IsRankOneSchemeModule M) :
    (gmProEtaleSheaf X).H 1 :=
  CechExt.cocycleClass (proEtaleFrameChoices M) (Scheme.ProEt.topology X)
    (gmProEtaleSheaf X) (proEtaleFrameChoices_locallyInhabited M hM)
    (proEtaleFrameCocycle M)

section Iso

variable {M} {N : X.Modules} (e : M ≅ N)

/-- An actual module isomorphism maps the presheaf of trivializing
choices to the corresponding choices of the target module. -/
def proEtaleFrameChoicesMapIso :
    proEtaleFrameChoices M ⟶ proEtaleFrameChoices N where
  app U := ↾fun p => ULift.up ⟨⟨(chartOf p).1, openFramePostcompose e (chartOf p).2⟩, p.down.prop⟩
  naturality U V f := by
    apply ConcreteCategory.hom_ext
    intro p
    apply ULift.ext
    apply Subtype.ext
    rfl

theorem proEtaleFrameRatio_iso {U : X.ProEtᵒᵖ}
    (p q : (proEtaleFrameChoices M).obj U) :
    proEtaleFrameRatio ((proEtaleFrameChoicesMapIso e).app U p)
        ((proEtaleFrameChoicesMapIso e).app U q) = proEtaleFrameRatio p q := by
  let W := (chartOf p).1 ⊓ (chartOf q).1
  have hW : (⊤ : U.unop.left.Opens) ≤ U.unop.hom ⁻¹ᵁ W := by
    change (⊤ : U.unop.left.Opens) ≤ U.unop.hom ⁻¹ᵁ ((chartOf p).1 ⊓ (chartOf q).1)
    rw [Scheme.Hom.preimage_inf]
    exact le_inf (choice_le_preimage p) (choice_le_preimage q)
  change pullFrameUnit U.unop.hom W hW
    (openFrameTransition (openFramePostcompose e (chartOf p).2)
      (openFramePostcompose e (chartOf q).2) inf_le_left inf_le_right) =
      pullFrameUnit U.unop.hom W hW
        (openFrameTransition (chartOf p).2 (chartOf q).2 inf_le_left inf_le_right)
  exact congrArg (pullFrameUnit U.unop.hom W hW)
    (openFrameTransition_postcompose e (chartOf p).2 (chartOf q).2 inf_le_left inf_le_right)

theorem proEtaleFrameCocycle_iso :
    (proEtaleFrameCocycle N).refine (proEtaleFrameChoicesMapIso e) = proEtaleFrameCocycle M := by
  apply CechExt.Cocycle.ext
  funext U p q
  change ULift.up (Additive.ofMul (proEtaleFrameRatio ((proEtaleFrameChoicesMapIso e).app U p)
        ((proEtaleFrameChoicesMapIso e).app U q))) =
      ULift.up (Additive.ofMul (proEtaleFrameRatio p q))
  rw [proEtaleFrameRatio_iso]

include e in
/-- The native degree-one class depends only on the isomorphism class
of the actual rank-one scheme module. -/
theorem lineBundleProEtaleClass_iso (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N) :
    lineBundleProEtaleClass M hM = lineBundleProEtaleClass N hN := by
  have h := CechExt.cocycleClass_refine (proEtaleFrameChoices N) (Scheme.ProEt.topology X)
    (gmProEtaleSheaf X) (proEtaleFrameChoices_locallyInhabited N hN)
    (proEtaleFrameChoices_locallyInhabited M hM) (proEtaleFrameCocycle N)
    (proEtaleFrameChoicesMapIso e)
  rw [proEtaleFrameCocycle_iso] at h
  exact h

end Iso

/-- A genuine global trivialization makes the multiplicative-group
cohomology class zero. -/
theorem lineBundleProEtaleClass_trivial (hM : IsRankOneSchemeModule M)
    (e : SheafOfModules.unit X.ringCatSheaf ≅ (M : SheafOfModules X.ringCatSheaf)) :
    lineBundleProEtaleClass M hM = 0 := by
  let s (U : X.ProEtᵒᵖ) : (proEtaleFrameChoices M).obj U :=
    ULift.up ⟨⟨⊤, restrictGlobalModuleFrame e ⊤⟩, fun _ => trivial⟩
  have hs {U V : X.ProEtᵒᵖ} (f : U ⟶ V) : (proEtaleFrameChoices M).map f (s U) = s V := by
    apply ULift.ext
    apply Subtype.ext
    rfl
  exact CechExt.cocycleClass_zero_of_section (proEtaleFrameChoices M) (Scheme.ProEt.topology X)
    (gmProEtaleSheaf X) (proEtaleFrameChoices_locallyInhabited M hM)
    (proEtaleFrameCocycle M) s hs

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
