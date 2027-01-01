/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ComposedModuleSectionPullback

/-! # Testing morphisms on the sections of an inverse image frame -/
@[expose] public noncomputable section
open CategoryTheory _root_.AlgebraicGeometry TopologicalSpace Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- To compare morphisms out of a pullback, it suffices to test the
sections pulled from one open carrying a vector frame if the source lies over that open. -/
theorem hom_ext_on_frame_sections {T S : Scheme.{u}} (g : T ⟶ S) {E : S.Modules} {N : T.Modules}
    {B U : S.Opens} {d : ℕ} (frame : OpenVectorFrame E B d) (hu : U ≤ B)
    (hf : ⊤ ≤ g ⁻¹ᵁ U) (p q : (Scheme.Modules.pullback g).obj E ⟶ N)
    (hh : ∀ (W : T.Opens) (v : Γ(E,U)), p.app W (pullSections g U W (le_top.trans hf) v) =
      q.app W (pullSections g U W (le_top.trans hf) v)) : p = q := by
  apply Scheme.Modules.hom_ext
  intro W
  let src := (Scheme.Modules.pullback g).obj E
  let lin (t : src ⟶ N) : Γ(src,W) →ₗ[Γ(T,W)] Γ(N,W) :=
    { toFun := t.app W
      map_add' := fun x y ↦ (t.app W).hom.map_add x y
      map_smul' := fun r x ↦ t.app_smul r x }
  have e : lin p = lin q := by
    apply (pulledSectionBasis g frame hu (show W ≤ g ⁻¹ᵁ U from le_top.trans hf)).ext
    intro i
    let b := pulledSectionBasis g frame hu (show W ≤ g ⁻¹ᵁ U from le_top.trans hf)
    change p.app W (b i) = q.app W (b i)
    rw [show b i = pullSections g U W (le_top.trans hf) (sectionBasis frame hu i) from pulledSectionBasis_apply _ _ _ _ _]
    exact hh W _
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  exact fun x ↦ LinearMap.congr_fun e x

/-- Three inverse images, as encountered on a projective chart over a
change of base, can all be tested on sections of the original local frame. -/
theorem hom_ext_on_triple_frame {T A B S : Scheme.{u}} (j : T ⟶ A) (k : A ⟶ B) (f : B ⟶ S)
    {E : S.Modules} {N : T.Modules} {B₀ U : S.Opens} {d : ℕ}
    (frame : OpenVectorFrame E B₀ d) (hu : U ≤ B₀) (V : B.Opens) (P : A.Opens)
    (hv : V ≤ f ⁻¹ᵁ U) (hp : P ≤ k ⁻¹ᵁ V) (hj : ⊤ ≤ j ⁻¹ᵁ P)
    (p q : (Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback k).obj ((Scheme.Modules.pullback f).obj E)) ⟶ N)
    (hh : ∀ (W : T.Opens) (v : Γ(E,U)),
      p.app W (pullSections j P W (le_top.trans hj) (pullSections k V P hp (pullSections f U V hv v))) =
      q.app W (pullSections j P W (le_top.trans hj) (pullSections k V P hp (pullSections f U V hv v)))) : p = q := by
  let z := (Scheme.Modules.pullbackComp j (k ≫ f)).inv.app E ≫
    (Scheme.Modules.pullback j).map ((Scheme.Modules.pullbackComp k f).inv.app E)
  have : IsIso z := by dsimp only [z]; infer_instance
  apply (cancel_epi z).mp
  have hP : P ≤ (k ≫ f) ⁻¹ᵁ U := hp.trans ((Opens.map k.base).monotone hv)
  apply hom_ext_on_frame_sections (j ≫ (k ≫ f)) frame hu (hj.trans ((Opens.map j.base).monotone hP))
  intro W v
  have hz : z.app W (pullSections (j ≫ (k ≫ f)) U W
      ((le_top.trans hj).trans ((Opens.map j.base).monotone hP)) v) =
      pullSections j P W (le_top.trans hj) (pullSections k V P hp (pullSections f U V hv v)) := by
    dsimp only [z]
    rw [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,
      pullSections_comp_inv j (k ≫ f) E U P W hP (le_top.trans hj)]
    exact (pullSections_natural j ((Scheme.Modules.pullbackComp k f).inv.app E) P W (le_top.trans hj)
      (pullSections (k ≫ f) U P hP v)).trans (congrArg (pullSections j P W (le_top.trans hj))
        (pullSections_comp_inv k f E U V P hv hp v))
  simp only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,hz]
  exact hh W v

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
