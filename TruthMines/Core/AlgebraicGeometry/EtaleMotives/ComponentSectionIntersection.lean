/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleZeroBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ComponentFunctionOrder

/-! # Restricting a local defining equation to an actual curve component
The equation of a pulled-back section differs from the image of the
original local equation by a unit in the actual local ring. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order Opposite Module
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X Y : Scheme.{u}} {M : Y.Modules}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem sectionLocalEquation_on (s : Γ(M,⊤)) (e : RationalFrame M) {x : Y} {W : Y.Opens}
    (hx : x ∈ W) (he : W ≤ e.U) :
    sectionLocalEquation s e (he hx) = Y.presheaf.germ W x hx (sectionFrameCoordinate e s W he) := by
  unfold sectionLocalEquation
  rw [← sectionFrameCoordinate_restrict e s le_rfl he]
  exact (Y.presheaf.germ_res_apply (homOfLE he) x hx _).symm

theorem localSection_pull_germ (f : X ⟶ Y) (U : Y.Opens) (W : X.Opens)
    (he : W ≤ f ⁻¹ᵁ U) {x : X} (hx : x ∈ W) (a : Γ(Y,U)) :
    X.presheaf.germ W x hx (f.appLE U W he a) =
      f.stalkMap x (Y.presheaf.germ U (f x) (he hx) a) := by
  rw [Scheme.Hom.germ_stalkMap_apply]
  exact X.presheaf.germ_res_apply (homOfLE he) x hx _

theorem pulledSectionLocalEquation (f : X ⟶ Y) (s : Γ(M,⊤))
    (e : RationalFrame M) (b : RationalFrame ((Scheme.Modules.pullback f).obj M))
    {x : X} (he : f x ∈ e.U) (hb : x ∈ b.U) :
    ∃ u : (X.presheaf.stalk x)ˣ,
      sectionLocalEquation (pullModuleSection f M ⊤ s) b hb =
        f.stalkMap x (sectionLocalEquation s e he) * u.val := by
  let W := b.U ⊓ f ⁻¹ᵁ e.U
  have hx : x ∈ W := ⟨hb,he⟩
  let h₁ : W ≤ f ⁻¹ᵁ e.U := inf_le_right
  let h₂ : W ≤ b.U := inf_le_left
  refine ⟨Units.map (X.presheaf.germ W x hx).hom.toMonoidHom (pulledFrameUnit f e.frame b.frame W h₁ h₂),?_⟩
  rw [sectionLocalEquation_on _ b hx h₂,pulledSection_frameCoordinate f e b s W h₁ h₂,map_mul,
    localSection_pull_germ]
  rfl

theorem pulledSectionLocalEquation_ord (f : X ⟶ Y) (s : Γ(M,⊤))
    (e : RationalFrame M) (b : RationalFrame ((Scheme.Modules.pullback f).obj M))
    {x : X} (he : f x ∈ e.U) (hb : x ∈ b.U) :
    Ring.ord (X.presheaf.stalk x) (sectionLocalEquation (pullModuleSection f M ⊤ s) b hb) =
      Ring.ord (X.presheaf.stalk x) (f.stalkMap x (sectionLocalEquation s e he)) := by
  obtain ⟨v,hv⟩ := pulledSectionLocalEquation f s e b he hb
  rw [hv]
  unfold Ring.ord
  rw [Ideal.span_singleton_mul_right_unit v.isUnit]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
