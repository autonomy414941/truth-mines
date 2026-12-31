/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PullbackSectionExt

/-! # Gluing marked quotients over two commuting squares -/
@[expose] public noncomputable section
open CategoryTheory _root_.AlgebraicGeometry TopologicalSpace Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.ChartPath
universe u
variable {T S P Q C D : Scheme.{u}} (f : S ⟶ T) (π : P ⟶ S) (γ : P ⟶ Q) (ρ : Q ⟶ T)
  (e : π ≫ f = γ ≫ ρ) (j : C ⟶ P) (a : C ⟶ D) (i : D ⟶ Q) (h : j ≫ γ = a ≫ i)
  (E : T.Modules) {N : Q.Modules} {N' : P.Modules} {Z : D.Modules} {Z' : C.Modules}
  (qy : (Scheme.Modules.pullback ρ).obj E ⟶ N)
  (qx : (Scheme.Modules.pullback π).obj ((Scheme.Modules.pullback f).obj E) ⟶ N')
  (ty : (Scheme.Modules.pullback i).obj N ≅ Z) (tx : (Scheme.Modules.pullback j).obj N' ≅ Z')
  (fy : (Scheme.Modules.pullback a).obj Z ≅ Z')
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev pathIso {K A B H : Scheme.{u}} (j : K ⟶ A) (g : A ⟶ H) (a : K ⟶ B) (i : B ⟶ H)
    (eq : j ≫ g = a ≫ i) :=
  Scheme.Modules.pullbackComp j g ≪≫ Scheme.Modules.pullbackCongr eq ≪≫ (Scheme.Modules.pullbackComp a i).symm

/-- An equality on genuine frame sections suffices to identify the two
local morphisms, including the comparison of the two paths. -/
theorem markedChart {U U₀ : T.Opens} {d : ℕ} (frame : OpenVectorFrame E U₀ d) (hu : U ≤ U₀)
    (V : S.Opens) (hv : V ≤ f ⁻¹ᵁ U) (hj : ⊤ ≤ j ⁻¹ᵁ (π ⁻¹ᵁ V))
    (hb : π ⁻¹ᵁ V ≤ γ ⁻¹ᵁ (ρ ⁻¹ᵁ U)) (ha : ⊤ ≤ a ⁻¹ᵁ (i ⁻¹ᵁ (ρ ⁻¹ᵁ U)))
    (pY : Γ(E,U) → Γ(Z, i ⁻¹ᵁ (ρ ⁻¹ᵁ U)))
    (pX : ∀ W : C.Opens, Γ(E,U) → Γ(Z',W))
    (hY : ∀ v : Γ(E,U), ((Scheme.Modules.pullback i).map qy ≫ ty.hom).app (i ⁻¹ᵁ (ρ ⁻¹ᵁ U))
      (pullSections i _ _ le_rfl (pullModuleSection ρ E U v)) = pY v)
    (hX : ∀ (W : C.Opens) (v : Γ(E,U)), ((Scheme.Modules.pullback j).map qx ≫ tx.hom).app W
      (pullSections j _ W (le_top.trans hj) (pullModuleSection π _ V (pullSections f U V hv v))) = pX W v)
    (hA : ∀ (W : C.Opens) (v : Γ(E,U)), fy.hom.app W
      (pullSections a _ W (le_top.trans ha) (pY v)) = pX W v) :
    (Scheme.Modules.pullback j).map ((pathIso π f γ ρ e).hom.app E ≫ (Scheme.Modules.pullback γ).map qy) ≫
      (pathIso j γ a i h).hom.app N ≫ (Scheme.Modules.pullback a).map ty.hom ≫ fy.hom ≫ tx.inv =
    (Scheme.Modules.pullback j).map qx := by
  let src := (pathIso π f γ ρ e).hom.app E ≫ (Scheme.Modules.pullback γ).map qy
  let k := (pathIso j γ a i h).hom.app N
  let P₀ := π ⁻¹ᵁ V
  let B₀ := ρ ⁻¹ᵁ U
  let J := i ⁻¹ᵁ B₀
  apply (cancel_mono tx.hom).mp
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  apply hom_ext_on_triple_frame j π f frame hu V P₀ hv le_rfl hj
  intro W v
  let w : W ≤ j ⁻¹ᵁ P₀ := le_top.trans hj
  let w' : W ≤ a ⁻¹ᵁ J := le_top.trans ha
  let m := pullSections f U V hv v
  let n := pullSections π V P₀ le_rfl m
  let n' := pullSections ρ U B₀ le_rfl v
  have h₁ : src.app P₀ n = pullSections γ B₀ P₀ hb (qy.app B₀ n') := by
    dsimp only [src]
    rw [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply]
    exact (congrArg (((Scheme.Modules.pullback γ).map qy).app P₀)
      (pullSections_square π f γ ρ e E U V B₀ P₀ hv le_rfl le_rfl hb v)).trans
      (pullSections_natural γ qy B₀ P₀ hb n')
  have h₂ : ty.hom.app J (pullSections i B₀ J le_rfl (qy.app B₀ n')) = pY v := by
    rw [← pullSections_natural i qy B₀ J le_rfl n']
    change ((Scheme.Modules.pullback i).map qy ≫ ty.hom).app J (pullSections i B₀ J le_rfl n') = _
    dsimp only [n']
    rw [pullSections_full ρ E U v]
    exact hY v
  have l : ((Scheme.Modules.pullback j).map src ≫ k ≫ (Scheme.Modules.pullback a).map ty.hom ≫ fy.hom).app W
      (pullSections j P₀ W w n) = pX W v := by
    simp only [Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply]
    rw [pullSections_natural j src P₀ W w n,h₁]
    have t := pullSections_square j γ a i h N B₀ P₀ J W hb le_rfl w w' (qy.app B₀ n')
    exact (congrArg (fun x ↦ fy.hom.app W (((Scheme.Modules.pullback a).map ty.hom).app W x)) t).trans
      ((congrArg (fun y ↦ fy.hom.app W y)
        (pullSections_natural a ty.hom J W w' (pullSections i B₀ J le_rfl (qy.app B₀ n')))).trans
       ((congrArg (fun z : Γ(Z,J) ↦ fy.hom.app W (pullSections a J W w' z)) h₂).trans (hA W v)))
  apply l.trans
  dsimp only [n]
  rw [pullSections_full π _ V m]
  exact (hX W v).symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization.ChartPath
