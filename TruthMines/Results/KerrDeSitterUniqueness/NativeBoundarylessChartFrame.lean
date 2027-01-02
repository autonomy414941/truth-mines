/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.ChartFrame
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Tactic

/-! # Genuine vector-space charts of a boundaryless native model

This is the same coordinate frame argument as the existing Core
AtlasChart, for an arbitrary boundaryless model with corners and
an actual smooth open partial homeomorphism to the model vector
space. The preferred chart is obtained by the genuine model
homeomorphism after the underlying manifold chart. No change of
charted-space instance, identification of ModelProd with its
normed vector model, or arbitrary global frame is required. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle Function
open scoped ContDiff Manifold Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
namespace TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessChart

variable {E H M:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][TopologicalSpace H]
    (I:ModelWithCorners ℝ E H)[TopologicalSpace M][ChartedSpace H M][IsManifold I ∞ M]
local notation "IE" => 𝓘(ℝ,E)

/-- A true native smooth chart with its genuine smooth inverse. -/
def IsSmoothChart (c:OpenPartialHomeomorph M E):Prop:=
  ContMDiffOn I IE ∞ c c.source ∧ ContMDiffOn IE I ∞ c.symm c.target

omit [IsManifold I ∞ M] in
theorem smoothAt {c:OpenPartialHomeomorph M E}(hc:IsSmoothChart I c){p:M}(hp:p∈c.source):
    ContMDiffAt I IE ∞ c p:=hc.1.contMDiffAt (c.open_source.mem_nhds hp)

omit [IsManifold I ∞ M] in
theorem smoothAt_symm {c:OpenPartialHomeomorph M E}(hc:IsSmoothChart I c){y:E}(hy:y∈c.target):
    ContMDiffAt IE I ∞ c.symm y:=hc.2.contMDiffAt (c.open_target.mem_nhds hy)

section Preferred
variable [I.Boundaryless]

def nativeChartAt (p:M):OpenPartialHomeomorph M E:=
  (chartAt H p).trans I.toHomeomorph.toOpenPartialHomeomorph

omit [IsManifold I ∞ M] in
theorem nativeChartAt_source (p:M):(nativeChartAt I p).source=(chartAt H p).source:=by
  simp [nativeChartAt]

omit [IsManifold I ∞ M] in
theorem nativeChartAt_mem (p:M):p∈(nativeChartAt I p).source:=by
  rw [nativeChartAt_source]
  exact mem_chart_source _ _

theorem nativeChartAt_smooth (p:M):IsSmoothChart I (nativeChartAt I p):=by
  let c:=nativeChartAt I p
  constructor
  · intro q hq
    change ContMDiffWithinAt I IE ∞ (extChartAt I p) c.source q
    have hq':q∈(chartAt H p).source:=nativeChartAt_source I p ▸ hq
    exact (contMDiffAt_extChartAt' hq').contMDiffWithinAt
  · intro y hy
    have hq:c.symm y∈(extChartAt I p).source:=by
      rw [extChartAt_source,←nativeChartAt_source I p]
      exact c.map_target hy
    have he:extChartAt I p (c.symm y)=y:=c.right_inv hy
    have h:=PartialEquiv.map_source (extChartAt I p) hq
    rw [he] at h
    change ContMDiffWithinAt IE I ∞ (extChartAt I p).symm c.target y
    exact ((contMDiffWithinAt_extChartAt_symm_target p h).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds h)).contMDiffWithinAt

end Preferred

variable (e:OpenPartialHomeomorph M E)

omit [IsManifold I ∞ M] in
theorem deriv_invertible (he:IsSmoothChart I e){p:M}(hp:p∈e.source):
    (mfderiv I IE e p).IsInvertible:=by
  have h:e.MDifferentiable I IE:=
    ⟨he.1.mdifferentiableOn (by simp),he.2.mdifferentiableOn (by simp)⟩
  exact ⟨h.mfderiv hp,rfl⟩

/-- The actual pulled-back constant model vector. -/
def field (v:E):∀q:M,TangentSpace I q:=
  VectorField.mpullback I IE e (Function.const E v)

variable [CompleteSpace E]

theorem field_smooth (he:IsSmoothChart I e)(u:E){p:M}(hp:p∈e.source):
    ContMDiffAt I I.tangent ∞ (fun q=>TotalSpace.mk' E q (field I e u q)) p:=by
  have hh:ContDiffAt ℝ ∞ (Function.const E u) (e p):=contDiffAt_const
  exact (contMDiffAt_vectorSpace_iff_contDiffAt.mpr hh).mpullback_vectorField_preimage
    (smoothAt I he hp) (deriv_invertible I e he hp) (by simp)

theorem field_mdifferentiable (he:IsSmoothChart I e)(u:E){p:M}(hp:p∈e.source):
    MDifferentiableAt I I.tangent (fun q=>TotalSpace.mk' E q (field I e u q)) p:=
  (field_smooth I e he u hp).mdifferentiableAt (by simp)

theorem field_bracket (he:IsSmoothChart I e)(v w:E){p:M}(hp:p∈e.source):
    VectorField.mlieBracket I (field I e v) (field I e w) p=0:=by
  let : IsManifold I (minSmoothness ℝ 2) M:=
    by simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance:IsManifold I 2 M)
  have nat:=VectorField.mpullback_mlieBracket (I:=I) (I':=IE) (f:=e)
    (V:=Function.const E v) (W:=Function.const E w)
    (constVector_mdifferentiable v _) (constVector_mdifferentiable w _)
    (smoothAt I he hp) (by simp)
  unfold field
  rw [←nat,constVector_bracket]
  change (mfderiv I IE e p).inverse 0=0
  exact map_zero _

omit [CompleteSpace E] [IsManifold I ∞ M] in
theorem push_field (he:IsSmoothChart I e)(u:E){p:M}(hp:p∈e.source):
    mfderiv I IE e p (field I e u p)=u:=
  (deriv_invertible I e he hp).self_apply_inverse u

omit [CompleteSpace E] [IsManifold I ∞ M] in
theorem field_inverse (he:IsSmoothChart I e){p:M}(hp:p∈e.source)(u:TangentSpace I p):
    field I e (mfderiv I IE e p u) p=u:=
  (deriv_invertible I e he hp).inverse_apply_self u

omit [CompleteSpace E] [IsManifold I ∞ M] in
/-- A genuine local derivative of a vector-valued field in this chart. -/
theorem rate (he:IsSmoothChart I e){p:M}(hp:p∈e.source)
    {Z:Type*}[NormedAddCommGroup Z][NormedSpace ℝ Z](f:M→Z)(u:E):
    mfderiv I 𝓘(ℝ,Z) f p (field I e u p)=
      fderiv ℝ (fun y=>f (e.symm y)) (e p) u:=by
  let F:=fun y=>f (e.symm y)
  have hE:MDifferentiableAt I IE e p:=(smoothAt I he hp).mdifferentiableAt (by simp)
  have hInv:MDifferentiableAt IE I e.symm (e p):=
    (smoothAt_symm I he (e.map_source hp)).mdifferentiableAt (by simp)
  have eq:F ∘ e=ᶠ[𝓝 p] f:=by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    exact congrArg f (e.left_inv hq)
  by_cases dF:DifferentiableAt ℝ F (e p)
  · have md:MDifferentiableAt IE 𝓘(ℝ,Z) F (e p):=dF.mdifferentiableAt
    have hEq:(mvfderiv I (F ∘ e) p) (field I e u p)=(mvfderiv I f p) (field I e u p):=by
      unfold mvfderiv
      rw [eq.mfderiv_eq (I:=I) (I':=𝓘(ℝ,Z))]
      rfl
    change (mvfderiv I f p) (field I e u p)=fderiv ℝ F (e p) u
    rw [←hEq,mvfderiv_comp p md hE,ContinuousLinearMap.comp_apply]
    rw [push_field I e he _ hp,mvfderiv_eq_fderiv]
    rfl
  · have nd:¬MDifferentiableAt I 𝓘(ℝ,Z) f p:=by
      intro df
      have df':MDifferentiableAt I 𝓘(ℝ,Z) f (e.symm (e p)):=(e.left_inv hp).symm ▸ df
      exact dF (df'.comp (e p) hInv).differentiableAt
    rw [mfderiv_zero_of_not_mdifferentiableAt nd,fderiv_zero_of_not_differentiableAt dF]
    rfl

end TruthMines.Results.KerrDeSitterUniqueness.NativeBoundarylessChart
