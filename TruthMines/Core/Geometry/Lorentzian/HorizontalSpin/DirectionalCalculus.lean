/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.HorizontalSpin.FramedConnection
public import TruthMines.Core.Geometry.Lorentzian.AtlasReference
import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.NormalMetricChart
import TruthMines.Core.Geometry.Lorentzian.ConnectionRegularity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Tactic.Ring

/-! Directional calculus for real spinor components on a genuine smooth
manifold. The derivative is the native manifold derivative; the commutator
formula is obtained by transporting the true Lie bracket in a chart. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace TruthMines.Core.Geometry.Lorentzian.HorizontalSpin

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Directional derivative of a component-valued function. -/
def dir (X : Field) (f : M → Z) (p : M) : Z := mvfderiv I₀ f p (X p)

theorem dir_smooth (X : Field) (hX : CMDiff ∞ (T% X))
    (f : M → Z) (hf : ContMDiff I₀ 𝓘(ℝ,Z) ∞ f) :
    ContMDiff I₀ 𝓘(ℝ,Z) ∞ (dir X f) := by
  let sec : M → TangentBundle I₀ M := fun q => TotalSpace.mk' E q (X q)
  have ht : ContMDiff I₀ (𝓘(ℝ,Z)).tangent ∞ ((tangentMap I₀ 𝓘(ℝ,Z) f) ∘ sec) :=
    (hf.contMDiff_tangentMap (by simp)).comp hX
  exact (contMDiff_snd_tangentBundle_modelSpace (n := ∞) Z 𝓘(ℝ,Z)).comp ht

theorem dir_chart (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) {p : M} (hp : p ∈ c.source)
    (X : Field) (f : M → Z) :
    dir X f p = fderiv ℝ (fun y => f (c.symm y)) (c p)
      (AtlasConnection.coordinateVelocity c X p) := by
  let u := AtlasConnection.coordinateVelocity c X p
  have hv : AtlasChart.field c u p = X p :=
    (AtlasChart.deriv_invertible c hc hp).inverse_apply_self _
  rw [dir, ← hv]
  exact AtlasChart.rate c hc hp f u

theorem smooth_comp_chart (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) {p : M} (hp : p ∈ c.source)
    (f : M → Z) (hf : ContMDiff I₀ 𝓘(ℝ,Z) ∞ f) :
    ContDiffAt ℝ ∞ (fun y => f (c.symm y)) (c p) := by
  have hs := contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hp)
  exact ((hf.contMDiffAt (x := c.symm (c p))).comp (c p) hs).contDiffAt

theorem dir_add (X : Field) (f h : M → Z)
    (hf : ContMDiff I₀ 𝓘(ℝ,Z) ∞ f) (hh : ContMDiff I₀ 𝓘(ℝ,Z) ∞ h) (p : M) :
    dir X (fun q => f q + h q) p = dir X f p + dir X h p := by
  rw [dir,dir,dir,mvfderiv_fun_add ((hf p).mdifferentiableAt (by simp))
    ((hh p).mdifferentiableAt (by simp)), ContinuousLinearMap.add_apply]

theorem dir_sub (X : Field) (f h : M → Z)
    (hf : ContMDiff I₀ 𝓘(ℝ,Z) ∞ f) (hh : ContMDiff I₀ 𝓘(ℝ,Z) ∞ h) (p : M) :
    dir X (fun q => f q - h q) p = dir X f p - dir X h p := by
  rw [dir,dir,dir,mvfderiv_fun_sub ((hf p).mdifferentiableAt (by simp))
    ((hh p).mdifferentiableAt (by simp)), ContinuousLinearMap.sub_apply]

theorem dir_smul (X : Field) (a : M → ℝ) (f : M → Z)
    (ha : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ a) (hf : ContMDiff I₀ 𝓘(ℝ,Z) ∞ f) (p : M) :
    dir X (fun q => a q • f q) p = a p • dir X f p + dir X a p • f p := by
  rw [dir,dir,dir,mvfderiv_fun_smul ((ha p).mdifferentiableAt (by simp))
    ((hf p).mdifferentiableAt (by simp))]
  simp

theorem dir_const (X : Field) (z : Z) (p : M) : dir X (fun _ => z) p = 0 := by
  simp [dir,mvfderiv_const]

theorem dir_exp (X : Field) (u : M → ℝ) (hu : ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ u) (p : M) :
    dir X (fun q => Real.exp (u q)) p = Real.exp (u p) * dir X u p := by
  let c := chartAt E p
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp := mem_chart_source E p
  rw [dir_chart c hc hp,dir_chart c hc hp]
  rw [((smooth_comp_chart c hc hp u hu).differentiableAt (by simp)).hasFDerivAt.exp.fderiv]
  simp [c.left_inv hp]

/-- Product rule for the real quaternion algebra (the factors are ordered). -/
theorem dir_mul (X : Field) (f h : M → Spinor)
    (hf : ContMDiff I₀ 𝓘(ℝ,Spinor) ∞ f) (hh : ContMDiff I₀ 𝓘(ℝ,Spinor) ∞ h) (p : M) :
    dir X (fun q => f q * h q) p = f p * dir X h p + dir X f p * h p := by
  let c := chartAt E p
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp := mem_chart_source E p
  rw [dir_chart c hc hp, dir_chart c hc hp, dir_chart c hc hp]
  rw [fderiv_fun_mul' ((smooth_comp_chart c hc hp f hf).differentiableAt (by simp))
    ((smooth_comp_chart c hc hp h hh).differentiableAt (by simp))]
  simp [c.left_inv hp]

theorem dir_inner (X : Field) (f h : M → Spinor)
    (hf : ContMDiff I₀ 𝓘(ℝ,Spinor) ∞ f) (hh : ContMDiff I₀ 𝓘(ℝ,Spinor) ∞ h) (p : M) :
    dir X (fun q => ⟪f q,h q⟫) p =
      ⟪dir X f p,h p⟫ + ⟪f p,dir X h p⟫ := by
  let c := chartAt E p
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp := mem_chart_source E p
  rw [dir_chart c hc hp, dir_chart c hc hp, dir_chart c hc hp]
  rw [fderiv_inner_apply ℝ ((smooth_comp_chart c hc hp f hf).differentiableAt (by simp))
    ((smooth_comp_chart c hc hp h hh).differentiableAt (by simp))]
  simp [c.left_inv hp,add_comm]

private theorem pullback_chart (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M) (X : Field) {y : E} (hy : y ∈ c.target) :
    VectorField.mpullback I₀ I₀ c.symm X y = AtlasConnection.coordinateVelocity c X (c.symm y) := by
  have he : mfderiv I₀ I₀ c.symm y = (mfderiv I₀ I₀ c (c.symm y)).inverse :=
    ContinuousLinearMap.ext fun u => (AtlasChart.field_eq_inverse_derivative c hc hy u).symm
  unfold VectorField.mpullback AtlasConnection.coordinateVelocity mvfderiv
  rw [he, (AtlasChart.deriv_invertible c hc (c.map_target hy)).inverse_inverse]
  rfl

/-- The commutator of two differentiations is differentiation along the
genuine manifold bracket. This holds for quaternion-valued functions as
well as scalar components. -/
theorem dir_commutator (X Y : Field) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (f : M → Z) (hf : ContMDiff I₀ 𝓘(ℝ,Z) ∞ f) (p : M) :
    dir X (dir Y f) p - dir Y (dir X f) p = dir (VectorField.mlieBracket I₀ X Y) f p := by
  let c := chartAt E p
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp := mem_chart_source E p
  have hy := c.map_source hp
  let F : E → Z := fun y => f (c.symm y)
  let X' : E → E := VectorField.mpullback I₀ I₀ c.symm X
  let Y' : E → E := VectorField.mpullback I₀ I₀ c.symm Y
  have bx : X' (c p) = AtlasConnection.coordinateVelocity c X p := by
    simpa [X',c.left_inv hp] using pullback_chart c hc X hy
  have by' : Y' (c p) = AtlasConnection.coordinateVelocity c Y p := by
    simpa [Y',c.left_inv hp] using pullback_chart c hc Y hy
  have hF : ContDiffAt ℝ ∞ F (c p) := smooth_comp_chart c hc hp f hf
  have ds (V : Field) (hV : CMDiff ∞ (T% V)) :
      DifferentiableAt ℝ (VectorField.mpullback I₀ I₀ c.symm V : E → E) (c p) := by
    have eq : (VectorField.mpullback I₀ I₀ c.symm V : E → E) =ᶠ[𝓝 (c p)]
        fun y => AtlasConnection.coordinateVelocity c V (c.symm y) :=
      Filter.eventually_of_mem (c.open_target.mem_nhds hy) fun y hy' => pullback_chart c hc V hy'
    have hvel := AtlasConnection.coordinateVelocity_smooth c hc (c.map_target hy) V (hV _)
    have hv := (hvel.comp (c p) (contMDiffAt_symm_of_mem_maximalAtlas hc hy)).contDiffAt
    exact (hv.differentiableAt (by simp)).congr_of_eventuallyEq eq
  let : IsManifold I₀ (minSmoothness ℝ 2) M := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (inferInstance : IsManifold I₀ 2 M)
  have br := VectorField.mpullback_mlieBracket (I := I₀) (I' := I₀) (f := (c.symm : E → M))
    (V := X) (W := Y)
    ((hX (c.symm (c p))).mdifferentiableAt (by simp))
    ((hY (c.symm (c p))).mdifferentiableAt (by simp))
    (contMDiffAt_symm_of_mem_maximalAtlas hc hy) (by simp [minSmoothness_of_isRCLikeNormedField])
  have br' : AtlasConnection.coordinateVelocity c (VectorField.mlieBracket I₀ X Y) p =
      VectorField.lieBracket ℝ X' Y' (c p) := by
    rw [pullback_chart c hc _ hy,c.left_inv hp] at br
    simpa only [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin,
      VectorField.lieBracketWithin_univ,X',Y'] using br
  have eq (V : Field) : (fun y => dir V f (c.symm y)) =ᶠ[𝓝 (c p)]
      fun y => fderiv ℝ F y (VectorField.mpullback I₀ I₀ c.symm V y) := by
    filter_upwards [c.open_target.mem_nhds hy] with y hy'
    rw [dir_chart c hc (c.map_target hy'), c.right_inv hy', pullback_chart c hc V hy']
  rw [dir_chart c hc hp X (dir Y f), dir_chart c hc hp Y (dir X f),
    dir_chart c hc hp (VectorField.mlieBracket I₀ X Y) f,
    (eq Y).fderiv_eq,(eq X).fderiv_eq,← bx,← by',br']
  exact (VectorField.fderiv_apply_lieBracket hF (by simp [minSmoothness_of_isRCLikeNormedField])
    (ds Y hY) (ds X hX)).symm

end TruthMines.Core.Geometry.Lorentzian.HorizontalSpin
end
