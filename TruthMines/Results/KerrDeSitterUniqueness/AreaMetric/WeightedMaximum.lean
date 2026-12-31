module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WeightedFieldEquations
public import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Tactic

/-! # The weighted Laplacian at an interior chart maximum

The one-dimensional test is used on actual affine lines in the orbit
plane. No sign condition on a formal Hessian is assumed. -/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

private theorem second_nonpos {f : ℝ→ℝ} {x : ℝ} (max : IsLocalMax f x)
    (hc : ContinuousAt f x) : deriv (deriv f) x≤0 := by
  by_contra! positive
  have min:=isLocalMin_of_deriv_deriv_pos positive max.deriv_eq_zero hc
  have same : f=ᶠ[𝓝 x] (fun _=>f x) := by
    filter_upwards [max,min] with t ht h't
    exact le_antisymm ht h't
  have H:=same.deriv.deriv_eq
  simp at H
  linarith

private theorem dd_nonpos_at_max {f : OrbitPlane→ℝ} {p : OrbitPlane}
    (h : ContDiffAt ℝ 2 f p) (max : IsLocalMax f p) (v : OrbitPlane) :
    directional v (directional v f) p≤0 := by
  let line : ℝ→OrbitPlane:=AffineMap.lineMap p (p+v)
  have at0 : line 0=p:=by simp [line]
  have dl(t:ℝ) : HasDerivAt line v t := by
    have h : HasDerivAt line ((p+v)-p) t:=AffineMap.hasDerivAt_lineMap
    simpa using h
  have hmax : IsLocalMax (f∘line) 0 :=
    (show IsLocalMax f (line 0) by rwa [at0]).comp_continuous (dl 0).continuousAt
  have hc : ContinuousAt f (line 0):=at0 ▸ h.continuousAt
  have germ : deriv (f∘line)=ᶠ[𝓝 0] directional v f ∘ line := by
    have ev := (dl 0).continuousAt.tendsto.eventually (show ∀ᶠ q in 𝓝 (line 0), ContDiffAt ℝ 2 f q by
      rw [at0]; exact h.eventually (by norm_num))
    filter_upwards [ev] with t dt
    exact ((dt.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (dl t)).deriv
  have Dh : DifferentiableAt ℝ (directional v f) (line 0) := by
    rw [at0]; exact (directional_contDiffAt (n:=1) v h).differentiableAt (by norm_num)
  have E := (Dh.hasFDerivAt.comp_hasDerivAt 0 (dl 0)).deriv
  have sign:=second_nonpos hmax (hc.comp (dl 0).continuousAt)
  rw [germ.deriv_eq,E,at0] at sign
  exact sign

theorem drift_nonpos_at_localMax (μ : ℝ) (ρ : OrbitPlane→ℝ) {f : OrbitPlane→ℝ}
    {p : OrbitPlane} (h : ContDiffAt ℝ 2 f p) (max : IsLocalMax f p) :
    drift μ ρ f p≤0 := by
  have hg (v:OrbitPlane) : directional v f p=0:=by simp [directional,max.fderiv_eq_zero]
  have x:=dd_nonpos_at_max h max (directions 0)
  have y:=dd_nonpos_at_max h max (directions 1)
  unfold drift conformalLaplacian conformalDot dxConformal dyConformal
  rw [hg,hg]
  simpa using add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (μ⁻¹)) x) y

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
