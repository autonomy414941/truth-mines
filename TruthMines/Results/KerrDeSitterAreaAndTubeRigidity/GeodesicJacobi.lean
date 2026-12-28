module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.HorizonJacobi
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # The kinetic index form on an actual smooth geodesic family

Here `s` is the interpolation variable and `x` is one spatial
coordinate. The Jacobi ODE is *derived* by differentiating the nonlinear
geodesic equation and interchanging the true mixed derivatives.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian

theorem slice_time {f : ℝ×ℝ→ℝ} {s x : ℝ} (hf : DifferentiableAt ℝ f (s,x)) :
    HasDerivAt (fun y => f (y,x)) (dxConformal f (s,x)) s := by
  exact hf.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))

theorem slice_space {f : ℝ×ℝ→ℝ} {s x : ℝ} (hf : DifferentiableAt ℝ f (s,x)) :
    HasDerivAt (fun y => f (s,y)) (dyConformal f (s,x)) x := by
  exact hf.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x s).prodMk (hasDerivAt_id x))

private theorem time_time_space {O : Set (ℝ×ℝ)} (ho : IsOpen O) {f : ℝ×ℝ→ℝ}
    (hf : ContDiffOn ℝ 3 f O) {b : ℝ×ℝ} (hb : b∈O) :
    dxConformal (dxConformal (dyConformal f)) b=dyConformal (dxConformal (dxConformal f)) b := by
  calc
    _ = dxConformal (dyConformal (dxConformal f)) b :=
      dir_comm3_inner ho hf hb (directions 0) (directions 0) (directions 1)
    _ = _ := dir_comm3_outer (hf.contDiffAt (ho.mem_nhds hb)) (directions 0) (directions 1) (directions 0)

theorem geodesic_spatial_jacobi {O : Set (ℝ×ℝ)} (ho : IsOpen O) {u Y : ℝ×ℝ→ℝ}
    (hu : ContDiffOn ℝ 3 u O) (hY : ContDiffOn ℝ 3 Y O)
    (eu : ∀ b∈O, dxConformal (dxConformal u) b =
      -Real.exp (-2*u b)*(dxConformal Y b)^2)
    (eY : ∀ b∈O, dxConformal (dxConformal Y) b =
      2*(dxConformal u b*dxConformal Y b)) {s x : ℝ} (hb : (s,x)∈O) :
    let b:=(s,x)
    dxConformal (dxConformal (dyConformal u)) b =
      2*Real.exp (-2*u b)*(dyConformal u b*(dxConformal Y b)^2-
        dxConformal Y b*dxConformal (dyConformal Y) b) ∧
    dxConformal (dxConformal (dyConformal Y)) b =
      2*(dxConformal (dyConformal u) b*dxConformal Y b+
        dxConformal u b*dxConformal (dyConformal Y) b) := by
  dsimp only
  let b:=(s,x)
  have U : ContDiffAt ℝ 3 u b := hu.contDiffAt (ho.mem_nhds hb)
  have Y₁ : ContDiffAt ℝ 3 Y b := hY.contDiffAt (ho.mem_nhds hb)
  have first {g : ℝ×ℝ→ℝ} (h : ContDiffAt ℝ 3 g b) : ContDiffAt ℝ 2 (dxConformal g) b :=
    directional_contDiffAt (n:=2) (directions 0) h
  have second {g : ℝ×ℝ→ℝ} (h : ContDiffAt ℝ 3 g b) : DifferentiableAt ℝ (dxConformal (dxConformal g)) b :=
    (directional_contDiffAt (n:=1) (directions 0) (first h)).differentiableAt (by norm_num)
  have dxdy {g : ℝ×ℝ→ℝ} (h : ContDiffAt ℝ 3 g b) :
      dyConformal (dxConformal g) b=dxConformal (dyConformal g) b :=
    dir_comm2 (h.of_le (by norm_num)) (directions 1) (directions 0)
  have visit : ∀ᶠ y in 𝓝 x, (s,y)∈O :=
    (continuous_const.prodMk continuous_id).continuousAt (ho.mem_nhds hb)
  have us := slice_space (U.differentiableAt (by norm_num))
  have ps := slice_space ((first U).differentiableAt (by norm_num))
  have qs := slice_space ((first Y₁).differentiableAt (by norm_num))
  have de := (((us.const_mul (-2)).exp).neg.mul (qs.pow 2))
  have df := (ps.mul qs).const_mul (2:ℝ)
  have ju : (fun y => dxConformal (dxConformal u) (s,y)) =ᶠ[𝓝 x]
       (fun y => -Real.exp (-2*u (s,y))*(dxConformal Y (s,y))^2) :=
    visit.mono (fun y h => eu (s,y) h)
  have jy : (fun y => dxConformal (dxConformal Y) (s,y)) =ᶠ[𝓝 x]
       (fun y => 2*(dxConformal u (s,y)*dxConformal Y (s,y))) :=
    visit.mono (fun y h => eY (s,y) h)
  rw [time_time_space ho hu hb,time_time_space ho hY hb]
  constructor
  · rw [←(slice_space (second U)).deriv,ju.deriv_eq,show deriv (fun y => -Real.exp (-2*u (s,y))*(dxConformal Y (s,y))^2) x = _ from de.deriv]
    change -(Real.exp (-2*u b)*(-2*dyConformal u b))*(dxConformal Y b)^2+
      -Real.exp (-2*u b)*(2*(dxConformal Y b)^(2-1)*dyConformal (dxConformal Y) b)=_
    rw [dxdy Y₁]; ring
  · rw [←(slice_space (second Y₁)).deriv,jy.deriv_eq,show deriv (fun y => 2*(dxConformal u (s,y)*dxConformal Y (s,y))) x = _ from df.deriv]
    change 2*(dyConformal (dxConformal u) b*dxConformal Y b+
      dxConformal u b*dyConformal (dxConformal Y) b)=_
    rw [dxdy U,dxdy Y₁]

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Routhian
