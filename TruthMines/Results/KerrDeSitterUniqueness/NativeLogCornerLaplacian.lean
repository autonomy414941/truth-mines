/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerGeometry
import Mathlib.Tactic

/-! # Actual conformal Laplacian of the logarithmic corner pullback

The derivative-of-coefficient terms cancel in the sum of the two
second derivatives. No independent transformed PDE is assumed.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem corner_orbD_mul {f g:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:DifferentiableAt ℝ f z)(hg:DifferentiableAt ℝ g z)(i:Fin 2):
    orbD i (fun w=>f w*g w) z=orbD i f z*g z+f z*orbD i g z:=
  directional_mul_real _ hf hg

private theorem corner_orbD_scale {f:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:DifferentiableAt ℝ f z)(c:ℝ)(i:Fin 2):
    orbD i (fun w=>c*f w) z=c*orbD i f z:=by
  rw [corner_orbD_mul (differentiableAt_const c) hf]
  have H:orbD i (fun _:OrbitPlane=>c) z=0:=by simp [orbD]
  rw [H,zero_mul,zero_add]

private theorem corner_orbD_germ {f g:OrbitPlane→ℝ}{z:OrbitPlane}
    (H:f=ᶠ[𝓝 z]g)(i:Fin 2):orbD i f z=orbD i g z:=directional_congr _ H

private theorem corner_orbD_linear {f g:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:DifferentiableAt ℝ f z)(hg:DifferentiableAt ℝ g z)(c e:ℝ)(i:Fin 2):
    orbD i (fun w=>c*f w+e*g w) z=c*orbD i f z+e*orbD i g z:=by
  rw [orbD_add_at (hf.const_mul c) (hg.const_mul e),corner_orbD_scale hf,corner_orbD_scale hg]

theorem logCornerPull_laplacian (μ r0:ℝ)(left north:Bool){f:OrbitPlane→ℝ}{z:OrbitPlane}
    (hf:ContDiffAt ℝ ∞ f (logCornerMap μ left north r0 z)):
    conformalLaplacian 1 (f∘logCornerMap μ left north r0) z=
      (logCornerRadius r0 z)^2*conformalLaplacian μ f (logCornerMap μ left north r0 z):=by
  let m:=logCornerMap μ left north r0
  let X:=logCornerX r0
  let Y:=logCornerY r0
  let sx:=logCornerSign left
  let sy:=logCornerSign north
  let a:=d μ 0 f∘m
  let b:=d μ 1 f∘m
  have ms:=logCornerMap_smooth μ left north r0
  have Xs:=logCornerX_smooth r0
  have Ys:=logCornerY_smooth r0
  have as:ContDiffAt ℝ ∞ a z:=(d_smoothAt μ 0 hf).comp z ms.contDiffAt
  have bs:ContDiffAt ℝ ∞ b z:=(d_smoothAt μ 1 hf).comp z ms.contDiffAt
  have ev:∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f (m w):=
    ms.continuous.continuousAt.tendsto.eventually
      (((hf.of_le (by simp:(1:ℕ∞ω)≤∞)).eventually (by norm_num)).mono fun _ h=>h.differentiableAt (by norm_num))
  have H0:orbD 0 (f∘m)=ᶠ[𝓝 z] fun w=>-sx*(X w*a w)+(-sy)*(Y w*b w):=by
    filter_upwards [ev] with w hw
    have H:=(logCornerPull_gradient μ r0 left north hw).1
    change orbD 0 (f∘m) w= -(sx*X w)*a w-(sy*Y w)*b w at H
    rw [H]
    ring
  have H1:orbD 1 (f∘m)=ᶠ[𝓝 z] fun w=>-sx*(Y w*a w)+sy*(X w*b w):=by
    filter_upwards [ev] with w hw
    have H:=(logCornerPull_gradient μ r0 left north hw).2
    change orbD 1 (f∘m) w= -(sx*Y w)*a w+sy*X w*b w at H
    rw [H]
    ring
  have X0:orbD 0 X z= -X z:=(logCornerX_derivatives r0 z).1
  have X1:orbD 1 X z= -Y z:=(logCornerX_derivatives r0 z).2
  have Y0:orbD 0 Y z= -Y z:=(logCornerY_derivatives r0 z).1
  have Y1:orbD 1 Y z=X z:=(logCornerY_derivatives r0 z).2
  have D0:orbD 0 (orbD 0 (f∘m)) z=
      -sx*((-X z)*a z+X z*orbD 0 a z)+(-sy)*((-Y z)*b z+Y z*orbD 0 b z):=by
    rw [corner_orbD_germ H0 0,corner_orbD_linear
      ((Xs.contDiffAt.mul as).differentiableAt (by simp))
      ((Ys.contDiffAt.mul bs).differentiableAt (by simp)),
      corner_orbD_mul (Xs.differentiable (by simp) z) (as.differentiableAt (by simp)),
      corner_orbD_mul (Ys.differentiable (by simp) z) (bs.differentiableAt (by simp)),X0,Y0]
  have D1:orbD 1 (orbD 1 (f∘m)) z=
      -sx*(X z*a z+Y z*orbD 1 a z)+sy*((-Y z)*b z+X z*orbD 1 b z):=by
    rw [corner_orbD_germ H1 1,corner_orbD_linear
      ((Ys.contDiffAt.mul as).differentiableAt (by simp))
      ((Xs.contDiffAt.mul bs).differentiableAt (by simp)),
      corner_orbD_mul (Ys.differentiable (by simp) z) (as.differentiableAt (by simp)),
      corner_orbD_mul (Xs.differentiable (by simp) z) (bs.differentiableAt (by simp)),Y1,X1]
  obtain ⟨a0,a1⟩:=logCornerPull_gradient μ r0 left north
    ((d_smoothAt μ 0 hf).differentiableAt (by simp))
  obtain ⟨b0,b1⟩:=logCornerPull_gradient μ r0 left north
    ((d_smoothAt μ 1 hf).differentiableAt (by simp))
  change orbD 0 a z= -(sx*X z)*d μ 0 (d μ 0 f) (m z)-(sy*Y z)*d μ 1 (d μ 0 f) (m z) at a0
  change orbD 1 a z= -(sx*Y z)*d μ 0 (d μ 0 f) (m z)+sy*X z*d μ 1 (d μ 0 f) (m z) at a1
  change orbD 0 b z= -(sx*X z)*d μ 0 (d μ 1 f) (m z)-(sy*Y z)*d μ 1 (d μ 1 f) (m z) at b0
  change orbD 1 b z= -(sx*Y z)*d μ 0 (d μ 1 f) (m z)+sy*X z*d μ 1 (d μ 1 f) (m z) at b1
  rw [laplacian_eq_dsum μ hf]
  change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 (f∘m)) z+orbD 1 (orbD 1 (f∘m)) z=_
  rw [D0,D1,a0,a1,b0,b1]
  simp only [Fin.sum_univ_two,inv_one,one_pow,one_mul]
  have sx2:sx^2=1:=logCornerSign_sq left
  have sy2:sy^2=1:=logCornerSign_sq north
  have xy:X z^2+Y z^2=(logCornerRadius r0 z)^2:=logCornerRadius_sq r0 z
  calc _=(X z^2+Y z^2)*(sx^2*d μ 0 (d μ 0 f) (m z)+sy^2*d μ 1 (d μ 1 f) (m z)):=by ring
       _=_:=by rw [sx2,sy2,xy,one_mul,one_mul]

theorem logCorner_logRadius_eq {r0:ℝ}(hr:0<r0)(z:OrbitPlane):
    Real.log (logCornerRadius r0 z)=Real.log r0-z.1:=by
  rw [logCornerRadius,Real.log_mul hr.ne' (Real.exp_ne_zero _),Real.log_exp]
  ring

theorem logCorner_logRadius_smooth {r0:ℝ}(hr:0<r0):
    ContDiff ℝ ∞ (fun z=>Real.log (logCornerRadius r0 z)):=
  (logCornerRadius_smooth r0).log (fun z=>(logCornerRadius_pos hr z).ne')

theorem logCorner_logRadius_laplacian {r0:ℝ}(hr:0<r0)(z:OrbitPlane):
    conformalLaplacian 1 (fun w=>Real.log (logCornerRadius r0 w)) z=0:=by
  rw [show (fun w=>Real.log (logCornerRadius r0 w))=(fun w:OrbitPlane=>Real.log r0-w.1) from
    funext (logCorner_logRadius_eq hr)]
  have H0:orbD 0 (fun w:OrbitPlane=>Real.log r0-w.1)=(fun _=> -1):=by
    funext w
    have D:HasDerivAt (fun t=>Real.log r0-t) (-1) w.1:=by
      convert (hasDerivAt_const w.1 (Real.log r0)).sub (hasDerivAt_id w.1) using 1
      · rfl
      · norm_num
    exact (sliceX_hasDeriv (contDiff_const.sub contDiff_fst) w.1 w.2).unique D
  have H1:orbD 1 (fun w:OrbitPlane=>Real.log r0-w.1)=(fun _=>0):=by
    funext w
    exact (sliceY_hasDeriv (contDiff_const.sub contDiff_fst) w.1 w.2).unique (hasDerivAt_const w.2 (Real.log r0-w.1))
  change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 _) z+orbD 1 (orbD 1 _) z=0
  rw [H0,H1]
  simp [orbD]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
