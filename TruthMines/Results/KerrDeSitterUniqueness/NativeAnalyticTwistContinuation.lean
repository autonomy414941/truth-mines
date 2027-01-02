/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTwistNoncriticalOrbit
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WeightedCalculus
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic

/-! # Analytic propagation of the actual harmonic twist coordinate

For an analytic noncritical scalar Y the genuine coefficient
-ΔY/|∇Y|² is analytic. A single smooth twist coordinate G with
nonzero derivative is available on its entire range from a split
tube. Analytic inversion on a transverse affine line shows that
G''/G' is analytic on that range; the identity principle then makes
G(Y) harmonic throughout the connected interior. No analyticity
of an arbitrary smooth parametrization of a leaf is assumed.

The analytic regularity of the nonlinear Einstein system and the
construction of the split tube are independent inputs, not asserted
by this propagation result.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

namespace TruthMines.Results.KerrDeSitterUniqueness.Comparison

/-- Analytic descent along a genuine scalar submersion, via slicing in
a direction with a nonzero Fréchet derivative and the analytic inverse
function theorem in that scalar direction. -/
theorem analytic_scalar_descend {Y A:OrbitPlane→ℝ}{g:ℝ→ℝ}{p v:OrbitPlane}
    (hY:AnalyticAt ℝ Y p)(hA:AnalyticAt ℝ A p)
    (hv:directional v Y p≠0)(h:A=ᶠ[𝓝 p] g∘Y):
    AnalyticAt ℝ g (Y p):=by
  let line:=fun s:ℝ=>p+s•v
  have l0:line 0=p:=by simp [line]
  have la:AnalyticAt ℝ line 0:=
    analyticAt_const.add ((ContinuousLinearMap.toSpanSingleton ℝ v).analyticAt 0)
  have ya:AnalyticAt ℝ (Y∘line) 0:=hY.comp_of_eq la l0
  have aa:AnalyticAt ℝ (A∘line) 0:=hA.comp_of_eq la l0
  have ld:HasDerivAt line v 0:=by simpa [line] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
  have yd:HasDerivAt (Y∘line) (directional v Y p) 0:=by
    have H:HasFDerivAt Y (fderiv ℝ Y p) (line 0):=by rw [l0];exact hY.differentiableAt.hasFDerivAt
    exact H.comp_hasDerivAt 0 ld
  have hd:deriv (Y∘line) 0≠0:=by rw [yd.deriv];exact hv
  have eq:A∘line=ᶠ[𝓝 0] g∘(Y∘line):=
    h.comp_tendsto (l0 ▸ ld.continuousAt.tendsto)
  have H:AnalyticAt ℝ (g∘(Y∘line)) 0:=aa.congr eq
  simpa [Function.comp_apply,l0] using (analyticAt_comp_iff_of_deriv_ne_zero ya hd).mp H

private theorem analytic_direction {f:OrbitPlane→ℝ}{p:OrbitPlane}(h:AnalyticAt ℝ f p)(v:OrbitPlane):
    AnalyticAt ℝ (directional v f) p:=
  ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt (fderiv ℝ f p)).comp h.fderiv

theorem analytic_conformalLap {f:OrbitPlane→ℝ}{p:OrbitPlane}(h:AnalyticAt ℝ f p)(μ:ℝ):
    AnalyticAt ℝ (conformalLaplacian μ f) p:=by
  unfold conformalLaplacian dxConformal dyConformal
  exact ((analyticAt_const.mul (analytic_direction (analytic_direction h _) _))).add
    (analytic_direction (analytic_direction h _) _)

theorem analytic_conformalDot {f:OrbitPlane→ℝ}{p:OrbitPlane}(h:AnalyticAt ℝ f p)(μ:ℝ):
    AnalyticAt ℝ (conformalDot μ f f) p:=by
  unfold conformalDot dxConformal dyConformal
  exact (analyticAt_const.mul ((analytic_direction h _).mul (analytic_direction h _))).add
    ((analytic_direction h _).mul (analytic_direction h _))

theorem conformalDot_positive_of_noncritical {μ:ℝ}(hm:μ≠0){Y:OrbitPlane→ℝ}{p:OrbitPlane}
    (hn:¬(orbD 0 Y p=0∧orbD 1 Y p=0)):0<conformalDot μ Y Y p:=by
  unfold conformalDot dxConformal dyConformal
  change 0<μ⁻¹^2*(orbD 0 Y p*orbD 0 Y p)+orbD 1 Y p*orbD 1 Y p
  by_cases h:orbD 0 Y p=0
  · have h':orbD 1 Y p≠0:=fun h'=>hn ⟨h,h'⟩
    simp [h,mul_self_pos.mpr h']
  · exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_ne_zero (inv_ne_zero hm)) (mul_self_pos.mpr h))
      (mul_self_nonneg _)

def harmonicTwistRatio (μ:ℝ)(Y:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  -conformalLaplacian μ Y p/conformalDot μ Y Y p

private theorem lap_twist_chain (μ:ℝ){Y:OrbitPlane→ℝ}{G:ℝ→ℝ}{p:OrbitPlane}
    (hY:ContDiffAt ℝ 2 Y p)(hG:ContDiffAt ℝ 2 G (Y p)):
    conformalLaplacian μ (G∘Y) p=
      deriv (deriv G) (Y p)*conformalDot μ Y Y p+
        deriv G (Y p)*conformalLaplacian μ Y p:=by
  have D:∀ᶠ t in 𝓝 (Y p),HasDerivAt G (deriv G t) t:=
    (hG.eventually (by norm_num)).mono fun t ht=>(ht.differentiableAt (by norm_num)).hasDerivAt
  have d:HasDerivAt (deriv G) (deriv (deriv G) (Y p)) (Y p):=
    ((hG.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt
  exact lap_chain μ hY D d

/-- The entire split tube (one common G, covering the whole scalar
range) propagates harmonicity to the connected true interior. -/
theorem analytic_native_twist_harmonic_global {μ:ℝ}(hm:μ≠0)
    {Y:OrbitPlane→ℝ}{G:ℝ→ℝ}
    (hY:AnalyticOnNhd ℝ Y Exterior)
    (hn:∀p∈Exterior,¬(orbD 0 Y p=0∧orbD 1 Y p=0))
    (hG:∀t∈Y '' Exterior,ContDiffAt ℝ 2 G t)
    (hGn:∀t∈Y '' Exterior,deriv G t≠0)
    (tube:∀t∈Y '' Exterior,∃p∈Exterior,Y p=t∧
      (∀ᶠ q in 𝓝 p,conformalLaplacian μ (G∘Y) q=0)):
    ∀p∈Exterior,conformalLaplacian μ (G∘Y) p=0:=by
  let g:=fun t=>deriv (deriv G) t/deriv G t
  let A:=harmonicTwistRatio μ Y
  have Oo:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have Op:IsPreconnected Exterior:=((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected
  have D(t:OrbitPlane)(ht:t∈Exterior):0<conformalDot μ Y Y t:=
    conformalDot_positive_of_noncritical hm (hn t ht)
  have Aa:AnalyticOnNhd ℝ A Exterior:=fun p hp=>
    ((analytic_conformalLap (hY p hp) μ).neg).div (analytic_conformalDot (hY p hp) μ) (D p hp).ne'
  have chain(p:OrbitPlane)(hp:p∈Exterior):conformalLaplacian μ (G∘Y) p=
      deriv (deriv G) (Y p)*conformalDot μ Y Y p+deriv G (Y p)*conformalLaplacian μ Y p:=
    lap_twist_chain μ ((hY p hp).contDiffAt) (hG _ ⟨p,hp,rfl⟩)
  have equ(p:OrbitPlane)(hp:p∈Exterior)
      (hp':∀ᶠ q in 𝓝 p,conformalLaplacian μ (G∘Y) q=0):A=ᶠ[𝓝 p] g∘Y:=by
    filter_upwards [Oo.mem_nhds hp,hp'] with q hq h
    rw [chain q hq] at h
    change -conformalLaplacian μ Y q/conformalDot μ Y Y q=
      deriv (deriv G) (Y q)/deriv G (Y q)
    apply (div_eq_div_iff (D q hq).ne' (hGn _ ⟨q,hq,rfl⟩)).mpr
    linarith
  have ga:AnalyticOnNhd ℝ g (Y '' Exterior):=by
    intro t ht
    obtain ⟨p,hp,eq,ev⟩:=tube t ht
    rw [←eq]
    by_cases h:orbD 0 Y p=0
    · have h':orbD 1 Y p≠0:=fun h'=>hn p hp ⟨h,h'⟩
      exact analytic_scalar_descend (hY p hp) (Aa p hp) (v:=planarBasis 1) h' (equ p hp ev)
    · exact analytic_scalar_descend (hY p hp) (Aa p hp) (v:=planarBasis 0) h (equ p hp ev)
  have gaY:AnalyticOnNhd ℝ (g∘Y) Exterior:=fun p hp=>(ga _ ⟨p,hp,rfl⟩).comp (hY p hp)
  have p₀:(Real.pi/2,Real.pi/2)∈Exterior:=⟨⟨by positivity,by linarith [Real.pi_pos]⟩,
    ⟨by positivity,by linarith [Real.pi_pos]⟩⟩
  obtain ⟨p,hp,_,ev⟩:=tube _ ⟨_,p₀,rfl⟩
  have eq:=Aa.eqOn_of_preconnected_of_eventuallyEq gaY Op hp (equ p hp ev)
  intro q hq
  have H:=eq hq
  change -conformalLaplacian μ Y q/conformalDot μ Y Y q=
    deriv (deriv G) (Y q)/deriv G (Y q) at H
  have H':= (div_eq_div_iff (D q hq).ne' (hGn _ ⟨q,hq,rfl⟩)).mp H
  rw [chain q hq]
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.Comparison
