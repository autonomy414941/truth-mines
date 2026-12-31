/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! The two vanishing axial jets of an actual twist difference
imply its quotient by the squared signed sine extends continuously
by zero. This is ordinary Taylor's theorem, including both axes. -/
@[expose] public noncomputable section
open Real Filter Set Asymptotics
open scoped Topology ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison

theorem zero_jet_sine_quotient {f:ℝ→ℝ}{a:ℝ}(hf:ContDiff ℝ 2 f)
    (h0:f a=0)(h1:deriv f a=0)(h2:deriv (deriv f) a=0)
    (hs:sin a=0)(hc:cos a≠0):
    ContinuousAt (fun y=>f y/(sin y)^2) a:=by
  have E:=taylor_isLittleO_univ (x₀:=a) (n:=2) hf
  have tzero(y:ℝ):taylorWithinEval f 2 univ a y=0:=by
    rw [show (2:ℕ)=1+1 by decide,taylorWithinEval_succ,
      show (1:ℕ)=0+1 by decide,taylorWithinEval_succ,taylor_within_zero_eval]
    simp [iteratedDerivWithin_univ,iteratedDeriv_succ',h0,h1,h2]
  have ez:f=o[𝓝 a] fun y=>(y-a)^2:=by simpa only [tzero,sub_zero] using E
  have hft:Tendsto (fun y=>f y/(y-a)^2) (𝓝 a) (𝓝 0):=
    (isLittleO_iff_tendsto (fun y hy=>by
      have e:y-a=0:=by by_contra h; exact (pow_ne_zero 2 h) hy
      rwa [sub_eq_zero.mp e])).mp ez
  have hst:Tendsto (fun y=>sin y/(y-a)) (𝓝[≠] a) (𝓝 (cos a)):=by
    have E:HasDerivAt sin (cos a) a:=hasDerivAt_sin a
    convert E.tendsto_slope using 1
    ext y
    simp [slope_def_field,hs]
  have hq: Tendsto (fun y=>f y/(sin y)^2) (𝓝[≠] a) (𝓝 0):=by
    have b:= (hft.mono_left nhdsWithin_le_nhds).div (hst.pow 2) (pow_ne_zero 2 hc)
    rw [zero_div] at b
    apply b.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hne:y-a≠0:=sub_ne_zero.mpr hy
    by_cases z:sin y=0
    · simp [z]
    · change (f y/(y-a)^2)/((sin y/(y-a))^2)=f y/(sin y)^2
      field_simp [hne,z]
  have ev:(fun y=>f y/(sin y)^2) a=0:=by simp [h0]
  rw [←ev] at hq
  exact continuousAt_iff_punctured_nhds.mpr hq

end TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison
