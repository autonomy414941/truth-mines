/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerWindowDensityBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerNormalizedWindowUniform
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.SmoothCompactIntegrals
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ScalarIntervalDerivative
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.LowerLapseSine
import Mathlib.Tactic

/-! # The actual first sine density moment on the corner cylinder -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The genuine first Dirichlet sine coefficient of the unscaled
native corner density, with the unit-normalizing prefactor. -/
def nativeCornerDensityMoment (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 t:ℝ):ℝ:=
  (4/Real.pi)*(∫θ in (0:ℝ)..Real.pi/2,logCornerR S T left north r0 (t,θ)*Real.sin (2*θ))

private theorem corner_sine_square_integral:
    (∫θ in (0:ℝ)..Real.pi/2,Real.sin (2*θ)^2)=Real.pi/4:=by
  have H:=(sine_index_integrals (r:=Real.pi/2) (by positivity)).1
  have htwo:Real.pi/(Real.pi/2)=2:=by field_simp [Real.pi_pos.ne']
  rw [htwo] at H
  convert H using 1; ring

/-- Smooth dependence of the actual first density moment through
compact interval integration of the genuine smooth density. -/
theorem nativeCornerDensityMoment_smooth (S:Space)(T:GlobalTwist S)(left north:Bool)(r0:ℝ):
    ContDiff ℝ ∞ (nativeCornerDensityMoment S T left north r0):=by
  have H:ContDiff ℝ ∞ (fun p:ℝ×ℝ=>logCornerR S T left north r0 p*Real.sin (2*p.2)):=
    (logCornerR_smooth S T left north r0).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))
  exact contDiff_const.mul (compactIntegral_contDiff_infty (by positivity:0≤Real.pi/2) H)

/-- The true first derivative is the angular moment of the native time
derivative, with the same prefactor and integration interval. -/
theorem nativeCornerDensityMoment_hasDerivAt (S:Space)(T:GlobalTwist S)(left north:Bool)(r0 t:ℝ):
    HasDerivAt (nativeCornerDensityMoment S T left north r0)
      ((4/Real.pi)*(∫θ in (0:ℝ)..Real.pi/2,orbD 0 (logCornerR S T left north r0) (t,θ)*Real.sin (2*θ))) t:=by
  let R:=logCornerR S T left north r0
  have hs:ContDiff ℝ ∞ R:=logCornerR_smooth S T left north r0
  have hF:Continuous (fun p:ℝ×ℝ=>R p*Real.sin (2*p.2)):=
    hs.continuous.mul (Real.continuous_sin.comp (continuous_const.mul continuous_snd))
  have hG:Continuous (fun p:ℝ×ℝ=>orbD 0 R p*Real.sin (2*p.2)):=
    (orbD_smooth hs 0).continuous.mul (Real.continuous_sin.comp (continuous_const.mul continuous_snd))
  have D:=compactInterval_deriv (U:=univ) isOpen_univ (mem_univ t)
    (by positivity:0≤Real.pi/2) hF.continuousOn hG.continuousOn
    (fun y _ θ _=>(sliceX_hasDeriv hs y θ).mul_const (Real.sin (2*θ)))
  exact D.const_mul _

/-- The actual unscaled density moment is uniformly comparable to the
true retained reference scale, with a uniform upper ceiling on the
original fixed admissible class. No asymptotic decay is asserted. -/
theorem nativeCornerDensityMoment_uniform_compare {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(left north:Bool):
    ∃tmin≥2,∃c>0,∃C≥0,∃C'≥0,
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)→
      nativePolarNormalization S T r0 δ B d≤Mmax→
      let m:=nativeCornerRetainedReference S T left north r0 t
      let D0:=nativeCornerDensityMoment S T left north r0 t
      c*Real.exp m≤D0∧D0≤C*Real.exp m∧D0≤C':=by
  obtain ⟨t0,ht0,c,hc,C,hC,H0⟩:=nativeCornerMatchedWindow_density_sine_bound hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  obtain ⟨t1,ht1,N,hN,H1⟩:=nativeCorner_normalized_window_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax
  refine ⟨max t0 t1,ht0.trans (le_max_left _ _),c,hc,C,hC,C*N,by positivity,?_⟩
  intro S T t ht hS hrx hb hM m D0
  let R:=logCornerR S T left north r0
  let u:=logCornerMatchedR S T left north r0 m
  have hs:ContDiff ℝ ∞ R:=logCornerR_smooth S T left north r0
  have hscale(w:OrbitPlane):R w=Real.exp m*u w:=by
    change R w=Real.exp m*(R w/Real.exp m)
    field_simp [Real.exp_ne_zero]
  have h0:∀θ∈Icc (0:ℝ) (Real.pi/2),
      (c*Real.exp m)*Real.sin (2*θ)^2≤R (t,θ)*Real.sin (2*θ)∧
      R (t,θ)*Real.sin (2*θ)≤(C*Real.exp m)*Real.sin (2*θ)^2:=by
    intro θ hθ
    obtain ⟨hlo,hhi,_⟩:=H0 S T t ((le_max_left _ _).trans ht) hS hrx hb hM
      0 (by norm_num) θ hθ
    change c*Real.sin (2*θ)≤u (t+0,θ) at hlo
    change u (t+0,θ)≤C*Real.sin (2*θ) at hhi
    rw [add_zero] at hlo hhi
    have hsin:0≤Real.sin (2*θ):=Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    rw [hscale]
    constructor
    · calc
        _=(Real.exp m*(c*Real.sin (2*θ)))*Real.sin (2*θ):=by ring
        _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo (Real.exp_nonneg _)) hsin
    · calc
        _≤(Real.exp m*(C*Real.sin (2*θ)))*Real.sin (2*θ):=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi (Real.exp_nonneg _)) hsin
        _=_:=by ring
  have hRc:Continuous (fun θ:ℝ=>R (t,θ)*Real.sin (2*θ)):=
    (hs.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hLc:Continuous (fun θ:ℝ=>(c*Real.exp m)*Real.sin (2*θ)^2):=
    continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2)
  have hUc:Continuous (fun θ:ℝ=>(C*Real.exp m)*Real.sin (2*θ)^2):=
    continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2)
  have L:=intervalIntegral.integral_mono_on (μ:=volume) (by positivity:0≤Real.pi/2)
    (hLc.intervalIntegrable 0 _) (hRc.intervalIntegrable 0 _) (fun θ hθ=>(h0 θ hθ).1)
  have U:=intervalIntegral.integral_mono_on (μ:=volume) (by positivity:0≤Real.pi/2)
    (hRc.intervalIntegrable 0 _) (hUc.intervalIntegrable 0 _) (fun θ hθ=>(h0 θ hθ).2)
  rw [intervalIntegral.integral_const_mul,corner_sine_square_integral] at L U
  have hL:c*Real.exp m≤D0:=by
    have H:=mul_le_mul_of_nonneg_left L (show 0≤4/Real.pi by positivity)
    change (4/Real.pi)*((c*Real.exp m)*(Real.pi/4))≤D0 at H
    convert H using 1
    field_simp [Real.pi_pos.ne']
  have hU:D0≤C*Real.exp m:=by
    have H:=mul_le_mul_of_nonneg_left U (show 0≤4/Real.pi by positivity)
    change D0≤(4/Real.pi)*((C*Real.exp m)*(Real.pi/4)) at H
    convert H using 1
    field_simp [Real.pi_pos.ne']
  have hm:Real.exp m≤N:=(H1 S T left north false t ((le_max_right _ _).trans ht) hS hrx hb hM).2.2.2.2.2.2
  exact ⟨hL,hU,hU.trans (mul_le_mul_of_nonneg_left hm hC)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
