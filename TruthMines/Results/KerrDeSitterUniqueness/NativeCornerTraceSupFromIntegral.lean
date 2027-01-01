/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedUniformTrace
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEdgeNormalComparison
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEdgeNormalTrace

/-! # Strict subcritical trace mass gives a pointwise trace ceiling -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Apply the strict mass threshold, the actual Lp density comparison,
and the exact normal trace in the common reference scale. -/
theorem nativeCornerMatchedEdge_trace_sup_actual_sequence {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north upper:Bool)
    (time:ℕ→ℝ)(htime:Tendsto time atTop atTop)
    (hpar:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax):
    ∃a>0,a≤(Real.pi/64)/64∧∃D≥0,∀ᶠ n in atTop,
      ∀x∈Icc (-a) a,Real.exp (nativeCornerMatchedEdgeQ (S n) (T n) left north upper r0 B (time n)
        (x•stdBasis 0))≤D:=by
  let R:=Real.pi/64
  have hR:0<R:=by dsimp [R];positivity
  obtain ⟨t0,ht0,H0⟩:=nativeCornerMatchedEdge_subcritical_actual_sequence hΛ hr hry hrδ hδ hδπ hB hd hMmax
  have ht0E:∀ᶠ n in atTop,t0≤time n:=(tendsto_atTop.1 htime) t0
  have hpar0:∀ᶠ n in atTop,t0≤time n∧(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax:=ht0E.and hpar
  obtain ⟨r,hrr,pExp,hpExp,N,hN,H⟩:=H0 S T left north upper time hpar0
  let ρ:=min r (R/8)
  have hρ:0<ρ:=lt_min hrr.1 (by positivity)
  have hρr:ρ≤r:=min_le_left _ _
  have hρR:ρ≤R/8:=min_le_right _ _
  obtain ⟨t1,ht1,a,ha,ha8,L,hL,D,hD,H1⟩:=nativeCornerMatchedEdge_normal_comparison_of_lp
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hρ hρR hN (pExp:=pExp/2) (by linarith)
  have haR:a≤R/64:=by linarith
  refine ⟨a,ha,haR,D,hD,?_⟩
  filter_upwards [hpar,hpar0,H,(tendsto_atTop.1 htime) t1] with n hn hn0 hQ ht1'
  let Q:=cornerMatchedEdgePull upper (time n) (logCornerQ (S n) left north r0)
  have hnon(z:E₂):0≤Q z:=by
    unfold Q cornerMatchedEdgePull logCornerQ
    exact mul_nonneg (mul_nonneg (by norm_num) (S n).Λ_pos.le) (Real.exp_pos _).le
  have hQint:IntegrableOn (fun z=>|Q z|^(pExp/2)) (ball 0 r):=by
    simpa only [abs_of_nonneg (hnon _)] using hQ.2.2.2.1
  have hQb:(∫z in ball 0 ρ,|Q z|^(pExp/2))≤N:=by
    apply (setIntegral_mono_set hQint (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall (ball_subset_ball hρr))).trans
    simpa only [abs_of_nonneg (hnon _)] using hQ.2.2.2.2
  have hzero:microscopicEuclidean (0,0)=(0:E₂):=by ext i;fin_cases i<;>rfl
  have HC:=H1 (S n) (T n) left north upper (time n) ht1' hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
    0 (by rw [abs_zero]; positivity) (by simpa only [hzero] using hQb)
  intro x hx
  have hxabs:|x|≤a:=abs_le.mpr hx
  have htpos:0≤time n+x:=by
    have hTime:2≤time n:=ht1.trans ht1'
    linarith [hx.1,Real.pi_lt_four,show R=Real.pi/64 from rfl]
  have hxgeo:microscopicEuclidean (0,time n+x)∈closedBall (microscopicEuclidean (0,time n+0)) a:=by
    have E:microscopicEuclidean (0,time n+x)-microscopicEuclidean (0,time n+0)=microscopicEuclidean (0,x):=by
      ext i;fin_cases i
      · change (0:ℝ)-0=0;ring
      · change (time n+x)-(time n+0)=x;ring
    rw [mem_closedBall,dist_eq_norm,E]
    have Hnorm:‖microscopicEuclidean (0,x)‖≤|x|:=by simpa using microscopicEuclidean_norm_le ((0,x):OrbitPlane)
    exact Hnorm.trans hxabs
  have hxx:r0<(S n).μ*Real.pi:=by linarith [hn.2.1,mul_pos (S n).μ_pos Real.pi_pos]
  have hyy:r0<Real.pi:=by linarith [Real.pi_pos]
  have hder:= (HC.2.2 (time n+x) hxgeo).2
  rw [nativeCornerMatchedEdgeQ_trace_normal_derivative (S n) (T n) left north upper hr hxx hyy B (time n) x htpos]
  exact hder

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
