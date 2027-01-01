/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisMatchedSubcritical
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisNormalComparison

/-! # Actual pointwise exponential trace from the strict ordinary-axis threshold

The actual local potential power (p>1) supplies the genuine density
comparison at the central ordinary-axis point. Its matched inward
derivative is the original exponentiated regular axis trace.
-/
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

theorem nativeOpenAxis_matched_trace_sup_actual_sequence {Λ J A r0 δ B Mmax:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hMmax:0≤Mmax)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(north:ℕ→Bool)(c:ℕ→ℝ)
    (hpar:∀ᶠ n in atTop,nativeOpenAxisAdmissible Λ J A r0 δ B Mmax (S n) (T n) (c n)):
    ∃a>0,a≤(r0/2048)/64∧∃D≥0,∀ᶠ n in atTop,
      ∀x∈Icc (-a) a,Real.exp (nativeOpenAxisMatchedWField (S n) (T n) (north n) (c n) r0 B
        (microscopicEuclidean (x,0)))≤D := by
  let R:=r0/2048
  have hR:0<R:=by positivity
  obtain ⟨r,hrr,pExp,hpExp,N,hN,H⟩:=nativeOpenAxis_matched_subcritical_actual_sequence
    hΛ hJ hr hry hrδ hδ hδπ hB hMmax S T north c hpar
  let h:=min r (R/32)
  have hh:0<h:=lt_min hrr.1 (by positivity)
  have hhr:h≤r:=min_le_left _ _
  have hhR:h≤R/32:=min_le_right _ _
  obtain ⟨a,ha,ha8,L,hL,D,hD,H1⟩:=nativeOpenAxis_matched_normal_comparison_of_lp
    hΛ hJ hr hry hh hhR hN (pExp:=pExp/2) (by linarith)
  have haR:a≤R/64:=by linarith
  refine ⟨a,ha,haR,D,hD,?_⟩
  filter_upwards [hpar,H] with n hn hQ
  let Q:=nativeOpenAxisPhysicalPotential (S n) (north n) (c n)
  let m:=nativeOpenAxisReferenceLogMean (S n) (north n) (c n) r0
  have hnon(z:E₂):0≤Q z:=nativeOpenAxisPhysicalPotential_nonneg _ _ _ _
  have hQint:IntegrableOn (fun z=>|Q z|^(pExp/2)) (ball 0 r):=by
    simpa only [abs_of_nonneg (hnon _)] using hQ.2.2.2.1
  have hQb:(∫z in ball 0 h,|Q z|^(pExp/2))≤N:=by
    apply (setIntegral_mono_set hQint (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall (ball_subset_ball hhr))).trans
    simpa only [abs_of_nonneg (hnon _)] using hQ.2.2.2.2
  have hzero:microscopicEuclidean (0,0)=(0:E₂):=by ext i;fin_cases i<;>rfl
  have HC:=H1 (S n) (T n) (north n) (c n) hn.1 hn.2.1 hn.2.2.2.2.1
    hn.2.2.2.2.2.1 hn.2.2.2.2.2.2.1
    0 (by rw [abs_zero];positivity) (by simpa only [hzero,Q,nativeOpenAxisPhysicalPotential] using hQb)
  intro x hx
  have hxabs:|x|≤a:=abs_le.mpr hx
  have hxgeo:microscopicEuclidean (0,x)∈closedBall (microscopicEuclidean (0,0)) a:=by
    rw [mem_closedBall,hzero,dist_zero_right]
    have Hnorm:‖microscopicEuclidean (0,x)‖≤|x|:=by simpa using microscopicEuclidean_norm_le ((0,x):OrbitPlane)
    exact Hnorm.trans hxabs
  have hhx:0<c n+x:=by
    have hcn:=hn.2.2.2.2.2.1
    dsimp [R] at haR
    linarith [hx.1,hcn,hr]
  have hhx':c n+x<(S n).μ*Real.pi:=by
    have hcn:=hn.2.2.2.2.2.2.1
    dsimp [R] at haR
    linarith [hx.2,hcn,hr]
  have hder:=(HC.2.2 x hxgeo).2
  change Real.exp (nativeOpenAxisReflectedW (S n) (T n) (north n) (c n) B (microscopicEuclidean (x,0))-m)≤D
  rw [Real.exp_sub,nativeOpenAxisNormalDensity_trace (S n) (T n) (north n) (c n) B x hhx hhx']
  exact hder

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
