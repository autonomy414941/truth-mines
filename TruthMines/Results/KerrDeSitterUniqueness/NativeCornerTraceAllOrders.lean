/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEdgeSourceMass
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEdgeSmallSourceExponential
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHorizonAtom
import Mathlib.Tactic

/-! # All finite conformal exponential powers from the true edge trace ceiling -/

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

/-- Arbitrarily small actual source mass follows by applying the already
proved strict mass threshold to a positive multiple of the actual
potential with a uniformly bounded exponential trace. -/
theorem nativeCornerMatchedEdge_small_source_mass_from_trace_sup {Λ r0 δ B d Mmax a D ε:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (ha:0<a)(haR:a≤(Real.pi/64)/64)(_hD:0≤D)(hε:0<ε)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north upper:Bool)
    (time:ℕ→ℝ)(htime:Tendsto time atTop atTop)
    (hpar:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hsup:∀ᶠ n in atTop,∀x∈Icc (-a) a,
      Real.exp (nativeCornerMatchedEdgeQ (S n) (T n) left north upper r0 B (time n) (x•stdBasis 0))≤D):
    ∃r∈Ioo (0:ℝ) (Real.pi/64),∀ᶠ n in atTop,
      let q:=nativeCornerMatchedEdgeQ (S n) (T n) left north upper r0 B (time n)
      IntegrableOn (fun z=>-Δ q z) (ball 0 r)∧
      (∀ z∈ball 0 r,0≤-Δ q z)∧
      (∫z in ball 0 r,-Δ q z)≤ε:=by
  let R:=Real.pi/64
  have hR:0<R:=by dsimp [R];positivity
  let ρ:=a/4
  have hρ:0<ρ:=by dsimp [ρ];positivity
  have hρR:ρ<R:=by dsimp [ρ,R];linarith [Real.pi_pos]
  let L:=1+surfaceMass/ε
  have hL:0<L:=by dsimp [L];have H:=surfaceMass_pos;positivity
  let q:=fun n=>nativeCornerMatchedEdgeQ (S n) (T n) left north upper r0 B (time n)
  let qL:=fun n z=>L*q n z
  obtain ⟨t0,ht0,M,hM,H0⟩:=nativeCornerMatchedEdge_disk_bounds hΛ hr hry hrδ hδ hδπ hB hd hMmax
  have hqgood:= (hpar.and ((tendsto_atTop.1 htime) t0)).mono
    (fun n hn=>H0 (S n) (T n) left north upper (time n) hn.2 hn.1.1 hn.1.2.1 hn.1.2.2.1 hn.1.2.2.2)
  have lapScale(n:ℕ){z:E₂}(hz:z∈ball 0 (4*R))
      (hq:ContDiffOn ℝ ∞ (q n) (ball 0 (4*R))):Δ (qL n) z=L*Δ (q n) z:=by
    have H:=InnerProductSpace.laplacian_smul L ((hq.contDiffAt (isOpen_ball.mem_nhds hz)).of_le (by simp))
    have E:qL n=L•q n:=rfl
    rw [E]
    simpa only [smul_eq_mul] using H
  let A:=volume.real (Ioo (-ρ) ρ)*D^L
  have hgood:∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (qL n) (ball 0 (4*ρ))∧
      (∀z∈ball (0:E₂) (3*ρ),Δ (qL n) z≤0)∧
      (∫z in ball (0:E₂) (3*ρ),|qL n z|)≤L*M∧
      IntegrableOn (fun x:ℝ=>Real.exp (qL n (x•stdBasis 0))) (Ioo (-ρ) ρ)∧
      (∫x in Ioo (-ρ) ρ,Real.exp (qL n (x•stdBasis 0)))≤A:=by
    filter_upwards [hqgood,hsup] with n hn hsupn
    have hq:ContDiffOn ℝ ∞ (q n) (ball 0 (4*R)):=hn.1
    have hs:ContDiffOn ℝ ∞ (qL n) (ball 0 (4*ρ)):=
      contDiffOn_const.mul (hq.mono (ball_subset_ball (by linarith)))
    have hsub:ball (0:E₂) (3*ρ)⊆ball 0 (3*R):=ball_subset_ball (by linarith)
    have hneg(z:E₂)(hz:z∈ball 0 (3*ρ)):Δ (qL n) z≤0:=by
      rw [lapScale n (ball_subset_ball (by linarith) hz) hq]
      exact mul_nonpos_of_nonneg_of_nonpos hL.le (hn.2.2.1 _ (hsub hz))
    have hLI:(∫z in ball 0 (3*ρ),|qL n z|)≤L*M:=by
      simp only [qL,abs_mul,abs_of_pos hL,integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set hn.2.2.2.1.1
        (Eventually.of_forall fun _=>abs_nonneg _) hsub.eventuallySubset).trans hn.2.2.2.1.2) hL.le
    have hMap:MapsTo (fun x:ℝ=>x•stdBasis 0) (Icc (-ρ) ρ) (ball (0:E₂) (4*R)):=by
      intro x hx
      apply mem_ball_zero_iff.mpr
      rw [norm_smul,Real.norm_eq_abs,norm_stdBasis,mul_one]
      exact (abs_le.mpr hx).trans_lt (by linarith)
    have hC:ContinuousOn (fun x:ℝ=>Real.exp (qL n (x•stdBasis 0))) (Icc (-ρ) ρ):=
      Real.continuous_exp.comp_continuousOn
        ((continuousOn_const.mul (hq.continuousOn.comp
          ((continuous_id.smul continuous_const).continuousOn) hMap)))
    have hI:IntegrableOn (fun x:ℝ=>Real.exp (qL n (x•stdBasis 0))) (Ioo (-ρ) ρ):=
      (hC.integrableOn_compact isCompact_Icc).mono_set (fun _ hx=>⟨hx.1.le,hx.2.le⟩)
    have hbound:∀x∈Ioo (-ρ) ρ,Real.exp (qL n (x•stdBasis 0))≤D^L:=by
      intro x hx
      have hxa:x∈Icc (-a) a:=⟨by dsimp [ρ] at hx;linarith [hx.1],by dsimp [ρ] at hx;linarith [hx.2]⟩
      change Real.exp (L*q n (x•stdBasis 0))≤D^L
      rw [mul_comm,Real.exp_mul]
      exact Real.rpow_le_rpow (Real.exp_nonneg _) (hsupn x hxa) hL.le
    have hconst:IntegrableOn (fun _:ℝ=>D^L) (Ioo (-ρ) ρ):=
      (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set (fun _ hx=>⟨hx.1.le,hx.2.le⟩)
    refine ⟨hs,hneg,hLI,hI,(setIntegral_mono_on hI hconst measurableSet_Ioo hbound).trans_eq ?_⟩
    rw [integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ]
    rfl
  obtain ⟨b,hb,m,hm0,hm,Hm⟩:=exists_eventually_subcritical_source_mass qL hρ (stdBasis 0) (norm_stdBasis _) hgood
  have hbr:b<R:=hb.2.trans hρR
  have hLe:L*ε=ε+surfaceMass:=by
    dsimp [L]
    field_simp [hε.ne']
  have hmdiv:m/L≤ε:=by
    apply (div_le_iff₀ hL).2
    nlinarith [hm,hLe]
  have hsmall:∀ᶠ n in atTop,(∫z in ball 0 b,-Δ (q n) z)≤ε:=by
    filter_upwards [Hm,hqgood] with n hmn hn
    have E:(∫z in ball 0 b,-Δ (qL n) z)=L*(∫z in ball 0 b,-Δ (q n) z):=by
      calc
        _=∫z in ball (0:E₂) b,L*(-Δ (q n) z):=by
          apply setIntegral_congr_fun measurableSet_ball
          intro z hz
          change -Δ (qL n) z=L*(-Δ (q n) z)
          rw [lapScale n (ball_subset_ball (by linarith [hbr]) hz) hn.1,mul_neg]
        _=_:=integral_const_mul _ _
    rw [E] at hmn
    exact ((le_div_iff₀ hL).2 (by linarith only [hmn])).trans hmdiv
  obtain ⟨t2,ht2,N,hN,H2⟩:=nativeCornerMatchedEdge_source_mass_bound hΛ hr hry hrδ hδ hδπ hB hd hMmax
  refine ⟨b,⟨hb.1,hbr⟩,?_⟩
  filter_upwards [hpar,hsmall,(tendsto_atTop.1 htime) t2] with n hn hm hn2
  have HS:=H2 (S n) (T n) left north upper (time n) hn2 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
  have hsub:ball (0:E₂) b⊆ball 0 (3*R):=ball_subset_ball (by linarith)
  exact ⟨HS.1.mono_set hsub,fun z hz=>HS.2.1 z (hsub hz),hm⟩

/-- All finite powers follow from the actual arbitrary small source mass
under the same pointwise exponential trace ceiling. -/
theorem nativeCornerMatchedEdge_all_orders_from_trace_sup {Λ r0 δ B d Mmax a D k:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (ha:0<a)(haR:a≤(Real.pi/64)/64)(_hD:0≤D)(hk:0<k)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north upper:Bool)
    (time:ℕ→ℝ)(htime:Tendsto time atTop atTop)
    (hpar:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hsup:∀ᶠ n in atTop,∀x∈Icc (-a) a,
      Real.exp (nativeCornerMatchedEdgeQ (S n) (T n) left north upper r0 B (time n) (x•stdBasis 0))≤D):
    ∃r∈Ioo (0:ℝ) (Real.pi/64),∃C≥0,∀ᶠ n in atTop,
      let σ:=nativeCornerMatchedEdgeSigma (S n) (T n) left north upper r0 (time n)
      let Q:=cornerMatchedEdgePull upper (time n) (logCornerQ (S n) left north r0)
      IntegrableOn (fun z=>Real.exp (k*σ z)) (ball 0 r)∧
      (∫z in ball 0 r,Real.exp (k*σ z))≤C∧
      IntegrableOn (fun z=>|Q z|^(k/2)) (ball 0 r)∧
      (∫z in ball 0 r,|Q z|^(k/2))≤C:=by
  let R:=Real.pi/64
  have hR:0<R:=by dsimp [R];positivity
  have hε:0<surfaceMass/(2*k):=by have H:=surfaceMass_pos;positivity
  obtain ⟨b,hb,hsmall⟩:=nativeCornerMatchedEdge_small_source_mass_from_trace_sup
    hΛ hr hry hrδ hδ hδπ hB hd hMmax ha haR _hD hε S T left north upper time htime hpar hsup
  let q:=fun n=>nativeCornerMatchedEdgeQ (S n) (T n) left north upper r0 B (time n)
  let r:=min (b/2) (R/8)
  have hr':0<r:=lt_min (by linarith [hb.1]) (by positivity)
  have hrR:r≤R/8:=min_le_right _ _
  have hrs:r<R:=hrR.trans_lt (by linarith)
  have h2rb:2*r≤b:=by have H:r≤b/2:=min_le_left _ _;linarith
  obtain ⟨t1,ht1,C,hC,H1⟩:=nativeCornerMatchedEdge_small_source_exponential hΛ hr hry hrδ hδ hδπ hB hd hMmax
    hr' hrR hk
  refine ⟨r,⟨hr',hrs⟩,C,hC,?_⟩
  filter_upwards [hpar,hsmall,(tendsto_atTop.1 htime) t1] with n hn hm hn1
  have hmass:(∫z in ball (0:E₂) (2*r),-Δ (q n) z)≤surfaceMass/(2*k):=by
    have hnon:0≤ᵐ[volume.restrict (ball (0:E₂) b)] (fun z=>-Δ (q n) z):=
      (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall hm.2.1)
    exact (setIntegral_mono_set hm.1 hnon (Eventually.of_forall (ball_subset_ball h2rb))).trans hm.2.2
  have hz0:microscopicEuclidean (0,0)=(0:E₂):=by ext i;fin_cases i<;>rfl
  have Hout:=H1 (S n) (T n) left north upper (time n) hn1 hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
    0 (by rw [abs_zero];positivity) (by simpa only [hz0] using hmass)
  simpa only [hz0] using Hout

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
