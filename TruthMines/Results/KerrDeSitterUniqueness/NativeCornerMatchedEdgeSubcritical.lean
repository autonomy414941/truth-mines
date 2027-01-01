/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedEdgeDiskBounds
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHorizonConformalExponential
import Mathlib.Tactic

/-! # Conditional strict boundary threshold for the actual matched fields

The genuine reflected disk bounds supply the superharmonic potential
and regular Dirichlet inputs. A true uniform exponential edge trace
is the remaining input to the strict mass-threshold theorem. The
bounded axis correction and the matched scale then transfer the
higher integrability to the actual conformal field and physical
corner potential. No trace or absence of boundary atoms is assumed
to have been proved by this theorem.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem nativeCornerMatchedEdge_sigma_eq (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    (r0 B t:ℝ)(z:E₂):
    nativeCornerMatchedEdgeSigma S T left north upper r0 t z=
      nativeCornerMatchedEdgeQ S T left north upper r0 B t z-
      nativeCornerMatchedEdgeP S T left north upper r0 t z+
      cornerRetainedOrbitF S T left north upper r0 B (cornerMatchedEdgeEquiv upper t z):=by
  let v:=cornerMatchedEdgeEquiv upper t z
  cases upper
  · simp only [nativeCornerMatchedEdgeSigma,cornerMatchedEdgePull,Function.comp_apply,
      logCornerMatchedSigma,nativeCornerMatchedEdgeQ,nativeCornerMatchedEdgeP,cornerRetainedOrbitW,
      cornerRetainedOrbitA,cornerRetainedOrbitF,Bool.false_eq_true,ite_false]
    rw [logCornerW_eq]
    unfold logCornerAxisCorrection
    ring
  · simp only [nativeCornerMatchedEdgeSigma,cornerMatchedEdgePull,Function.comp_apply,
      logCornerMatchedSigma,nativeCornerMatchedEdgeQ,nativeCornerMatchedEdgeP,cornerRetainedOrbitW,
      cornerRetainedOrbitA,cornerRetainedOrbitF,ite_true]
    rw [logCornerw_eq]
    ring

theorem nativeCornerMatchedEdge_sigma_upper (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    {r0 B R t:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)(hB:0≤B)
    (hb:∀p∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist S T north p|≤B)
    (hsmall:R≤Real.pi/16)(ht:2≤t){z:E₂}(hz:z∈closedBall 0 R):
    nativeCornerMatchedEdgeSigma S T left north upper r0 t z≤
      nativeCornerMatchedEdgeQ S T left north upper r0 B t z-
      nativeCornerMatchedEdgeP S T left north upper r0 t z+retainedCorrectionBound B:=by
  rw [nativeCornerMatchedEdge_sigma_eq S T left north upper r0 B t z]
  have hc:=cornerMatchedEdge_coords hsmall ht hz upper
  apply add_le_add_right
  cases upper
  · have H:=logCornerAxisCorrection_bound S T left north
      (logCornerB_reflected_bound S T left north hr hrx hry hB hb hc.1 hc.2)
    exact (le_abs_self _).trans H
  · exact retainedCorrectionBound_nonneg B

theorem nativeCornerMatchedEdge_subcritical {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax):
    ∃tmin≥2,∀(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north upper:Bool)(time:ℕ→ℝ)
      (Htrace:ℝ),
      (∀ᶠ n in atTop,tmin≤time n∧(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
        (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
        nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax) →
      let R:=Real.pi/64
      let q:=fun n=>nativeCornerMatchedEdgeQ (S n) (T n) left north upper r0 B (time n)
      let σ:=fun n=>nativeCornerMatchedEdgeSigma (S n) (T n) left north upper r0 (time n)
      let Q:=fun n=>cornerMatchedEdgePull upper (time n) (logCornerQ (S n) left north r0)
      (∀ᶠ n in atTop,IntegrableOn (fun x:ℝ=>Real.exp (q n (x•stdBasis 0))) (Ioo (-R) R) ∧
        (∫x in Ioo (-R) R,Real.exp (q n (x•stdBasis 0)))≤Htrace) →
      ∃r∈Ioo (0:ℝ) R,∃s>2,∃C≥0,∀ᶠ n in atTop,
        IntegrableOn (fun z=>Real.exp (s*σ n z)) (ball 0 r) ∧
        (∫z in ball 0 r,Real.exp (s*σ n z))≤C ∧
        MemLp (Q n) (ENNReal.ofReal (s/2)) (volume.restrict (ball 0 r)) ∧
        IntegrableOn (fun z=>Q n z^(s/2)) (ball 0 r) ∧
        (∫z in ball 0 r,Q n z^(s/2))≤C:=by
  obtain ⟨t0,ht0,N0,hN0,H0⟩:=nativeCornerMatchedEdge_disk_bounds hΛ hr hry hrδ hδ hδπ hB hd hMmax
  obtain ⟨t1,_ht1,N1,hN1,H1⟩:=nativeCorner_normalized_window_uniform hΛ hr hry hrδ hδ hδπ hB hd hMmax
  refine ⟨max t0 t1,ht0.trans (le_max_left _ _),?_⟩
  intro S T left north upper time Htrace hpar htrace
  let R:=Real.pi/64
  let q:=fun n=>nativeCornerMatchedEdgeQ (S n) (T n) left north upper r0 B (time n)
  let p:=fun n=>nativeCornerMatchedEdgeP (S n) (T n) left north upper r0 (time n)
  let σ:=fun n=>nativeCornerMatchedEdgeSigma (S n) (T n) left north upper r0 (time n)
  let Q:=fun n=>cornerMatchedEdgePull upper (time n) (logCornerQ (S n) left north r0)
  let m:=fun n=>nativeCornerRetainedReference (S n) (T n) left north r0 (time n)
  have hR:0<R:=by dsimp [R];positivity
  have h0:=hpar.mono fun n hn=>H0 (S n) (T n) left north upper (time n)
    ((le_max_left _ _).trans hn.1) hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2
  have h1:=hpar.mono fun n hn=>H1 (S n) (T n) left north upper (time n)
    ((le_max_right _ _).trans hn.1) hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2
  have hq:∀ᶠ n in atTop,ContDiffOn ℝ ∞ (q n) (ball 0 (4*R))∧
      (∀z∈ball 0 (3*R),Δ (q n) z≤0)∧
      (∫z in ball 0 (3*R),|q n z|)≤N0∧
      IntegrableOn (fun x:ℝ=>Real.exp (q n (x•stdBasis 0))) (Ioo (-R) R)∧
      (∫x in Ioo (-R) R,Real.exp (q n (x•stdBasis 0)))≤Htrace:=by
    filter_upwards [h0,htrace] with n hn ht
    exact ⟨hn.1,hn.2.2.1,hn.2.2.2.1.2,ht.1,ht.2⟩
  have hp:∀ᶠ n in atTop,ContDiffOn ℝ ∞ (p n) (ball 0 (4*R))∧
      IntegrableOn (fun z=>|p n z|) (ball 0 (3*R))∧(∫z in ball 0 (3*R),|p n z|)≤N0∧
      IntegrableOn (gradSq (p n)) (ball 0 (3*R))∧(∫z in ball 0 (3*R),gradSq (p n) z)≤N0:=by
    filter_upwards [h0] with n hn
    exact ⟨hn.2.1,hn.2.2.2.2.1.1,hn.2.2.2.2.1.2,hn.2.2.2.2.2.1,hn.2.2.2.2.2.2⟩
  obtain ⟨r,hrr,s,hs,C,hC,H⟩:=horizon_conformal_exponential_uniform p q hR hN0
    (stdBasis 0) (norm_stdBasis _) hq hp
  let Cσ:=Real.exp (s*retainedCorrectionBound B)*C
  let CQ:=(2*Λ*N1)^(s/2)*Cσ
  have hCσ:0≤Cσ:=by dsimp [Cσ];positivity
  refine ⟨r,hrr,s,hs,max Cσ CQ,hCσ.trans (le_max_left _ _),?_⟩
  filter_upwards [hpar,h1,H] with n hn hM1 hC1
  have hx:r0<(S n).μ*Real.pi:=by linarith [hn.2.2.1,mul_pos (S n).μ_pos Real.pi_pos]
  have hy:r0<Real.pi:=by linarith [Real.pi_pos]
  have ht:2≤time n:=ht0.trans ((le_max_left _ _).trans hn.1)
  have hbr:∀v∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist (S n) (T n) north v|≤B:=by
    intro v hv
    apply hn.2.2.2.1 north v
    cases north <;> simp [relativeAxisCollar,relativeAxisCollarLower,relativeAxisCollarUpper] at hv ⊢
    · exact ⟨hv.1,by linarith [hv.2.1],hv.2.2⟩
    · exact ⟨hv.1,hv.2.1,hv.2.2.trans hrδ⟩
  have hσC:ContinuousOn (σ n) (closedBall 0 r):=by
    intro z _
    apply (cornerMatchedEdgePull_smoothAt upper (time n) (f:=logCornerMatchedSigma (S n) left north r0 (m n)) ?_).continuousAt.continuousWithinAt
    exact ((logCornerSigma_smooth_reflected (S n) left north hr).contDiffAt.sub contDiffAt_const)
  have hσi:IntegrableOn (fun z=>Real.exp (s*σ n z)) (ball 0 r):=
    ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hσC)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hσb:(∫z in ball 0 r,Real.exp (s*σ n z))≤Cσ:=by
    have hI:=hC1.2.1.const_mul (Real.exp (s*retainedCorrectionBound B))
    calc
      _≤∫z in ball 0 r,Real.exp (s*retainedCorrectionBound B)*
          Real.exp (s*(q n z-p n z)):=by
        apply setIntegral_mono_on hσi hI measurableSet_ball
        intro z hz
        rw [←Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hs0:0≤s:=by linarith
        have hB':r≤Real.pi/16:=by dsimp [R] at hrr;linarith [hrr.2,Real.pi_pos]
        have Hσ:=nativeCornerMatchedEdge_sigma_upper (S n) (T n) left north upper
          hr hx hy hB hbr hB' ht (ball_subset_closedBall hz)
        change σ n z≤q n z-p n z+retainedCorrectionBound B at Hσ
        nlinarith [mul_le_mul_of_nonneg_left Hσ hs0]
      _=Real.exp (s*retainedCorrectionBound B)*(∫z in ball 0 r,Real.exp (s*(q n z-p n z))):=integral_const_mul _ _
      _≤Cσ:=mul_le_mul_of_nonneg_left hC1.2.2 (Real.exp_pos _).le
  have hm:Real.exp (m n)≤N1:=hM1.2.2.2.2.2.2
  have hQeq(z:E₂):Q n z=2*Λ*Real.exp (m n)*Real.exp (2*σ n z):=by
    change logCornerQ (S n) left north r0 (cornerMatchedEdgeEquiv upper (time n) z)=_
    rw [logCornerMatched_Q_eq (S n) left north r0 (m n),hn.2.1]
    rfl
  have hQ0(z:E₂):0≤Q n z:=by rw [hQeq];positivity
  have hQpow(z:E₂):Q n z^(s/2)=(2*Λ*Real.exp (m n))^(s/2)*Real.exp (s*σ n z):=by
    rw [hQeq,Real.mul_rpow (by positivity) (Real.exp_nonneg _),←Real.exp_mul]
    congr 1
    congr 1
    ring
  have hQi:IntegrableOn (fun z=>Q n z^(s/2)) (ball 0 r):=by
    simp_rw [hQpow]
    exact hσi.const_mul _
  have hQb:(∫z in ball 0 r,Q n z^(s/2))≤CQ:=by
    simp_rw [hQpow]
    rw [integral_const_mul]
    apply mul_le_mul
    · exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hm (by positivity)) (by linarith)
    · exact hσb
    · exact integral_nonneg fun _=>Real.exp_nonneg _
    · positivity
  have hQc:ContinuousOn (Q n) (closedBall 0 r):=by
    simp_rw [hQeq]
    exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hσC))
  have hQlp:MemLp (Q n) (ENNReal.ofReal (s/2)) (volume.restrict (ball 0 r)):=by
    have hs2:0<s/2:=by linarith
    apply (integrable_norm_rpow_iff ((hQc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
      (by simp [hs2]) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hs2.le,Real.norm_eq_abs,abs_of_nonneg (hQ0 _),IntegrableOn] using hQi
  exact ⟨hσi,hσb.trans (le_max_left _ _),hQlp,hQi,hQb.trans (le_max_right _ _)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
