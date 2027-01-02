/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAngularCoupledSourceAlgebra
import Mathlib.Tactic

/-! # Actual conditional Theorem D for the native angular equations

The Newton split, finite flat drift moment, kinetic coefficient bound
and two-parameter absorption are combined on a true unit ball.
All local positivity, potential moment, drift moment, and small
oscillation hypotheses are retained, with constants chosen first.
The result is independent of how the physical unit patch was selected.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped ENNReal ContDiff Topology Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- The exact local Newton estimate used by either actual chart type.
The concrete convolution constructions below discharge this proposition. -/
def UnitAngularNewtonEstimate {n:ℕ}(projection:Euclidean n→Euclidean 2)(M W N:ℝ):Prop:=
  ∀ (P:Euclidean 2→ℝ),Measurable P→(∀x,0≤P x)→
    (∃B≥0,∀x,P x≤B)→flatPotentialMomentThreeHalves P≤ENNReal.ofReal M→
    ∀ (c:Euclidean n)(Q:Euclidean n→ℝ),ContDiffOn ℝ ∞ Q (ball c 3)→
      (∀x∈ball c 2,|Q x|≤P (projection x))→
      ∃w₀:Euclidean n→ℝ,∃G:Euclidean 2→ℝ,ContDiff ℝ ∞ w₀ ∧
        (∀x∈ball c 1,Δ w₀ x= -Q x/2) ∧ (∀x∈ball c 1,|w₀ x|≤W) ∧
        Measurable G ∧ (∀z,0≤G z) ∧ flatPotentialMomentFive G≤ENNReal.ofReal N ∧
        (∀x∈ball c 1,‖fderiv ℝ w₀ x‖≤G (projection x))

theorem projected_unitAngular_newtonEstimate {p:ℕ}(hp:0<p)
    {projection:Euclidean (p+2)→Euclidean 2}(hproj:Measurable projection)
    {C M:ℝ}(hC:0≤C)(hM:0≤M)(hker:HasFlatLiftKernelBounds projection p C):
    ∃W≥0,∃N≥0, UnitAngularNewtonEstimate projection M W N:=by
  obtain ⟨W,hW,N,hN,H⟩:=projected_unit_cutoff_newton_split hp hproj hC hM hker
  refine ⟨W,hW,N,hN,?_⟩
  intro P hP hP0 hPB hPM c Q hQ hQP
  obtain ⟨Qext,hs,he,hfs,hfc,hws,hLap,hval,hGm,hG0,hG5,hGrad⟩:=
    H P hP hP0 hPB hPM c Q hQ hQP
  exact ⟨euclideanConvolution (unitNewtonSource c Qext) (gamma (p+2)),
    fun z=>(euclideanSurfaceMass (p+2))⁻¹*C*flatNewtonInverseMajorant 3 P z,
    hws,hLap,hval,hGm,hG0,hG5,hGrad⟩

theorem planar_unitAngular_newtonEstimate {M:ℝ}(hM:0≤M):
    ∃W≥0,∃N≥0,UnitAngularNewtonEstimate (id:Plane→Plane) M W N:=by
  obtain ⟨W,hW,N,hN,H⟩:=planar_unit_cutoff_newton_split hM
  refine ⟨W,hW,N,hN,?_⟩
  intro P hP hP0 hPB hPM c Q hQ hQP
  obtain ⟨Qext,hs,he,hfs,hfc,hws,hLap,hval,hGm,hG0,hG5,hGrad⟩:=
    H P hP hP0 hPB hPM c Q hQ hQP
  exact ⟨euclideanConvolution (unitNewtonSource c Qext) (planarGamma 3),
    fun z=>2*surfaceMass⁻¹*flatNewtonInverseMajorant 3 P z,
    hws,hLap,hval,hGm,hG0,hG5,hGrad⟩

/-- Actual conditional unit-ball estimate with local data on the
larger neighborhood. The final witness is the separated Newton
potential, not a bound on the full axial derivative without its
moment contribution. -/
def UnitAngularCoupledEstimate {n:ℕ}(projection:Euclidean n→Euclidean 2)
    (M NB U m:ℝ):Prop:=
  ∃εcap>0,∃L≥0,∃W≥0,∃N≥0,∀(ε a η:ℝ)(c:Euclidean n)
    (q w ψ Q Tk V:Euclidean n→ℝ)(P B:Euclidean 2→ℝ),
    0≤ε→ε≤εcap→0<η→
    ContDiff ℝ ∞ q→ContDiff ℝ ∞ w→ContDiff ℝ ∞ ψ→
    ContDiffOn ℝ ∞ Q (ball c 3)→
    Measurable P→(∀x,0≤P x)→(∃B0≥0,∀x,P x≤B0)→
    flatPotentialMomentThreeHalves P≤ENNReal.ofReal M→
    (∀x∈ball c 2,|Q x|≤P (projection x))→
    Measurable B→(∀x,0≤B x)→flatPotentialMomentFive B≤ENNReal.ofReal NB→
    (∀x∈ball c 1,‖fderiv ℝ (fun y=>Real.log (q y)) x‖≤B (projection x))→
    (∀x∈ball c 1,AngularEuclideanSystem q w ψ Q Tk V η x)→
    (∀x∈ball c 1,m*Real.sqrt η≤V x)→
    (∀x∈ball c 1,|w x-a|≤U)→(∀x∈ball c 1,|ψ x|≤ε)→
    ∃w₀:Euclidean n→ℝ,∃G:Euclidean 2→ℝ,
      ContDiff ℝ ∞ w₀ ∧ (∀x∈ball c 1,Δ w₀ x= -Q x/2) ∧ (∀x∈ball c 1,|w₀ x|≤W) ∧
      Measurable G ∧ (∀z,0≤G z) ∧ flatPotentialMomentFive G≤ENNReal.ofReal N ∧
      (∀x∈ball c 1,‖fderiv ℝ w₀ x‖≤G (projection x)) ∧
      (∀x∈closedBall c (1/2),
        ‖fderiv ℝ (w-w₀) x‖≤L ∧ ‖fderiv ℝ ψ x‖≤L*ε ∧
        0≤Tk x ∧ Tk x≤(4*m^4)⁻¹*(L*ε)^2)

theorem unitAngular_coupledEstimate_of_newton {p:ℕ}
    {projection:Euclidean (p+2)→Euclidean 2}(hproj:Measurable projection)
    {C M NB U m:ℝ}(hC:0≤C)(hNB:0≤NB)(hU:0≤U)(hm:0<m)
    (hker:∀(c:Euclidean (p+2))(r:ℝ)(f:Euclidean 2→ℝ≥0∞),Measurable f→
      (∫⁻ y in ball c r,ENNReal.ofReal (inverseGradientKernel c y)*f (projection y))≤
        ENNReal.ofReal C * positiveEuclideanConvolution f
          (fun y=>ENNReal.ofReal (radialPower (Ioo 0 r) (-1) y)) (projection c))
    (hNewton:∃W≥0,∃N≥0,UnitAngularNewtonEstimate projection M W N):
    UnitAngularCoupledEstimate projection M NB U m:=by
  obtain ⟨W,hW,N,hN,hNew⟩:=hNewton
  let κ:ℝ:=(4*m^4)⁻¹
  have hκ:0≤κ:=by dsimp[κ];positivity
  let D:=32*(NB+4^5*N)
  have hD:0≤D:=by dsimp[D];positivity
  obtain ⟨εcap,hεcap,L,hL,H⟩:=euclidean_coupled_newton_split_bound hproj hC hD
    (show 0≤U+W by positivity) (show 0≤2*κ by positivity) hker
  refine ⟨εcap,hεcap,L,hL,W,hW,N,hN,?_⟩
  intro ε a η c q w ψ Q Tk V P B hε hε' hη hq hw hψ hQ hP hP0 hPB hPM hQP
    hB hB0 hBM hdr hEq hV hwB hψB
  obtain ⟨w₀,G,hws,hLap,hval,hGm,hG0,hG5,hGrad⟩:=
    hNew P hP hP0 hPB hPM c Q hQ hQP
  obtain ⟨hFm,hF0,hF5⟩:=flatPotentialMomentFive_drift_majorant B G hB hGm hB0 hG0 hNB hN hBM hG5
  let F:=fun z=>B z+4*G z
  let b:=angularLogDrift q
  let w':=w-(fun _=>a)
  have hw':ContDiff ℝ ∞ w':=hw.sub contDiff_const
  have Hbd:∀x∈ball c 1,|w' x-w₀ x|≤U+W:=by
    intro x hx
    exact (abs_sub _ _).trans (add_le_add (hwB x hx) (hval x hx))
  have Hdr:∀x∈ball c 1,‖b x‖+4*‖fderiv ℝ w₀ x‖≤F (projection x):=by
    intro x hx
    have hPos:0<q x:=(hEq x hx).1
    have H1:‖b x‖≤B (projection x):=by
      rw [show b x=angularLogDrift q x from rfl,angularLogDrift_norm (hq.differentiable (by simp) x) hPos]
      exact hdr x hx
    exact add_le_add H1 (mul_le_mul_of_nonneg_left (hGrad x hx) (by norm_num))
  have H1:∀x∈ball c 1,|Δ (w'-w₀) x|≤‖b x‖*‖fderiv ℝ (w'-w₀) x‖+
      ‖b x‖*‖fderiv ℝ w₀ x‖+(2*κ)*‖fderiv ℝ ψ x‖^2:=by
    intro x hx
    exact ((hEq x hx).newton_split_sources hw hws (hLap x hx) hm hη (hV x hx) (a:=a)).1
  have H2:∀x∈ball c 1,|Δ ψ x|≤(‖b x‖+4*‖fderiv ℝ w₀ x‖)*‖fderiv ℝ ψ x‖+
      4*‖fderiv ℝ (w'-w₀) x‖*‖fderiv ℝ ψ x‖:=by
    intro x hx
    exact ((hEq x hx).newton_split_sources hw hws (hLap x hx) hm hη (hV x hx) (a:=a)).2
  have HB:=H ε c w' w₀ ψ b F hε hε' (hw'.sub hws) hψ hFm hF0 hF5 Hbd hψB Hdr H1 H2
  refine ⟨w₀,G,hws,hLap,hval,hGm,hG0,hG5,hGrad,?_⟩
  intro x hx
  have hx1:x∈ball c 1:=mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by norm_num))
  have HD:fderiv ℝ (w'-w₀) x=fderiv ℝ (w-w₀) x:=by
    have E:w'-w₀=(w-w₀)-(fun _=>a):=by ext z;dsimp[w'];ring
    rw [E]
    exact (((hw.sub hws).differentiable (by simp) x).hasFDerivAt.sub_const a).fderiv
  have HT:=(hEq x hx1).energy_norm_bounds hm hη (hV x hx1)
  have Hx:=HB x hx
  rw [HD] at Hx
  refine ⟨Hx.1,Hx.2,HT.1,HT.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) Hx.2 2) hκ

theorem projected_unitAngular_coupledEstimate {p:ℕ}(hp:0<p)
    {projection:Euclidean (p+2)→Euclidean 2}(hproj:Measurable projection)
    {C M NB U m:ℝ}(hC:0≤C)(hM:0≤M)(hNB:0≤NB)(hU:0≤U)(hm:0<m)
    (hker:HasFlatLiftKernelBounds projection p C):
    UnitAngularCoupledEstimate projection M NB U m:=
  unitAngular_coupledEstimate_of_newton hproj hC hNB hU hm
    (fun c r f hf=>(hker c r f hf).2) (projected_unitAngular_newtonEstimate hp hproj hC hM hker)

theorem planar_unitAngular_coupledEstimate {M NB U m:ℝ}
    (hM:0≤M)(hNB:0≤NB)(hU:0≤U)(hm:0<m):
    UnitAngularCoupledEstimate (id:Plane→Plane) M NB U m:=
  unitAngular_coupledEstimate_of_newton (p:=0) measurable_id (C:=1) (by norm_num) hNB hU hm
    (fun c r f _=>by simpa only [id_eq,ENNReal.ofReal_one,one_mul] using
      (planar_inverse_kernel_projection c r f).le) (planar_unitAngular_newtonEstimate hM)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
