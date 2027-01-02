/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFrozenVariationalComparison
public import TruthMines.Results.KerrDeSitterUniqueness.NativeWeakHarmonicGradientDecay3
import Mathlib.Tactic

/-! # Scalar frozen-coefficient energy and mean-oscillation recurrences

Ambrosio, Lecture Notes on Partial Differential Equations
(2009--2010), §10, (10.5)--(10.8). The correction is obtained from
the actual native Sobolev variational comparison. The frozen
homogeneous replacement has the existing weak harmonic gradient
decay. The quadratic energy and minimized ball oscillation of
the original weak gradient then have the announced recurrences.

The forcing error is centered at the actual prescribed value at
the center, as is appropriate for the subsequent Hölder data.
No regularity of an arbitrary L² representative is inferred. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal RealInnerProductSpace
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.Campanato

namespace TruthMines.Results.KerrDeSitterUniqueness.FrozenComparison

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem norm_add_sq_le (x y:E3):
    ‖x+y‖^2≤2*‖x‖^2+2*‖y‖^2:=by
  calc
    _≤(‖x‖+‖y‖)^2:=pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _≤_:=by nlinarith [sq_nonneg (‖x‖-‖y‖)]

private def fieldEnergy (f:E3→E3)(c:E3)(r:ℝ):ℝ:=
    ∫z in closedBall c r,‖f z‖^2

private theorem fieldEnergy_nonneg (f:E3→E3)(c:E3)(r:ℝ):
    0≤fieldEnergy f c r:=integral_nonneg fun _=>sq_nonneg _

private theorem fieldEnergy_mono {f:E3→E3}{c:E3}{ρ R:ℝ}
    (hρR:ρ≤R)(hf:MemLp f 2 (volume.restrict (closedBall c R))):
    fieldEnergy f c ρ≤fieldEnergy f c R:=
  setIntegral_mono_set hf.norm.integrable_sq
    (Eventually.of_forall fun _=>sq_nonneg _) (closedBall_subset_closedBall hρR).eventuallySubset

private theorem energy_le_of_split {μ:Measure E3}{f g h:E3→E3}
    (hf:MemLp f 2 μ)(hg:MemLp g 2 μ)(hh:MemLp h 2 μ)
    (he:f=ᵐ[μ]fun z=>g z+h z):
    (∫z,‖f z‖^2 ∂μ)≤2*(∫z,‖g z‖^2 ∂μ)+2*(∫z,‖h z‖^2 ∂μ):=by
  have hi:=hg.norm.integrable_sq
  have hj:=hh.norm.integrable_sq
  have H:(∫z,‖f z‖^2 ∂μ)≤∫z,2*‖g z‖^2+2*‖h z‖^2 ∂μ:=
    integral_mono_ae hf.norm.integrable_sq ((hi.const_mul 2).add (hj.const_mul 2)) (by
      filter_upwards [he] with z hz
      rw [hz]
      exact norm_add_sq_le _ _)
  rw [show (∫z,2*‖g z‖^2+2*‖h z‖^2 ∂μ)=
      (∫z,2*‖g z‖^2 ∂μ)+(∫z,2*‖h z‖^2 ∂μ) from
      integral_add (hi.const_mul 2) (hj.const_mul 2),
    integral_const_mul,integral_const_mul] at H
  exact H

private theorem oscillation_le_of_split {c:E3}{r:ℝ}{f g h:E3→E3}
    (hf:MemLp f 2 (volume.restrict (closedBall c r)))
    (hg:MemLp g 2 (volume.restrict (closedBall c r)))
    (hh:MemLp h 2 (volume.restrict (closedBall c r)))
    (he:f=ᵐ[volume.restrict (closedBall c r)]fun z=>g z+h z):
    ballL2Oscillation f c r≤2*ballL2Oscillation g c r+2*fieldEnergy h c r:=by
  let μ:=volume.restrict (closedBall c r)
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let m:=ballL2Mean g c r
  have hfg:(fun z=>f z-m)=ᵐ[μ]fun z=>(g z-m)+h z:=by
    filter_upwards [he] with z hz
    rw [hz]
    abel
  exact (ballL2Oscillation_minimal hf m).trans
    (energy_le_of_split (hf.sub (memLp_const m)) (hg.sub (memLp_const m)) hh hfg)

private theorem reverse_split {μ:Measure E3}{f g h:E3→E3}
    (he:f=ᵐ[μ]fun z=>g z+h z):
    g=ᵐ[μ]fun z=>f z+(-h z):=by
  filter_upwards [he] with z hz
  rw [hz]
  abel

private theorem packed_norm_sq (gu:Fin 3→E3→ℝ)(z:E3):
    ‖weakGradientVector3 gu z‖^2=∑i:Fin 3,(gu i z)^2:=by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.norm_eq_abs,sq_abs]
  rfl

private theorem correction_forcing_bound {c:E3}{R a0 ω:ℝ}
    (a:E3→ℝ)(ha:AEStronglyMeasurable a (volume.restrict (ball c R)))
    (_hω:0≤ω)(hmod:∀z∈ball c R,|a0-a z|≤ω)
    (Du F:Fin 3→E3→ℝ)
    (hDu:∀i,MemLp (Du i) 2 (volume.restrict (ball c R)))
    (hF:∀i,MemLp (F i) 2 (volume.restrict (ball c R))):
    let d:=weakGradientVector3 Du
    let f:=weakGradientVector3 F
    let G:=fun i z=>F i z-F i c+(a0-a z)*Du i z
    (∫z in ball c R,∑i:Fin 3,(G i z)^2)≤
      2*((∫z in closedBall c R,‖f z-f c‖^2)+ω^2*fieldEnergy d c R):=by
  intro d f G
  let μ:=volume.restrict (ball c R)
  let :IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hcoeff:MemLp (fun z=>a0-a z) ∞ μ:=by
    apply memLp_top_of_bound (aestronglyMeasurable_const.sub ha) ω
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    change ‖a0-a z‖≤ω
    simpa only [Real.norm_eq_abs] using hmod z hz
  have hG(i:Fin 3):MemLp (G i) 2 μ:=
    ((hF i).sub (memLp_const _)).add (hcoeff.mul (hDu i))
  have hd:MemLp d 2 μ:=weakGradientVector3_memLp hDu
  have hf:MemLp f 2 μ:=weakGradientVector3_memLp hF
  have hfc:MemLp (fun z=>f z-f c) 2 μ:=hf.sub (memLp_const _)
  have hi:Integrable (fun z=>∑i:Fin 3,(G i z)^2) μ:=
    integrable_finsetSum _ fun i _=>(hG i).integrable_sq
  have hJ:Integrable (fun z=>2*‖f z-f c‖^2+2*ω^2*‖d z‖^2) μ:=
    (hfc.norm.integrable_sq.const_mul 2).add (hd.norm.integrable_sq.const_mul (2*ω^2))
  have H:(∫z,∑i:Fin 3,(G i z)^2 ∂μ)≤∫z,2*‖f z-f c‖^2+2*ω^2*‖d z‖^2 ∂μ:=by
    apply integral_mono_ae hi hJ
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hvec:weakGradientVector3 G z=(f z-f c)+(a0-a z)•d z:=by
      ext i
      rfl
    rw [←packed_norm_sq,hvec]
    refine (norm_add_sq_le _ _).trans ?_
    rw [norm_smul,mul_pow,Real.norm_eq_abs]
    have hle:|a0-a z|^2≤ω^2:=pow_le_pow_left₀ (abs_nonneg _) (hmod z hz) 2
    have hp:=mul_le_mul_of_nonneg_right hle (sq_nonneg ‖d z‖)
    linarith
  have he:(∫z,2*‖f z-f c‖^2+2*ω^2*‖d z‖^2 ∂μ)=
      2*(∫z,‖f z-f c‖^2 ∂μ)+2*ω^2*(∫z,‖d z‖^2 ∂μ):=by
    rw [show (∫z,2*‖f z-f c‖^2+2*ω^2*‖d z‖^2 ∂μ)=
      (∫z,2*‖f z-f c‖^2 ∂μ)+(∫z,2*ω^2*‖d z‖^2 ∂μ) from
      integral_add (hfc.norm.integrable_sq.const_mul 2)
        (hd.norm.integrable_sq.const_mul (2*ω^2)),integral_const_mul,integral_const_mul]
  rw [he] at H
  unfold fieldEnergy
  rw [closedBall_three_restrict_eq_ball]
  change (∫z,∑i:Fin 3,(G i z)^2 ∂μ)≤2*((∫z,‖f z-f c‖^2 ∂μ)+ω^2*(∫z,‖d z‖^2 ∂μ))
  linarith

set_option maxHeartbeats 800000 in
/-- True scalar frozen-coefficient energy and centered-oscillation
recurrences in dimension three. The literal correction energy is
bounded by the actual coefficient variation and centered forcing
energy. The harmonic constant is independent of the ball and all
equation data. -/
theorem scalar_frozen_variational_decay_three:
    ∃C≥0,∀(c:E3){R lam ω M:ℝ},0<R→0<lam→0≤ω→0≤M→
      ∀(a:E3→ℝ),AEStronglyMeasurable a (volume.restrict (ball c R))→
      (∀z∈ball c R,|a z|≤M)→lam≤a c→(∀z∈ball c R,|a c-a z|≤ω)→
      ∀(u:E3→ℝ)(Du F:Fin 3→E3→ℝ),
      HasH1GradOn (ball c R) u Du→(∀i,MemLp (F i) 2 (volume.restrict (ball c R)))→
      (∀φ:E3→ℝ,IsSmoothTestOn (ball c R) φ→
        (∫z in ball c R,∑i:Fin 3,a z*Du i z*partialDeriv i φ z)=
          ∫z in ball c R,∑i:Fin 3,F i z*partialDeriv i φ z)→
      let d:=weakGradientVector3 Du
      let f:=weakGradientVector3 F
      let J:ℝ:=(∫z in closedBall c R,‖f z-f c‖^2)+ω^2*(∫z in closedBall c R,‖d z‖^2)
      MemLp d 2 (volume.restrict (closedBall c R)) ∧
      ∀ρ:ℝ,0<ρ→ρ≤R→
        (∫z in closedBall c ρ,‖d z‖^2)≤4*C*(ρ/R)^3*(∫z in closedBall c R,‖d z‖^2)+
          (8*C+4)/lam^2*J ∧
        ballL2Oscillation d c ρ≤4*C*(ρ/R)^5*ballL2Oscillation d c R+
          (8*C+4)/lam^2*J:=by
  obtain ⟨C,hC,H⟩:=weakHarmonic_gradient_ball_decay_three
  refine ⟨C,hC,?_⟩
  intro c R lam ω M hR hlam hω hM a ha hab hlama hmod u Du F hu hF hweak d f J
  let U:=ball c R
  have ha0:0<a c:=hlam.trans_le hlama
  obtain ⟨w,hval,hgrad,hsol,_,herror⟩:=
    scalar_frozen_variational_comparison c hR a hM ha hab ha0 u Du F hu hF hweak
  let v:=mkH1 hu-h1ZeroToH1 U w
  let dv:=weakGradientVector3 (fun i z=>ambientGrad v.1 i z)
  let dw:=weakGradientVector3 (fun i z=>ambientGrad w.1 i z)
  have hd:MemLp d 2 (volume.restrict (closedBall c R)):=by
    rw [closedBall_three_restrict_eq_ball]
    exact weakGradientVector3_memLp fun i=>(hu.2 i).1
  obtain ⟨hv,hdecay⟩:=H c hR _ _ hsol
  have hvR:MemLp dv 2 (volume.restrict (closedBall c R)):=hv
  have hwR:MemLp dw 2 (volume.restrict (closedBall c R)):=by
    rw [closedBall_three_restrict_eq_ball]
    exact weakGradientVector3_memLp fun _=>Lp.memLp _
  have he:d=ᵐ[volume.restrict (closedBall c R)]fun z=>dv z+dw z:=by
    rw [closedBall_three_restrict_eq_ball]
    filter_upwards [ae_all_iff.mpr hgrad] with z hz
    ext i
    exact hz i
  have hrev:=reverse_split he
  have hwpos:0≤fieldEnergy dw c R:=fieldEnergy_nonneg _ _ _
  have hforce:=correction_forcing_bound a ha hω hmod Du F (fun i=>(hu.2 i).1) hF
  have hWE: (a c)^2*fieldEnergy dw c R≤2*J:=by
    unfold fieldEnergy
    rw [closedBall_three_restrict_eq_ball]
    change (a c)^2*(∫z in ball c R,‖weakGradientVector3 (fun i z=>ambientGrad w.1 i z) z‖^2)≤2*J
    simp_rw [packed_norm_sq]
    exact herror.trans hforce
  have hlam2:lam^2≤(a c)^2:=pow_le_pow_left₀ hlam.le hlama 2
  have hEw:fieldEnergy dw c R≤2/lam^2*J:=by
    have H2:lam^2*fieldEnergy dw c R≤2*J:=
      (mul_le_mul_of_nonneg_right hlam2 hwpos).trans hWE
    rw [show 2/lam^2*J = 2*J/lam^2 by ring]
    apply (le_div_iff₀ (pow_pos hlam 2)).2
    simpa only [mul_comm] using H2
  have hEv:fieldEnergy dv c R≤2*fieldEnergy d c R+2*fieldEnergy dw c R:=by
    have H2:=energy_le_of_split hvR hd hwR.neg hrev
    simpa only [fieldEnergy,Pi.neg_apply,norm_neg] using H2
  have hOv:ballL2Oscillation dv c R≤2*ballL2Oscillation d c R+2*fieldEnergy dw c R:=by
    have H2:=oscillation_le_of_split hvR hd hwR.neg hrev
    simpa only [fieldEnergy,Pi.neg_apply,norm_neg] using H2
  refine ⟨hd,?_⟩
  intro ρ hρ hρR
  let θ:=ρ/R
  have hθ:0≤θ:=div_nonneg hρ.le hR.le
  have hθ1:θ≤1:=(div_le_iff₀ hR).2 (by simpa using hρR)
  have hθ3:θ^3≤1:=by simpa using pow_le_pow_left₀ hθ hθ1 3
  have hθ5:θ^5≤1:=by simpa using pow_le_pow_left₀ hθ hθ1 5
  have hsub:volume.restrict (closedBall c ρ)≤volume.restrict (closedBall c R):=
    Measure.restrict_mono (closedBall_subset_closedBall hρR) le_rfl
  have hdρ:=hd.mono_measure hsub
  have hvρ:=hvR.mono_measure hsub
  have hwρ:=hwR.mono_measure hsub
  have heρ:=he.filter_mono (ae_mono hsub)
  have hWs:=fieldEnergy_mono hρR hwR
  have hEd:fieldEnergy d c ρ≤2*fieldEnergy dv c ρ+2*fieldEnergy dw c ρ:=
    energy_le_of_split hdρ hvρ hwρ heρ
  have hOd:=oscillation_le_of_split hdρ hvρ hwρ heρ
  have hde:=hdecay ρ hρ hρR
  have hdeE:fieldEnergy dv c ρ≤C*θ^3*fieldEnergy dv c R:=hde.1
  have hdeO:ballL2Oscillation dv c ρ≤C*θ^5*ballL2Oscillation dv c R:=hde.2
  have hbound:(4*C+2)*fieldEnergy dw c R≤(8*C+4)/lam^2*J:=by
    calc
      _≤(4*C+2)*(2/lam^2*J):=mul_le_mul_of_nonneg_left hEw (by positivity)
      _=_:=by ring
  constructor
  · change fieldEnergy d c ρ≤4*C*θ^3*fieldEnergy d c R+(8*C+4)/lam^2*J
    calc
      _≤2*fieldEnergy dv c ρ+2*fieldEnergy dw c ρ:=hEd
      _≤2*(C*θ^3*fieldEnergy dv c R)+2*fieldEnergy dw c R:=by linarith
      _≤2*(C*θ^3*(2*fieldEnergy d c R+2*fieldEnergy dw c R))+2*fieldEnergy dw c R:=by
        have hh:=mul_le_mul_of_nonneg_left hEv (show 0≤C*θ^3 by positivity)
        linarith
      _≤4*C*θ^3*fieldEnergy d c R+(4*C+2)*fieldEnergy dw c R:=by
        have hh:=mul_le_mul_of_nonneg_left hθ3 (show 0≤4*C*fieldEnergy dw c R by positivity)
        nlinarith
      _≤_:=by linarith
  · change ballL2Oscillation d c ρ≤4*C*θ^5*ballL2Oscillation d c R+(8*C+4)/lam^2*J
    calc
      _≤2*ballL2Oscillation dv c ρ+2*fieldEnergy dw c ρ:=hOd
      _≤2*(C*θ^5*ballL2Oscillation dv c R)+2*fieldEnergy dw c R:=by linarith
      _≤2*(C*θ^5*(2*ballL2Oscillation d c R+2*fieldEnergy dw c R))+2*fieldEnergy dw c R:=by
        have hh:=mul_le_mul_of_nonneg_left hOv (show 0≤C*θ^5 by positivity)
        linarith
      _≤4*C*θ^5*ballL2Oscillation d c R+(4*C+2)*fieldEnergy dw c R:=by
        have hh:=mul_le_mul_of_nonneg_left hθ5 (show 0≤4*C*fieldEnergy dw c R by positivity)
        nlinarith
      _≤_:=by linarith

end TruthMines.Results.KerrDeSitterUniqueness.FrozenComparison
end
