/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialAxialProductDrift
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalDriftHolder
import Mathlib.Tactic

/-! No singular source is present in the regular axial logarithm
equation on horizon and interior charts. Its exact product
identity and explicit value, logarithmic drift, potential and
twist caps directly give a genuine local C1 Holder estimate. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff ENNReal NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

/-- Bounded-source analogue of the first radial axial bootstrap.
All fields and both first-order and second-order operators are
the actual Euclidean ones; the drift and product equation are
not replaced by a bound on the unknown derivative. -/
theorem axialProduct_noNormal_holder_twenty {n:ℕ}(hn:3≤n)(hn4:n≤4)
    {R M B Pcap Tcap:ℝ}(hR:0<R)(hM:0≤M)(hB:0≤B)(hP:0≤Pcap)(hT:0≤Tcap):
    ∃C:ℝ≥0,∀(c:Euclidean n)(q v Q T:Euclidean n→ℝ),
      ContDiff ℝ ∞ q→ContDiff ℝ ∞ v→
      (∀z∈ball c R,0<q z∧‖fderiv ℝ q z‖/q z≤B)→
      (∀z∈closedBall c R,|v z|≤M)→
      (∀z∈ball c R,|Q z|≤Pcap∧|T z|≤Tcap)→
      (∀z∈ball c R,Δ (fun w=>q w*v w) z=
        conductivityDiv v q z-q z*Q z/2-2*q z*T z)→
      (∀z∈closedBall c (R/32),|v z|≤(C:ℝ)∧‖fderiv ℝ v z‖≤(C:ℝ))∧
      HolderOnWith C (Real.toNNReal (1-(n:ℝ)/20)) (fderiv ℝ v) (closedBall c (R/32)):=by
  let A:=Pcap/2+2*Tcap
  let P:=A^(20:ℝ)*volume.real (ball (0:Euclidean n) R)
  have hA:0≤A:=by dsimp [A];positivity
  have hP0:0≤P:=by dsimp [P];positivity
  have hnp:(n:ℝ)<20:=by
    have h:(n:ℝ)≤4:=by exact_mod_cast hn4
    linarith
  have hpq:(20:ℝ).HolderConjugate (20/19:ℝ):=by rw [Real.holderConjugate_iff];norm_num
  obtain ⟨C,HC⟩:=euclidean_linearDrift_C1_holder_bound hn hnp hpq hR hM
    (show 0≤4*B by positivity) hP0
  refine ⟨C,?_⟩
  intro c q v Q T qs vs hq hv hQT hEq
  let :IsFiniteMeasure (volume.restrict (ball c R)):=isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hf:MemLp (fun _:Euclidean n=>A) (ENNReal.ofReal (20:ℝ)) (volume.restrict (ball c R)):=memLp_const _
  have hF:(∫z in ball c R,|A|^(20:ℝ))≤P:=by
    rw [abs_of_nonneg hA,setIntegral_const,smul_eq_mul,measureReal_def,Measure.addHaar_ball_center volume c,←measureReal_def]
    exact (mul_comm _ _).le
  apply HC c v (fun _=>A) vs hv hf hF
  intro z hz
  have Hp:=hq z hz
  have He:=axialProduct_euclidean_drift_bound qs vs Hp.1 hB hn4 Hp.2 (N:=0) (by simpa using hEq z hz)
  simp only [zero_div,abs_zero,add_zero] at He
  rw [abs_of_nonneg hA]
  dsimp [A]
  linarith [He,(hQT z hz).1,(hQT z hz).2]

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
