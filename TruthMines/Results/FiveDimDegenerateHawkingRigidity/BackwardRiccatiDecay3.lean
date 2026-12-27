/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiOperatorJets3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace BackwardRiccati

/-- The growing Riccati scale overwhelms every moderate symbol. This is
a limit in the mode index, not an assumption on the unknown fields. -/
theorem superexp_tendsto_zero {B P ρ c : ℝ} (hP : 0<P) (hρ : 1<ρ) (hc : 0<c) :
    Tendsto (fun n : ℕ => B*P^n*Real.exp (-c*ρ^n)) atTop (𝓝 0) := by
  let s := Real.log P/Real.log ρ
  have hρ0 : 0<ρ := by linarith
  have hlog : Real.log ρ≠0 := (Real.log_pos hρ).ne'
  have he (n : ℕ) : (ρ^n)^s=P^n := by
    rw [Real.rpow_def_of_pos (pow_pos hρ0 n),Real.log_pow]
    have h : s*((n:ℝ)*Real.log ρ)=(n:ℝ)*Real.log P := by
      dsimp [s]
      field_simp [hlog]
    rw [mul_comm, h,Real.exp_nat_mul,Real.exp_log hP]
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s c hc).comp
    (tendsto_pow_atTop_atTop_of_one_lt hρ)
  have hh := tendsto_const_nhds (x := B) |>.mul h
  convert hh using 1
  · funext n
    simp only [Function.comp_apply,he]
    ring
  · simp

namespace NativeModeChain
variable {M : DegenerateHorizonModelOpData}

theorem scale_tendsto (C : NativeModeChain M) :
    Tendsto C.S atTop atTop := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt C.ρ_gt).const_mul_atTop (C.scale_pos 0)
  exact h.congr fun n => (C.scale_eq n).symm

theorem weighted_decay (C : NativeModeChain M) {B P c : ℝ} (hP : 0<P) (hc : 0<c) :
    Tendsto (fun n : ℕ => B*P^n*Real.exp (-c*C.S n)) atTop (𝓝 0) := by
  have h := superexp_tendsto_zero (B := B) hP C.ρ_gt (mul_pos hc (C.scale_pos 0))
  apply h.congr
  intro n
  rw [C.scale_eq n]
  congr 2
  ring

theorem switchWeight_decay (C : NativeModeChain M) {B P : ℝ} (hP : 0<P) :
    Tendsto (fun n : ℕ => B*P^n*C.switchWeight n) atTop (𝓝 0) :=
  C.weighted_decay hP (div_pos (mul_pos C.κ_pos C.h_pos) (by norm_num))

theorem amplitudeWeight_decay (C : NativeModeChain M) {B P : ℝ} (hP : 0<P) :
    Tendsto (fun n : ℕ => B*P^n*C.amplitudeWeight n) atTop (𝓝 0) :=
  C.weighted_decay hP (div_pos (mul_pos C.κ_pos C.L_pos) (mul_pos (by norm_num) (pow_pos (by linarith [C.ρ_gt]) 2)))

theorem switchWeight_le_one (C : NativeModeChain M) (n : ℕ) : C.switchWeight n≤1 := by
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
    (div_nonneg (mul_nonneg C.κ_pos.le C.h_pos.le) (by norm_num))) (C.scale_pos n).le

theorem amplitudeWeight_succ_le (C : NativeModeChain M) (n : ℕ) :
    C.amplitudeWeight (n+1)≤C.amplitudeWeight n := by
  unfold amplitudeWeight
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left
  · rw [C.scale_succ n]
    exact le_mul_of_one_le_left (C.scale_pos n).le C.ρ_gt.le
  · exact neg_nonpos.mpr (div_nonneg (mul_nonneg C.κ_pos.le C.L_pos.le) (by positivity))

/-- Eventually any moderate prefactor times an exponentially decaying
native-mode weight is bounded by the square of physical radius throughout
the moving band. -/
theorem weight_radial_flat (C : NativeModeChain M) {B P c : ℝ} (hP : 0<P) (hc : 0<c) :
    ∃ N : ℕ, ∀ n≥N, ∀ r∈C.radialBand n, B*P^n*Real.exp (-c*C.S n)≤r^2 := by
  have hP' : 0<P*Real.exp (2*C.L) := mul_pos hP (Real.exp_pos _)
  have ht := C.weighted_decay (B := B*Real.exp (2*(C.t 0+C.h))) hP' hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 1 zero_lt_one)
  refine ⟨N,fun n hn r hr => ?_⟩
  have h := hN n hn
  rw [mul_pow,← Real.exp_nat_mul] at h
  have hx : Real.exp (2*(C.t 0+C.h))*Real.exp ((n:ℝ)*(2*C.L))=Real.exp (2*(C.t n+C.h)) := by
    rw [← Real.exp_add,C.time_eq n]
    congr 1
    ring
  have h' : (B*P^n*Real.exp (-c*C.S n))*Real.exp (2*(C.t n+C.h))<1 := by
    rw [←hx]
    linarith only [show (B*Real.exp (2*(C.t 0+C.h))*(P^n*Real.exp ((n:ℝ)*(2*C.L)))*Real.exp (-c*C.S n)) =
      (B*P^n*Real.exp (-c*C.S n))*(Real.exp (2*(C.t 0+C.h))*Real.exp ((n:ℝ)*(2*C.L))) by ring,h]
  have h'' := (lt_div_iff₀ (Real.exp_pos (2*(C.t n+C.h)))).mpr h'
  have hE : 1/Real.exp (2*(C.t n+C.h))=(Real.exp (-(C.t n+C.h)))^2 := by
    rw [one_div,← Real.exp_neg,← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hE] at h''
  exact h''.le.trans (pow_le_pow_left₀ (Real.exp_pos _).le hr.1.le _)

end NativeModeChain

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
