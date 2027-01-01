/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.SU2WilsonSandwich
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure

/-! Finite-volume energy bound with explicit volume-independent remainder. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Finset Set Filter
open scoped Topology
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

namespace TruthMines.Results.YangMills4DMassGap.BesselEnergy

variable (L : Fin 4 → ℕ) [∀ i,NeZero (L i)]

def totalDefect (U : GaugeConfig 2 L) : ℝ :=
  ∑ p : Plaquette4D L,(1-halfTrace (plaquetteHolonomy U p))

def meanEnergy (b : ℝ) : ℝ :=
  ∫ U,totalDefect L U ∂wilsonMeasure 2 L b

theorem continuous_totalDefect : Continuous (totalDefect L) := by
  have he : totalDefect L = fun U => wilsonAction 1 U := by
    funext U
    simp [totalDefect,wilsonAction,halfTrace]
  rw [he]
  exact continuous_wilsonAction 1

/-- Exact Gibbs exponential moment, hence the convex free-energy slope bound. -/
theorem energy_le_log_partition_difference {b : ℝ} (hb : 0<b) :
    meanEnergy L b ≤ 4/(3*b) *
      (Real.log (partitionFunction 2 L (b/4))-Real.log (partitionFunction 2 L b)) := by
  let ν := wilsonMeasure 2 L b
  let F (U : GaugeConfig 2 L) := (3*b/4)*totalDefect L U
  have hF : Continuous F := continuous_const.mul (continuous_totalDefect L)
  have hj := convexOn_exp.map_integral_le (μ := ν) Real.continuous_exp.continuousOn
    isClosed_univ (ae_of_all ν fun _ => mem_univ _)
    (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((Real.continuous_exp.comp hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hFint : (∫ U,F U ∂ν)=(3*b/4)*meanEnergy L b := by
    unfold F meanEnergy ν
    rw [integral_const_mul]
  have he : (∫ U,Real.exp (F U) ∂ν)=partitionFunction 2 L (b/4)/partitionFunction 2 L b := by
    unfold ν
    rw [integral_wilsonMeasure, wilsonExpectation]
    congr 1
    unfold partitionFunction
    apply integral_congr_ae
    exact ae_of_all _ fun U => by
      change Real.exp (F U)*Real.exp (-wilsonAction b U)=Real.exp (-wilsonAction (b/4) U)
      rw [← Real.exp_add]
      unfold F wilsonAction totalDefect
      simp only [halfTrace,Nat.cast_ofNat]
      congr 1
      ring
  rw [hFint,he] at hj
  have hlog := Real.strictMonoOn_log.monotoneOn (Real.exp_pos _)
    (div_pos (partitionFunction_pos 2 L _) (partitionFunction_pos 2 L _)) hj
  rw [Real.log_exp,Real.log_div (partitionFunction_pos 2 L _).ne'
    (partitionFunction_pos 2 L _).ne'] at hlog
  have hpos : 0<3*b := by positivity
  have hle : meanEnergy L b ≤
      (Real.log (partitionFunction 2 L (b/4))-Real.log (partitionFunction 2 L b))/(3*b/4) :=
    (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hlog)
  calc
    _ ≤ _ := hle
    _ = _ := by field_simp

/-- The finite volume correction is explicit and independent of the torus. -/
theorem meanEnergy_le (hL : ∀ i,2≤L i) {b : ℝ} (hb : 0<b) :
    meanEnergy L b ≤
      (6*Real.log 24/b)*(Fintype.card (Site4D L):ℝ)+
        4/(3*b)*(-3*Real.log (I (b/4))-Real.log (I (6*b))) := by
  let V := Fintype.card (Site4D L)
  have hV : 1≤V := Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hlo := partition_lower L hL hb
  have hhi := partition_upper L hL (show 0<b/4 by positivity)
  have hloglo := Real.strictMonoOn_log.monotoneOn
    (pow_pos (I_pos (show 0<6*b by positivity)) _) (partitionFunction_pos 2 L b) hlo
  have hloghi := Real.strictMonoOn_log.monotoneOn
    (partitionFunction_pos 2 L (b/4)) (pow_pos (I_pos (show 0<b/4 by positivity)) _) hhi
  rw [Real.log_pow] at hloglo hloghi
  have hp : 3≤3*V := by omega
  rw [Nat.cast_sub hp] at hloghi
  push_cast at hloglo hloghi
  have hdiff := logI_energy_window hb
  have hsum : Real.log (partitionFunction 2 L (b/4))-Real.log (partitionFunction 2 L b) ≤
      (9/2:ℝ)*Real.log 24*(V:ℝ)-3*Real.log (I (b/4))-Real.log (I (6*b)) := by
    have hVm := mul_le_mul_of_nonneg_left hdiff (show 0≤3*(V:ℝ) by positivity)
    dsimp [V] at hVm ⊢
    linarith
  refine (energy_le_log_partition_difference L hb).trans
    ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_)
  field_simp
  ring

/-- Literal unnormalized trace partition and the normalization in Theorem 5. -/
def tracePartition (b : ℝ) : ℝ :=
  ∫ U : GaugeConfig 2 L,Real.exp (b*∑ p : Plaquette4D L,halfTrace (plaquetteHolonomy U p))
    ∂configHaar 2 L

theorem partition_eq_tracePartition (b : ℝ) :
    partitionFunction 2 L b = tracePartition L b * Real.exp (-6*(Fintype.card (Site4D L):ℝ)*b) := by
  unfold partitionFunction tracePartition
  rw [← integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all _ fun U => by
    change Real.exp (-wilsonAction b U) = Real.exp (b*∑ p : Plaquette4D L,halfTrace (plaquetteHolonomy U p))*
      Real.exp (-6*(Fintype.card (Site4D L):ℝ)*b)
    rw [← Real.exp_add]
    unfold wilsonAction halfTrace
    rw [sum_sub_distrib,sum_const,card_univ,Wegner.card_plaquette4D]
    congr 1
    push_cast
    ring

end TruthMines.Results.YangMills4DMassGap.BesselEnergy
