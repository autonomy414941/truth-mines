/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CenterCoverMultiplicity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

/-! # The surviving topological offset in the box defect

The two box volumes are V and 2V. Each monopole-free partition carries
|A|^(3V-3) coboundaries and |A|^6 periods. Keeping the failure mass and
the dressed period ratios explicit gives +3 log |A|, not zero.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.CenterCover

open TruthMines.Core.MeasureTheory.GaugeTheory
open scoped BigOperators Topology
open Filter

variable {A : Type*} [AddCommGroup A] [Fintype A]

/-- The actual closed-cochain offset for two boxes of double volume. -/
theorem closedFace_log_offset {S D : Fin 4 → ℕ} [∀ i, NeZero (S i)] [∀ i, NeZero (D i)]
    (hvol : Fintype.card (Site4D D) = 2 * Fintype.card (Site4D S)) :
    2 * Real.log (Nat.card (ClosedFace S A)) -
      Real.log (Nat.card (ClosedFace D A)) = 3 * Real.log (Fintype.card A) := by
  rw [card_closedFace,card_closedFace,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,hvol]
  push_cast
  ring

/-- The failure correction comes from the full normalized good-event mass. -/
def defectFailure (εS εD : ℝ) : ℝ :=
  -2 * Real.log (1-εS) + Real.log (1-εD)

theorem log_one_sub_bounds {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1/2) :
    -2*ε ≤ Real.log (1-ε) ∧ Real.log (1-ε) ≤ 0 := by
  have hp : 0 < 1-ε := by linarith
  refine ⟨?_, Real.log_nonpos hp.le (by linarith)⟩
  have h := Real.one_sub_inv_le_log_of_pos hp
  have hh : -2*ε ≤ 1-(1-ε)⁻¹ := by
    have hh' : 1/(1-ε) ≤ 1+2*ε := by
      apply (div_le_iff₀ hp).2
      nlinarith [mul_nonneg h0 (show 0 ≤ 1-2*ε by linarith)]
    rw [inv_eq_one_div]
    linarith
  exact hh.trans h

theorem defectFailure_abs_le {εS εD ε : ℝ}
    (hS : 0 ≤ εS) (hD : 0 ≤ εD) (hs : εS ≤ ε) (hd : εD ≤ ε) (hε : ε ≤ 1/2) :
    |defectFailure εS εD| ≤ 4*ε := by
  obtain ⟨hsl,hsu⟩ := log_one_sub_bounds hS (hs.trans hε)
  obtain ⟨hdl,hdu⟩ := log_one_sub_bounds hD (hd.trans hε)
  unfold defectFailure
  rw [abs_le]
  constructor <;> linarith

/-- Exact log-algebra of the genuine dressed period sums, with
positive good masses. Here q is the cardinality of the coefficient group. -/
theorem dressed_box_defect {V q : ℕ} (hV : 0 < V) (hq : 0 < q)
    {ZS ZD zS zD RS RD εS εD : ℝ}
    (hzS : 0 < zS) (hzD : 0 < zD) (hRS : 0 < RS) (hRD : 0 < RD)
    (hS : εS < 1) (hD : εD < 1)
    (hZS : ZS = (q:ℝ)^(3*V-3) * (q:ℝ)^6 * RS*zS/(1-εS))
    (hZD : ZD = (q:ℝ)^(3*(2*V)-3) * (q:ℝ)^6 * RD*zD/(1-εD)) :
    2*Real.log ZS - Real.log ZD =
      3*Real.log q + (2*Real.log zS - Real.log zD) +
        2*Real.log RS - Real.log RD + defectFailure εS εD := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hS' : 0 < 1-εS := by linarith
  have hD' : 0 < 1-εD := by linarith
  rw [hZS,hZD,Real.log_div (by positivity) hS'.ne',Real.log_div (by positivity) hD'.ne']
  rw [Real.log_mul (by positivity) hzS.ne',Real.log_mul (by positivity) hRS.ne',
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_mul (by positivity) hzD.ne',Real.log_mul (by positivity) hRD.ne',
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  have heS : (3*V-3:ℕ) + 3 = 3*V := by omega
  have heD : (3*(2*V)-3:ℕ) + 3 = 6*V := by omega
  have hs := congrArg (fun n : ℕ => (n:ℝ)) heS
  have hd := congrArg (fun n : ℕ => (n:ℝ)) heD
  push_cast at hs hd
  unfold defectFailure
  have hc : 2 * ((3*V-3:ℕ):ℝ) - ((3*(2*V)-3:ℕ):ℝ) = -3 := by linarith
  linear_combination hc * Real.log q

/-- Actual finite mean of the six-period ratios. -/
def periodRatioMean (r : FluxLabel A → ℝ) : ℝ :=
  (∑ ω, r ω) / (Fintype.card A : ℝ)^6

theorem periodRatioMean_tendsto_one (r : ℕ → FluxLabel A → ℝ)
    (hr : ∀ ω, Tendsto (fun n => r n ω) atTop (𝓝 1)) :
    Tendsto (fun n => periodRatioMean (r n)) atTop (𝓝 1) := by
  classical
  have h := tendsto_finsetSum Finset.univ (fun ω _ => hr ω)
  have hcard : Fintype.card (FluxLabel A) = Fintype.card A ^ 6 := by
    rw [Fintype.card_fun,TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.card_planeAxes]
  have hq : 0 < (Fintype.card A : ℝ) := by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0:A)⟩)
  have hh : Tendsto (fun n => ∑ ω, r n ω) atTop (𝓝 ((Fintype.card A : ℝ)^6)) := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,hcard,Nat.cast_pow] using h
  have hd := hh.div_const ((Fintype.card A : ℝ)^6)
  rw [div_self (pow_pos hq 6).ne'] at hd
  exact hd

/-- The confinement hypothesis is a genuine limit assumption, not a claim
proved by the covering algebra. It forces a nonzero offset if |A|>1. -/
theorem defect_offset_tendsto (α αhat : ℕ → ℝ) (rS rD : ℕ → FluxLabel A → ℝ)
    (εS εD : ℕ → ℝ)
    (hα : ∀ n, α n = 3*Real.log (Fintype.card A) + αhat n +
      2*Real.log (periodRatioMean (rS n)) - Real.log (periodRatioMean (rD n)) +
      defectFailure (εS n) (εD n))
    (hhat : Tendsto αhat atTop (𝓝 0))
    (hs : ∀ ω, Tendsto (fun n => rS n ω) atTop (𝓝 1))
    (hd : ∀ ω, Tendsto (fun n => rD n ω) atTop (𝓝 1))
    (heS : Tendsto εS atTop (𝓝 0)) (heD : Tendsto εD atTop (𝓝 0)) :
    Tendsto α atTop (𝓝 (3*Real.log (Fintype.card A))) := by
  have hs' := (Real.continuousAt_log (show (1:ℝ) ≠ 0 by norm_num)).tendsto.comp
    (periodRatioMean_tendsto_one rS hs)
  have hd' := (Real.continuousAt_log (show (1:ℝ) ≠ 0 by norm_num)).tendsto.comp
    (periodRatioMean_tendsto_one rD hd)
  have heS0 : Tendsto (fun n => 1-εS n) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub heS
  have heD0 : Tendsto (fun n => 1-εD n) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub heD
  have heS' := (Real.continuousAt_log (show (1:ℝ) ≠ 0 by norm_num)).tendsto.comp
    heS0
  have heD' := (Real.continuousAt_log (show (1:ℝ) ≠ 0 by norm_num)).tendsto.comp
    heD0
  rw [show α = fun n => 3*Real.log (Fintype.card A) + αhat n +
      2*Real.log (periodRatioMean (rS n)) - Real.log (periodRatioMean (rD n)) +
      defectFailure (εS n) (εD n) from funext hα]
  have hs0 : Tendsto (fun n => Real.log (periodRatioMean (rS n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.log_one] using hs'
  have hd0 : Tendsto (fun n => Real.log (periodRatioMean (rD n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.log_one] using hd'
  have hE0 : Tendsto (fun n => defectFailure (εS n) (εD n)) atTop (𝓝 0) := by
    have hSlog : Tendsto (fun n => Real.log (1-εS n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Real.log_one] using heS'
    have hDlog : Tendsto (fun n => Real.log (1-εD n)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Real.log_one] using heD'
    simpa [defectFailure,neg_mul] using (hSlog.const_mul (-2:ℝ)).add hDlog
  simpa using (((hhat.const_add (3*Real.log (Fintype.card A))).add
    (hs0.const_mul 2)).sub hd0).add hE0

end TruthMines.Results.YangMills4DMassGap.CenterCover
