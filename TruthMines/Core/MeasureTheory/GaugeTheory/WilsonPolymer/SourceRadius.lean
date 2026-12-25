module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.LogControl

/-! # Sharper surface cost on a common subdisk

For marked local observable expansions a rooted coefficient bound
of 1/21 rather than one cancels the degree-21 deletion cost. This
uses the same exact face-polymer Kotecký--Preiss proof with unequal
rates and retains a fixed substantial fraction of the pressure disk.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Vortex
open TruthMines.Core.Probability.StatMech
namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {L : Fin 4→ℕ} [∀ i,NeZero (L i)]

/-- Common finite local observable coupling radius, independent of
rank, support and volume. -/
def sourceRadius : ℝ := strongCouplingRadius/2

theorem sourceRadius_pos : 0<sourceRadius :=
  div_pos strongCouplingRadius_pos (by norm_num)

theorem sourceRadius_le_strongCouplingRadius : sourceRadius≤strongCouplingRadius := by
  unfold sourceRadius
  linarith [strongCouplingRadius_pos]

private theorem source_weight_exp_two (β : ℂ) (hβ : ‖β‖≤sourceRadius) :
    842*(4*‖β‖*Real.exp 2)≤1 := by
  have hR : strongCouplingRadius≤1/(1684*Real.exp 2) := min_le_right _ _
  have h := (le_div_iff₀ (by positivity : 0<1684*Real.exp 2)).mp hR
  have hb : 2*‖β‖≤strongCouplingRadius := by
    unfold sourceRadius at hβ
    linarith
  have hm := mul_le_mul_of_nonneg_right hb (show 0≤Real.exp 2 from (Real.exp_pos _).le)
  nlinarith

theorem source_weight_small (β : ℂ) (hβ : ‖β‖≤sourceRadius) :
    (4*‖β‖*Real.exp 1)≤1/800 := by
  have he := Real.exp_le_exp.mpr (show (1:ℝ)≤2 by norm_num)
  have h := mul_le_mul_of_nonneg_left he (show (0:ℝ)≤4*‖β‖ by positivity)
  have h₂ := source_weight_exp_two β hβ
  linarith

/-- The actual weighted criterion on the source disk, with
a(P)=|P|/21 and d(P)=|P|. -/
theorem wilson_source_kp_condition {N : ℕ} (hN : 1≤N) (β : ℂ)
    (hβ : ‖β‖≤sourceRadius) :
    KoteckyPreissCondition (incompatGraph (faceGraph L))
      (fun P : FacePolymer L=>‖occupiedActivity N β P.val‖*Real.exp (P.val.card:ℝ))
      (fun P=>(1/21)*(P.val.card:ℝ)) := by
  let r := 4*‖β‖*Real.exp ((1:ℝ)/21+1)
  have hr : 0≤r := by positivity
  have he := Real.exp_le_exp.mpr (show (1:ℝ)/21+1≤2 by norm_num)
  have h := mul_le_mul_of_nonneg_left he (show (0:ℝ)≤4*‖β‖ by positivity)
  have h842 := source_weight_exp_two β hβ
  have hr842 : 842*r≤1 := by dsimp [r]; linarith
  have hSmall : (20:ℝ)^2*r<1 := by norm_num; linarith
  have hRate : (400*((1:ℝ)/21)+21)*r≤1/21 := by norm_num; linarith
  simpa only [one_mul] using weighted_kp_condition_of_rate (L:=L) (4*‖β‖) (1/21) 1
    (by positivity) hSmall hRate (fun P=>occupiedActivity N β P.val)
    (fun P=>norm_occupiedActivity_le hN β
      (hβ.trans (sourceRadius_le_strongCouplingRadius.trans strongCouplingRadius_le_half)) P.val)

/-- The sharper genuine face deletion bound on the common
local-observable disk. -/
theorem norm_log_sub_log_le_source_deleted {N : ℕ} (hN : 1≤N) (β : ℂ)
    (hβ : ‖β‖≤sourceRadius) {A B : Finset (Plaquette4D L)} (hAB : A⊆B) :
    ‖wilsonClusterLog N β B-wilsonClusterLog N β A‖≤((1:ℝ)/21)*((B\A).card:ℝ) :=
  norm_log_sub_log_le_deleted_of_condition hN β (hβ.trans sourceRadius_le_strongCouplingRadius)
    (1/21) (wilson_source_kp_condition hN β hβ) hAB

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
