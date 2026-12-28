module

public import TruthMines.Results.VacuumHarmonicContinuation.WaveBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two energy inequalities and the missing time derivative -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

theorem trace_solve (A : Arr (r+2)) (I : Fin r → Idx) :
    slice A 0 0 I = (∑ i : J, slice A i.succ i.succ I) - tr A I := by
  unfold tr
  rw [Fin.sum_univ_succ (n := 3)]
  simp [sign,slice,row]

theorem missing_component {A : Arr (r+2)} {x y : ℝ}
    (ht : Fits (tr A) x) (hc : Fits (curl A) y) :
    size A ≤ 2^(r+2)*(3*side A+x+y) := by
  apply Fits.size_le
  have hs := side_nn A
  have hx := ht.nn
  have hy := hc.nn
  have hi (i : J) := (fits_size (row A i.succ)).le (cut_spatial A i)
  apply fits_cons
  refine Fin.cases ?_ (fun i => (hi i).le (by linarith))
  apply fits_cons
  refine Fin.cases ?_ (fun i => ?_)
  · intro I
    change |slice A 0 0 I| ≤ _
    rw [trace_solve]
    exact (bound_sub (sum_abs3 fun i => (hi i).cut i.succ I) (ht I)).trans
      (le_add_of_nonneg_right hy)
  intro I
  have he := bound_add (((hc.cut 0).cut i.succ) I) ((hi i).cut 0 I)
  change |slice (curl A) 0 i.succ I + slice A i.succ 0 I| ≤ _ at he
  rw [curl_slice,Pi.sub_apply,sub_add_cancel] at he
  exact he.trans (by linarith)

def energyK (Λ : ℝ) := 10000000 * (1+Λ)^3

variable {Λ : ℝ} (h : Region g U) (hp : p ∈ U)
  (hn : 0 < admLapse4 g p) (hl : admLapse4 g p ≤ Λ) (hw : waveTime g U)
include h hp hn hl hw

theorem low_div : |divergence g (vector g (waveFlow g 2)) p| ≤
    energyK Λ * mag g 2 p * mag g 3 p ^ 2 := by
  refine (pulse_est h hp hn hl (r := 2) (force_low h hp hn hl hw)).trans ?_
  have hb := hn.le.trans hl
  have hy := mag_nn g 2 p
  have hs := mag_nn g 3 p
  apply sub_nonneg.mp
  dsimp only [energyK,waveK,source₂,W₀]
  push_cast
  ring_nf
  positivity

theorem high_div : |divergence g (vector g (waveFlow g 4)) p| ≤
    energyK Λ * mag g 5 p * source₄ (mag g 2 p) (mag g 3 p) (mag g 4 p) (mag g 5 p) := by
  refine (pulse_est h hp hn hl (r := 4) (force_high h hp hn hl hw)).trans ?_
  have hb := hn.le.trans hl
  have hy := mag_nn g 2 p
  have hs := mag_nn g 3 p
  have hj := mag_nn g 4 p
  have hl' := mag_nn g 5 p
  apply sub_nonneg.mp
  dsimp only [energyK,waveK,source₄,W₀]
  push_cast
  ring_nf
  positivity

theorem recover_time : mag g 4 p ≤
    energyK Λ * (side (T g 4 p) + mag g 2 p * mag g 3 p) := by
  refine (missing_component (force_low h hp hn hl hw) (force_curl h hp hn hl 2)).trans ?_
  have hb := hn.le.trans hl
  have hy := mag_nn g 2 p
  have hs := mag_nn g 3 p
  have hf := side_nn (T g 4 p)
  apply sub_nonneg.mp
  unfold energyK waveK source₂ W₀
  push_cast
  ring_nf
  positivity

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
