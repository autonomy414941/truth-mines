module

public import TruthMines.Results.VacuumCurvatureContinuation.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Cancellation of the Jacobian against the local mean normalization -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Average

variable {a r s t R : ℝ} {f : Space → ℝ} {g : V → ℝ}

theorem cutoff_scale (ha : 0 < a) (r : ℝ) (z x : Space) :
    cutoff (a*r) (a • z) (a • x) = cutoff r z x := by
  unfold cutoff
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha,
    mul_div_mul_left _ _ ha.ne']

theorem mask_scale (hf : ContinuousOn f ball) (hr : 0 < r) (ha : 0 < a) (hl : a ≤ 1)
    {z : Space} (hz : z ∈ ball) :
    two (masked r z (fun x => f (a • x))) ≤ peakRms f (a*r) * Real.sqrt (r^3) := by
  have hs : a ∈ Icc (0:ℝ) 1 := ⟨ha.le,hl⟩
  have hh := sample_two (masked_cont hf (a*r) (a • z)) (x := 0)
    (in_ball.mpr (by simp)) hs ha
  simp only [mix,smul_zero,zero_add,masked,cutoff_scale ha] at hh
  have hu := pow_le_pow_left₀ (two_nn _) (masked_rms hf (mul_pos ha hr) (shrink_into hz hs)) 2
  have hn := peak_nn hf (a*r)
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos ha 3)
  refine (hh.trans hu).trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  ring

def past (g : V → ℝ) (t s : ℝ) (x : Space) := g (event s ((-t) • x))

def ratio (t s : ℝ) := (-t)/(-s)

def traceRms (g : V → ℝ) (t r s : ℝ) := peakRms (profile g s) (ratio t s * r)

theorem ratio_mem (ht : t < 0) (hs : s ≤ t) : ratio t s ∈ Ioc (0:ℝ) 1 :=
  ⟨div_pos (neg_pos.mpr ht) (neg_pos.mpr (hs.trans_lt ht)),
    (div_le_one (neg_pos.mpr (hs.trans_lt ht))).mpr (neg_le_neg hs)⟩

theorem past_eq (g : V → ℝ) (t : ℝ) (hs : s < 0) :
    past g t s = fun x => profile g s (ratio t s • x) := by
  ext x
  rw [past,profile,location,smul_smul,ratio,mul_div_cancel₀ _ (neg_pos.mpr hs).ne']

theorem past_cont (hg : ContinuousOn g (cone R)) (ht : t ∈ Time.span R) :
    ContinuousOn (Function.uncurry (past g t)) (Icc (-R) t ×ˢ ball) := by
  refine hg.comp (f := fun p : ℝ × Space => event p.1 ((-t) • p.2)) ?_
    (fun _ h => scaled_early ht h.2 h.1)
  simp only [event_sum]
  fun_prop

theorem past_mask (hg : ContinuousOn g (cone R)) (ht : t ∈ Time.span R)
    (hs : s ∈ Icc (-R) t) (hr : 0 < r) {z : Space} (hz : z ∈ ball) :
    two (masked r z (past g t s)) ≤ traceRms g t r s * Real.sqrt (r^3) := by
  have he := Time.earlier ht hs
  have ha := ratio_mem ht.2 hs.2
  rw [past_eq _ _ he.2]
  exact mask_scale (profile_cont hg he) hr ha.1 ha.2 hz

end Average

end TruthMines.Results.VacuumCurvatureContinuation
