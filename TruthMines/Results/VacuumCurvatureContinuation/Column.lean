module

public import TruthMines.Results.VacuumCurvatureContinuation.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Control of the spatial connection norm by vertical transport -/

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

namespace Average

variable {R t s : ℝ} {f g : V → ℝ}

theorem column_four (hg : ContinuousOn g (cone R)) (ht : t ∈ Time.span R)
    (hs : s ∈ Icc (-R) t) :
    four (fun x => g (event s ((-t) • x))) ≤
      Time.weight (-3/4) t * Time.load (cost g) s := by
  have hs' := Time.earlier ht hs
  let b := (-t) / (-s)
  have hp := neg_pos.mpr ht.2
  have hq := neg_pos.mpr hs'.2
  have hb : 0 < b := div_pos hp hq
  have hl : b ≤ 1 := (div_le_one hq).mpr (neg_le_neg hs.2)
  have hm (x : Space) : event s ((-t) • x) = location s (mix b 0 x) := by
    rw [location,mix,smul_zero,zero_add,smul_smul,show (-s)*b = -t by
      unfold b;rw [mul_div_cancel₀ _ hq.ne']]
  simp_rw [hm]
  refine (sample_bound_four (profile_cont hg hs') (x := 0)
    (in_ball.mpr (by simp)) ⟨hb.le,hl⟩ hb).trans_eq ?_
  change moment g s * b ^ (-3/4:ℝ) = _
  have hh : b ^ (-3/4:ℝ) = Time.weight (-3/4) t * Time.weight (3/4) s := by
    unfold b Time.weight
    rw [Real.div_rpow hp.le hq.le,div_eq_mul_inv,← Real.rpow_neg hq.le]
    norm_num
  rw [hh,Time.load,cost,← mul_assoc (Time.weight _ s),mul_comm (Time.weight _ s),
    Time.weight_time hs'.2]
  norm_num
  ring

theorem column_estimate (hf : ContinuousOn f (cone R)) (hn : ∀ p ∈ cone R, 0 ≤ f p)
    (hg : ContinuousOn g (cone R)) (ht : t ∈ Time.span R)
    (he : ∀ x ∈ ball, f (location t x) ≤ f (event (-R) ((-t) • x)) +
      ∫ s in (-R)..t, g (event s ((-t) • x))) :
    moment f t ≤ Time.envelope R (Time.weight (3/4) (-R) * moment f (-R)) (cost g) t := by
  let G := fun s x => g (event s ((-t) • x))
  let k := fun x => f (event (-R) ((-t) • x))
  let q := fun s => Time.weight (-3/4) t * Time.load (cost g) s
  have hG : ContinuousOn G.uncurry (Icc (-R) t ×ˢ ball) := by
    refine hg.comp (f := fun p : ℝ × Space => event p.1 ((-t) • p.2)) ?_
      (fun _ h => scaled_early ht h.2 h.1)
    simp only [event_sum]
    fun_prop
  have hk : ContinuousOn k ball := by
    refine hf.comp (f := fun x => event (-R) ((-t) • x)) ?_
      (fun _ h => scaled_early ht h (left_mem_Icc.mpr ht.1))
    simp only [event_sum]
    fun_prop
  have hq : ContinuousOn q (Icc (-R) t) :=
    (((Time.weight_cont R (-1/4)).mul (cost_cont hg)).mono (Time.earlier ht)).const_mul _
  refine (vertical ht.1 hG (profile_cont hf ht) (fun _ h => hn _ (scaled_mem ht h))
    hk hq (fun _ h => column_four hg ht h) he).trans ?_
  have hi := column_four hf ht (left_mem_Icc.mpr ht.1)
  have hm : Time.load (cost f) (-R) = Time.weight (3/4) (-R) * moment f (-R) := by
    rw [Time.load,cost,← mul_assoc,mul_comm (Time.weight _ _),
      Time.weight_time (ht.1.trans_lt ht.2)]
    norm_num
  rw [hm] at hi
  rw [Time.envelope,Time.bank,mul_add]
  unfold q Time.total
  rw [intervalIntegral.integral_const_mul]
  exact add_le_add hi le_rfl

end Average

end TruthMines.Results.VacuumCurvatureContinuation
