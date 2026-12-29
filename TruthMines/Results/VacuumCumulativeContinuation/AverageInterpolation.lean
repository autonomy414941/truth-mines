module

public import TruthMines.Results.VacuumCumulativeContinuation.BallAverages
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Dual L-fourth estimates for the backward averaging operator -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar
variable {t : ℝ} {U : Set Vec3} {f G : Vec3 → ℝ}

variable {s a : ℝ}

theorem sample_ltwo (hs : 0 ≤ s) (hf : ContinuousOn f (ballAt (t-s)))
    (ha : (body (t-s)).ltwo f ≤ a) :
    (body t).ltwo (sampleBall s f) ≤ averageCost*a := by
  let F := sampleBall s f
  let L := (body t).ltwo F
  have hc : ContinuousOn F (ballAt t) := sample_cont hs hf
  have hxy : ContinuousOn (fun z : Vec3 × Vec3 => F z.1 * f (z.1+s • z.2)) (ballAt t ×ˢ disk) :=
    (hc.comp continuousOn_fst (fun _ h => h.1)).mul
      (hf.comp (by fun_prop) fun _ h => in_segment hs h.1 h.2)
  have h₁ : L ^ 2 = ∫ y in disk, ∫ x in ballAt t, F x * f (x+s • y) := by
    rw [← swap_balls (F := fun x y => F x * f (x+s • y)) hxy]
    unfold L
    rw [(body t).ltwo_sq,body_eq]
    simp_rw [integral_const_mul,sq]
    rfl
  have h₂ : L ^ 2 ≤ diskVol * (L*a) := by
    rw [h₁,← disk_const]
    have hyx : ContinuousOn (fun z : Vec3 × Vec3 => F z.2 * f (z.2+s • z.1)) (disk ×ˢ ballAt t) :=
      hxy.comp (by fun_prop : ContinuousOn Prod.swap _) (fun _ h => ⟨h.2,h.1⟩)
    have hd := continuousOn_setIntegral_closedBall (isCompact_closedBall _ _) _ _ hyx
    refine setIntegral_mono_on (hd.integrableOn_compact (isCompact_closedBall _ _))
      (continuousOn_const.integrableOn_compact (isCompact_closedBall _ _))
      measurableSet_closedBall (fun y hy => ?_)
    have hy' : MapsTo (fun x => x+s • y) (ballAt t) (ballAt (t-s)) :=
      fun _ hx => in_segment hs hx hy
    have hm : (body t).ltwo (fun x => f (x+s • y)) ≤ a := by
      have h := affine_square (x := s • y) (c := -t) zero_lt_one hf ha
        (fun x hx => by simpa only [one_smul,add_comm (s • y)] using hy' hx)
      apply Real.sqrt_le_iff.mpr
      refine ⟨((body _).ltwo_nn _).trans ha,?_⟩
      rw [body_eq]
      simpa only [one_smul,add_comm (s • y),one_pow,one_mul] using h
    have hh := (CompactIntegral.Upper.product hc (hf.comp (by fun_prop) hy')
      (le_refl L) hm).bound
    rwa [body_eq] at hh
  have hn := ((body _).ltwo_nn _).trans ha
  rcases ((body t).ltwo_nn F).eq_or_lt with hh|hh
  · rw [← hh];exact mul_nonneg cost_pos.le hn
  apply le_of_mul_le_mul_left _ hh
  change L * L ≤ L * (averageCost*a)
  exact (sq L).symm.trans_le (h₂.trans (by
    rw [← mul_assoc,mul_comm diskVol L,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) hn) hh.le))

theorem sample_fourth (hs : 0 < s) (hf : ContinuousOn f (ballAt (t-s)))
    (hn : ∀ x ∈ ballAt (t-s), 0 ≤ f x) (ha : (body (t-s)).ltwo f ≤ a) :
    fourth t (sampleBall s f) ≤ (averageCost * a * s ^ (-3/4:ℝ)) ^ 2 := by
  have ha' := ((body _).ltwo_nn _).trans ha
  have hc := cost_pos
  have hm := sample_cont hs.le hf
  have hx (x : Vec3) (hx : x ∈ ballAt t) :
      |sampleBall s f x ^ 2| ≤ (averageCost * a * s ^ (-3/2:ℝ)) * |sampleBall s f x| := by
    have hh : 0 ≤ sampleBall s f x :=
      setIntegral_nonneg measurableSet_closedBall (fun _ hy => hn _ (in_segment hs.le hx hy))
    rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg hh,sq]
    exact mul_le_mul_of_nonneg_right (sample_bound hs hf ha hx) hh
  refine (CompactIntegral.ltwo_control (hm.pow 2) hm (sample_ltwo hs.le hf ha)
    (by positivity) hx).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast hs.le,
    show (-3/4:ℝ)*(↑(2:ℕ)) = -3/2 by norm_num]
  ring

theorem dual_fourth {d : ℝ} (hd : 0 ≤ d) (hf : ContinuousOn f (ballAt t))
    (hg : ContinuousOn G (ballAt t)) (he : fourth t G ≤ d^2) :
    (∫ x in ballAt t, f x ^ 3 * G x) ≤ fourth t f * Real.sqrt (fourth t f) * d := by
  let Y := fourth t f
  have hy : 0 ≤ Y := Real.sqrt_nonneg _
  have hgl : (body t).ltwo (fun x => f x * G x) ≤ Real.sqrt Y * d := by
    apply CompactIntegral.Upper.root _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hy]
    refine (CompactIntegral.Upper.product (hf.pow 2) (hg.pow 2) (le_refl Y) he).compare
      ((hf.mul hg).pow 2) (fun x _ => (mul_pow _ _ _).le)
  rw [mul_assoc,← body_eq]
  refine ((CompactIntegral.Upper.product (hf.pow 2) (hf.mul hg) (le_refl Y) hgl).compare
    ((hf.pow 3).mul hg) fun _ _ => le_of_eq ?_).bound
  simp only [Pi.mul_apply,Pi.pow_apply]
  ring

end TruthMines.Results.VacuumCumulativeContinuation
