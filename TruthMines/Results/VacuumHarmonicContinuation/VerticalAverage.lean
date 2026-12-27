module

public import TruthMines.Results.VacuumHarmonicContinuation.VerticalSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform second-jet energy without a regular limiting slice -/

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

variable {g : Sym2Field4} {U : Set V} {R Λ t s r B : ℝ} {x y : Vec3} {f : ℝ → ℝ}
theorem ball_width (t : ℝ) : ballAt (2*t) = ball t := by simp [ballAt,ball]

theorem vertical_cont (a : Patch g U R Λ) (hr : Reach R t r) (n : ℕ) :
    ContinuousOn (fun z : Vec3 × ℝ => mag g n (point (t-z.2) z.1)) (ball t ×ˢ Icc 0 r) := by
  have he := path_cont (P := Vec3 × ℝ) (D := ball t ×ˢ Icc 0 r) (Y := fun _ => 0)
    a hr n continuousOn_fst continuousOn_const continuousOn_snd
    (fun _ h => h.1) (fun _ _ => label_zero) fun _ h => h.2
  simpa only [path_zero] using he

namespace Data
variable (b : Data g U R Λ f)
include b

theorem vertical_average (hB : boundedOffset g R f B)
    {C : ℝ} (hC : ∀ t ∈ times R, squareCost g 3 t ≤ C) (hr : Reach R t r) :
    squareCost g 2 t ≤
      2 * pathK Λ B ^ 2 * squareCost g 2 (t-r) + 2 * (pathK Λ B * trackK Λ)^2 * r * (r*C) := by
  let k := pathK Λ B
  let a := 2*k^2
  let c := 2*(k*trackK Λ)^2*r
  let X (x : Vec3) (s : ℝ) := mag g 3 (point (t-s) x)^2
  have hX : ContinuousOn (Function.uncurry X) (ball t ×ˢ Icc 0 r) :=
    (vertical_cont b.toPatch hr 3).pow 2
  have h₁ := ((b.on_ball hr.present (mag_cont b.geo 2)).pow 2)
  have he : ContinuousOn (fun x => mag g 2 (point (t-r) x)^2) (ball t) :=
    ((vertical_cont b.toPatch hr 2).pow 2).comp (f := fun x => (x,r))
      (by fun_prop) fun _ hx => ⟨hx,right_mem_Icc.mpr hr.radius.le⟩
  have hh := integrate_segment (t := 2*t) (v := fun x => mag g 2 (point t x)^2)
    (f := fun x => mag g 2 (point (t-r) x)^2) (F := X) (a := a) (b := c) hr.radius
    (by rw [ball_width]; exact h₁) (by rw [ball_width]; exact he)
    (by rw [ball_width]; exact hX) (fun x hx => b.square_ray hB hr
      (by rwa [ball_width] at hx))
  rw [ball_width] at hh
  have hc : ContinuousOn (fun s => ∫ x in ball t, X x s) (Icc 0 r) :=
    continuousOn_setIntegral_closedBall (F := fun z : ℝ × Vec3 => X z.2 z.1)
      isCompact_Icc _ _ (hX.comp (f := Prod.swap) (by fun_prop) (fun _ h => ⟨h.2,h.1⟩))
  have hi : (∫ s in (0:ℝ)..r, ∫ x in ball t, X x s) ≤ r*C := by
    refine (intervalIntegral.integral_mono_on hr.radius.le
      (hc.intervalIntegrable_of_Icc hr.radius.le) (intervalIntegrable_const (c := C))
      (fun s hs => (enlarge_label (n := 3) b.toPatch (hr.time hs)
        (sub_le_self t hs.1)).trans (hC _ (hr.time hs)))).trans_eq ?_
    simp
  refine hh.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left hi ?_))
  · exact mul_le_mul_of_nonneg_left (enlarge_label b.toPatch
      (hr.time (right_mem_Icc.mpr hr.radius.le)) (sub_le_self t hr.radius.le)) (by positivity)
  exact mul_nonneg (by positivity) hr.radius.le

theorem hessian_square : ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ times R, squareCost g 2 t ≤ C := by
  obtain ⟨B,_,hB⟩ := b.offset_bound
  obtain ⟨C,hc,hC⟩ := b.low_square
  let k := pathK Λ B
  let d := 2*k^2*squareCost g 2 (-R) + 2*(k*trackK Λ)^2 * R * (R*C)
  refine ⟨max 1 (max (squareCost g 2 (-R)) d),le_max_left _ _,?_⟩
  intro t ht
  refine le_trans ?_ (le_max_right _ _)
  rcases eq_or_lt_of_le ht.1 with h|h
  · exact h ▸ le_max_left _ _
  have hr : Reach R t (t+R) := ⟨ht.2,by linarith,by linarith⟩
  have hi := b.vertical_average hB hC hr
  rw [show t-(t+R) = -R by ring] at hi
  have he : t+R ≤ R := by linarith only [ht.2]
  have hn := zero_le_one.trans hc
  refine hi.trans (le_trans ?_ (le_max_right _ _))
  unfold d k
  exact add_le_add le_rfl (mul_le_mul
    (mul_le_mul_of_nonneg_left he (by positivity)) (mul_le_mul_of_nonneg_right he hn)
    (mul_nonneg hr.radius.le hn) (mul_nonneg (by positivity) b.positive.le))

end Data

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
