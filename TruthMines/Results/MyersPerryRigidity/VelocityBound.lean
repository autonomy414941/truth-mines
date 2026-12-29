module
public import TruthMines.Results.MyersPerryRigidity.VelocityEnergy
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The public component error controls the velocity with no derivative assumption at infinity. -/

@[expose] public noncomputable section
open TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
open scoped ContDiff
open Set
namespace TruthMines.Results.MyersPerryRigidity


open Matrix
open TruthMines.Core.Geometry.Lorentzian
open Filter Topology
open Multiplier
open Optics
open Radial
namespace Far
open Ref

variable {M N : Matrix I I ℝ} {a b ε R : ℝ} {x : E} {g : MetricField}

private theorem diagonal (h : ∀ i j, |M i j - N i j| ≤ 1/40) (u : E) :
    |form M u u - form N u u| ≤ 1/8 * ∑ i, (u i)^2 := by
  simp only [form,← Finset.sum_sub_distrib,← sub_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (b :=
    ∑ i, ∑ j, 1/80 * ((u i)^2+(u j)^2)) ?_ ?_)
  · refine Finset.sum_le_sum fun i _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
      (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul,abs_mul,mul_assoc]
    have hh := mul_le_mul_of_nonneg_right (h i j) (mul_nonneg (abs_nonneg (u i))
      (abs_nonneg (u j)))
    nlinarith only [hh,sq_nonneg (|u i|-|u j|),sq_abs (u i),sq_abs (u j)]
  · simp only [mul_add,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
      Fintype.card_fin,← Finset.mul_sum]
    norm_num
    exact le_of_eq (by ring)

private theorem slot_bound (u : E) (i : I) : (u i)^2 ≤ ∑ j, (u j)^2 :=
  Finset.single_le_sum (f := fun j => (u j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem mixed (h : ∀ i j, |M i j - N i j| ≤ 1/40) (u : E) :
    |2 * u 0 * (form M u (e 0) - form N u (e 0))| ≤ 1/4 * ∑ i, (u i)^2 := by
  simp [form,e,Pi.single_apply,← Finset.sum_sub_distrib,← sub_mul,Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (b :=
    ∑ _i : I, 1/20 * (∑ j, (u j)^2)) ?_ ?_)
  · refine Finset.sum_le_sum fun i _ => ?_
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hh := mul_le_mul_of_nonneg_right (h i 0) (mul_nonneg (abs_nonneg (u 0))
      (abs_nonneg (u i)))
    nlinarith only [hh,sq_nonneg (|u 0|-|u i|),sq_abs (u 0),sq_abs (u i),
      slot_bound u i,slot_bound u 0]
  · simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,← Finset.mul_sum]
    exact le_of_eq (by ring)

theorem coercive (h : Close g (reference a b) R ε) (he : ε ≤ 1/40)
    (hr : 4 * mass a b ≤ r x) (u : E) :
    3/8 * (∑ i, (u i)^2) ≤ energy (g x) u := by
  have hx : 1 ≤ r x := by nlinarith [scale_large a b]
  have hd (i j : I) : |g x i j - reference a b x i j| ≤ 1/40 :=
    (h _ hx i j).1.le.trans he
  have h₁ := (abs_le.mp (diagonal hd u)).1
  have h₂ := (abs_le.mp (mixed hd u)).2
  have h₃ := lower hr u
  unfold energy at h₃ ⊢
  linarith only [h₁,h₂,h₃]

/-- A bound uniform in x, with only the two first integrals fixed. -/
theorem speed (h : Close g (reference a b) R ε) (he : ε ≤ 1/40)
    (hr : 4 * mass a b ≤ r x) (v : Vec5) :
    ‖v‖^2 ≤ 8 * form (g x) (coords v) (coords v) +
      32 * (form (g x) (coords v) (e 0))^2 := by
  have hh := coercive h he hr (coords v)
  unfold energy at hh
  rw [norm_sq]
  linarith only [hh,slot_bound (coords v) 0,
    sq_nonneg (coords v 0 + 4 * form (g x) (coords v) (e 0))]

end Far

end TruthMines.Results.MyersPerryRigidity
