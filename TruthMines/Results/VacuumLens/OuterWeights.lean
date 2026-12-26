module

public import TruthMines.Results.VacuumLens.ChainFacts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control of a weighted sum on the opposite chain
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

namespace Chain

variable {A B : Chain} {h : ℝ}

theorem Moments.weighted (e : A.Moments h B) (b : B.Regular h A) (hh : 0 ≤ h)
    (f : ℝ → ℝ) (hf : ∀ i ∈ A.sites, 0 ≤ f i ∧ f i ≤ 1) :
    (∑ i ∈ A.sites, f i * A.axis i^2) < 1 + ∑ i ∈ A.sites, f i*A.time i^2 := by
  let w := ∑ i ∈ A.sites, f i * A.axis i^2
  let t := ∑ i ∈ A.sites, f i * A.time i^2
  let F := fun i => f i * A.axis i
  have htime : 1*(B.jump^2-∑ i ∈ A.sites, A.time i^2)=1 := by
    rw [e.time_coeff]; unfold timeNorm; ring
  have hp := signedProjection A.sites A.time A.axis B.jump (B.oppAxis h)
    1 zero_lt_one htime e.mixed_coeff F
  have h₀ : (∑ i ∈ A.sites, A.axis i^2) - B.oppAxis h ^ 2 ≤ 1-B.r := by
    change A.angleNorm - _ ≤ _
    linarith only [e.angle_coeff, b.pos, b.opposite_lower]
  have h₁ : (∑ i ∈ A.sites, F i*A.axis i)=w := by
    simp only [w,F,sq,mul_assoc]
  have h₂ : (∑ i ∈ A.sites, F i^2) ≤ w := by
    refine sum_le_sum fun i hi => ?_
    unfold F
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [(hf i hi).1,(hf i hi).2]) (sq_nonneg _)
  have h₃ : (∑ i ∈ A.sites, F i*A.time i)^2 ≤ w*t :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul A.sites
      (fun i hi => mul_nonneg (hf i hi).1 (sq_nonneg (A.axis i)))
      (fun i hi => mul_nonneg (hf i hi).1 (sq_nonneg (A.time i)))
      (fun i _ => le_of_eq (by dsimp [F]; ring))
  rw [h₁] at hp
  have h₄ : w^2 ≤ (1-B.r)*(w+w*t) := by
    refine hp.trans (mul_le_mul h₀ ?_ ?_ (sub_nonneg.mpr (b.lapse_lt e hh).le))
    · linarith only [h₂,h₃]
    · exact add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have ht : 0 ≤ t := sum_nonneg fun i hi => mul_nonneg (hf _ hi).1 (sq_nonneg _)
  change w < 1+t
  by_contra! hc
  have hw : 0 < w := by linarith
  have h₅ := mul_lt_mul_of_pos_right (sub_lt_self (1:ℝ) b.pos)
    (show 0 < w+w*t by positivity)
  linarith only [h₄,h₅,mul_le_mul_of_nonneg_left hc hw.le]

end Chain

namespace Exterior

variable {e : Exterior}

@[expose] noncomputable def weight (e : Exterior) (j : ℝ) :=
  (j-e.h)/(j+(e.A.tip-e.h))

@[expose] noncomputable def opposite (e : Exterior) :=
  ∑ j ∈ e.B.corners e.h, e.weight j*e.B.oppAxis j^2

theorem Cut.weight_pos (p : e.Cut) {j : ℝ} (hj : j ∈ e.B.sites) :
    0 ≤ e.weight j ∧ e.weight j ≤ 1 := by
  have h := (p.far.bounds _ hj).1
  have h' := p.left.separated
  have h₀ := p.length
  unfold weight
  exact ⟨div_nonneg (by linarith) (by linarith),
    (div_le_iff₀ (by linarith)).mpr (by linarith)⟩

theorem Cut.weight_le (p : e.Cut) {j : ℝ} (hj : j ∈ e.B.corners e.h) :
    e.weight j ≤ (e.B.tip-e.h)/e.D := by
  have h := p.far.bounds _ (mem_erase.mp hj).2
  have h₀ := p.length
  have h₁ := p.left.separated
  unfold weight D
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_right h.2 (show 0 ≤ e.A.tip by linarith)]

theorem Cut.opposite_lt (p : e.Cut) :
    e.opposite < e.A.tip*(1-e.A.r^2) := by
  have hw := p.far.weighted p.left p.length e.weight fun _ h => p.weight_pos h
  have hh := p.length
  have hsep := p.left.separated
  have hr := p.left.pos
  have he : (∑ j ∈ e.B.corners e.h, e.weight j*e.B.axis j^2) =
      ∑ j ∈ e.B.sites, e.weight j*e.B.axis j^2 := by
    rw [p.far.corner_split (fun j => e.weight j*e.B.axis j^2)]
    simp [weight]
  have h₁ : e.opposite ≤ e.A.r^2 *
      ∑ j ∈ e.B.corners e.h, e.weight j*e.B.axis j^2 := by
    unfold opposite
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hl := p.max_lapse _ hj
    rw [p.far.cofactor j hj, ← mul_assoc, mul_comm (e.weight j),mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (p.far.positive j hj).le hl 2)
      (mul_nonneg (p.weight_pos (mem_erase.mp hj).2).1 (sq_nonneg _))
  have h₂ : (∑ j ∈ e.B.sites, e.weight j*e.B.time j^2) ≤ e.B.shifted e.h e.A.tip := by
    refine le_trans ?_ (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (hh.trans hsep.le)))
    refine sum_le_sum fun j hj => ?_
    have h := hh.trans (p.far.bounds _ hj).1
    unfold weight
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : j-e.h ≤ j) (sq_nonneg _)) (by linarith)
  have h₃ : (e.A.tip-e.h)*(1/e.A.r^2-1) = 1+e.B.shifted e.h e.A.tip :=
    p.left.lapse_eq _ p.left.tip_corner
  have h₄ : e.A.r^2*(1+e.B.shifted e.h e.A.tip) = (e.A.tip-e.h)*(1-e.A.r^2) := by
    rw [← h₃]; field_simp
  rw [he] at h₁
  have hr' := p.left.lapse_lt p.far hh
  refine lt_of_lt_of_le (h₁.trans_lt (mul_lt_mul_of_pos_left
    (hw.trans_le (add_le_add_right h₂ 1)) (sq_pos_of_pos hr))) ?_
  rw [h₄]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ hh) (by nlinarith)

theorem Cut.opposite_small (p : e.Cut) : e.opposite < 1 := by
  have hu := p.left.one_u
  have hv : e.B.oppositeNorm e.h < 1 := by
    apply lt_of_mul_lt_mul_right _ hu.le
    linarith only [p.left.opposite_bound]
  refine lt_of_le_of_lt ?_ hv
  exact sum_le_sum fun j hj => mul_le_of_le_one_left (sq_nonneg _)
    (p.weight_pos (mem_erase.mp hj).2).2

theorem Regular.opposite_bound (p : e.Regular) :
    e.opposite ≤ ((e.B.tip-e.h)/e.D) * (e.A.u/(1+e.A.u)) := by
  have hu := p.left.u_pos p.right
  have h₁ := p.right.separated
  have h₂ := p.left.separated
  have hh := p.length
  have hD : 0 < e.D := by unfold D; linarith
  refine le_trans (b := ((e.B.tip-e.h)/e.D) * e.B.oppositeNorm e.h) ?_ ?_
  · unfold opposite Chain.oppositeNorm
    rw [mul_sum]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (p.weight_le hj) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by linarith)).mpr p.left.opposite_bound)
    (div_nonneg (by linarith) hD.le)

end Exterior

end TruthMines.Results.VacuumLens
