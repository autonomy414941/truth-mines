module

public import TruthMines.Results.VacuumLens.ExteriorIdentities
public import TruthMines.Results.VacuumLens.Signed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Time moments and the normalization at the outer endpoint
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset

namespace Chain

variable {A B : Chain} {h : ℝ}

theorem Regular.tip_corner (e : A.Regular h B) : A.tip ∈ A.corners h :=
  mem_erase.mpr ⟨ne_of_gt e.separated,e.tip_mem⟩

theorem Regular.pos (e : A.Regular h B) : 0 < A.r := e.positive _ e.tip_corner

theorem Moments.corner_lt (e : A.Moments h B) {i : ℝ} (hi : i ∈ A.corners h) : h < i :=
  lt_of_le_of_ne (e.bounds i (mem_erase.mp hi).2).1 (mem_erase.mp hi).1.symm

theorem Moments.inner_lt (e : A.Moments h B) {i : ℝ} (hi : i ∈ A.inside) : i < A.tip :=
  lt_of_le_of_ne (e.bounds i (mem_erase.mp hi).2).2 (mem_erase.mp hi).1

theorem Regular.horizon_inside (e : A.Regular h B) : h ∈ A.inside :=
  mem_erase.mpr ⟨ne_of_lt e.separated, e.horizon_mem⟩

theorem Moments.split (e : A.Moments h B) (f : ℝ → ℝ) :
    ∑ i ∈ A.sites, f i = f A.tip + ∑ i ∈ A.inside, f i :=
  (add_sum_erase _ _ e.tip_mem).symm

theorem Moments.corner_split (e : A.Moments h B) (f : ℝ → ℝ) :
    ∑ i ∈ A.sites, f i = f h + ∑ i ∈ A.corners h, f i :=
  (add_sum_erase _ _ e.horizon_mem).symm

theorem Regular.opp_sq (e : A.Regular h B) : A.r ≤ A.oppAxis A.tip^2 := by
  have hr := e.pos
  have ha := A.α_pos
  rw [e.cofactor _ e.tip_corner, e.outer_residue]
  change A.r ≤ A.r^2*(1/(A.α*A.r))
  field_simp
  exact A.α_le

theorem Regular.time_sq (e : A.Regular h B) : A.time A.tip^2 = A.p^2/(A.α*A.r) := by
  rw [e.time_tip,mul_pow,e.outer_residue]
  ring

theorem Regular.time_lower (e : A.Regular h B) : A.p^2/A.r ≤ A.time A.tip^2 := by
  rw [e.time_sq]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos A.α_pos e.pos)
    (mul_le_of_le_one_left e.pos.le A.α_le)

theorem Moments.energy_nonneg (e : A.Moments h B) (hh : 0 ≤ h) : 0 ≤ A.energy :=
  add_nonneg (sum_nonneg fun _ hi => mul_nonneg (hh.trans (e.bounds _ hi).1) (sq_nonneg _))
    (sq_nonneg _)

theorem Regular.energy_lower (e : A.Regular h B) (hh : 0 ≤ h) :
    A.tip*A.p^2/A.r ≤ A.energy := by
  unfold energy
  rw [e.split,mul_div_assoc,add_assoc]
  refine (mul_le_mul_of_nonneg_left e.time_lower (hh.trans e.separated.le)).trans ?_
  exact le_add_of_nonneg_right (add_nonneg (sum_nonneg fun i hi =>
    mul_nonneg (hh.trans (e.bounds _ (mem_erase.mp hi).2).1) (sq_nonneg _)) (sq_nonneg _))

theorem Moments.shifted_nonneg (e : A.Moments h B) (hh : 0 ≤ h)
    {x : ℝ} (hx : h < x) : 0 ≤ A.shifted h x := by
  refine add_nonneg ?_ (div_nonneg (sq_nonneg _) (hh.trans hx.le))
  refine sum_nonneg fun i hi => ?_
  have hi' := hh.trans (e.bounds _ hi).1
  have hx' := sub_pos.mpr hx
  positivity

theorem Regular.lapse_lt (e : A.Regular h B) (b : B.Moments h A) (hh : 0 ≤ h) :
    A.r < 1 := by
  have hp := e.pos
  have hl : (A.tip-h)*(1/A.r^2-1) = 1+B.shifted h A.tip := e.lapse_eq _ e.tip_corner
  have hq := b.shifted_nonneg hh e.separated
  have hr := pos_of_mul_pos_right (show 0 < (A.tip-h)*(1/A.r^2-1) by linarith)
    (sub_pos.mpr e.separated).le
  have h₁ := (lt_div_iff₀ (sq_pos_of_pos hp)).mp (sub_pos.mp hr)
  nlinarith

theorem Regular.lapse_max (e : A.Regular h B) (b : B.Moments h A) (hh : 0 ≤ h)
    {i : ℝ} (hi : i ∈ A.corners h) : A.lapse i ≤ A.r := by
  have hi' := e.corner_lt hi
  have hu := (e.bounds _ (mem_erase.mp hi).2).2
  have hl : B.shifted h A.tip ≤ B.shifted h i := by
    refine add_le_add ?_ (div_le_div_of_nonneg_left (sq_nonneg _) (hh.trans_lt hi') hu)
    refine sum_le_sum fun j hj => ?_
    have hj' := hh.trans (b.bounds _ hj).1
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have hr := e.pos
  have h₁ := e.lapse_lt b hh
  have h₂ : 0 < 1/A.r^2-1 :=
    sub_pos.mpr ((lt_div_iff₀ (by positivity)).mpr (by nlinarith))
  have h₃ : (A.tip-h)*(1/A.r^2-1) = 1+B.shifted h A.tip := e.lapse_eq _ e.tip_corner
  by_contra! hc
  have h₄ := one_div_lt_one_div_of_lt (sq_pos_of_pos hr)
    (show A.r^2 < A.lapse i^2 by nlinarith)
  linarith only [mul_lt_mul_of_pos_left h₄ (sub_pos.mpr hi'),
    mul_le_mul_of_nonneg_right hu h₂.le, hl, h₃,e.lapse_eq _ hi]

/-- Projection away from the tip controls the entire opposite chain. -/
theorem Regular.opposite_bound (e : A.Regular h B) :
    B.oppositeNorm h * (1+A.u) ≤ A.u := by
  have hr := e.pos
  have htime : 1*(B.jump^2-∑ i ∈ A.sites, A.time i^2)=1 := by
    rw [e.time_coeff]; unfold timeNorm; ring
  have h₁ := signedCoordinate A.sites A.time A.axis B.jump (B.oppAxis h)
    1 zero_lt_one htime e.mixed_coeff e.tip_mem
  rw [e.outer_residue,e.time_sq] at h₁
  change 1/(A.α*A.r) ≤ (A.angleNorm-B.oppAxis h^2)*(1+1*(A.p^2/(A.α*A.r))) at h₁
  rw [show A.angleNorm-B.oppAxis h^2=1-B.oppositeNorm h by linarith only [e.angle_coeff]] at h₁
  have ha := A.α_pos
  have h₂ : 0 ≤ 1-B.oppositeNorm h := (pos_of_mul_pos_left
    ((by positivity : 0 < 1/(A.α*A.r)).trans_le h₁) (by positivity)).le
  field_simp at h₁
  unfold u
  linarith only [h₁,mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hr.le A.α_le) h₂]

theorem Regular.opposite_lower (e : A.Regular h B) : A.r ≤ A.oppositeNorm h := by
  refine e.opp_sq.trans ?_
  exact single_le_sum (f := fun i => A.oppAxis i ^ 2) (fun i _ => sq_nonneg _) e.tip_corner

theorem Regular.one_u (e : A.Regular h B) : 0 < 1+A.u := by
  unfold u
  nlinarith [e.pos]

theorem Regular.u_nonneg (e : A.Regular h B) : 0 ≤ A.u :=
  (mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) e.one_u.le).trans e.opposite_bound

theorem Regular.u_pos (e : A.Regular h B) (b : B.Regular h A) : 0 < A.u := by
  have hu : 0 < 1+A.u := by unfold u; nlinarith [e.pos]
  exact (mul_pos (b.pos.trans_le b.opposite_lower) hu).trans_le e.opposite_bound

theorem Regular.lower (e : A.Regular h B) (b : B.Regular h A) :
    B.r ≤ (1-B.r)*A.u := by
  have hu := e.u_pos b
  linarith only [e.opposite_bound,
    mul_le_mul_of_nonneg_right b.opposite_lower (show 0 ≤ 1+A.u by linarith)]

end Chain

end TruthMines.Results.VacuumLens
