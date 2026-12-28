/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.MultiWordShiftLowerBound

/-!
# Rounding the second coefficient

In units of powers of the root, the second coefficient of the trial left
polynomial has mesh `z^2`. Here `z` is the reciprocal of the root. The
linear term cancels on interpolating the adjacent lattice values. To keep
the error below the gain from shortening a block we need the *slope* in
the lower bound on the derivative, even when the mesh is small.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.TwoLevel

noncomputable section

/-- Constraints on the length, the left mass above level one, the
normalized excess of the alphabet size over the root, and the mesh unit. -/
structure Scale (n : ℕ) (u d z : ℝ) : Prop where
  length : 11 ≤ n
  pos : 0 < z
  nonneg : 0 ≤ u
  small : u ≤ z
  lower : z ≤ d
  upper : d ≤ 1 / 5
  mesh : n * z ≤ 1
  mass : (n + 1 : ℝ) * u ≤ 1
  ratio : (n + 1 : ℝ) * z ^ 2 ≤ d

namespace Scale

variable {n : ℕ} {u d z : ℝ} (h : Scale n u d z)
include h

lemma dpos : 0 < d := h.pos.trans_le h.lower

lemma ud : u ≤ d := h.small.trans h.lower

lemma u12 : u ≤ 1 / 12 := by
  have hn : (11 : ℝ) ≤ n := by exact_mod_cast h.length
  nlinarith [h.nonneg, h.mass]

lemma z11 : z ≤ 1 / 11 := by
  have hn : (11 : ℝ) ≤ n := by exact_mod_cast h.length
  nlinarith [h.pos, h.mesh]

end Scale

/-- Scaled right counts, including the negative constant term, when
the scaled left counts at lengths one and two are `1-u` and `p`. -/
def trial (u d p : ℝ) : ℕ → ℝ
  | 0 => -1
  | 1 => d + u
  | j + 2 => (1 - u) * trial u d p (j + 1) + p * trial u d p j

lemma trial_same (u d : ℝ) (j : ℕ) :
    trial u d u (j+1) = d - u * trial u d u j := by
  induction j with
  | zero => simp [trial]
  | succ j ih =>
    rw [trial]
    linarith

/-- Linear coefficient at a trial parameter t. -/
def slope (u d t : ℝ) : ℕ → ℝ
  | 0 | 1 => 0
  | j + 2 => (1 - u) * slope u d t (j+1) + t * slope u d t j + trial u d t j

/-- Remainder after removing the constant and linear terms, divided
by the squared parameter change via its recurrence. -/
def remTerm (u d t p : ℝ) : ℕ → ℝ
  | 0 | 1 => 0
  | j + 2 => (1 - u) * remTerm u d t p (j+1) + p * remTerm u d t p j + slope u d t j

lemma expansion (u d t p : ℝ) (j : ℕ) :
    trial u d p j = trial u d t j + (p-t) * slope u d t j + (p-t)^2 * remTerm u d t p j := by
  induction j using Nat.twoStepInduction with
  | zero | one => simp [trial, slope, remTerm]
  | more j h0 h1 =>
    rw [trial, trial, slope, remTerm, h0, h1]
    ring

namespace Scale

variable {n : ℕ} {u d z : ℝ} (h : Scale n u d z)
include h

lemma trial_range {m : ℕ} (hm : 2 ≤ m) :
    0 ≤ trial u d u m ∧ trial u d u m ≤ d := by
  have hu := h.nonneg
  have hd := h.dpos
  have hu1 := h.u12
  induction m, hm using Nat.le_induction with
  | base =>
    rw [trial_same, show trial u d u 1 = d + u by rfl]
    constructor <;> nlinarith [h.ud]
  | succ j _ ih =>
    rw [trial_same]
    constructor <;> nlinarith [ih.1, ih.2]

lemma trial_lower {m : ℕ} (hm : 3 ≤ m) :
    (1-u) * d ≤ trial u d u m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j+1 := ⟨m-1, by omega⟩
  rw [trial_same]
  linarith [mul_le_mul_of_nonneg_left (h.trial_range (m := j) (by omega)).2 h.nonneg]

private lemma slope_lower {v : ℝ} (hv : 0 ≤ v) (hvd : v ≤ d) (j : ℕ) :
    -1 + j * (5/6 : ℝ) * v ≤ slope u d u (j+2) := by
  have hu := h.nonneg
  have hu1 := h.u12
  have hd := h.dpos
  induction j using Nat.twoStepInduction with
  | zero => simp [trial, slope]
  | one =>
    simp [trial, slope]
    linarith
  | more j h0 h1 =>
    by_cases hj : j = 0
    · subst j
      norm_num [trial, slope]
      nlinarith
    · have htrial := h.trial_lower (m := j+2) (by omega)
      have ht : (1+u) * (5/6) * v ≤ (1-u) * d := by nlinarith
      rw [slope]
      push_cast
      push_cast at h1
      linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1-u by linarith),
        mul_le_mul_of_nonneg_left h0 hu]

end Scale

/-- Sum of the successive possible losses, with room for propagation
by a recurrence whose coefficients can sum to slightly more than one. -/
private def budget (v z : ℝ) (k : ℕ) : ℝ :=
  k * v * (1 - 5/12 * ((k:ℝ) - 1) * v) + k * (3/5) * z^2

private lemma budget_step (v z : ℝ) (k : ℕ) :
    budget v z (k+1) = budget v z k + v * (1 - k * (5/6) * v) + 3/5 * z^2 := by
  unfold budget
  push_cast
  ring

private lemma budget_bound {v z : ℝ} {k : ℕ}
    (hv : 0 ≤ v) (hz : 0 ≤ z)
    (hvk : ((k:ℝ)+5)*v ≤ 1) (hzk : ((k:ℝ)+4)*z ≤ 1) :
    budget v z (k+1) ≤ 3/5 := by
  let x := (k:ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have h4 : 0 < x+4 := by linarith
  have h5 : 0 < x+5 := by linarith
  have hv' : v ≤ 1/(x+5) := (le_div_iff₀ h5).mpr (by unfold x; linarith)
  have hz' : z ≤ 1/(x+4) := (le_div_iff₀ h4).mpr (by unfold x; linarith)
  have hm : 0 ≤ 1 - 5/12*x*(1/(x+5) + v) := by
    have hh : x * (1/(x+5)) ≤ 1 := by field_simp; linarith
    nlinarith [mul_le_mul_of_nonneg_left hv' hx]
  have hq : v * (1 - 5/12*x*v) ≤ 1/(x+5) * (1 - 5/12*x*(1/(x+5))) := by
    linarith [mul_nonneg (sub_nonneg.mpr hv') hm]
  unfold budget
  push_cast
  rw [add_sub_cancel_right]
  change (x+1) * v * (1-5/12*x*v) + (x+1)*(3/5)*z^2 ≤ _
  calc
    _ ≤ (x+1) * (1/(x+5) * (1 - 5/12*x*(1/(x+5)))) + (x+1)*(3/5)*(1/(x+4))^2 := by
      rw [mul_assoc (x+1) v]
      exact add_le_add (mul_le_mul_of_nonneg_left hq (by positivity))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hz' _) (by positivity))
    _ ≤ 3/5 := by
      field_simp
      linarith [show 0 ≤ x^2 * (x-3/2)^2 by positivity, sq_nonneg x]

namespace Scale

variable {n : ℕ} {u d z : ℝ} (h : Scale n u d z)
include h

private lemma remainder_lower {p v : ℝ} (hp : 0 ≤ p) (hpu : p ≤ u + z^2)
    (hv : 0 ≤ v) (hvd : v ≤ d) (hvn : (n + 1 : ℝ) * v ≤ 1) :
    -(3/5) ≤ v * remTerm u d u p n := by
  have ha : 0 ≤ 1-u := by linarith [h.u12]
  have hb : ∀ j : ℕ, j ≤ n → budget v z (j-3) ≤ 3/5 := by
    intro j hj
    by_cases hj4 : 4 ≤ j
    · obtain ⟨k, rfl⟩ : ∃ k, j = k+4 := ⟨j-4, by omega⟩
      have hk : (k : ℝ) + 4 ≤ n := by exact_mod_cast hj
      apply budget_bound hv h.pos.le
      · nlinarith
      · nlinarith [h.mesh, h.pos]
    · rw [Nat.sub_eq_zero_of_le (by omega : j ≤ 3)]
      norm_num [budget]
  have hrec : ∀ j : ℕ, j ≤ n → -(v * remTerm u d u p j) ≤ budget v z (j-3) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      by_cases hj4 : 4 ≤ j
      · obtain ⟨k, rfl⟩ : ∃ k, j = k+4 := ⟨j-4, by omega⟩
        have h1 := ih (k+3) (by omega) (by omega)
        have h2 := ih (k+2) (by omega) (by omega)
        rw [show k+3-3 = k by omega] at h1
        have hm : budget v z (k+2-3) ≤ budget v z k := by
          cases k with
          | zero => simp
          | succ t =>
            rw [show t+1+2-3 = t by omega, budget_step]
            have ht : (t:ℝ) ≤ n := by exact_mod_cast (show t ≤ n by omega)
            have : 0 ≤ 1 - t * (5/6) * v := by
              nlinarith [Nat.cast_nonneg (α := ℝ) n]
            linarith [mul_nonneg hv this, sq_nonneg z]
        have h3 := h2.trans hm
        have h4 : budget v z k ≤ 3/5 := by
          simpa using hb (k+3) (by omega)
        have h5 : p * budget v z k ≤ u * budget v z k + 3/5 * z^2 := by
          have hk : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
          have hh : 0 ≤ budget v z k := by
            unfold budget
            have : 0 ≤ 1-5/12*((k:ℝ)-1)*v := by nlinarith
            positivity
          linarith only [mul_le_mul_of_nonneg_right hpu hh,
            mul_le_mul_of_nonneg_left h4 (sq_nonneg z)]
        rw [show k+4-3 = k+1 by omega, budget_step, remTerm]
        linarith only [mul_le_mul_of_nonneg_left h1 ha,
          mul_le_mul_of_nonneg_left h3 hp, h5, mul_le_mul_of_nonneg_left (h.slope_lower hv hvd k) hv]
      · interval_cases j <;> norm_num [budget, remTerm, slope]
  linarith [hrec n le_rfl |>.trans (hb n le_rfl)]

private lemma quadratic_support {p : ℝ} (hp : 0 ≤ p) (hpu : p ≤ u + z^2) :
    z^2 * (trial u d u n + (p-u) * slope u d u n - trial u d p n) ≤
      3/5 * d * (p-u)^2 := by
  let v := z^2/d
  have hd := h.dpos
  have hv : 0 ≤ v := by unfold v; positivity
  have hvd : v ≤ d := by
    unfold v
    rw [div_le_iff₀ hd]
    nlinarith [h.pos, h.lower]
  have hvn : (n + 1 : ℝ) * v ≤ 1 := by
    unfold v
    rw [← mul_div_assoc, div_le_iff₀ hd, one_mul]
    exact h.ratio
  have hb := h.remainder_lower hp hpu hv hvd hvn
  have hid : d * v = z^2 := by unfold v; field_simp
  rw [expansion u d u p n]
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ d*(p-u)^2 by positivity),
    congrArg (fun x => x * (p-u)^2 * remTerm u d u p n) hid]

/-- At least one of the two rounded trials reaches the interpolated bound. -/
theorem round {p : ℝ} (hp : 0 ≤ p) (hlo : p ≤ u) (hhi : u ≤ p + z^2) :
    trial u d u n ≤ max (trial u d p n) (trial u d (p+z^2) n) +
      (3/5) * d * min (u-p) (z^2/4) := by
  let M := max (trial u d p n) (trial u d (p+z^2) n)
  have hlo' := h.quadratic_support hp (show p ≤ u + z^2 by nlinarith)
  have hhi' := h.quadratic_support (p := p+z^2) (by positivity) (by linarith)
  have hs : 0 < z^2 := pow_pos h.pos _
  have hs1 : trial u d p n ≤ M := le_max_left _ _
  have hs2 : trial u d (p+z^2) n ≤ M := le_max_right _ _
  have he : z^2 * (trial u d u n - M) ≤ (3/5) * d * (u-p) * (p+z^2-u) := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [mul_le_mul_of_nonneg_left hlo' (sub_nonneg.mpr hhi),
      mul_le_mul_of_nonneg_left hhi' (sub_nonneg.mpr hlo),
      mul_le_mul_of_nonneg_left hs1 (mul_nonneg hs.le (sub_nonneg.mpr hhi)),
      mul_le_mul_of_nonneg_left hs2 (mul_nonneg hs.le (sub_nonneg.mpr hlo))]
  have hf : (u-p) * (p+z^2-u) ≤ z^2 * min (u-p) (z^2/4) := by
    rw [mul_min_of_nonneg _ _ hs.le]
    exact le_min (by nlinarith [sq_nonneg (u-p)]) (by linarith [sq_nonneg (u-p-z^2/2)])
  apply le_of_mul_le_mul_left _ hs
  change _ ≤ z^2 * (M + _)
  linarith only [he, mul_le_mul_of_nonneg_left hf (show 0 ≤ 3/5*d by have := h.dpos; positivity)]

end Scale

end

end TruthMines.NonOverlappingCodes.TwoLevel
