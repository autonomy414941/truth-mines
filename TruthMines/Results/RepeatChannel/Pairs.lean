module

public import TruthMines.Results.RepeatChannel.Channel

/-!
# Geometrically weighted repeat counts and thinning
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q : ℕ} {d r t : ℝ}

/-- Discounted matches of a marked letter with a subsequent word. -/
def near (r : ℝ) (b : Option (Fin q)) : Word q → ℝ
  | [] => 0
  | a :: y => (if b = some a then 1 else 0) + r * near r b y

def pairs (r : ℝ) : Word q → ℝ
  | [] => 0
  | a :: y => near r (some a) y + pairs r y

@[simp] lemma near_none (r : ℝ) (y : Word q) : near r none y = 0 := by
  induction y <;> simp_all [near]

lemma near_nonneg (hr : 0 ≤ r) (b : Option (Fin q)) (y : Word q) :
    0 ≤ near r b y := by
  induction y with
  | nil => exact le_rfl
  | cons a y ih =>
    rw [near]
    exact add_nonneg (ite_nonneg zero_le_one le_rfl) (mul_nonneg hr ih)

lemma near_le (hr : 0 ≤ r) (hr' : r < 1) (b : Option (Fin q)) (y : Word q) :
    near r b y ≤ (1-r)⁻¹ := by
  have hp := sub_pos.mpr hr'
  have he := mul_inv_cancel₀ hp.ne'
  induction y with
  | nil => exact (inv_pos.mpr hp).le
  | cons a y ih =>
    rw [near]
    split <;> linarith only [mul_le_mul_of_nonneg_left ih hr, he, (inv_pos.mpr hp).le]

lemma near_sum (hr : 0 ≤ r) (hr' : r < 1) (y : Word q) :
    ∑ a : Fin q, near r (some a) y ≤ (1-r)⁻¹ := by
  have hp := sub_pos.mpr hr'
  have he := mul_inv_cancel₀ hp.ne'
  induction y with
  | nil => simpa [near] using (inv_pos.mpr hp).le
  | cons a y ih =>
    simp only [near, Option.some.injEq, sum_add_distrib, sum_ite_eq', mem_univ,
      ite_true, ← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left ih hr, he]

lemma near_mono (hr : 0 ≤ r) (hrt : r ≤ t) (b : Option (Fin q)) (y : Word q) :
    near r b y ≤ near t b y := by
  induction y with
  | nil => exact le_rfl
  | cons a y ih =>
    rw [near, near]
    exact add_le_add le_rfl (mul_le_mul hrt ih (near_nonneg hr _ _) (hr.trans hrt))

lemma pairs_nonneg (hr : 0 ≤ r) (y : Word q) : 0 ≤ pairs r y := by
  induction y with
  | nil => exact le_rfl
  | cons a y ih => exact add_nonneg (near_nonneg hr _ _) ih

lemma pairs_mono (hr : 0 ≤ r) (hrt : r ≤ t) (y : Word q) : pairs r y ≤ pairs t y := by
  induction y with
  | nil => exact le_rfl
  | cons a y ih => exact add_le_add (near_mono hr hrt _ _) ih

lemma near_zero (a : Fin q) (y : Word q) : near 0 (some a) y = hit a 0 y := by
  cases y with
  | nil => simp [near, hit]
  | cons b y => simp [near, hit, eq_comm]

lemma pairs_zero (y : Word q) : pairs 0 y = dups y := by
  induction y with
  | nil => rfl
  | cons a y ih => rw [pairs, near_zero, dups, ih]

lemma dups_nonneg (y : Word q) : 0 ≤ dups y := by
  rw [← pairs_zero]
  exact pairs_nonneg le_rfl _

def shift (d r : ℝ) : ℝ := d + (1-d)*r

lemma thin_near (b : Option (Fin q)) (x : Word q) :
    avg d x (near r b) = (1-d)*near (shift d r) b x := by
  induction x with
  | nil => simp [near]
  | cons a x ih =>
    rw [avg_cons]
    simp only [near, avg_add, avg_const, avg_mul, ih, shift]
    ring

lemma thin_pairs (x : Word q) :
    avg d x (pairs r) = (1-d)^2 * pairs (shift d r) x := by
  induction x with
  | nil => simp [pairs]
  | cons a x ih =>
    rw [avg_cons]
    simp only [pairs, avg_add, thin_near, ih]
    ring

lemma thin_dups (x : Word q) : avg d x dups = (1-d)^2 * pairs d x := by
  simpa only [show shift d 0 = d by simp [shift], ← funext pairs_zero] using
    thin_pairs (d := d) (r := 0) x

lemma front_two (a : Fin q) (y : Word q) :
    hit a 0 y + (1/2) * hit a 1 y ≤ near (1/2) (some a) y := by
  cases y with
  | nil => simp [hit, near]
  | cons b y =>
    have he : hit a 1 (b::y) = hit a 0 y := rfl
    rw [he, ← near_zero a y, ← near_zero a (b::y), near, near]
    simp only [zero_mul, add_zero]
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (near_mono (r := 0) le_rfl (by norm_num) _ _) (by norm_num))

lemma prob_near (hd : 0 < d) (hd' : d < 1) (a : Fin q) (x : Word q) :
    prob d a 0 x + (1/2) * prob d a 1 x ≤ avg d x (near (1/2) (some a)) := by
  have h := avg_le hd hd' x (fun y _ => front_two a y)
  rw [avg_add, avg_mul] at h
  exact h

end

end TruthMines.Results.RepeatChannel
