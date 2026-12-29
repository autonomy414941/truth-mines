/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.TwoLevel.Compression
public import TruthMines.Results.NonOverlappingCodes.TwoLevel.Root

/-!
# An integer trial dominating a given nonsplit profile

Only the two adjacent integers at the root of the given profile need
to be considered. Both are at most one more than the first left count
of the trial, regardless of the size of the second level.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.TwoLevel

open Finset
variable {n q : ℕ}

lemma trial_integral {A B k : ℕ} {u d z : ℝ} (hk : k ≤ A*B)
    (hu : 1-u = A*z) (hd : d+u = B*z) {j : ℕ} (hj : 1 ≤ j) :
    trial u d (k*z^2) j = multiWordShiftR A B k j * z^j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => omega
    | 1 => simp [trial, multiWordShiftR, hd]
    | 2 =>
      simp only [trial, multiWordShiftR, Nat.cast_sub hk, Nat.cast_mul, hu, hd]
      ring
    | j+3 =>
      rw [trial, multiWordShiftR, ih (j+2) (by omega) (by omega),
        ih (j+1) (by omega) (by omega), hu]
      push_cast
      ring

lemma trial_fits {A : ℕ} (ha : 1 ≤ A) (haq : A+2 ≤ q) :
    A + 1 ≤ A * (q-A) := by
  have hh := Nat.mul_le_mul_left A (show 2 ≤ q-A by omega)
  omega

private lemma mesh_index {A : ℕ} {u z : ℝ} (hz : 0 < z) (hu : 0 ≤ u) (huz : u ≤ z)
    (hAz : 1 < ((A:ℝ)+1)*z) :
    ∃ k : ℕ, k ≤ A ∧ k*z^2 ≤ u ∧ u < (k+1:ℝ)*z^2 := by
  let k := ⌊u/z^2⌋₊
  have h1 : (k : ℝ)*z^2 ≤ u :=
    (le_div_iff₀ (by positivity : 0 < z^2)).mp (Nat.floor_le (by positivity))
  have h2 : u < (k+1:ℝ)*z^2 :=
    (div_lt_iff₀ (by positivity : 0 < z^2)).mp (Nat.lt_floor_add_one _)
  have hk : (k:ℝ) < A+1 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ z^2)
    linarith [mul_lt_mul_of_pos_right hAz hz]
  exact ⟨k, Nat.lt_succ_iff.mp (by exact_mod_cast hk), h1, h2⟩

private lemma compare_scaled {a b : ℕ → ℝ} {u d z p : ℝ}
    (f : Scaled n a b) (h : Scale n u d z)
    (hlast : a (n-1) = 0) (hs : a 1 + b 1 = 1+d) (ho : b 1 ≤ a 1)
    (hD : b n + tailMass n a b = d)
    (hp : 0 ≤ p) (hlo : p ≤ u) (hhi : u ≤ p + z^2)
    (cases : (a 1 = 1-u ∧ a 2 ≤ p) ∨ u+z ≤ 1-a 1) :
    b n ≤ max (trial u d p n) (trial u d (p+z^2) n) := by
  have ht := h.round_lower hp hlo hhi
  rcases cases with ⟨hl,ha⟩ | he
  · rcases le_total (b n) (9/10*d) with hm | hm
    · exact hm.trans ((le_max_left _ _).trans ht)
    have hc := f.compress h hl (by linarith : b 1 = d+u) hm
    have hr := h.round hp hlo hhi
    have hmin : min (u-p) (z^2/4) ≤ min (u-a 2) (z^2/4) :=
      min_le_min (by linarith) le_rfl
    linarith [mul_le_mul_of_nonneg_left hmin h.dpos.le]
  · exact (f.loss h hlast hs ho hD he).trans ((le_max_right _ _).trans ht)

private lemma grid_cases (F : FeasibleProfile q n) {A k : ℕ} {z : ℝ} (hz : 0 < z)
    (f : Scaled n (leftAt F z) (rightAt F z)) (hAz : 1 < ((A:ℝ)+1)*z)
    (hh : 1-A*z < (k+1:ℝ)*z^2) :
    (leftAt F z 1 = 1-(1-A*z) ∧ leftAt F z 2 ≤ k*z^2) ∨ 1-A*z+z ≤ 1-leftAt F z 1 := by
  have h1 : 0 ≤ 1-leftAt F z 1 := f.total_two ▸ sum_nonneg fun i _ => f.left i
  have h2 : 0 ≤ 1-leftAt F z 1-leftAt F z 2 := f.total_three ▸ sum_nonneg fun i _ => f.left i
  simp only [leftAt, pow_one] at h1 h2 ⊢
  rcases lt_trichotomy (F.l 1) A with hlt | heq | hgt
  · right
    have hi : (F.l 1:ℝ)+1 ≤ A := by exact_mod_cast hlt
    linarith [mul_le_mul_of_nonneg_right hi hz.le]
  · left
    rw [heq] at h2 ⊢
    refine ⟨by ring, ?_⟩
    by_contra! hgt
    have hk : (k:ℝ) < F.l 2 :=
      lt_of_mul_lt_mul_right hgt (sq_nonneg _)
    have hk' : k < F.l 2 := by exact_mod_cast hk
    have hi : (k:ℝ)+1 ≤ F.l 2 := by exact_mod_cast hk'
    linarith [mul_le_mul_of_nonneg_right hi (sq_nonneg z)]
  · have hi : (A:ℝ)+1 ≤ F.l 1 := by exact_mod_cast hgt
    linarith [mul_le_mul_of_nonneg_right hi hz.le]

private lemma dominating_trial (hn : 11 ≤ n) (hq : n+2 ≤ q) (F : FeasibleProfile q n)
    (ho : F.r 1 ≤ F.l 1) (hlast : F.l (n-1) = 0)
    (hbetter : blackburnBound n q < F.size) :
    ∃ k ≤ pivot n q+1, F.size ≤ multiWordShiftR (pivot n q) (q-pivot n q) k n := by
  obtain ⟨z,hz,f,hD⟩ := root_data F (by omega) (by omega) (by omega)
  have he : (blackburnBound n q : ℝ) * z^n < q*z-1 := by
    rw [← hD, rightAt_last F z (by omega)]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by exact_mod_cast hbetter) (pow_pos hz n))
      (le_add_of_nonneg_right f.tail_nonneg)
  have h := pivot_scale hz hn hq he
  obtain ⟨hlo,hhi⟩ := pivot_bounds (by omega) hq
  have haz := (pivot_bracket hz (by omega : 2 ≤ n) hq he).2.1
  obtain ⟨k,hk,hk1,hk2⟩ := mesh_index hz h.nonneg h.small haz
  have hcases := grid_cases F hz f haz hk2
  have hl : leftAt F z (n-1) = 0 := by simp [leftAt, hlast]
  have hs : leftAt F z 1 + rightAt F z 1 = 1 + ((q:ℝ)*z-1) := by
    rw [rightAt_middle F z le_rfl (by omega), leftAt, pow_one, ← add_mul, ← Nat.cast_add,
      F.level1_sum]
    ring
  have ho' : rightAt F z 1 ≤ leftAt F z 1 := by
    rw [rightAt_middle F z le_rfl (by omega), leftAt]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ho) (by positivity)
  have hh := compare_scaled f h hl hs ho' hD (by positivity) hk1 (by linarith) hcases
  have hu : 1 - (1 - pivot n q*z) = pivot n q*z := by ring
  have hd : (q*z-1) + (1 - pivot n q*z) = ((q-pivot n q:ℕ):ℝ)*z := by
    rw [Nat.cast_sub (by omega : pivot n q ≤ q)]
    ring
  have hf := trial_fits (by omega : 1 ≤ pivot n q) hhi
  have hn1 : 1 ≤ n := by omega
  rw [rightAt_last F z hn1, trial_integral (show k ≤ pivot n q*(q-pivot n q) by omega)
      hu hd hn1, show (k:ℝ)*z^2 + z^2 = ((k+1:ℕ):ℝ)*z^2 by push_cast; ring,
    trial_integral (show k+1 ≤ pivot n q*(q-pivot n q) by omega) hu hd hn1] at hh
  rcases le_max_iff.mp hh with h0 | h1
  · exact ⟨k, by omega, by exact_mod_cast (le_of_mul_le_mul_right h0 (pow_pos hz n))⟩
  · exact ⟨k+1, by omega, by exact_mod_cast (le_of_mul_le_mul_right h1 (pow_pos hz n))⟩

/-- Move the entire penultimate level to the right, where its weight is
at least as large. Nothing below it is affected. -/
private lemma move_last (hn : 4 ≤ n) (F : FeasibleProfile q n) (ho : F.r 1 ≤ F.l 1) :
    ∃ G : FeasibleProfile q n, G.r 1 ≤ G.l 1 ∧ G.l (n-1) = 0 ∧ F.size ≤ G.size := by
  let l := fun i => if i = n-1 then 0 else F.l i
  let r := fun i => if i = n-1 then F.l i + F.r i else F.r i
  have h1 : 1 ≠ n-1 := by omega
  let G : FeasibleProfile q n := {
    l := l
    r := r
    l1_pos := by simpa [l, h1] using F.l1_pos
    r1_pos := by simpa [r, h1] using F.r1_pos
    level1_sum := by simpa [l, r, h1] using F.level1_sum
    level_step := by
      intro m hm hmn
      have hw : l m + r m = F.l m + F.r m := by
        by_cases he : m = n-1 <;> simp [l,r,he]
      rw [hw, F.level_step m hm hmn]
      refine sum_congr rfl fun i hi => ?_
      have := mem_Icc.mp hi
      simp [l,r, show i ≠ n-1 by omega, show m-i ≠ n-1 by omega] }
  refine ⟨G, by simpa [G,l,r,h1] using ho, by simp [G,l], ?_⟩
  have hi : Icc 1 (n-1) = insert 1 (insert (n-1) (Icc 2 (n-2))) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  have he : ∑ i ∈ Icc 2 (n-2), G.l i * G.r (n-i) =
      ∑ i ∈ Icc 2 (n-2), F.l i * F.r (n-i) := by
    refine sum_congr rfl fun i hmem => ?_
    have := mem_Icc.mp hmem
    simp [G,l,r, show i ≠ n-1 by omega, show n-i ≠ n-1 by omega]
  unfold FeasibleProfile.size
  rw [hi, sum_insert (by simp; omega), sum_insert (by simp; omega),
    sum_insert (by simp; omega), sum_insert (by simp; omega), he]
  simp [G,l,r,h1,show n-(n-1) = 1 by omega]
  nlinarith [Nat.mul_le_mul_left (F.l (n-1)) ho]

/-- Every improving profile is dominated by a two-level integer trial at
the single split chosen from the length and alphabet size. -/
theorem profile_bound (hn : 11 ≤ n) (hq : n+2 ≤ q) (F : FeasibleProfile q n)
    (ho : F.r 1 ≤ F.l 1) (hbetter : blackburnBound n q < F.size) :
    ∃ k ≤ pivot n q+1, F.size ≤ multiWordShiftR (pivot n q) (q-pivot n q) k n := by
  obtain ⟨G,hgo,hgl,hsize⟩ := move_last (by omega) F ho
  obtain ⟨k,hk,hw⟩ := dominating_trial hn hq G hgo hgl (hbetter.trans_le hsize)
  exact ⟨k,hk,hsize.trans hw⟩

end TruthMines.NonOverlappingCodes.TwoLevel
