/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.TwoLevel.Integer
public import TruthMines.Results.NonOverlappingCodes.TwoLevel.Slope

/-!
# The two adjacent integer candidates

Once the first split is fixed, `center` requires one integer division.
The negative numerator case uses truncated natural subtraction, giving
the two candidates zero and one.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.TwoLevel

variable {a b n q : ℕ}

/-- Lower of the two second-level counts. The first-level counts are
`a` on the left and `b` on the right. -/
def center (n a b : ℕ) : ℕ :=
  ((n-2)*b - a) * ((n-2)*(a+b)) / (n-1)^2

lemma pivot_band (hn : 6 ≤ n) (hq : n+2 ≤ q) :
    Band n (pivot n q) (q-pivot n q : ℕ) := by
  obtain ⟨hl,hh⟩ := pivot_bounds (by omega) hq
  have hb : 2 ≤ q-pivot n q := by omega
  have he : (n-1)*q < (pivot n q+1)*n :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < n)).mp (Nat.lt_succ_self _)
  have he' : (n-1)*q + q = n*q := by
    rw [← Nat.succ_mul, show (n-1).succ = n by omega]
  have hbase : (n-1)*(q-pivot n q-1) ≤ pivot n q := by
    have hq' : q-pivot n q-1 + pivot n q + 1 = q := by omega
    have hu := congrArg (fun w => (n-1)*w) hq'
    have hv : (n-1)*pivot n q + pivot n q = n*pivot n q := by
      rw [← Nat.succ_mul, show (n-1).succ = n by omega]
    nlinarith [show n-1+1 = n by omega]
  refine ⟨hn, by exact_mod_cast hl, by exact_mod_cast hb, ?_, ?_⟩
  · rcases hb.eq_or_lt with heq | hlt
    · left; exact_mod_cast heq.symm
    · right; exact_mod_cast (show 3 ≤ q-pivot n q by omega)
  · have hh' := (Nat.cast_le (α := ℝ)).mpr hbase
    rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub (by omega : 1 ≤ q-pivot n q), Nat.cast_one] at hh'

private lemma center_real (hn : 6 ≤ n) (a b : ℕ) :
    (((n-2)*b-a)*((n-2)*(a+b)) : ℕ) / ((n-1:ℕ)^2:ℝ) =
      offset n a b * (a + offset n a b) := by
  have hn' : 6 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr : 0 < (n:ℝ)-1 := by linarith
  by_cases h : a ≤ (n-2)*b
  · have hh := (Nat.cast_le (α := ℝ)).mpr h
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n)] at hh
    norm_num at hh
    have hu : 0 ≤ (((n:ℝ)-2)*b-a)/((n:ℝ)-1) :=
      div_nonneg (by linarith) hr.le
    rw [offset, max_eq_right hu, Nat.cast_mul, Nat.cast_sub h,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_add,
      Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
    field_simp
    ring
  · have hh := (Nat.cast_lt (α := ℝ)).mpr (lt_of_not_ge h)
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n)] at hh
    norm_num at hh
    have hu : (((n:ℝ)-2)*b-a)/((n:ℝ)-1) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le
    rw [offset, max_eq_left hu, Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    simp

lemma center_bounds (hn : 6 ≤ n) (a b : ℕ) :
    (center n a b:ℝ) ≤ offset n a b * (a + offset n a b) ∧
    offset n a b * (a + offset n a b) < (center n a b:ℝ) + 1 := by
  rw [← center_real hn]
  have hden : 0 < (n-1)^2 := Nat.pow_pos (by omega)
  have hden' : (0:ℝ) < ((n-1:ℕ):ℝ)^2 := by exact_mod_cast hden
  constructor
  · rw [le_div_iff₀ hden']
    exact_mod_cast Nat.div_mul_le_self (((n-2)*b-a)*((n-2)*(a+b))) ((n-1)^2)
  · rw [div_lt_iff₀ hden']
    exact_mod_cast (Nat.div_lt_iff_lt_mul hden).mp
      (Nat.lt_succ_self (center n a b))

lemma center_le (h : Band n a b) : center n a b ≤ a := by
  have hh := (center_bounds h.length a b).1
  have hx := h.offset_lt_one
  have h0 := Band.offset_nonneg n a b
  have : (center n a b:ℝ) < (a:ℝ)+1 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) a]
  exact Nat.lt_succ_iff.mp (by exact_mod_cast this)

private lemma at_root (h : Band n a b) {k : ℝ} (hk : 0 ≤ k) (hka : k ≤ a+1) :
    ∃ x z u d : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 < z ∧ u*(a+x) = x ∧ d*(a+x) = b-x ∧
      x*(a+x) = k ∧ k*z^2 = u ∧ 1-u = a*z ∧ d+u = b*z ∧
      0 ≤ 1-u ∧ 0 ≤ d+u ∧ ((n:ℝ)-4)*(d+u) ≤ 2*(1-u) := by
  let f := fun x : ℝ => x*(a+x)
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show k ∈ Set.Icc (f 0) (f 1) by simpa [f] using And.intro hk hka)
  change x * (a+x) = k at he
  let z := 1/((a:ℝ)+x)
  have ht : 0 < (a:ℝ)+x := by linarith [h.apos, hx.1]
  have hz : 0 < z := by unfold z; positivity
  have hez : (a+x)*z = 1 := by unfold z; field_simp
  refine ⟨x,z,x*z,(b-x)*z,hx.1,hx.2,hz,?_,?_,he,?_,?_,?_,?_,?_,?_⟩
  · linarith only [congrArg (fun w => x*w) hez]
  · linarith only [congrArg (fun w => ((b:ℝ)-x)*w) hez]
  · rw [← he]
    linarith only [congrArg (fun w => x*z*w) hez]
  · linarith
  · ring
  · linarith [show 0 ≤ a*z by positivity]
  · linarith [show 0 ≤ b*z by positivity]
  · linarith [mul_le_mul_of_nonneg_right h.moderate hz.le]

private lemma admissible (h : Band n a b) : a+1 ≤ a*b := by
  have ha : n ≤ a := by exact_mod_cast h.large
  have hb : 2 ≤ b := by exact_mod_cast h.small
  have := h.length
  nlinarith

/-- All indices on the left are dominated by the lower candidate. -/
private lemma before_center (h : Band n a b) {j : ℕ} (hj : j ≤ center n a b) :
    multiWordShiftR a b j n ≤ multiWordShiftR a b (center n a b) n := by
  let k := center n a b
  have hk : k ≤ a := center_le h
  by_cases hk0 : k = 0
  · have hj0 : j = center n a b := by unfold k at hk0; omega
    rw [hj0]
  have hkpos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨x,z,u,d,hx,hx1,hz,hu,hd,hk',hu',ha,hb,h1,h2,hs⟩ :=
    at_root h hkpos.le (by exact_mod_cast (show k ≤ a+1 by omega))
  have hder := h.slope_nonneg hx hx1 hu hd (by rwa [hk']) (by
    rw [hk']; exact (center_bounds h.length a b).1)
  have hu0 : 0 ≤ u := by rw [← hu']; positivity
  have hju : j*z^2 ≤ u := by
    rw [← hu']
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (sq_nonneg _)
  have hh : trial u d (j*z^2) n ≤ trial u d (k*z^2) n := by
    rw [hu']
    exact (trial_tangent h1 h2 hs hu0 (by positivity)).trans
      (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hju) hder))
  have hn : 1 ≤ n := by have := h.length; omega
  have hj' : j ≤ a*b := by have := admissible h; unfold k at hk; omega
  have hk'' : k ≤ a*b := by have := admissible h; omega
  rw [trial_integral hj' ha hb hn, trial_integral hk'' ha hb hn] at hh
  exact_mod_cast (le_of_mul_le_mul_right hh (pow_pos hz n))

/-- The trial values decrease from the upper candidate onwards. -/
private lemma after_center_step (h : Band n a b) {j : ℕ} (hj : center n a b + 1 ≤ j)
    (hja : j ≤ a) : multiWordShiftR a b (j+1) n ≤ multiWordShiftR a b j n := by
  have hj' : (j:ℝ) ≤ a := by exact_mod_cast hja
  obtain ⟨x,z,u,d,hx,hx1,hz,hu,hd,hk',hu',ha,hb,h1,h2,hs⟩ :=
    at_root h (k := (j:ℝ)+1/2) (by positivity) (by linarith)
  have hder := h.slope_nonpos hx hx1 hu hd (by
    rw [hk']
    have hh : (center n a b:ℝ)+1 ≤ j := by exact_mod_cast hj
    linarith [(center_bounds h.length a b).2])
  have hm : (j:ℝ)*z^2 + ((j+1 : ℕ):ℝ)*z^2 = 2*u := by
    push_cast
    linarith
  have hh := trial_midpoint h1 h2 hs (by positivity) (by push_cast; nlinarith) hm hder
  have hn : 1 ≤ n := by have := h.length; omega
  have hj0 : j+1 ≤ a*b := by have := admissible h; omega
  rw [trial_integral (show j ≤ a*b by omega) ha hb hn, trial_integral hj0 ha hb hn] at hh
  exact_mod_cast (le_of_mul_le_mul_right hh (pow_pos hz n))

theorem two_candidates (h : Band n a b) {j : ℕ} (hj : j ≤ a+1) :
    multiWordShiftR a b j n ≤ max (multiWordShiftR a b (center n a b) n)
      (multiWordShiftR a b (center n a b+1) n) := by
  rcases le_or_gt j (center n a b) with h1 | h2
  · exact (before_center h h1).trans (le_max_left _ _)
  have hj' : center n a b+1 ≤ j := h2
  clear h2
  induction j, hj' using Nat.le_induction with
  | base => exact le_max_right _ _
  | succ j hs ih =>
    exact (after_center_step h hs (by omega)).trans (ih (by omega))

end TruthMines.NonOverlappingCodes.TwoLevel
