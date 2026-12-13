import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Constants in the partial sums of real powers

Control the constant term on both sides of the pole by trapping it
between two monotone sequences. In particular its sign in the interval
from zero to one follows without analytic continuation.
-/

open Filter Finset Real Topology

noncomputable section

namespace SquarefulTriples.Hyperbola

def segment (z : ℝ) : Finset ℕ := Icc 1 ⌊z⌋₊

lemma mem_segment {n : ℕ} {z : ℝ} : n ∈ segment z ↔ 0 < n ∧ (n:ℝ) ≤ z := by
  rw [segment,mem_Icc]
  by_cases hn : n = 0
  · simp [hn]
  rw [Nat.le_floor_iff' hn]
  exact Iff.rfl

def area (r z : ℝ) := z^(1-r)/(1-r)

def upper (r : ℝ) (n : ℕ) := (∑ i ∈ Icc 1 n, (i:ℝ)^(-r)) - area r n

def lower (r : ℝ) (n : ℕ) := upper r n - (n:ℝ)^(-r)

variable {r x y : ℝ} {n m : ℕ}

lemma area_deriv (hr : r ≠ 1) (hx : 0 < x) :
    HasDerivAt (area r) (x^(-r)) x := by
  have he : 1-r ≠ 0 := sub_ne_zero.mpr hr.symm
  have hh := (Real.hasDerivAt_rpow_const (p := 1-r) (Or.inl hx.ne')).div_const (1-r)
  rw [show 1-r-1 = -r by ring,mul_div_cancel_left₀ _ he] at hh
  exact hh

lemma area_step (hr : r ≠ 1) (hr' : 0 ≤ r) (hx : 0 < x) (hxy : x ≤ y) :
    y^(-r)*(y-x) ≤ area r y - area r x ∧ area r y - area r x ≤ x^(-r)*(y-x) := by
  rcases hxy.eq_or_lt with rfl|hlt
  · simp
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (area r) (fun u => u^(-r)) hlt
    (fun u hu => (area_deriv hr (hx.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun u hu => area_deriv hr (hx.trans hu.1))
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at he
  rw [← he]
  exact ⟨mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_nonpos (hx.trans hz.1) hz.2.le (by linarith)) (by linarith),
    mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos hx hz.1.le (by linarith)) (by linarith)⟩

lemma bracket_step (hr : r ≠ 1) (hr' : 0 ≤ r) (hn : 0 < n) :
    upper r (n+1) ≤ upper r n ∧ lower r n ≤ lower r (n+1) := by
  have he := area_step hr hr' (by exact_mod_cast hn : 0 < (n:ℝ))
    (show (n:ℝ) ≤ (n:ℝ)+1 by linarith)
  simp only [add_sub_cancel_left,mul_one] at he
  simp only [lower,upper,sum_Icc_succ_top (show 1 ≤ n+1 by omega),Nat.cast_add,Nat.cast_one]
  constructor <;> linarith

lemma bracket_monotone (hr : r ≠ 1) (hr' : 0 ≤ r) (hn : 0 < n) (hm : n ≤ m) :
    upper r m ≤ upper r n ∧ lower r n ≤ lower r m := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ m hm ih =>
    obtain ⟨hu,hl⟩ := bracket_step hr hr' (hn.trans_le hm)
    exact ⟨hu.trans ih.1,ih.2.trans hl⟩

lemma bracket (hr : r ≠ 1) (hr' : 0 ≤ r) (hn : 0 < n) (hm : 0 < m) :
    lower r n ≤ upper r m := by
  have hu := (bracket_monotone hr hr' hm (le_max_right n m)).1
  have hl := (bracket_monotone hr hr' hn (le_max_left n m)).2
  exact hl.trans ((sub_le_self _ (by positivity)).trans hu)

def term (r : ℝ) := sInf (upper r '' Set.Ioi 0)

theorem term_bounds (hr : r ≠ 1) (hr' : 0 ≤ r) (hn : 0 < n) :
    lower r n ≤ term r ∧ term r ≤ upper r n := by
  have hl : lower r n ∈ lowerBounds (upper r '' Set.Ioi 0) := by
    rintro _ ⟨m,hm,rfl⟩
    exact bracket hr hr' hn hm
  have hu : upper r n ∈ upper r '' Set.Ioi 0 := ⟨n,hn,rfl⟩
  exact ⟨le_csInf ⟨_,hu⟩ hl,csInf_le ⟨_,hl⟩ hu⟩

end SquarefulTriples.Hyperbola
