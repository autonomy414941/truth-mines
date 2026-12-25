module

public import TruthMines.Results.RamseyMultiplicity.QuadraticBlowup
public import TruthMines.Results.RamseyMultiplicity.NeighbourhoodGain
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Comparing the punctured neighbourhood with the best whole-space form

On five of the eight residue classes the omitted blue step cannot help.
Deleting the origin can lower the red count, but its effect is smaller
than the cost of renormalizing the distribution. This determines all
orders at which the dimension-2t punctured construction improves the
whole-space optimum. At every such size we get a strict gap between
the unrestricted multiplicity constant and every balanced blow-up limit.
-/

@[expose] public section

namespace TruthMines.Results.RamseyMultiplicity

/-- At each pivot the missing mass contributes at most 2^n times its
initial weight, since doubling the weight also removes one vertex. -/
theorem puncturedRed_loss (n : ℕ) (x u : ℚ) (hx : 0 ≤ x) (hb : x ≤ d n)
    (hu : 0 ≤ u) (hv : u ≤ x*x) :
    red n (-x) - puncturedRed n (-x) u ≤ n * (2^n * u) := by
  induction n generalizing x u with
  | zero => simp [red, puncturedRed]
  | succ n ih =>
    have hd := d_succ n
    have h := half_bound (show 1 ≤ n+1 by omega)
    have ha : 0 ≤ 1 + -x - 2 * -x * -x := by nlinarith
    have hc : (2:ℚ)^(n+1)*x ≤ 1 :=
      (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (d_cancel _)
    have hs : (2:ℚ)^(n+1)*(x*x) + (1 + -x - 2 * -x * -x) ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_right hc hx, sq_nonneg x]
    have h₁ := mul_le_mul_of_nonneg_left (ih x u hx (by linarith) hu hv)
      (show 0 ≤ (2:ℚ)^(n+1)*(x*x-u) from mul_nonneg (by positivity) (sub_nonneg.mpr hv))
    have h₂ := mul_le_mul_of_nonneg_left
      (ih (2*x) (2*u) (by positivity) (by linarith) (by positivity) (by nlinarith)) ha
    have h₃ := mul_le_mul_of_nonneg_left (red_unit n x hx (by linarith))
      (show 0 ≤ (2:ℚ)^(n+1)*u by positivity)
    have h₄ := mul_le_mul_of_nonneg_right hs (show 0 ≤ (n:ℚ)*(2^(n+1)*u) by positivity)
    have h₅ : (n:ℚ)*(2^n * u) ≤ n*(2^(n+1)*u) := by
      gcongr
      all_goals norm_num
    have h₆ := mul_le_mul_of_nonneg_left h₅
      (show 0 ≤ (2:ℚ)^(n+1)*(x*x-u) from mul_nonneg (by positivity) (sub_nonneg.mpr hv))
    rw [red, puncturedRed, Nat.cast_succ, show 2 * -x = -(2*x) by ring]
    rw [pow_succ] at h₁ h₃ h₄ h₆ ⊢
    linarith only [h₁, h₂, h₃, h₄, h₆,
      show 0 ≤ (n:ℚ) * (2^n * 2 * u)^2 by positivity]

theorem blue_cycle_nonincrease (j i : ℕ) (hl : 3 ≤ i) (hu : i ≤ 7)
    (x : ℚ) (hx : 0 ≤ x) (hb : 32 * 16^j * x ≤ 1) :
    blue (8*j+i+1) (-1) (-x) ≤ blue (8*j+i) (-1) (-x) := by
  induction j generalizing x with
  | zero =>
    norm_num at hb
    rcases (show i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
      rfl|rfl|rfl|rfl|rfl <;> norm_num [blue,pairs]
    all_goals
      repeat' first | apply mul_le_mul_of_nonneg_left | apply mul_le_of_le_one_right
      repeat' apply mul_nonneg
      all_goals nlinarith
  | succ j ih =>
    rw [show 8*(j+1)+i+1 = 8*j+i+1+8 by omega, show 8*(j+1)+i = 8*j+i+8 by omega,
      blue_cycle, blue_cycle]
    rw [pow_succ] at hb
    have hp : (1:ℚ) ≤ 16^j := one_le_pow₀ (by norm_num)
    have hh : 32*x ≤ 1 := by nlinarith
    apply mul_le_mul_of_nonneg_left (ih (16*x) (by positivity) (by linarith))
    unfold cycleFactor
    repeat' apply mul_nonneg
    all_goals nlinarith

theorem blue_last_step (n : ℕ) (hn : 16 ≤ n) (hc : ¬(1 ≤ n%8 ∧ n%8 ≤ 3)) :
    blue n (-1) (-d n) ≤ blue (n-1) (-1) (-d n) := by
  let j := (n-1)/8
  let i := (n-1)%8
  have he : 8*j+i+1 = n := by unfold i j; omega
  have hb : (32:ℚ)*16^j*d n ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (d_pos n).le) (d_cancel n).le
    rw [show (16:ℚ) = 2^4 by norm_num, show (32:ℚ) = 2^5 by norm_num, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h := blue_cycle_nonincrease j i (by unfold i; omega) (by unfold i; omega) _ (d_pos n).le hb
  rwa [he, show 8*j+i = n-1 by omega] at h

private theorem normalization_cost (n : ℕ) (hn : 16 ≤ n) :
    n * d n / 2 < (1 - neighbourhoodMass (n+1)^n) * (2 * ratio n) := by
  have hd := d_pos n
  have hr (m : ℕ) (hm : 8 ≤ m) : 1/2 + 2*(1/2)*d m ≤ red m (-d m) := by
    induction m, hm using Nat.le_induction with
    | base => decide +kernel
    | succ m hm ih => exact red_propagate m m _ (by norm_num) (by omega) ih
  have hb : cost n * d n < 1/16 :=
    (cost_d n).trans_le (by
      have hh := d_mono (show 8 ≤ (n+1)/2 by omega)
      norm_num [d] at hh
      unfold d
      linarith)
  have hq : 4/3 < 2 * ratio n := by
    unfold ratio
    linarith [hr n (by omega), blue_lower n _ (-1) _ (.inr rfl) (.inr rfl) hd.le (by linarith)]
  have hs (m : ℕ) (hm : 4 ≤ m) : (m:ℚ) * d m ≤ 1/4 := by
    induction m, hm using Nat.le_induction with
    | base => norm_num [d]
    | succ m hm ih =>
      rw [Nat.cast_succ, d_succ]
      have h := d_mono hm
      rw [show d 4 = 1/16 by norm_num [d]] at h
      linarith
  let M := neighbourhoodMass (n+1)
  have hm : 3/4 ≤ M^n := by
    unfold M
    linarith [(neighbourhoodMass_pow n (by omega)).1, hs n (by omega)]
  have hm' : M^n * (1+n*(d n/2)) ≤ 1 := by
    have hp : 0 ≤ M := (neighbourhoodMass_pos _ (by omega)).le
    refine le_trans (mul_le_mul_of_nonneg_left
      (one_add_mul_le_pow (a := d n/2) (by linarith) n) (pow_nonneg hp n)) ?_
    rw [← mul_pow]
    apply pow_le_one₀ (by positivity)
    have h : M ≤ 1 - d n/2 := by
      unfold M neighbourhoodMass
      rw [d_succ]
      nlinarith
    linarith [mul_le_mul_of_nonneg_right h hd.le, sq_nonneg (d n)]
  have hp : 0 < (n:ℚ) * d n / 2 := by
    have : 0 < n := by omega
    positivity
  have hl : 3/4 * (n * d n / 2) ≤ 1 - M^n := by
    linarith [mul_le_mul_of_nonneg_right hm hp.le]
  linarith only [mul_lt_mul_of_pos_left hq (show 0 < 1 - M^n by linarith), hl]

theorem neighbourhood_above_optimum (t : ℕ) (ht : 4 ≤ t)
    (hc : ¬(10 ≤ t ∧ 2 ≤ t%8 ∧ t%8 ≤ 4)) :
    optimum (t-1) < neighbourhoodRatio t t := by
  by_cases hs : t < 17
  · have H : ∀ i : Fin 13, let k := i.val + 4
        ¬(10 ≤ k ∧ 2 ≤ k%8 ∧ k%8 ≤ 4) → optimum (k-1) < neighbourhoodRatio k k := by
      decide +kernel
    simpa [Nat.sub_add_cancel ht, hc] using H ⟨t-4, by omega⟩
  obtain _|n := t
  · omega
  have hn : 16 ≤ n := by omega
  rw [Nat.add_sub_cancel]
  have he : optimum n = ratio n := by
    simp only [optimum, bestExponent, ite_eq_right (show ¬ n ≤ 6 by omega)]
    rfl
  rw [he]
  have hd := d_pos n
  have hr := puncturedRed_loss n (d n) (d n*d n/2) hd.le le_rfl (by positivity) (by nlinarith)
  rw [show 2^n * (d n*d n/2) = d n/2 by
    linear_combination d n / 2 * d_cancel n] at hr
  have hb := blue_last_step n hn (by omega)
  have hu := normalization_cost n hn
  apply lt_of_mul_lt_mul_left _ (pow_nonneg (neighbourhoodMass_pos (n+1) (by omega)).le n)
  rw [neighbourhood_eq _ (by omega)]
  unfold ratio at hu ⊢
  linarith only [hu, hb, hr]

theorem neighbourhood_below_optimum (t : ℕ) (ht : 10 ≤ t) (hc : 2 ≤ t%8 ∧ t%8 ≤ 4) :
    neighbourhoodRatio t t + d (t/2)/3 < optimum (t-1) := by
  have he : optimum (t-1) = ratio (t-1) := by
    simp only [optimum, bestExponent, ite_eq_right (show ¬ t-1 ≤ 6 by omega)]
    rfl
  rw [he]
  exact neighbourhood_gain_proof t ht hc

/-- Exact range of improvement for the punctured positive set in dimension 2t. -/
theorem neighbourhood_improves_iff_proof (t : ℕ) (ht : 4 ≤ t) :
    neighbourhoodRatio t t < optimum (t-1) ↔ 10 ≤ t ∧ 2 ≤ t%8 ∧ t%8 ≤ 4 := by
  constructor
  · intro h
    exact of_not_not fun h' => (neighbourhood_above_optimum t ht h').not_ge h.le
  · rintro ⟨hn,hc⟩
    linarith [neighbourhood_below_optimum t hn hc, d_pos (t/2)]

/-- No sequence of balanced quadratic blow-ups can attain the unrestricted
multiplicity constant at these clique sizes, even with varying forms. -/
theorem multiplicity_below_blowups_proof (t : ℕ) (ht : 10 ≤ t) (hc : 2 ≤ t%8 ∧ t%8 ≤ 4)
    {r : ℝ} (hr : r ∈ blowupLimits t) :
    multiplicity t < (r - (d (t/2) : ℝ)/3) * (2 / 2^(t.choose 2)) := by
  have hl : (optimum (t-1) : ℝ) ≤ r := by
    apply (blowup_minimum_proof (t-1) (by omega)).2
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)]
  apply (multiplicity_le_neighbourhood t t (by omega) (by omega)).trans_lt
  apply mul_lt_mul_of_pos_right _ (by positivity)
  have he := (Rat.cast_lt (K := ℝ)).mpr (neighbourhood_below_optimum t ht hc)
  push_cast at he
  linarith

end TruthMines.Results.RamseyMultiplicity
