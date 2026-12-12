module

public import TruthMines.RamseyMultiplicity.BlueBound

/-!
# Optimizing the two quadratic clique recursions

For t = n + 1 ≥ 4 the optimal negative bias is −1/32 through t = 7,
then −2⁻ⁿ from t = 8 onwards.
Large biases force too many positive cliques by the radical branch.
For small biases the negative-clique count stays close to one, and
discarding the radical branch already gives a useful lower bound.
-/

@[expose] public section

namespace TruthMines.RamseyMultiplicity

/-- Twice the density relative to the random benchmark in the elliptic case. -/
def ellipticSum (n m : ℕ) := red n (-d m) + blue n (-1) (-d m)

/-- The exponent giving the minimum at order n + 1. -/
def bestExponent (n : ℕ) := if n ≤ 6 then 5 else n

theorem blue_lower (n : ℕ) (g h x : ℚ) (hg : g = x ∨ g = -x)
    (hh : h = 1 ∨ h = -1) (hx : 0 ≤ x) (hb : cost n * x < 1) :
    1 - cost n * x ≤ blue n h g := by
  induction n using Nat.twoStepInduction generalizing g h x with
  | zero => rw [blue]; linarith [mul_nonneg (show 0 ≤ cost 0 by norm_num [cost]) hx]
  | one =>
    rw [blue, show cost 1 = 1 by norm_num [cost]]
    rcases hg with rfl|rfl <;> rcases hh with rfl|rfl <;> linarith
  | more n ih _ =>
    rw [blue, cost_step]
    rw [cost_step] at hb
    have hc : 0 ≤ cost n * x := mul_nonneg (by linarith [cost_ge n]) hx
    have he : 2*h*g = 2*x ∨ 2*h*g = -(2*x) := by
      rcases hg with rfl|rfl <;> rcases hh with rfl|rfl <;> simp
    have hi := ih _ (-h) _ he (by rcases hh with rfl|rfl <;> simp)
      (by positivity) (by linarith)
    have hp : 1 - 3*x ≤ pairs h g := by
      unfold pairs
      rcases hg with rfl|rfl <;> rcases hh with rfl|rfl <;> nlinarith
    have hm := mul_le_mul hp hi (by linarith) (by linarith)
    linarith [mul_nonneg hc hx]

theorem half_bound {m : ℕ} (hm : 1 ≤ m) : d m ≤ 1/2 :=
  (d_mono hm).trans_eq (by norm_num [d])

theorem branch_nonneg {m : ℕ} (hm : 1 ≤ m) : 0 ≤ 1 + -d m - 2 * -d m * -d m := by
  nlinarith [half_bound hm, d_pos m]

theorem red_nonneg (n m : ℕ) (hm : 1 ≤ m) : 0 ≤ red n (-d m) := by
  induction n generalizing m with
  | zero => simp [red]
  | succ n ih =>
    rw [red]
    apply add_nonneg
    · rw [mul_neg (2^(n+1)), neg_mul_neg]
      exact mul_nonneg (by have := d_pos m; positivity) (ih _ hm)
    · obtain _|m := m
      · omega
      by_cases h : m = 0
      · subst m; norm_num [d]
      rw [show 2 * -d (m+1) = -d m by rw [d_succ]; ring]
      exact mul_nonneg (by have := branch_nonneg hm; rw [d_succ] at *; linarith)
        (ih _ (by omega))

theorem red_radical (n m : ℕ) (hm : 1 ≤ m) :
    (2:ℚ)^(n+1) * d m * d m * red n (-d m) ≤ red (n+1) (-d m) := by
  rw [red, mul_neg (2^(n+1)), neg_mul_neg]
  refine le_add_of_nonneg_right ?_
  obtain _|m := m
  · omega
  by_cases h : m = 0
  · subst m; norm_num [d]
  have he : 2 * -d (m+1) = -d m := by rw [d_succ]; ring
  have hc := branch_nonneg hm
  rw [he] at hc ⊢
  exact mul_nonneg hc (red_nonneg _ _ (by omega))

theorem red_step (n m : ℕ) :
    (1 - d (m+1) - 2*d (m+1)*d (m+1)) * red n (-d m) ≤ red (n+1) (-d (m+1)) := by
  rw [red, show 1 + -d (m+1) - 2 * -d (m+1) * -d (m+1) =
    1 - d (m+1) - 2*d (m+1)*d (m+1) by ring,
    show 2 * -d (m+1) = -d m by rw [d_succ]; ring]
  apply le_add_of_nonneg_left
  rw [mul_neg (2^(n+1)), neg_mul_neg]
  exact mul_nonneg (by have := d_pos (m+1); positivity) (red_nonneg _ _ (by omega))

/-- The radical pivot alone keeps the count large at the two smallest ranks. -/
theorem red_small_rank (n m : ℕ) (hn : 5 ≤ n) (hm : 1 ≤ m) (hm' : m ≤ 2) :
    3 ≤ red n (-d m) := by
  induction n, hn using Nat.le_induction with
  | base => rcases (show m = 1 ∨ m = 2 by omega) with rfl|rfl <;> decide +kernel
  | succ n hn ih =>
    refine le_trans ih (le_trans ?_ (red_radical n m hm))
    have hx : (1:ℚ)/4 ≤ d m := (show (1:ℚ)/4 = d 2 by norm_num [d]).trans_le (d_mono hm')
    have hp : (16:ℚ) ≤ 2^(n+1) := by
      exact (show (16:ℚ) ≤ 2^4 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have hc : 1 ≤ (2:ℚ)^(n+1) * d m * d m := by
      calc
        _ = 16 * (1/4:ℚ) * (1/4) := by norm_num
        _ ≤ _ := by gcongr
    exact le_mul_of_one_le_left (by linarith) hc

/-- Propagate a constant lower bound with slack proportional to the bias. -/
theorem red_propagate (n m : ℕ) (a : ℚ) (ha : 0 ≤ a) (hm : 2 ≤ m)
    (h : a + 2*a*d m ≤ red n (-d m)) :
    a + 2*a*d (m+1) ≤ red (n+1) (-d (m+1)) := by
  refine le_trans ?_ (red_step n m)
  have hc := d_mono hm
  rw [show d 2 = 1/4 by norm_num [d]] at hc
  have hp := d_pos m
  rw [d_succ]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by nlinarith))
  have hx : 0 ≤ d m * (1 - 3*d m - 2*d m^2) := mul_nonneg hp.le (by nlinarith)
  linarith [mul_nonneg ha hx]

theorem red_low (n m : ℕ) (hn : 5 ≤ n) (hm : 1 ≤ m) (h : m + 3 ≤ n) :
    2 ≤ red n (-d m) := by
  by_cases hh : m < 2
  · linarith [red_small_rank n m hn hm (by omega)]
  suffices 2 + 2*2*d m ≤ red n (-d m) by linarith [d_pos m]
  have hb : 2 ≤ m := by omega
  clear hm hh
  induction m, hb using Nat.le_induction generalizing n with
  | base =>
    rw [show d 2 = 1/4 by norm_num [d]]
    have hh := red_small_rank n 2 hn (by omega) (by omega)
    norm_num [d] at hh
    linarith
  | succ m hm ih =>
    obtain _|n := n
    · omega
    exact red_propagate n m 2 (by norm_num) hm (ih n (by omega) (by omega))

theorem red_high (n m : ℕ) (hm : n + 2 ≤ m) :
    1 - (2^n-1) * d m ≤ red n (-d m) := by
  induction n generalizing m with
  | zero => simp [red]
  | succ n ih =>
    obtain _|m := m
    · omega
    by_cases hn : n = 0
    · subst n; simp [red]; linarith
    have hc : 0 ≤ 1 - d (m+1) - 2*d (m+1)*d (m+1) := by
      nlinarith [half_bound (show 1 ≤ m+1 by omega), d_pos (m+1)]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (ih m (by omega)) hc).trans (red_step n m))
    have ht : (2:ℚ) ≤ 2^n := by
      simpa using pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num) (show 1 ≤ n by omega)
    rw [d_succ, pow_succ]
    have hp := d_pos m
    linarith [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg (d m)),
      mul_nonneg (show 0 ≤ (2:ℚ)^n-1 by linarith) (show 0 ≤ d m ^ 3 by positivity)]

/-- The three neighbouring exponents can be bounded simultaneously at
any later order by checking a single initial triple. -/
theorem red_near (n m k : ℕ) (a : ℚ) (ha : 0 ≤ a) (hk : 2 ≤ k) (hm : k ≤ m)
    (h : m = n+1 ∨ m+1 = n ∨ m+2 = n)
    (base : ∀ i, k = i+1 ∨ k+1 = i ∨ k+2 = i → a + 2*a*d k ≤ red i (-d k)) :
    a ≤ red n (-d m) := by
  suffices a + 2*a*d m ≤ red n (-d m) by
    linarith [mul_nonneg ha (d_pos m).le]
  induction m, hm using Nat.le_induction generalizing n with
  | base => exact base n h
  | succ m hm ih =>
    obtain _|n := n
    · omega
    exact red_propagate n m _ ha (by omega) (ih n (by omega))

theorem red_far (n m : ℕ) (hm : n+2 ≤ m) : 3/4 ≤ red n (-d m) := by
  have hx : (2:ℚ)^n * d m ≤ 1/4 := by
    refine le_trans (mul_le_mul_of_nonneg_left (d_mono hm) (by positivity)) ?_
    rw [d_succ, d_succ]
    linarith [d_cancel n]
  linarith [red_high n m hm, d_pos m]

theorem cost_near (n m k : ℕ) (hn : k ≤ (n+1)/2) (hm : n ≤ m+2) :
    cost n * d m < 16 * d k := by
  have hw := d_mono hm
  rw [d_succ, d_succ] at hw
  linarith [cost_d n, d_mono hn, mul_le_mul_of_nonneg_left hw
    (show 0 ≤ cost n by linarith [cost_ge n])]

theorem best_small (n : ℕ) (hn : 5 ≤ n) : ellipticSum n (bestExponent n) < 1553/1000 := by
  by_cases h : n ≤ 6
  · rcases (show n = 5 ∨ n = 6 by omega) with rfl|rfl <;> decide +kernel
  simp only [bestExponent, ite_eq_right h, ellipticSum]
  have hr := ratio_uniform n hn
  unfold ratio at hr
  linarith

theorem elliptic_far (n m : ℕ) (hn : 5 ≤ n) (hm : n + 2 ≤ m) :
    1553/1000 < ellipticSum n m := by
  have hp := d_pos m
  have hb : cost n * d m < 1/8 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (d_mono hm)
      (by linarith [cost_ge n])) ?_
    rw [d_succ, d_succ]
    have hu := d_mono (show 3 ≤ (n+1)/2 by omega)
    rw [show d 3 = 1/8 by norm_num [d]] at hu
    linarith [cost_d n]
  unfold ellipticSum
  linarith [red_far n m hm, blue_lower n _ (-1) _ (.inr rfl) (.inr rfl) hp.le (by linarith)]

theorem elliptic_near (n m : ℕ) (hn : 16 ≤ n) (hm : m = n+1 ∨ m+1 = n ∨ m+2 = n) :
    1553/1000 < ellipticSum n m := by
  have hp := d_pos m
  have hb : cost n * d m < 1/16 :=
    (cost_near n m 8 (by omega) (by omega)).trans_eq (by norm_num [d])
  have hr : 63/100 ≤ red n (-d m) := by
    apply red_near n m 9 _ (by norm_num) (by omega) (by omega) hm
    intro i hi
    rcases (show i = 8 ∨ i = 10 ∨ i = 11 by omega) with rfl|rfl|rfl <;> decide +kernel
  unfold ellipticSum
  linarith [blue_lower n _ (-1) _ (.inr rfl) (.inr rfl) hp.le (by linarith)]

theorem elliptic_boundary (n m : ℕ) (hn : 5 ≤ n) (hn' : n < 16)
    (hm : m+2 ≥ n) (hm' : m ≤ n+1) (hne : m ≠ bestExponent n) :
    ellipticSum n (bestExponent n) < ellipticSum n m := by
  have H : ∀ i : Fin 11, ∀ j : Fin 4,
      let a := i.val + 5
      let b := i.val + 3 + j.val
      b ≠ bestExponent a → ellipticSum a (bestExponent a) < ellipticSum a b := by
    decide +kernel
  have h := H ⟨n-5, by omega⟩ ⟨m-(n-5+3), by omega⟩
  dsimp only at h
  rw [show n-5+5 = n by omega, show n-5+3+(m-(n-5+3)) = m by omega] at h
  exact h hne

theorem initial_small (n : ℕ) (hn : 3 ≤ n) (hu : n < 5) :
    ellipticSum n (bestExponent n) < 198/100 := by
  rcases (show n = 3 ∨ n = 4 by omega) with rfl|rfl <;> decide +kernel

theorem elliptic_initial (n m : ℕ) (hn : 3 ≤ n) (hu : n < 5) (hm : 1 ≤ m)
    (hne : m ≠ bestExponent n) : ellipticSum n (bestExponent n) < ellipticSum n m := by
  by_cases h : m ≤ 10
  · have H : ∀ i : Fin 2, ∀ j : Fin 10, j.val+1 ≠ bestExponent (i.val+3) →
        ellipticSum (i.val+3) (bestExponent (i.val+3)) < ellipticSum (i.val+3) (j.val+1) := by
      decide +kernel
    simpa [show n-3+3 = n by omega, show m-1+1 = m by omega, hne] using
      H ⟨n-3, by omega⟩ ⟨m-1, by omega⟩
  apply (initial_small n hn hu).trans
  unfold ellipticSum
  have hd := d_mono (show 11 ≤ m by omega)
  rw [show d 11 = 1/2048 by norm_num [d]] at hd
  have hc : cost n * d m < 1/100 := by
    rcases (show n = 3 ∨ n = 4 by omega) with rfl|rfl <;> norm_num [cost] <;> linarith
  have hx := blue_lower n _ (-1) _ (.inr rfl) (.inr rfl) (d_pos m).le (by linarith)
  have hr := red_high n m (by omega)
  rcases (show n = 3 ∨ n = 4 by omega) with rfl|rfl <;> norm_num [cost] at hx hr <;> linarith

/-- Unique minimizing exponent among all negative dyadic biases.
The last hypothesis follows from the interpretation as a clique count. -/
theorem elliptic_min (n m : ℕ) (hn : 3 ≤ n) (hm : 1 ≤ m) (hne : m ≠ bestExponent n)
    (hb : 0 ≤ blue n (-1) (-d m)) :
    ellipticSum n (bestExponent n) < ellipticSum n m := by
  by_cases hinit : n < 5
  · exact elliptic_initial n m hn hinit hm hne
  have hn : 5 ≤ n := by omega
  by_cases hl : m+3 ≤ n
  · apply (best_small n hn).trans
    unfold ellipticSum
    linarith [red_low n m hn hm hl]
  by_cases hh : n+2 ≤ m
  · exact (best_small n hn).trans (elliptic_far n m hn hh)
  by_cases hs : n < 16
  · exact elliptic_boundary n m hn hs (by omega) (by omega) hne
  rw [bestExponent, ite_eq_right (by omega)] at hne
  exact (best_small n hn).trans (elliptic_near n m (by omega) (by omega))

end TruthMines.RamseyMultiplicity
