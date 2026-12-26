module

public import TruthMines.Results.TotallyRealFiniteFold.SmallCongruence

/-!
# An effective scale separation for the Pell index

The logarithmic height test allows growth bounded by an exponential of
a quadratic in log M. Even the coarse lower bound 2^(n−1) on the Pell
sequence forces the index n into the range of the small congruence lemma.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open NumberField Real Filter

lemma exp_dominates (C : ℝ) (m : ℕ) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → C * x ^ m < exp x := by
  obtain ⟨x₀, hx⟩ := eventually_atTop.mp
    ((Real.tendsto_exp_div_pow_atTop m).eventually (eventually_gt_atTop C))
  refine ⟨max 1 x₀, le_max_left .., fun x h => ?_⟩
  have hp := zero_lt_one.trans_le ((le_max_left ..).trans h)
  exact (lt_div_iff₀ (pow_pos hp _)).mp (hx _ ((le_max_right ..).trans h))

private lemma index_arithmetic {B x n c : ℝ}
    (hb : 1 ≤ B) (hx : 1 ≤ x) (hc : 0 ≤ c)
    (hn : n * log 2 ≤ log 2 + B * (1 + c * x) ^ 2) :
    4 * n ≤ (4 * (log 2 + B * (1 + c) ^ 2) / log 2) * x ^ 2 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have he : (1 + c * x) ^ 2 ≤ ((1 + c) * x) ^ 2 := by
    apply pow_le_pow_left₀ (by nlinarith) (by nlinarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ h2]
  have hx' : 1 ≤ x ^ 2 := one_le_pow₀ hx
  nlinarith only [hn, mul_le_mul_of_nonneg_left he (zero_le_one.trans hb),
    mul_le_mul_of_nonneg_left hx' h2.le]

/-- The uniform threshold may depend on the polynomial degree r in the
height test. It is independent of the integer being represented. -/
theorem index_cutoff {B : ℝ} (hb : 1 ≤ B) {d : ℕ} (hd : 0 < d) (r : ℕ) :
    ∃ N : ℕ, 2 + ((2 : ℝ) ^ d) ^ 2 ≤ N ∧ ∀ (M : ℝ) (n : ℕ), (N : ℝ) ≤ M →
      (2 : ℝ) ^ n ≤ 2 * exp (B * (1 + log (((d : ℝ) * M ^ 2) ^ r)) ^ 2) →
      (4 * (n : ℝ)) ^ d < M := by
  let c : ℝ := r * (log d + 2)
  let C := 4 * (log 2 + B * (1 + c) ^ 2) / log 2
  obtain ⟨x₀, hx₀, he⟩ := exp_dominates (C ^ d) (2 * d)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 + ((2 : ℝ) ^ d) ^ 2) (exp x₀))
  refine ⟨N, (le_max_left ..).trans hN.le, fun M n hm hn => ?_⟩
  have hM : exp x₀ ≤ M := (le_max_right ..).trans (hN.le.trans hm)
  have hm' := (exp_pos x₀).trans_le hM
  have hx : x₀ ≤ log M := (le_log_iff_exp_le hm').mpr hM
  have hl := hx₀.trans hx
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 := zero_lt_one.trans_le hd'
  have hd1 := log_nonneg hd'
  have hc : 0 ≤ c := by unfold c; positivity
  have hlog : 0 ≤ log (((d : ℝ) * M ^ 2) ^ r) ∧ log (((d : ℝ) * M ^ 2) ^ r) ≤ c * log M := by
    rw [log_pow, log_mul hd0.ne' (pow_ne_zero _ hm'.ne'), log_pow, Nat.cast_ofNat]
    have hl0 := zero_le_one.trans hl
    refine ⟨by positivity, ?_⟩
    unfold c
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
  have hn' : (n : ℝ) * log 2 ≤ log 2 + B * (1 + c * log M) ^ 2 := by
    have hg := log_le_log (by positivity) hn
    rw [log_pow, log_mul (by norm_num) (exp_pos _).ne', log_exp] at hg
    apply hg.trans
    have := hlog.1
    have := hlog.2
    gcongr
  have hh : 4 * (n : ℝ) ≤ C * log M ^ 2 := index_arithmetic hb hl hc hn'
  apply (pow_le_pow_left₀ (by positivity) hh d).trans_lt
  rw [mul_pow, ← pow_mul, ← exp_log hm', log_exp]
  exact he _ hx

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

/-- A Pell solution with its second coordinate in the selected residue class. -/
def Link (a t F : 𝓞 K) : Prop := (∃ X, Solves a X F) ∧ (a - 1) ∣ F - t

omit [NumberField K] [IsTotallyReal K] in
lemma pell_link (a : 𝓞 K) (n : ℕ) : Link a n (pellY a n) :=
  ⟨⟨_, pell_solves a n⟩, (pell_mod a n).2⟩

private lemma pell_exp_bound {a E : ℝ} (ha : 2 ≤ a) (he : 0 ≤ E)
    {n : ℕ} (hf : pellY a n ^ 2 ≤ exp E) : (2 : ℝ) ^ n ≤ 2 * exp E := by
  have h1 := one_le_exp_iff.mpr he
  cases n with
  | zero => rw [pow_zero]; linarith
  | succ n =>
    have hh : pellY a (n + 1) ≤ exp E := by nlinarith [sq_nonneg (pellY a (n + 1) - 1)]
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by norm_num) ha n).trans ((pell_bounds ha n).1.trans hh)) (by norm_num)

/-- A bounded Pell solution pins down the input as its exact index. -/
theorem Link.pin {v : InfinitePlace K} {a t F : 𝓞 K} {E M : ℝ} (h : Link a t F)
    (ha : Tall v a) (hm : M ≤ ev v a) (ht : Small M t) (hn : 0 ≤ ev v t)
    (he : 0 ≤ E) (hf : ev v F ^ 2 ≤ exp E)
    (hcut : ∀ i : ℕ, (2 : ℝ) ^ i ≤ 2 * exp E → (4 * (i : ℝ)) ^ places K < M) :
    ∃ i : ℕ, t = i ∧ ev v F ^ 2 = pellY (ev v a) i ^ 2 := by
  obtain ⟨⟨x, hx⟩, hd⟩ := h
  obtain ⟨i, hi⟩ := hx.index ha
  have hsq : ev v F ^ 2 = pellY (ev v a) i ^ 2 := by
    rcases hi with rfl | rfl <;> simp only [map_neg, neg_sq, (map_pell (ev v) a i).2]
  have hb := hcut i (pell_exp_bound ha.large he (hsq ▸ hf))
  have hs : Small M (i : 𝓞 K) := by
    intro w
    simpa only [map_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i)] using hb
  have hm' := (pell_mod a i).2
  refine ⟨i, ?_, hsq⟩
  rcases hi with rfl | rfl
  · apply ha.pin hm ht hs
    convert dvd_sub hm' hd using 1
    ring
  · have hs' : Small M (-(i : 𝓞 K)) := by
      intro w
      simpa only [map_neg, abs_neg] using hs w
    have hti : t = -(i : 𝓞 K) := by
      apply ha.pin hm ht hs'
      convert dvd_sub (dvd_neg.mpr hm') hd using 1
      ring
    rw [hti, map_neg, map_natCast] at hn
    have hi0 : i = 0 := by exact_mod_cast (show (i : ℝ) = 0 by linarith [Nat.cast_nonneg (α := ℝ) i])
    simpa [hi0] using hti

end TruthMines.Results.TotallyRealFiniteFold
