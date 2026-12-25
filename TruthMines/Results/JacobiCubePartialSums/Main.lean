module

public import TruthMines.Results.JacobiCubePartialSums.ThetaPositivity
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Real zeros of the partial sums of Jacobi's cube identity

For `p_n(z) = ∑_{k=0}^n (-1)^k (2k+1) z^{k(k+1)}` we prove A. Vishnyakova's conjecture
(AimPL, *Stability, hyperbolicity, and zero localization of functions*, Conjecture 8.1) together
with its sharper odd case:

* `jacobiCubePartialSum_roots_of_even_proof`: for even `n`, `p_n` has no real zeros (indeed `p_n > 0`);
* `jacobiCubePartialSum_roots_of_odd_proof`: for odd `n`, the real zeros of `p_n` are exactly `±ζ_n`,
  both simple, with `0 < ζ_n < 1`, and `p_n` is strictly decreasing on `[0, 1]`;
* `zero_sq_pow_le_proof`, `zero_lt_zero_add_two_proof`, `zero_one_sq_proof`, `eventually_lt_zero_proof`: the zeros
  satisfy `ζ_n^{2n} ≤ (2n-1)/(2n+1)`, `ζ_1^2 = 1/3`, `ζ_n < ζ_{n+2}`, and `ζ_n → 1`.

The proof follows `experiments/jacobi-cube-partial-sums/README.md`: the terms of `p_n(z)` and of
`z p_n'(z)` have strictly decreasing ratios, so a partial sum has the sign of its last term unless
the terms have started to decrease, in which case it has the sign of the full series; the full
series `P(z)` and `z P'(z)` have signs `+` and `-` on `(0, 1)` by
`TruthMines.Results.JacobiCubePartialSums.ThetaPositivity`.
-/

set_option autoImplicit false

@[expose] public section


namespace TruthMines.Results.JacobiCubePartialSums

open Polynomial Finset Filter Topology Set

local notation "p" => jacobiCubePartialSum

/-! ### Elementary evaluations -/

lemma term_neg (z : ℝ) (k : ℕ) : term (-z) k = term z k := by
  unfold term
  rw [Even.neg_pow (Nat.even_mul_succ_self k)]

lemma derivTerm_neg (z : ℝ) (k : ℕ) : derivTerm (-z) k = derivTerm z k := by
  unfold derivTerm
  rw [term_neg]

lemma eval_neg (n : ℕ) (z : ℝ) : (p n).eval (-z) = (p n).eval z := by
  simp only [eval_jacobiCubePartialSum, term_neg]

lemma mul_eval_derivative_neg (n : ℕ) (z : ℝ) :
    -z * (derivative (p n)).eval (-z) = z * (derivative (p n)).eval z := by
  simp only [mul_eval_derivative_jacobiCubePartialSum, derivTerm_neg]

lemma eval_zero' (n : ℕ) : (p n).eval 0 = 1 := by
  rw [eval_jacobiCubePartialSum, sum_range_succ']
  have : ∀ i ∈ range n, (-1 : ℝ) ^ (i + 1) * term 0 (i + 1) = 0 := by
    intro i _
    simp [term]
  rw [sum_eq_zero this]
  simp

lemma jacobiCubePartialSum_ne_zero (n : ℕ) : p n ≠ 0 := by
  intro h
  have := eval_zero' n
  rw [h, eval_zero] at this
  exact zero_ne_one this

/-! ### Ratio monotonicity -/

/-- If `x_k = c_k z^{e_k}` with log-concave positive coefficients and convex exponents, then once
the terms stop increasing they decrease strictly. -/
lemma step_of_logConcave {x c : ℕ → ℝ} {e d : ℕ → ℕ} {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1)
    (hx : ∀ k, x k = c k * z ^ e k) (hc : ∀ k, 0 < c k) (he : ∀ k, e (k + 1) = e k + d k)
    (hd : ∀ k, d k ≤ d (k + 1)) (hlc : ∀ k, c (k + 2) * c k < c (k + 1) ^ 2) (k : ℕ) :
    x (k + 1) ≤ x k → x (k + 2) < x (k + 1) := by
  intro h
  have hA : 0 < z ^ e k := pow_pos hz0 _
  have hw : 0 < z ^ d k := pow_pos hz0 _
  have hv : z ^ d (k + 1) ≤ z ^ d k := pow_le_pow_of_le_one hz0.le hz1 (hd k)
  rw [hx, hx, he k, pow_add] at h
  rw [hx, hx, show k + 2 = k + 1 + 1 from rfl, he (k + 1), he k, pow_add, pow_add]
  have h1 : c (k + 1) * z ^ d k ≤ c k := by
    have : c (k + 1) * z ^ d k * z ^ e k ≤ c k * z ^ e k := by linarith [h]
    exact le_of_mul_le_mul_right this hA
  have hc1 := hc (k + 1)
  have hc2 := hc (k + 2)
  have h2 : c (k + 2) * z ^ d k < c (k + 1) := by
    have : c (k + 1) * (c (k + 2) * z ^ d k) < c (k + 1) * c (k + 1) := by
      have := mul_le_mul_of_nonneg_left h1 hc2.le
      nlinarith [hlc k]
    exact lt_of_mul_lt_mul_left this hc1.le
  have h3 : c (k + 2) * z ^ d (k + 1) < c (k + 1) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hv hc2.le) h2
  have hAw : 0 < z ^ e k * z ^ d k := mul_pos hA hw
  nlinarith [mul_lt_mul_of_pos_left h3 hAw]

lemma term_step {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) (k : ℕ) :
    term z (k + 1) ≤ term z k → term z (k + 2) < term z (k + 1) :=
  step_of_logConcave (c := fun k => 2 * (k : ℝ) + 1) (e := fun k => k * (k + 1))
    (d := fun k => 2 * k + 2) hz0 hz1 (fun k => rfl) (fun k => by positivity)
    (fun k => by ring) (fun k => by omega) (fun k => by push_cast; nlinarith) k

lemma derivTerm_step {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) (k : ℕ) :
    derivTerm z (k + 1 + 1) ≤ derivTerm z (k + 1) →
      derivTerm z (k + 2 + 1) < derivTerm z (k + 1 + 1) :=
  step_of_logConcave (x := fun i => derivTerm z (i + 1))
    (c := fun i => ((i : ℝ) + 1) * (i + 2) * (2 * i + 3)) (e := fun i => (i + 1) * (i + 2))
    (d := fun i => 2 * i + 4) hz0 hz1
    (fun i => by simp only [derivTerm, term]; push_cast; ring) (fun i => by positivity)
    (fun i => by ring) (fun i => by omega)
    (fun i => by push_cast; nlinarith [sq_nonneg (i : ℝ)]) k

/-! ### The half-line `z ≥ 1` -/

lemma neg_one_pow_mul_eval_pos_of_one_le (n : ℕ) {z : ℝ} (hz : 1 ≤ z) :
    0 < (-1 : ℝ) ^ n * (p n).eval z := by
  rw [eval_jacobiCubePartialSum]
  refine (alternating_sum_increasing (term z) n (by simp) fun i _ => ?_).1
  unfold term
  have hz0 : 0 < z := by linarith
  have hle : z ^ (i * (i + 1)) ≤ z ^ ((i + 1) * (i + 1 + 1)) :=
    pow_le_pow_right₀ hz (by nlinarith)
  have hpos : 0 < z ^ (i * (i + 1)) := pow_pos hz0 _
  push_cast
  nlinarith

/-! ### Signs on `(0, 1)` -/

lemma eval_pos_of_even_of_mem {n : ℕ} (hn : Even n) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    0 < (p n).eval z := by
  have h := alternating_partial_pos (term z) (term_pos hz0) (summable_term hz0.le hz1)
    (term_step hz0 hz1.le) n (by rw [hn.neg_one_pow, one_mul]; exact (jacobiCubeSeries_pos hz0 hz1).le)
  rwa [hn.neg_one_pow, one_mul, ← eval_jacobiCubePartialSum] at h

lemma mul_eval_derivative_neg_of_odd {n : ℕ} (hn : Odd n) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    z * (derivative (p n)).eval z < 0 := by
  obtain ⟨j, rfl⟩ := hn
  have hm : Even (2 * j) := even_two_mul j
  have hsum : Summable fun i => derivTerm z (i + 1) :=
    (summable_nat_add_iff 1).mpr (summable_derivTerm hz0.le hz1)
  have hS : 0 ≤ (-1 : ℝ) ^ (2 * j) * ∑' i, (-1 : ℝ) ^ i * derivTerm z (i + 1) := by
    rw [hm.neg_one_pow, one_mul]
    have := tsum_derivTerm_neg hz0 hz1
    rw [tsum_derivTerm_eq_neg hz0.le hz1] at this
    linarith
  have h := alternating_partial_pos (fun i => derivTerm z (i + 1))
    (fun i => derivTerm_succ_pos hz0 i) hsum (derivTerm_step hz0 hz1.le) (2 * j) hS
  rw [hm.neg_one_pow, one_mul] at h
  rw [mul_eval_derivative_jacobiCubePartialSum, sum_range_succ']
  simp only [derivTerm_zero, mul_zero, add_zero, pow_succ]
  have : ∑ i ∈ range (2 * j + 1), (-1 : ℝ) ^ i * -1 * derivTerm z (i + 1) =
      -∑ i ∈ range (2 * j + 1), (-1 : ℝ) ^ i * derivTerm z (i + 1) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [this]
  linarith

/-! ### Even degree: no real zeros -/

/-- For even `n`, `p_n(z) > 0` for every real `z`. -/
theorem eval_pos_of_even_proof {n : ℕ} (hn : Even n) (z : ℝ) : 0 < (p n).eval z := by
  wlog hz : 0 ≤ z generalizing z
  · rw [← eval_neg]
    exact this (-z) (by linarith)
  rcases hz.eq_or_lt with rfl | hz0
  · rw [eval_zero']
    exact one_pos
  rcases lt_or_ge z 1 with hz1 | hz1
  · exact eval_pos_of_even_of_mem hn hz0 hz1
  · have := neg_one_pow_mul_eval_pos_of_one_le n hz1
    rwa [hn.neg_one_pow, one_mul] at this

/-- **Vishnyakova's conjecture, even case.** For even `n`, `p_n` has no real zeros. -/
theorem jacobiCubePartialSum_roots_of_even_proof {n : ℕ} (hn : Even n) : (p n).roots = 0 := by
  refine Multiset.eq_zero_of_forall_notMem fun z hz => ?_
  rw [mem_roots (jacobiCubePartialSum_ne_zero n)] at hz
  exact (eval_pos_of_even_proof hn z).ne' hz

/-! ### Odd degree: exactly two simple real zeros -/

lemma eval_neg_of_odd_of_one_le {n : ℕ} (hn : Odd n) {z : ℝ} (hz : 1 ≤ z) : (p n).eval z < 0 := by
  have := neg_one_pow_mul_eval_pos_of_one_le n hz
  rw [hn.neg_one_pow] at this
  linarith

lemma strictAntiOn_of_odd {n : ℕ} (hn : Odd n) : StrictAntiOn (fun z => (p n).eval z) (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (p n).continuousOn fun z hz => ?_
  rw [interior_Icc] at hz
  rw [Polynomial.deriv]
  have := mul_eval_derivative_neg_of_odd hn hz.1 hz.2
  by_contra h
  have := mul_nonneg hz.1.le (not_lt.mp h)
  linarith

lemma isRoot_iff_of_odd {n : ℕ} (hn : Odd n) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1)
    (hζ : (p n).eval ζ = 0) (z : ℝ) : (p n).eval z = 0 ↔ z = ζ ∨ z = -ζ := by
  have key : ∀ y : ℝ, 0 ≤ y → (p n).eval y = 0 → y = ζ := by
    intro y hy0 hy
    rcases hy0.eq_or_lt with rfl | hy0'
    · rw [eval_zero'] at hy
      exact absurd hy one_ne_zero
    rcases lt_or_ge y 1 with hy1 | hy1
    · exact (strictAntiOn_of_odd hn).injOn ⟨hy0, hy1.le⟩ ⟨hζ0.le, hζ1.le⟩ (by simp [hy, hζ])
    · exact absurd hy (eval_neg_of_odd_of_one_le hn hy1).ne
  constructor
  · intro hz
    rcases le_or_gt 0 z with hz0 | hz0
    · exact Or.inl (key z hz0 hz)
    · right
      have := key (-z) (by linarith) (by rwa [eval_neg])
      linarith
  · rintro (rfl | rfl)
    · exact hζ
    · rwa [eval_neg]

lemma derivative_ne_zero_of_odd {n : ℕ} (hn : Odd n) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    (derivative (p n)).eval ζ ≠ 0 ∧ (derivative (p n)).eval (-ζ) ≠ 0 := by
  have h := mul_eval_derivative_neg_of_odd hn hζ0 hζ1
  have h' := mul_eval_derivative_neg n ζ
  constructor
  · intro h0
    rw [h0, mul_zero] at h
    exact lt_irrefl 0 h
  · intro h0
    rw [h0, mul_zero] at h'
    rw [← h'] at h
    exact lt_irrefl 0 h

/-- **Vishnyakova's conjecture, odd case.** For odd `n`, the real zeros of `p_n` are exactly
`ζ_n` and `-ζ_n`, each of multiplicity one, with `0 < ζ_n < 1`; moreover `p_n` is strictly
decreasing on `[0, 1]`. -/
theorem jacobiCubePartialSum_roots_of_odd_proof {n : ℕ} (hn : Odd n) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 ∧ (p n).roots = {ζ, -ζ} ∧
      StrictAntiOn (fun z => (p n).eval z) (Icc 0 1) := by
  have hcont : ContinuousOn (fun z => (p n).eval z) (Icc 0 1) := (p n).continuousOn
  have h0 : (0 : ℝ) ∈ Icc ((p n).eval 1) ((p n).eval 0) := by
    rw [eval_zero']
    exact ⟨(eval_neg_of_odd_of_one_le hn le_rfl).le, zero_le_one⟩
  obtain ⟨ζ, ⟨hζ0, hζ1⟩, hζ⟩ := intermediate_value_Icc' zero_le_one hcont h0
  have hζ0' : 0 < ζ := by
    rcases hζ0.eq_or_lt with rfl | h
    · change (p n).eval 0 = 0 at hζ
      rw [eval_zero'] at hζ
      exact absurd hζ one_ne_zero
    · exact h
  have hζ1' : ζ < 1 := by
    rcases hζ1.eq_or_lt with rfl | h
    · exact absurd hζ (eval_neg_of_odd_of_one_le hn le_rfl).ne
    · exact h
  refine ⟨ζ, hζ0', hζ1', ?_, strictAntiOn_of_odd hn⟩
  have hp := jacobiCubePartialSum_ne_zero n
  have hiff := isRoot_iff_of_odd hn hζ0' hζ1' hζ
  have hder := derivative_ne_zero_of_odd hn hζ0' hζ1'
  have hne : ζ ≠ -ζ := by intro h; linarith
  ext z
  rw [count_roots]
  by_cases hz : (p n).eval z = 0
  · have hpos : 0 < rootMultiplicity z (p n) := (rootMultiplicity_pos hp).mpr hz
    have hle : rootMultiplicity z (p n) ≤ 1 := by
      by_contra hlt
      have := (one_lt_rootMultiplicity_iff_isRoot hp).mp (not_le.mp hlt)
      rcases (hiff z).mp hz with rfl | rfl
      · exact hder.1 this.2
      · exact hder.2 this.2
    have h1 : rootMultiplicity z (p n) = 1 := by omega
    rw [h1]
    rcases (hiff z).mp hz with rfl | rfl
    · rw [Multiset.insert_eq_cons, Multiset.count_cons_self]
      simp [hne]
    · rw [Multiset.insert_eq_cons, Multiset.count_cons_of_ne hne.symm,
        Multiset.count_singleton_self]
  · rw [rootMultiplicity_eq_zero hz]
    have h1 : z ≠ ζ := fun h => hz ((hiff z).mpr (Or.inl h))
    have h2 : z ≠ -ζ := fun h => hz ((hiff z).mpr (Or.inr h))
    rw [Multiset.insert_eq_cons, Multiset.count_cons_of_ne h1]
    simp [h2]

/-! ### The positive zeros `ζ_n` -/

/-- At a positive zero `ζ` of `p_n`, the last term does not exceed the one before it:
`(2n+1) ζ^{2n} ≤ 2n - 1`, i.e. `q_n^n ≤ (2n-1)/(2n+1)` for `q_n = ζ_n^2`. -/
theorem zero_sq_pow_le_proof {n : ℕ} (hn : 1 ≤ n) {ζ : ℝ} (hζ0 : 0 < ζ) (hζ : (p n).eval ζ = 0) :
    (2 * n + 1) * ζ ^ (2 * n) ≤ 2 * n - 1 := by
  have hζ1 : ζ < 1 := by
    by_contra h
    have := neg_one_pow_mul_eval_pos_of_one_le n (not_lt.mp h)
    rw [hζ, mul_zero] at this
    exact lt_irrefl 0 this
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- `term ζ (m+1) ≤ term ζ m`, otherwise all terms up to `m+1` increase
  have hle : term ζ (m + 1) ≤ term ζ m := by
    by_contra hlt
    rw [not_le] at hlt
    have hinc : ∀ i < m + 1, term ζ i < term ζ (i + 1) := by
      intro i hi
      by_contra hi'
      rw [not_lt] at hi'
      rcases (show i = m ∨ i < m by omega) with rfl | him
      · exact absurd hlt (not_lt.mpr hi')
      · have := strictAnti_from (term ζ) (term_step hζ0 hζ1.le) hi' (m - (i + 1))
        rw [show i + 1 + (m - (i + 1)) = m by omega] at this
        exact absurd hlt (not_lt.mpr this.le)
    have := (alternating_sum_increasing (term ζ) (m + 1) (by simp) hinc).1
    rw [← eval_jacobiCubePartialSum, hζ, mul_zero] at this
    exact lt_irrefl 0 this
  unfold term at hle
  have hexp : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
  rw [hexp, pow_add] at hle
  have hpos : 0 < ζ ^ (m * (m + 1)) := pow_pos hζ0 _
  push_cast at hle ⊢
  have : ((2 * ((m : ℝ) + 1) + 1) * ζ ^ (2 * (m + 1))) * ζ ^ (m * (m + 1)) ≤
      (2 * (m : ℝ) + 1) * ζ ^ (m * (m + 1)) := by linarith
  have := le_of_mul_le_mul_right this hpos
  linarith

/-- `ζ_1^2 = 1/3`. -/
theorem zero_one_sq_proof {ζ : ℝ} (hζ : (p 1).eval ζ = 0) : ζ ^ 2 = 1 / 3 := by
  rw [eval_jacobiCubePartialSum] at hζ
  simp [sum_range_succ, term] at hζ
  linarith

/-- The positive zeros increase: `ζ_n < ζ_{n+2}` for odd `n`. -/
theorem zero_lt_zero_add_two_proof {n : ℕ} (hn : Odd n) {ζ ζ' : ℝ} (hζ0 : 0 < ζ)
    (hζ : (p n).eval ζ = 0) (hζ'0 : 0 < ζ') (hζ' : (p (n + 2)).eval ζ' = 0) : ζ < ζ' := by
  have hn1 : 1 ≤ n := by obtain ⟨j, rfl⟩ := hn; omega
  have hζ1 : ζ < 1 := by
    by_contra h
    exact (eval_neg_of_odd_of_one_le hn (not_lt.mp h)).ne hζ
  have hn2 : Odd (n + 2) := hn.add_even even_two
  have hζ'1 : ζ' < 1 := by
    by_contra h
    exact (eval_neg_of_odd_of_one_le hn2 (not_lt.mp h)).ne hζ'
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- the terms decrease from index `m + 1` on
  have hle := zero_sq_pow_le_proof hn1 hζ0 hζ
  have hstep : term ζ (m + 1) ≤ term ζ m := by
    unfold term
    have hexp : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    rw [hexp, pow_add]
    have hpos : 0 < ζ ^ (m * (m + 1)) := pow_pos hζ0 _
    push_cast at hle ⊢
    nlinarith [mul_le_mul_of_nonneg_right hle hpos.le]
  have hdec := strictAnti_from (term ζ) (term_step hζ0 hζ1.le) hstep
  have h1 : term ζ (m + 1 + 2) < term ζ (m + 1 + 1) := by simpa using hdec 1
  -- `p_{n+2}(ζ) = term (n+1) - term (n+2) > 0`
  have hval : (p (m + 1 + 2)).eval ζ = term ζ (m + 1 + 1) - term ζ (m + 1 + 2) := by
    rw [eval_jacobiCubePartialSum, show m + 1 + 2 + 1 = m + 1 + 1 + 1 + 1 by ring,
      sum_range_succ, sum_range_succ, ← eval_jacobiCubePartialSum, hζ]
    obtain ⟨j, hj⟩ := hn
    have e1 : (-1 : ℝ) ^ (m + 1 + 1) = 1 := by
      rw [hj]; exact (show Even (2 * j + 1 + 1) from ⟨j + 1, by ring⟩).neg_one_pow
    have e2 : (-1 : ℝ) ^ (m + 1 + 1 + 1) = -1 := by
      rw [hj]; exact (show Odd (2 * j + 1 + 1 + 1) from ⟨j + 1, by ring⟩).neg_one_pow
    rw [e1, e2]
    ring
  have hpos : 0 < (p (m + 1 + 2)).eval ζ := by rw [hval]; linarith
  by_contra h
  rw [not_lt] at h
  have : (p (m + 1 + 2)).eval ζ ≤ (p (m + 1 + 2)).eval ζ' :=
    (strictAntiOn_of_odd hn2).antitoneOn ⟨hζ'0.le, hζ'1.le⟩ ⟨hζ0.le, hζ1.le⟩ h
  rw [hζ'] at this
  linarith

/-- The positive zeros tend to `1`: for every `z < 1`, all positive zeros of `p_n` exceed `z` once
`n` is large. -/
theorem eventually_lt_zero_proof {z : ℝ} (hz1 : z < 1) :
    ∃ N, ∀ n ≥ N, ∀ ζ : ℝ, 0 < ζ → (p n).eval ζ = 0 → z < ζ := by
  rcases le_or_gt z 0 with hz0 | hz0
  · exact ⟨0, fun n _ ζ hζ0 _ => lt_of_le_of_lt hz0 hζ0⟩
  have hs := (summable_alternating (summable_term hz0.le hz1) (term_nonneg hz0.le)).hasSum
  have ht := (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).eventually
    (lt_mem_nhds (jacobiCubeSeries_pos hz0 hz1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht
  refine ⟨N, fun n hn ζ hζ0 hζ => ?_⟩
  have hpz : 0 < (p n).eval z := by
    rw [eval_jacobiCubePartialSum]
    exact hN n hn
  rcases Nat.even_or_odd n with he | ho
  · exact absurd hζ (eval_pos_of_even_proof he ζ).ne'
  have hζ1 : ζ < 1 := by
    by_contra h
    exact (eval_neg_of_odd_of_one_le ho (not_lt.mp h)).ne hζ
  by_contra h
  rw [not_lt] at h
  have : (p n).eval z ≤ (p n).eval ζ :=
    (strictAntiOn_of_odd ho).antitoneOn ⟨hζ0.le, hζ1.le⟩ ⟨hz0.le, hz1.le⟩ h
  rw [hζ] at this
  linarith

/-- The positive zeros `ζ_n` as a sequence: for odd `n`, `ζ_n ∈ (0, 1)` and the real zeros of `p_n`
are exactly the simple zeros `±ζ_n`; moreover `(2n+1) ζ_n^{2n} ≤ 2n - 1`, `ζ_n < ζ_{n+2}`,
`ζ_1^2 = 1/3`, and `ζ_{2j+1} → 1`. -/
theorem exists_positive_zeros_proof :
    ∃ ζ : ℕ → ℝ, (∀ n, Odd n → 0 < ζ n ∧ ζ n < 1 ∧ (p n).roots = {ζ n, -ζ n} ∧
        (2 * n + 1) * ζ n ^ (2 * n) ≤ 2 * n - 1 ∧ ζ n < ζ (n + 2)) ∧
      ζ 1 ^ 2 = 1 / 3 ∧ Tendsto (fun j => ζ (2 * j + 1)) atTop (𝓝 1) := by
  classical
  let ζ : ℕ → ℝ := fun n =>
    if h : Odd n then (jacobiCubePartialSum_roots_of_odd_proof h).choose else 0
  have hspec : ∀ n (h : Odd n), 0 < ζ n ∧ ζ n < 1 ∧ (p n).roots = {ζ n, -ζ n} := by
    intro n h
    obtain ⟨h0, h1, hr, -⟩ := (jacobiCubePartialSum_roots_of_odd_proof h).choose_spec
    simp only [ζ, h, ↓reduceDIte]
    exact ⟨h0, h1, hr⟩
  have hroot : ∀ n, Odd n → (p n).eval (ζ n) = 0 := by
    intro n h
    have hp := jacobiCubePartialSum_ne_zero n
    have hmem : ζ n ∈ (p n).roots := by rw [(hspec n h).2.2]; simp
    exact (mem_roots hp).mp hmem
  have hodd2 : ∀ n, Odd n → Odd (n + 2) := fun n h => h.add_even even_two
  refine ⟨ζ, fun n h => ⟨(hspec n h).1, (hspec n h).2.1, (hspec n h).2.2,
    zero_sq_pow_le_proof (by obtain ⟨j, rfl⟩ := h; omega) (hspec n h).1 (hroot n h),
    zero_lt_zero_add_two_proof h (hspec n h).1 (hroot n h) (hspec _ (hodd2 n h)).1
      (hroot _ (hodd2 n h))⟩, zero_one_sq_proof (hroot 1 odd_one), ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_lt_zero_proof (show 1 - ε < 1 by linarith)
  refine ⟨N, fun j hj => ?_⟩
  have hodd : Odd (2 * j + 1) := odd_two_mul_add_one j
  have h1 := hN (2 * j + 1) (by omega) _ (hspec _ hodd).1 (hroot _ hodd)
  have h2 := (hspec _ hodd).2.1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end TruthMines.Results.JacobiCubePartialSums
