module

public import TruthMines.TwinPrimeParityBarrier.UnnormalizedVaughanL2Dispersion

/-!
# Regime-II Shifted-Friable Duality, Short-Quotient Fubini Swap, and the $(\log N) \cdot W$ Positive-Part Obstruction

In `HyperbolaRoughLiouvilleDuality.lean`, we decomposed $\mathbf{1}_{\mathrm{IsRough}\,z\,(n+2)}\,\lambda(n + 2)$
into `hyperbolaRegimeI z E₀ (n + 2) + hyperbolaRegimeII z E₀ (n + 2)` and proved that in the
Hardy–Littlewood regime at $\beta = 27 / 100$, the full rough-Liouville sum has negative limit
$\approx -0.0888\,W$, so only a **one-sided** upper bound $\le +(3/1000)\,W$ is required.

A natural temptation on a one-sided upper bound is to discard the negative $\lambda(m) = -1$ fibers
in `hyperbolaRegimeII` and bound only the positive $\lambda(m) = +1$ fibers ($\Omega(m)$ even, starting
at $m = 1$) via Bombieri–Vinogradov upper-bound sieves. This module formalizes the exact structure of
`hyperbolaRegimeII` and proves rigorously why **dropping $\lambda(m) = -1$ in Regime II fails by a
factor of $\Theta(\log N)$**:

1. **Exact Rough Vanishing & Non-Rough Negation (`smoothSqfreeDivisors_eq_singleton_one_of_isRough`,
   `hyperbolaRegimeI_eq_liouvilleSign_of_isRough`, `hyperbolaRegimeII_eq_zero_of_isRough`,
   `hyperbolaRegimeII_eq_neg_regimeI_of_not_isRough`)**:
   - On every $z$-rough integer $k \ge 1$ ($E_0 \ge 1$), `hyperbolaRegimeI z E₀ k = liouvilleSign k`
     and **`hyperbolaRegimeII z E₀ k = 0` identically**.
   - On every non-$z$-rough integer $k \ge 1$, **`hyperbolaRegimeII z E₀ k = - hyperbolaRegimeI z E₀ k`**;
     its role is purely to cancel the short-modulus leak from non-rough integers!
2. **Exact Short-Quotient Fubini Swap & BV Divisor Extraction (`friableQuotientSlice`,
   `sum_hyperbolaRegimeII_eq_shortQuotient_friableSum`,
   `exists_divisor_in_bvWindow_of_mem_friableQuotientSlice`)**:
   Swaps $\sum_{n \in (D, N]} w(n)\,\mathrm{hyperbolaRegimeII}\ z\ E_0\ (n + 2)$ identically into
   $\sum_{1 \le m \le (N+2)/(E_0+1)} \lambda(m) \sum_{e \in \mathrm{friableQuotientSlice}} w(m e - 2)$,
   where every $e$ in the inner sum possesses a divisor $d \mid e$ in $(E_0 / z, E_0]$.
3. **$\Theta(\log N) \cdot W$ Positive-Part Divergence Obstruction (`regimeIIPositiveSubsum`,
   `m1_friableSlice_le_regimeIIPositiveSubsum`,
   `regimeIIPositiveSubsum_eventually_gt_mul_twinSieveScale`)**:
   For any non-negative prime/von-Mangoldt weight $w(n) \ge 0$, the positive $\lambda(m) = +1$
   sub-sum of Regime II dominates its $m = 1$ slice (squarefree $< z$-smooth shifts $n + 2 > E_0$).
   Whenever that $m = 1$ Dickman-friable prime slice has its standard scale $\ge c_{\mathrm{fri}} N / \log N$
   ($c_{\mathrm{fri}} > 0$), `regimeIIPositiveSubsum` exceeds **$M \cdot \mathrm{twinSieveScale}\ C_2\ N$
   for every constant $M > 0$** eventually. Thus any proof bounding `E_oneSidedHyperbola` at scale
   $O(W)$ **must** retain $\lambda(m) = (-1)^{\Omega(m)}$ cancellation across short quotients
   $1 \le m \le (N + 2)/(E_0 + 1)$ (cancelling the $\Theta(N / \log N)$ Dickman main terms between
   even-$\Omega(m)$ and odd-$\Omega(m)$ quotients).
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators ArithmeticFunction

/-! ### Part 1: Exact Rough Vanishing & Non-Rough Negation of `hyperbolaRegimeII` -/

/-- The only `< z`-smooth squarefree divisor of a `z`-rough integer `k ≥ 1` is `1`. -/
theorem smoothSqfreeDivisors_eq_singleton_one_of_isRough
    {z k : ℕ} (hk : 1 ≤ k) (hr : IsRough z k) :
    smoothSqfreeDivisors z k = {1} := by
  ext e
  unfold smoothSqfreeDivisors
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hek, hk0⟩, _, hsm⟩
    by_contra hne1
    have he0 : e ≠ 0 := by
      intro hz; rw [hz] at hek; exact hk0 (Nat.eq_zero_of_zero_dvd hek)
    have he2 : 2 ≤ e := by omega
    let p : ℕ := e.minFac
    have hp : Nat.Prime p := Nat.minFac_prime hne1
    have hpe : p ∣ e := Nat.minFac_dvd e
    have hp_lt : p < z := hsm p hp hpe
    have hp_ge : z ≤ p := hr p hp (dvd_trans hpe hek)
    omega
  · rintro rfl
    refine ⟨⟨one_dvd k, by omega⟩, squarefree_one, ?_⟩
    intro p hp hp1
    exact absurd hp1 hp.not_dvd_one

/-- On every `z`-rough integer `k ≥ 1` (`E₀ ≥ 1`), `hyperbolaRegimeI z E₀ k = liouvilleSign k`. -/
theorem hyperbolaRegimeI_eq_liouvilleSign_of_isRough
    {z E₀ k : ℕ} (hE₀ : 1 ≤ E₀) (hk : 1 ≤ k) (hr : IsRough z k) :
    hyperbolaRegimeI z E₀ k = liouvilleSign k := by
  unfold hyperbolaRegimeI
  rw [smoothSqfreeDivisors_eq_singleton_one_of_isRough hk hr]
  have hfilt : ({1} : Finset ℕ).filter (fun e => e ≤ E₀) = {1} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact And.left
    · rintro rfl; exact ⟨rfl, hE₀⟩
  rw [hfilt, Finset.sum_singleton, Nat.div_one]

/-- On every `z`-rough integer `k ≥ 1` (`E₀ ≥ 1`), **`hyperbolaRegimeII z E₀ k = 0` identically**. -/
theorem hyperbolaRegimeII_eq_zero_of_isRough
    {z E₀ k : ℕ} (hE₀ : 1 ≤ E₀) (hk : 1 ≤ k) (hr : IsRough z k) :
    hyperbolaRegimeII z E₀ k = 0 := by
  have hsum := rough_liouvilleSign_eq_hyperbolaRegimeI_add_regimeII z E₀ hk
  simp only [hr, ↓reduceIte] at hsum; rw [ hyperbolaRegimeI_eq_liouvilleSign_of_isRough hE₀ hk hr] at hsum
  omega

/-- On every **non-`z`-rough** integer `k ≥ 1`, `hyperbolaRegimeII z E₀ k = - hyperbolaRegimeI z E₀ k`. -/
theorem hyperbolaRegimeII_eq_neg_regimeI_of_not_isRough
    (z E₀ : ℕ) {k : ℕ} (hk : 1 ≤ k) (hnr : ¬ IsRough z k) :
    hyperbolaRegimeII z E₀ k = - hyperbolaRegimeI z E₀ k := by
  have hsum := rough_liouvilleSign_eq_hyperbolaRegimeI_add_regimeII z E₀ hk
  simp only [hnr, ↓reduceIte] at hsum
  omega

/-! ### Part 2: Exact Short-Quotient Fubini Swap & Bombieri–Vinogradov Divisor Extraction -/

/-- Friable quotient slice for a fixed short quotient `m ≥ 1`: squarefree `< z`-smooth integers
`e > E₀` such that `n = m * e - 2` lies in `Finset.Ioc D N` (`D + 2 < m * e ≤ N + 2`). -/
noncomputable def friableQuotientSlice (z E₀ D N m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc E₀ ((N + 2) / m)).filter
    (fun e => D + 2 < m * e ∧ m * e ≤ N + 2 ∧
      Squarefree e ∧ ∀ p : ℕ, Nat.Prime p → p ∣ e → p < z)

/-- Every `e ∈ friableQuotientSlice z E₀ D N m` (`2 ≤ z`, `1 ≤ E₀`) possesses a divisor `d ∣ e`
in the Bombieri–Vinogradov window `E₀ / z < d ≤ E₀`. -/
theorem exists_divisor_in_bvWindow_of_mem_friableQuotientSlice
    {z E₀ D N m e : ℕ} (hz : 2 ≤ z) (hE₀ : 1 ≤ E₀)
    (he : e ∈ friableQuotientSlice z E₀ D N m) :
    ∃ d : ℕ, d ∣ e ∧ E₀ / z < d ∧ d ≤ E₀ := by
  classical
  unfold friableQuotientSlice at he
  rcases Finset.mem_filter.mp he with ⟨hIoc, _, _, _, hsm⟩
  have hgt : E₀ < e := (Finset.mem_Ioc.mp hIoc).1
  exact exists_divisor_in_bvWindow_of_smooth_gt hz hE₀ hgt
    (fun p hp hpe => (hsm p hp hpe).le)

open Classical in
/-- **Exact Short-Quotient Fubini Swap of `hyperbolaRegimeII`**:
For any weight `w : ℕ → ℝ` on `(D, N]`, summing `w(n) * hyperbolaRegimeII z E₀ (n + 2)` over
`n ∈ Finset.Ioc D N` swaps **identically** into the `λ(m)`-weighted short-quotient sum over
`1 ≤ m ≤ (N + 2) / (E₀ + 1)` and `e ∈ friableQuotientSlice z E₀ D N m`. -/
theorem sum_hyperbolaRegimeII_eq_shortQuotient_friableSum
    (z E₀ D N : ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ Finset.Ioc D N, w n * (hyperbolaRegimeII z E₀ (n + 2) : ℝ)) =
      ∑ m ∈ Finset.Icc 1 ((N + 2) / (E₀ + 1)), (liouvilleSign m : ℝ) *
        ∑ e ∈ friableQuotientSlice z E₀ D N m, w (m * e - 2) := by
  let M_hi : ℕ := (N + 2) / (E₀ + 1)
  -- Expand `hyperbolaRegimeII` as an indicator sum over `m ∈ Finset.Icc 1 M_hi`:
  have hpt : ∀ n ∈ Finset.Ioc D N,
      w n * (hyperbolaRegimeII z E₀ (n + 2) : ℝ) =
        ∑ m ∈ Finset.Icc 1 M_hi,
          (if m ∣ (n + 2) ∧ E₀ < (n + 2) / m ∧ Squarefree ((n + 2) / m) ∧
              (∀ p : ℕ, Nat.Prime p → p ∣ ((n + 2) / m) → p < z)
            then (liouvilleSign m : ℝ) * w n else 0) := by
    intro n hn
    rcases Finset.mem_Ioc.mp hn with ⟨hDn, hnN⟩
    unfold hyperbolaRegimeII
    simp only [Int.cast_sum]
    rw [Finset.mul_sum]
    have hset :
        (n + 2).divisors.filter
          (fun m => E₀ < (n + 2) / m ∧ Squarefree ((n + 2) / m) ∧
            ∀ p : ℕ, Nat.Prime p → p ∣ ((n + 2) / m) → p < z) =
        (Finset.Icc 1 M_hi).filter
          (fun m => m ∣ (n + 2) ∧ E₀ < (n + 2) / m ∧ Squarefree ((n + 2) / m) ∧
            ∀ p : ℕ, Nat.Prime p → p ∣ ((n + 2) / m) → p < z) := by
      ext m
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hmn, _⟩, hgt, hsq, hsm⟩
        have hm1 : 1 ≤ m := Nat.pos_of_dvd_of_pos hmn (by omega)
        have hmul_eq : m * ((n + 2) / m) = n + 2 := Nat.mul_div_cancel' hmn
        have hm_le : m ≤ M_hi := by
          dsimp [M_hi]
          rw [Nat.le_div_iff_mul_le (by omega : 0 < E₀ + 1)]
          have h1 : m * (E₀ + 1) ≤ m * ((n + 2) / m) := Nat.mul_le_mul_left m (by omega)
          omega
        exact ⟨⟨hm1, hm_le⟩, hmn, hgt, hsq, hsm⟩
      · rintro ⟨⟨_, _⟩, hmn, hgt, hsq, hsm⟩
        exact ⟨⟨hmn, by omega⟩, hgt, hsq, hsm⟩
    rw [← Finset.sum_filter, ← hset]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  rcases Finset.mem_Icc.mp hm with ⟨hm1, _⟩
  rw [Finset.mul_sum, ← Finset.sum_filter]
  have himg :
      (Finset.Ioc D N).filter
        (fun n => m ∣ (n + 2) ∧ E₀ < (n + 2) / m ∧ Squarefree ((n + 2) / m) ∧
          ∀ p : ℕ, Nat.Prime p → p ∣ ((n + 2) / m) → p < z) =
      (friableQuotientSlice z E₀ D N m).image (fun e => m * e - 2) := by
    ext n
    unfold friableQuotientSlice
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hDn, hnN⟩, hmn, hgt, hsq, hsm⟩
      let e : ℕ := (n + 2) / m
      have hmul : m * e = n + 2 := Nat.mul_div_cancel' hmn
      have he_hi : e ≤ (N + 2) / m := by
        rw [Nat.le_div_iff_mul_le hm1]
        rw [mul_comm]; omega
      exact ⟨e, ⟨⟨hgt, he_hi⟩, by omega, by omega, hsq, hsm⟩, by omega⟩
    · rintro ⟨e, ⟨⟨hgt, _⟩, hD_lt, hN_le, hsq, hsm⟩, rfl⟩
      have hsub_add : m * e - 2 + 2 = m * e := by omega
      rw [hsub_add]
      have hdiv_eq : (m * e) / m = e := Nat.mul_div_right e hm1
      rw [hdiv_eq]
      exact ⟨⟨by omega, by omega⟩, ⟨e, rfl⟩, hgt, hsq, hsm⟩
  have hinj :
      Set.InjOn (fun e => m * e - 2) (friableQuotientSlice z E₀ D N m : Set ℕ) := by
    intro e₁ he₁ e₂ he₂ heq
    unfold friableQuotientSlice at he₁ he₂
    have h₁ : D + 2 < m * e₁ := (Finset.mem_filter.mp he₁).2.1
    have h₂ : D + 2 < m * e₂ := (Finset.mem_filter.mp he₂).2.1
    dsimp at heq
    have hme_eq : m * e₁ = m * e₂ := by omega
    exact mul_left_cancel₀ (by omega : m ≠ 0) hme_eq
  rw [himg, Finset.sum_image hinj]

/-! ### Part 3: $\Theta(\log N) \cdot W$ Divergence Obstruction on Positive-Part Truncation -/

/-- Positive ($\lambda(m) = +1$, i.e., $\Omega(m)$ even) sub-sum of `hyperbolaRegimeII`. -/
noncomputable def regimeIIPositiveSubsum (z E₀ D N : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 ((N + 2) / (E₀ + 1))).filter (fun m => liouvilleSign m = 1),
    ∑ e ∈ friableQuotientSlice z E₀ D N m, w (m * e - 2)

/-- For any non-negative weight `w ≥ 0` on `(D, N]` and `E₀ + 1 ≤ N + 2`, the positive sub-sum
`regimeIIPositiveSubsum` is bounded below by its `m = 1` squarefree `< z`-friable shifted slice. -/
theorem m1_friableSlice_le_regimeIIPositiveSubsum
    {z E₀ D N : ℕ} (hEN : E₀ + 1 ≤ N + 2) (w : ℕ → ℝ)
    (hw_nn : ∀ n ∈ Finset.Ioc D N, 0 ≤ w n) :
    (∑ e ∈ friableQuotientSlice z E₀ D N 1, w (e - 2)) ≤
      regimeIIPositiveSubsum z E₀ D N w := by
  unfold regimeIIPositiveSubsum
  have h1_mem :
      (1 : ℕ) ∈ (Finset.Icc 1 ((N + 2) / (E₀ + 1))).filter (fun m => liouvilleSign m = 1) := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_rfl, Nat.div_pos hEN (by omega)⟩, ?_⟩
    unfold liouvilleSign bigOmega
    simp
  have hterm_nn :
      ∀ m ∈ (Finset.Icc 1 ((N + 2) / (E₀ + 1))).filter (fun m => liouvilleSign m = 1),
        0 ≤ ∑ e ∈ friableQuotientSlice z E₀ D N m, w (m * e - 2) := by
    intro m _
    refine Finset.sum_nonneg fun e he => ?_
    classical
    unfold friableQuotientSlice at he
    rcases Finset.mem_filter.mp he with ⟨_, hD_lt, hN_le, _, _⟩
    exact hw_nn (m * e - 2) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
  have hle := Finset.single_le_sum hterm_nn h1_mem
  simpa only [one_mul] using hle

/-- **$\Theta(\log N) \cdot W$ Divergence Obstruction Theorem for Regime-II Positive-Part Truncation**:
Whenever the `m = 1` squarefree `< z(N)`-friable shifted weight sum has its Dickman-order lower bound
`c_fri * (N / log N)` (`c_fri > 0`) and `w N ≥ 0` on `(D N, N]`, **for every arbitrary constant
`M > 0`**, `M * twinSieveScale C₂ N < regimeIIPositiveSubsum (z N) (E₀ N) (D N) N (w N)` eventually.
Thus dropping the negative `λ(m) = -1` terms in `hyperbolaRegimeII` diverges relative to
`twinSieveScale C₂ N` and cannot yield an `O(W)` upper bound on `E_oneSidedHyperbola`. -/
theorem regimeIIPositiveSubsum_eventually_gt_mul_twinSieveScale
    {C₂ c_fri : ℝ} (hC₂ : 0 < C₂) (hcf : 0 < c_fri)
    (z E₀ D : ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    (hEN : ∀ᶠ N : ℕ in Filter.atTop, E₀ N + 1 ≤ N + 2)
    (hw_nn : ∀ᶠ N : ℕ in Filter.atTop, ∀ n ∈ Finset.Ioc (D N) N, 0 ≤ w N n)
    (hdickman : ∀ᶠ N : ℕ in Filter.atTop,
      c_fri * ((N : ℝ) / Real.log (N : ℝ)) ≤
        ∑ e ∈ friableQuotientSlice (z N) (E₀ N) (D N) N 1, w N (e - 2))
    (M : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      M * twinSieveScale C₂ N <
        regimeIIPositiveSubsum (z N) (E₀ N) (D N) N (w N) := by
  have hlog_top : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_log_big :
      ∀ᶠ N : ℕ in Filter.atTop, (max 1 ((2 * C₂ * max M 0) / c_fri + 1)) < Real.log (N : ℝ) :=
    hlog_top.eventually_gt_atTop _
  filter_upwards [Filter.eventually_ge_atTop 3, hEN, hw_nn, hdickman, hev_log_big]
    with N hN3 hEN_N hwnn_N hdick_N hlog_big
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_gt1 : 1 < Real.log (N : ℝ) := (le_max_left _ _).trans_lt hlog_big
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_trans zero_lt_one hlog_gt1
  have hlog_thresh : (2 * C₂ * max M 0) / c_fri < Real.log (N : ℝ) :=
    lt_trans (by linarith [le_max_right (1 : ℝ) ((2 * C₂ * max M 0) / c_fri + 1)]) hlog_big
  have hcf_log : 2 * C₂ * max M 0 < c_fri * Real.log (N : ℝ) := by
    have := (div_lt_iff₀ hcf).mp hlog_thresh
    linarith
  have hscale_lt :
      M * twinSieveScale C₂ N < c_fri * ((N : ℝ) / Real.log (N : ℝ)) := by
    unfold twinSieveScale
    have hM_le : M ≤ max M 0 := le_max_left M 0
    have hW_pos : 0 < 2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by positivity
    calc
      M * (2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2)
          ≤ max M 0 * (2 * C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hM_le hW_pos.le
      _ = (2 * C₂ * max M 0) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring
      _ < (c_fri * Real.log (N : ℝ)) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
            mul_lt_mul_of_pos_right hcf_log (by positivity)
      _ = c_fri * ((N : ℝ) / Real.log (N : ℝ)) := by
            have hne : Real.log (N : ℝ) ≠ 0 := ne_of_gt hlog_pos
            field_simp [hne]
  exact hscale_lt.trans_le
    (hdick_N.trans (m1_friableSlice_le_regimeIIPositiveSubsum hEN_N (w N) hwnn_N))

end TruthMines.TwinPrimeParityBarrier
