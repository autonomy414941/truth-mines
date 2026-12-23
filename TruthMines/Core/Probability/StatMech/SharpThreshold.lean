module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.PSeries
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A differential inequality with a sharp threshold

Let `θ 0 = 1 ≥ θ 1 ≥ θ 2 ≥ …` be nonnegative differentiable functions on `(0, 1)` with `θ n < 1` for
`n ≥ 1`, and let `S n = θ 0 + … + θ (n - 1)`. Suppose that

`n θ n (1 - θ n) ≤ 2 S n (θ n)'`

for all `n` (`IsThresholdFamily`). Then for every `a ∈ (0, 1)` one of the following holds
(`IsThresholdFamily.exp_decay_or_le_lim`):

* for every `t ∈ (0, a)` there is `c > 0` such that `θ n t ≤ exp (-c n)` for all `n ≥ 1`;
* for every `t ∈ (a, 1)` the limit of `θ n t` is at least `1 - exp (-(t - a) / 2)`.

The first case holds if `S n a ≤ n ^ (1 - α)` for some `α > 0` and all large `n`. Then the
inequality gives a stretched exponential bound for `θ n` slightly below `a`. So `S n` is bounded
there, and the inequality gives an exponential bound at all smaller points. In the second case the
inequality is summed over `n` with the weights `1 / n`.

The paper of Duminil-Copin, Raoufi and Tassion assumes `(θ n)' ≥ n θ n / S n`. Here the factor
`1 - θ n` is kept, and `-log (1 - θ n)` is used in the second case. This gives a bound without an
unspecified constant.

Reference: H. Duminil-Copin, A. Raoufi and V. Tassion, *Ann. of Math.* 189 (2019) 75–99, Lemma 3.1.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech

open Filter Topology Set Asymptotics

/-- Decreasing sequences of functions on `(0, 1)` which satisfy the differential inequality
`n θ n (1 - θ n) ≤ 2 (θ 0 + … + θ (n - 1)) (θ n)'`. -/
structure IsThresholdFamily (θ θ' : ℕ → ℝ → ℝ) : Prop where
  zero : ∀ t ∈ Ioo (0 : ℝ) 1, θ 0 t = 1
  lt_one : ∀ n, 1 ≤ n → ∀ t ∈ Ioo (0 : ℝ) 1, θ n t < 1
  nonneg : ∀ n, ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ θ n t
  anti : ∀ t ∈ Ioo (0 : ℝ) 1, Antitone fun n ↦ θ n t
  hasDerivAt : ∀ n, ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (θ n) (θ' n t) t
  le_deriv : ∀ n : ℕ, ∀ t ∈ Ioo (0 : ℝ) 1,
    n * (θ n t * (1 - θ n t)) ≤ 2 * (∑ k ∈ Finset.range n, θ k t) * θ' n t

namespace IsThresholdFamily

variable {θ θ' : ℕ → ℝ → ℝ} {a b t : ℝ} {n : ℕ}

private theorem le_one (h : IsThresholdFamily θ θ') (n : ℕ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    θ n t ≤ 1 := (h.anti t ht n.zero_le).trans_eq (h.zero t ht)

private theorem one_le_sum (h : IsThresholdFamily θ θ') (hn : 1 ≤ n) (ht : t ∈ Ioo (0 : ℝ) 1) :
    1 ≤ ∑ k ∈ Finset.range n, θ k t := by
  rw [← h.zero t ht]
  exact Finset.single_le_sum (f := fun k ↦ θ k t) (fun k _ ↦ h.nonneg k t ht)
    (Finset.mem_range.2 hn)

private theorem deriv_nonneg (h : IsThresholdFamily θ θ') (hn : 1 ≤ n) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 ≤ θ' n t := by
  have h₁ := h.le_deriv n t ht
  have h₂ : 0 ≤ n * (θ n t * (1 - θ n t)) := mul_nonneg n.cast_nonneg
    (mul_nonneg (h.nonneg n t ht) (sub_nonneg.2 (h.le_one n ht)))
  exact nonneg_of_mul_nonneg_right (h₂.trans h₁) (by linarith [h.one_le_sum hn ht])

private theorem Icc_subset (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    Icc a b ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦ ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩

private theorem mono (h : IsThresholdFamily θ θ') (n : ℕ) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) (hab : a ≤ b) : θ n a ≤ θ n b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [h.zero a ha, h.zero b hb]
  have hs := Icc_subset ha hb
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx ↦ (h.hasDerivAt n x (hs hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦
      (h.hasDerivAt n x (hs (interior_subset hx))).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ ?_) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  rw [(h.hasDerivAt n x (hs (interior_subset hx))).deriv]
  exact h.deriv_nonneg hn (hs (interior_subset hx))

private theorem sum_mono (h : IsThresholdFamily θ θ') (n : ℕ) (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) (hab : a ≤ b) :
    ∑ k ∈ Finset.range n, θ k a ≤ ∑ k ∈ Finset.range n, θ k b :=
  Finset.sum_le_sum fun k _ ↦ h.mono k ha hb hab

/-- The integrated inequality for a single `n`. -/
private theorem le_exp (h : IsThresholdFamily θ θ') (ht : t ∈ Ioo (0 : ℝ) 1)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hta : t ≤ a) {M : ℝ} (hM : 0 < M)
    (hS : ∑ k ∈ Finset.range n, θ k a ≤ M) (hn : θ n a ≤ 1 / 2) :
    θ n t ≤ Real.exp (-((a - t) * (n / (4 * M)))) := by
  have hn₀ : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn₀
    · rw [h.zero a ha] at hn; norm_num at hn
    · exact hn₀
  set κ : ℝ := n / (4 * M) with hκ
  have hs := Icc_subset ht ha
  have hd (x : ℝ) (hx : x ∈ Icc t a) : HasDerivAt (fun x ↦ θ n x * Real.exp (-(κ * x)))
      ((θ' n x - κ * θ n x) * Real.exp (-(κ * x))) x := by
    have h₁ : HasDerivAt (fun x ↦ Real.exp (-(κ * x))) (Real.exp (-(κ * x)) * -(κ * 1)) x :=
      (((hasDerivAt_id' x).const_mul κ).neg).exp
    refine ((h.hasDerivAt n x (hs hx)).mul h₁).congr_deriv ?_
    ring
  have key : θ n t * Real.exp (-(κ * t)) ≤ θ n a * Real.exp (-(κ * a)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t a)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_) (left_mem_Icc.2 hta) (right_mem_Icc.2 hta) hta
    have hx := interior_subset hx
    rw [(hd x hx).deriv]
    refine mul_nonneg (sub_nonneg.2 ?_) (Real.exp_pos _).le
    have hx' := hs hx
    have h₀ := h.nonneg n x hx'
    have h₁ : θ n x ≤ 1 / 2 := (h.mono n hx' ha hx.2).trans hn
    have h₂ : n * (θ n x * (1 / 2)) ≤ 2 * M * θ' n x := by
      refine le_trans ?_ ((h.le_deriv n x hx').trans ?_)
      · gcongr; linarith
      · have := h.deriv_nonneg hn₀ hx'
        gcongr
        exact (h.sum_mono n hx' ha hx.2).trans hS
    rw [hκ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  calc θ n t = θ n t * Real.exp (-(κ * t)) * Real.exp (κ * t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ θ n a * Real.exp (-(κ * a)) * Real.exp (κ * t) := by gcongr
    _ ≤ 1 * Real.exp (-(κ * a)) * Real.exp (κ * t) := by gcongr; exact h.le_one n ha
    _ = _ := by rw [one_mul, ← Real.exp_add]; congr 1; ring

/-- **Exponential decay** below a point where the sums grow at most like `n ^ (1 - α)`. -/
private theorem exp_decay (h : IsThresholdFamily θ θ') (ht : t ∈ Ioo (0 : ℝ) 1)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hta : t < a) {α : ℝ} (hα : 0 < α)
    (hS : ∀ᶠ n : ℕ in atTop, ∑ k ∈ Finset.range n, θ k a ≤ (n : ℝ) ^ (1 - α)) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → θ n t ≤ Real.exp (-c * n) := by
  set b := (t + a) / 2 with hb_def
  have htb : t < b := by linarith
  have hba : b < a := by linarith
  have hb : b ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.trans htb, hba.trans ha.2⟩
  have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  -- The sums control the functions, since these decrease with `n`.
  have hhalf : ∀ᶠ n : ℕ in atTop, θ n a ≤ 1 / 2 := by
    have h₁ : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα).comp hcast
    filter_upwards [hS, h₁.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop 1] with n h₂ h₃ hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h₄ : n * θ n a ≤ ∑ k ∈ Finset.range n, θ k a := by
      have := Finset.card_nsmul_le_sum (Finset.range n) (fun k ↦ θ k a) (θ n a)
        fun k hk ↦ h.anti a ha (Finset.mem_range.1 hk).le
      simpa using this
    refine le_trans (le_of_mul_le_mul_left ((h₄.trans h₂).trans_eq ?_) hn') h₃
    rw [sub_eq_add_neg, Real.rpow_add hn', Real.rpow_one]
  -- A stretched exponential bound at `b`.
  have hstretch : ∀ᶠ n : ℕ in atTop,
      θ n b ≤ Real.exp (-((a - b) / 4) * (n : ℝ) ^ α) := by
    filter_upwards [hS, hhalf, eventually_ge_atTop 1] with n h₁ h₂ hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine (h.le_exp hb ha hba.le (Real.rpow_pos_of_pos hn' _) h₁ h₂).trans_eq ?_
    have h₃ : (n : ℝ) ^ α * (n : ℝ) ^ (1 - α) = n := by
      rw [← Real.rpow_add hn', add_sub_cancel, Real.rpow_one]
    have h₄ := (Real.rpow_pos_of_pos hn' (1 - α)).ne'
    have h₅ : (n : ℝ) / (4 * (n : ℝ) ^ (1 - α)) = (n : ℝ) ^ α / 4 := by
      rw [div_eq_div_iff (by positivity) (by norm_num)]
      linear_combination (-4) * h₃
    rw [h₅]
    congr 1
    ring
  -- Hence the functions are summable at `b`.
  have hsum : Summable fun n ↦ θ n b := by
    have hO : (fun n : ℕ ↦ Real.exp (-((a - b) / 4) * (n : ℝ) ^ α)) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ) := by
      have h₁ := (isLittleO_exp_neg_mul_rpow_atTop (a := (a - b) / 4) (by linarith)
        (-2 / α)).comp_tendsto ((tendsto_rpow_atTop hα).comp hcast)
      refine h₁.isBigO.congr' (.of_forall fun n ↦ rfl) (.of_forall fun n ↦ ?_)
      simp only [Function.comp_apply]
      rw [← Real.rpow_mul n.cast_nonneg, mul_div_cancel₀ _ hα.ne']
    refine summable_of_isBigO_nat (Real.summable_nat_rpow.2 (by norm_num : (-2 : ℝ) < -1))
      ((IsBigO.of_bound 1 ?_).trans hO)
    filter_upwards [hstretch] with n hn
    rw [one_mul, Real.norm_of_nonneg (h.nonneg n b hb), Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hn
  set M := ∑' n, θ n b
  have hSM (n : ℕ) : ∑ k ∈ Finset.range n, θ k b ≤ M :=
    hsum.sum_le_tsum _ fun k _ ↦ h.nonneg k b hb
  have hM : 0 < M := one_pos.trans_le ((h.one_le_sum le_rfl hb).trans (hSM 1))
  have hlarge : ∀ᶠ n : ℕ in atTop, θ n t ≤ Real.exp (-((b - t) / (4 * M)) * n) := by
    filter_upwards [hhalf] with n hn
    refine (h.le_exp ht hb htb.le hM (hSM n) ((h.mono n hb ha hba.le).trans hn)).trans_eq ?_
    congr 1
    ring
  -- The remaining finitely many `n`.
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlarge
  set r := max (θ 1 t) (1 / 2)
  have hr₀ : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr₁ : r < 1 := max_lt (h.lt_one 1 le_rfl t ht) (by norm_num)
  have hlog : 0 < -Real.log r := neg_pos.2 (Real.log_neg hr₀ hr₁)
  have hc₁ : 0 < (b - t) / (4 * M) := div_pos (sub_pos.2 htb) (by positivity)
  refine ⟨min ((b - t) / (4 * M)) (-Real.log r / (N + 1)), lt_min hc₁ (by positivity),
    fun n hn ↦ ?_⟩
  rcases le_or_gt N n with hNn | hNn
  · refine (hN n hNn).trans (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) n.cast_nonneg
  · calc θ n t ≤ r := (h.anti t ht hn).trans (le_max_left _ _)
      _ = Real.exp (-(-Real.log r)) := by rw [neg_neg, Real.exp_log hr₀]
      _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        rw [neg_mul]
        refine neg_le_neg ?_
        calc _ ≤ -Real.log r / (N + 1) * n :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) n.cast_nonneg
          _ ≤ -Real.log r := by
              rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
              refine mul_le_mul_of_nonneg_left ?_ hlog.le
              have : (n : ℝ) < N := by exact_mod_cast hNn
              linarith

/-- The inequality summed with the weights `1 / n`. -/
private theorem mul_log_sum_le (h : IsThresholdFamily θ θ') (ha : a ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hat : a ≤ t) (n : ℕ) :
    (t - a) / 2 * Real.log (∑ k ∈ Finset.range (n + 1), θ k a) ≤
      ∑ i ∈ Finset.range n, -Real.log (1 - θ (i + 1) t) / (i + 1) := by
  have hs := Icc_subset ha ht
  set c := Real.log (∑ k ∈ Finset.range (n + 1), θ k a)
  let W : ℝ → ℝ := fun x ↦ ∑ i ∈ Finset.range n, -Real.log (1 - θ (i + 1) x) / (i + 1)
  have hlt (i : ℕ) {x : ℝ} (hx : x ∈ Icc a t) : 0 < 1 - θ (i + 1) x :=
    sub_pos.2 (h.lt_one _ (Nat.le_add_left 1 i) x (hs hx))
  have hd (x : ℝ) (hx : x ∈ Icc a t) : HasDerivAt (fun x ↦ W x - c / 2 * x)
      (∑ i ∈ Finset.range n, θ' (i + 1) x / (1 - θ (i + 1) x) / (i + 1) - c / 2 * 1) x := by
    refine HasDerivAt.sub (HasDerivAt.fun_sum fun i _ ↦ ?_) ((hasDerivAt_id' x).const_mul _)
    refine ((((h.hasDerivAt (i + 1) x (hs hx)).const_sub 1).log (hlt i hx).ne').neg.div_const
      _).congr_deriv ?_
    ring
  have key : W a - c / 2 * a ≤ W t - c / 2 * t := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a t)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_) (left_mem_Icc.2 hat) (right_mem_Icc.2 hat) hat
    have hx := interior_subset hx
    rw [(hd x hx).deriv, mul_one, sub_nonneg]
    have hx' := hs hx
    -- Every term is at least half of an increment of the logarithm of the sums.
    have hterm (i : ℕ) : (Real.log (∑ k ∈ Finset.range (i + 1 + 1), θ k x) -
        Real.log (∑ k ∈ Finset.range (i + 1), θ k x)) / 2 ≤
          θ' (i + 1) x / (1 - θ (i + 1) x) / (i + 1) := by
      have hS := one_pos.trans_le (h.one_le_sum (Nat.le_add_left 1 i) hx')
      set S := ∑ k ∈ Finset.range (i + 1), θ k x
      have hθ := h.nonneg (i + 1) x hx'
      have h₁ : Real.log (S + θ (i + 1) x) - Real.log S ≤ θ (i + 1) x / S := by
        rw [← Real.log_div (by positivity) hS.ne']
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
        field_simp
        ring
      have h₂ := h.le_deriv (i + 1) x hx'
      push_cast at h₂
      rw [Finset.sum_range_succ]
      refine (div_le_div_of_nonneg_right h₁ zero_le_two).trans ?_
      rw [div_div, div_div, div_le_div_iff₀ (by positivity) (mul_pos (hlt i hx) (by positivity))]
      linarith
    calc c / 2 ≤ Real.log (∑ k ∈ Finset.range (n + 1), θ k x) / 2 := by
          refine div_le_div_of_nonneg_right (Real.log_le_log ?_ (h.sum_mono _ ha hx' hx.1))
            zero_le_two
          exact one_pos.trans_le (h.one_le_sum (Nat.le_add_left 1 n) ha)
      _ = ∑ i ∈ Finset.range n, (Real.log (∑ k ∈ Finset.range (i + 1 + 1), θ k x) -
            Real.log (∑ k ∈ Finset.range (i + 1), θ k x)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_range_sub
            fun i ↦ Real.log (∑ k ∈ Finset.range (i + 1), θ k x)]
          simp [h.zero x hx']
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hterm i
  have hW : 0 ≤ W a := Finset.sum_nonneg fun i _ ↦ by
    have ha' := left_mem_Icc.2 hat
    refine div_nonneg (neg_nonneg.2 (Real.log_nonpos (hlt i ha').le ?_)) (by positivity)
    linarith [h.nonneg (i + 1) a ha]
  change _ ≤ W t
  linarith

/-- **The lower bound for the limit** above a point where the sums are not smaller than
`n ^ (1 - α)`. -/
private theorem le_lim (h : IsThresholdFamily θ θ') (ha : a ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hat : a < t)
    (hS : ∀ α : ℝ, 0 < α → ∃ᶠ n : ℕ in atTop, (n : ℝ) ^ (1 - α) < ∑ k ∈ Finset.range n, θ k a)
    {L : ℝ}
    (hL : Tendsto (fun n ↦ θ n t) atTop (𝓝 L)) : 1 - Real.exp (-((t - a) / 2)) ≤ L := by
  set x := (t - a) / 2 with hx_def
  have hx : 0 < x := by linarith
  have hL₁ : 0 < 1 - L := by
    have : L ≤ θ 1 t := le_of_tendsto hL ((eventually_ge_atTop 1).mono fun n hn ↦ h.anti t ht hn)
    linarith [h.lt_one 1 le_rfl t ht]
  have hL₀ : 0 ≤ L := ge_of_tendsto' hL fun n ↦ h.nonneg n t ht
  set l := -Real.log (1 - L) with hl
  have hl₀ : 0 ≤ l := neg_nonneg.2 (Real.log_nonpos hL₁.le (by linarith))
  suffices hxl : x ≤ l by
    have := Real.exp_le_exp.2 (neg_le_neg hxl)
    rw [hl, neg_neg, Real.exp_log hL₁] at this
    linarith
  by_contra! hlx
  -- Choose `l < m` and `α > 0` with `m < x (1 - α)`.
  obtain ⟨m, hlm, hmx⟩ := exists_between hlx
  have hm : 0 < m := hl₀.trans_lt hlm
  set α := (x - m) / (2 * x) with hα_def
  have hα : 0 < α := div_pos (by linarith) (by linarith)
  have hαx : x * (1 - α) - m = (x - m) / 2 := by rw [hα_def]; field_simp; ring
  have hterms : Tendsto (fun i : ℕ ↦ -Real.log (1 - θ (i + 1) t)) atTop (𝓝 l) :=
    ((((hL.comp (tendsto_add_atTop_nat 1)).const_sub 1).log hL₁.ne').neg)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hterms.eventually (gt_mem_nhds hlm))
  set K := ∑ i ∈ Finset.range N, |-Real.log (1 - θ (i + 1) t)|
  -- The logarithmic averages of the terms are at most `m`, up to a constant.
  have hupper (n : ℕ) : ∑ i ∈ Finset.range n, -Real.log (1 - θ (i + 1) t) / (i + 1) ≤
      K + m * (1 + Real.log (n + 1)) := by
    have hterm (i : ℕ) : -Real.log (1 - θ (i + 1) t) / (i + 1) ≤
        (if i ∈ Finset.range N then |-Real.log (1 - θ (i + 1) t)| else 0) + m * (i + 1 : ℝ)⁻¹ := by
      have hi : (0 : ℝ) < i + 1 := by positivity
      split_ifs with h₁
      · refine le_add_of_le_of_nonneg ((div_le_div_of_nonneg_right (le_abs_self _) hi.le).trans
          (div_le_self (abs_nonneg _) (by linarith))) (by positivity)
      · rw [zero_add, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_right (hN i ?_).le (by positivity)
        simpa using h₁
    refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ (Finset.mem_filter.1 hi).2) fun i _ _ ↦ abs_nonneg _)
      (mul_le_mul_of_nonneg_left ?_ hm.le)
    have h₁ := harmonic_le_one_add_log n
    rw [harmonic] at h₁
    push_cast at h₁
    refine h₁.trans (add_le_add_right ?_ 1)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Real.log_le_log (by exact_mod_cast hn) (by linarith)
  -- Compare both bounds for a large `n`.
  have hlog : Tendsto (fun n : ℕ ↦ (x - m) / 2 * Real.log n) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by linarith)
  obtain ⟨n, h₁, h₂, hn⟩ := ((hS α hα).and_eventually ((hlog.eventually_gt_atTop (K + m)).and
    (eventually_ge_atTop 1))).exists
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hn' : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have h₃ := Real.log_lt_log (Real.rpow_pos_of_pos hn' _) h₁
  rw [Real.log_rpow hn'] at h₃
  have h₄ := (mul_le_mul_of_nonneg_left h₃.le hx.le).trans
    ((h.mul_log_sum_le ha ht hat.le n).trans (hupper n))
  push_cast at h₂ h₄
  have h₅ : x * ((1 - α) * Real.log (n + 1)) - m * Real.log (n + 1) =
      (x - m) / 2 * Real.log (n + 1) := by rw [← hαx]; ring
  linarith

/-- **The threshold.** For every `a ∈ (0, 1)`, either the functions decay exponentially below `a`,
or their limit is at least `1 - exp (-(t - a) / 2)` at every `t > a`. -/
theorem exp_decay_or_le_lim (h : IsThresholdFamily θ θ') (ha : a ∈ Ioo (0 : ℝ) 1) :
    (∀ t ∈ Ioo 0 a, ∃ c > 0, ∀ n : ℕ, 1 ≤ n → θ n t ≤ Real.exp (-c * n)) ∨
      ∀ t ∈ Ioo a 1, ∀ L, Tendsto (fun n ↦ θ n t) atTop (𝓝 L) →
        1 - Real.exp (-((t - a) / 2)) ≤ L := by
  by_cases hS : ∃ α : ℝ, 0 < α ∧ ∀ᶠ n : ℕ in atTop, ∑ k ∈ Finset.range n, θ k a ≤ (n : ℝ) ^ (1 - α)
  · obtain ⟨α, hα, hS⟩ := hS
    exact .inl fun t ht ↦ h.exp_decay ⟨ht.1, ht.2.trans ha.2⟩ ha ht.2 hα hS
  · refine .inr fun t ht L hL ↦ h.le_lim ha ⟨ha.1.trans ht.1, ht.2⟩ ht.1 (fun α hα ↦ ?_) hL
    simpa only [Filter.Frequently, not_lt] using fun h ↦ hS ⟨α, hα, h⟩

end IsThresholdFamily

end TruthMines.Core.Probability.StatMech
