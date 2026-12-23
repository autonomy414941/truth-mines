module

public import Mathlib.Analysis.PSeries
public import TruthMines.Core.Probability.StatMech.SelfAvoidingWalk.Strip
public import TruthMines.Core.Probability.StatMech.SelfAvoidingWalk.WalkSum

/-!
# Bridges at the critical fugacity

At the critical fugacity `x = 1 / √(2 + √2)`, the contour integral of the parafermionic observable
gives, for the generating functions `A T` of arches and `B T` of bridges in the strip of width `T`:

* `x * B T ≤ 1` (`mul_walkSum_isBridge_le_one`);
* `cos (3 π / 8) * (x * A T) + x * B T = 1`, if the generating function of all self-avoiding walks
  is finite (`arch_add_bridge_eq_one`).

The factor `x` belongs to the step with which the walk leaves the strip: `x * B T` is the sum over
the walks that leave the strip on the right side, like the quantity `B_T` of the paper. Here the
strip of width `T` has `T` columns of vertices, which are zigzag lines.

An arch in the strip of width `T + 1` which reaches the last column consists of two bridges. So, if
the generating function of all self-avoiding walks is finite, the second relation gives a lower
bound `c / T` for `B T`. Bridges of different widths are different walks, so the sum of the `B T` is
finite, too. This is a contradiction. Hence the generating function of the self-avoiding walks is
infinite at the critical fugacity (`walkSum_isSelfAvoiding_eq_top`).

Reference: H. Duminil-Copin and S. Smirnov, *The connective constant of the honeycomb lattice equals
√(2+√2)*, Ann. of Math. 175 (2012) 1653–1665, Section 3.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.SelfAvoidingWalk

open Real HoneycombVertex Finset Filter ENNReal
open scoped Topology

theorem norm_domainWeight_le {D : Set HoneycombVertex} (n : ℕ) :
    ‖domainWeight D n‖ ≤ wordCount IsSelfAvoiding n * criticalFugacity ^ n := by
  classical
  rw [domainWeight, wordCount, ← nsmul_eq_mul, ← sum_const]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (t := (words n).filter IsSelfAvoiding)
    (fun l hl ↦ ?_) fun _ _ _ ↦ norm_nonneg _).trans (sum_le_sum fun l hl ↦ ?_)
  · rw [mem_filter] at hl ⊢
    exact ⟨hl.1, hl.2.1⟩
  · rw [norm_weight, mem_words.1 (mem_filter.1 hl).1]

theorem domainWeight_box_eq_zero (T L : ℕ) {n : ℕ} (hn : (box_finite T L).toFinset.card ≤ n) :
    domainWeight (box T L) n = 0 := by
  classical
  refine sum_eq_zero fun l hl ↦ ?_
  rw [mem_filter, mem_words] at hl
  have h₁ : (trail walkOrigin l).toFinset ⊆ (box_finite T L).toFinset := fun v hv ↦ by
    rw [Set.Finite.mem_toFinset]
    exact hl.2.2 v (List.mem_toFinset.1 hv)
  have h₂ := card_le_card h₁
  rw [List.toFinset_card_of_nodup hl.2.1, length_trail] at h₂
  omega

theorem re_exitWeight_box_nonneg {T : ℕ} (hT : 1 ≤ T) (L n : ℕ) :
    0 ≤ (exitWeight (box T L) n).re := by
  classical
  rw [exitWeight, Complex.re_sum]
  exact sum_nonneg fun m hm ↦ (mem_filter.1 hm).2.re_weight_nonneg hT

theorem bridge_le_re_exitWeight_box {T L n : ℕ} (hT : 1 ≤ T) (hn : n < L) :
    criticalFugacity ^ (n + 1) * wordCount (IsBridge T) n ≤ (exitWeight (box T L) n).re := by
  classical
  rw [exitWeight, Complex.re_sum, sum_filter, sum_words_succ, mul_comm, wordCount, ← nsmul_eq_mul,
    ← sum_const, sum_filter]
  refine sum_le_sum fun l hl ↦ ?_
  rw [mem_words] at hl
  have h₁ (i : Fin 3) : 0 ≤ if Leaves (box T L) (i :: l) then (weight (i :: l)).re else 0 := by
    split_ifs with h
    · exact h.re_weight_nonneg hT
    · exact le_rfl
  split_ifs with h
  · refine le_trans ?_ (single_le_sum (fun i _ ↦ h₁ i) (mem_univ (0 : Fin 3)))
    rw [ite_eq_left ((leaves_strip_iff.2 ⟨rfl, .inl h⟩).box_of_strip (by simpa [hl] using hn)),
      h.re_weight hT, hl]
  · exact sum_nonneg fun i _ ↦ h₁ i

theorem sum_bridge_le_one {T : ℕ} (hT : 1 ≤ T) (N : ℕ) :
    ∑ n ∈ range N, criticalFugacity ^ (n + 1) * wordCount (IsBridge T) n ≤ 1 := by
  obtain ⟨M, hM₁, hM₂⟩ : ∃ M, N ≤ M ∧ (box_finite T N).toFinset.card ≤ M :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  have h₁ := congrArg Complex.re (sum_exitWeight_add_domainWeight (isRightDomain_box T N)
    (walkOrigin_mem_box hT N) M)
  rw [domainWeight_box_eq_zero T N hM₂, add_zero, Complex.re_sum, Complex.one_re] at h₁
  rw [← h₁]
  refine (sum_le_sum fun n hn ↦ bridge_le_re_exitWeight_box hT (mem_range.1 hn)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (range_mono hM₁) fun n _ _ ↦
    re_exitWeight_box_nonneg hT N n

/-- The critical fugacity as an extended nonnegative number. -/
noncomputable def critical : ℝ≥0∞ := ENNReal.ofReal criticalFugacity

theorem critical_ne_top : critical ≠ ⊤ := ENNReal.ofReal_ne_top

theorem critical_ne_zero : critical ≠ 0 := (ENNReal.ofReal_pos.2 criticalFugacity_pos).ne'

theorem ofReal_term (c : ℕ) (n : ℕ) :
    ENNReal.ofReal (criticalFugacity ^ (n + 1) * c) = critical * (c * critical ^ n) := by
  rw [ENNReal.ofReal_mul (by have := criticalFugacity_pos; positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow criticalFugacity_pos.le, ← critical, pow_succ]
  ring

/-- At the critical fugacity `x`, the product of `x` and the generating function of the bridges of
width `T` is at most `1`. -/
theorem mul_walkSum_isBridge_le_one {T : ℕ} (hT : 1 ≤ T) :
    critical * walkSum (IsBridge T) critical ≤ 1 := by
  rw [walkSum_eq_tsum, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  rw [← ENNReal.ofReal_one]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (sum_bridge_le_one hT N))
  rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ by have := criticalFugacity_pos; positivity]
  exact sum_congr rfl fun n _ ↦ (ofReal_term _ n).symm

theorem re_exitWeight_strip {T : ℕ} (hT : 1 ≤ T) (n : ℕ) :
    (exitWeight (strip T) n).re = Real.cos (3 * (π / 8)) *
      (criticalFugacity ^ (n + 1) * wordCount (IsArch T) n) +
        criticalFugacity ^ (n + 1) * wordCount (IsBridge T) n := by
  classical
  have h : ∀ l ∈ words n, (∑ i, if Leaves (strip T) (i :: l) then (weight (i :: l)).re else 0) =
      (if IsArch T l then Real.cos (3 * (π / 8)) * criticalFugacity ^ (n + 1) else 0) +
        if IsBridge T l then criticalFugacity ^ (n + 1) else 0 := by
    intro l hl
    rw [mem_words] at hl
    rw [sum_eq_single_of_mem (0 : Fin 3) (mem_univ _) fun i _ hi ↦
      ite_eq_right fun h ↦ hi (leaves_strip_iff.1 h).1]
    by_cases h₁ : IsBridge T l
    · rw [ite_eq_left (leaves_strip_iff.2 ⟨rfl, .inl h₁⟩), ite_eq_left h₁,
        ite_eq_right h₁.not_isArch, h₁.re_weight hT, hl, zero_add]
    · by_cases h₂ : IsArch T l
      · rw [ite_eq_left (leaves_strip_iff.2 ⟨rfl, .inr h₂⟩), ite_eq_right h₁,
          ite_eq_left h₂, h₂.re_weight hT, hl, add_zero]
      · rw [ite_eq_right h₁, ite_eq_right h₂, add_zero]
        exact ite_eq_right fun h ↦ (leaves_strip_iff.1 h).2.elim h₁ h₂
  rw [exitWeight, Complex.re_sum, sum_filter, sum_words_succ, sum_congr rfl h, sum_add_distrib,
    ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, wordCount,
    wordCount]
  ring

/-- The relation between arches and bridges at the critical fugacity, if the generating function of
all self-avoiding walks is finite there. -/
theorem arch_add_bridge_eq_one (hZ : walkSum IsSelfAvoiding critical ≠ ⊤) {T : ℕ} (hT : 1 ≤ T) :
    ENNReal.ofReal (Real.cos (3 * (π / 8))) * (critical * walkSum (IsArch T) critical) +
      critical * walkSum (IsBridge T) critical = 1 := by
  have hx := criticalFugacity_pos
  have hc : 0 ≤ Real.cos (3 * (π / 8)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h₁ : Tendsto (fun n ↦ (wordCount IsSelfAvoiding n * criticalFugacity ^ n : ℝ)) atTop
      (𝓝 0) := by
    rw [walkSum_eq_tsum] at hZ
    have := (ENNReal.tendsto_toReal zero_ne_top).comp (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hZ)
    refine this.congr fun n ↦ ?_
    simp [critical, ENNReal.toReal_ofReal hx.le]
  have h₂ : Tendsto (fun N ↦ (domainWeight (strip T) N).re) atTop (𝓝 0) :=
    squeeze_zero_norm (fun N ↦ (Complex.abs_re_le_norm _).trans (norm_domainWeight_le N)) h₁
  have hnonneg (n : ℕ) : 0 ≤ (exitWeight (strip T) n).re := by
    rw [re_exitWeight_strip hT]; positivity
  have h₃ : HasSum (fun n ↦ (exitWeight (strip T) n).re) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
    have h₄ : Tendsto (fun N ↦ 1 - (domainWeight (strip T) N).re) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h₂
    rw [sub_zero] at h₄
    refine h₄.congr fun N ↦ ?_
    have := congrArg Complex.re (sum_exitWeight_add_domainWeight (isRightDomain_strip T)
      (walkOrigin_mem_strip hT) N)
    rw [Complex.add_re, Complex.re_sum, Complex.one_re] at this
    linarith
  have h₅ := ENNReal.ofReal_tsum_of_nonneg hnonneg h₃.summable
  rw [h₃.tsum_eq, ENNReal.ofReal_one] at h₅
  rw [h₅, walkSum_eq_tsum, walkSum_eq_tsum, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine tsum_congr fun n ↦ ?_
  rw [re_exitWeight_strip hT, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul hc, ofReal_term, ofReal_term]

/-! ### Arches consist of two bridges -/

/-- A vertex of a self-avoiding walk which is not an end point has two neighbours on the walk. -/
theorem exists_two_steps {v w : HoneycombVertex} {l : List (Fin 3)} (h : IsSelfAvoiding l)
    (hw : w ∈ trail v l) (h₁ : w ≠ v) (h₂ : w ≠ walkEnd v l) :
    ∃ i j, i ≠ j ∧ step i w ∈ trail v l ∧ step j w ∈ trail v l := by
  obtain ⟨l₁, l₂, rfl, rfl⟩ := mem_trail_iff.1 hw
  cases l₂ with
  | nil => exact absurd rfl h₁
  | cons i l₂ =>
    rcases List.eq_nil_or_concat' l₁ with rfl | ⟨q, j, rfl⟩
    · exact absurd rfl h₂
    · have h₃ := h.isChain_ne
      rw [List.append_assoc] at h₃
      refine ⟨i, j, (List.isChain_cons_cons.1 h₃.right_of_append).1.symm, ?_, ?_⟩
      · rw [walkEnd, step_step]
        exact mem_trail_iff.2 ⟨q ++ [j] ++ [i], l₂, by simp, rfl⟩
      · exact mem_trail_iff.2 ⟨q, j :: i :: l₂, by simp, rfl⟩

theorem frame_of_sum_eq_one {v : HoneycombVertex} (hv : v.x + v.y + v.z = 1)
    (w : HoneycombVertex) : (frame v w).x = v.x + w.x - 1 ∧ (frame v w).y = v.y + w.y ∧
      (frame v w).z = v.z + w.z := by
  simp only [frame, hv]
  omega

/-- An arch which reaches the column `T + 1` is made of two bridges. -/
theorem IsArch.exists_bridges {T : ℕ} (hT : 1 ≤ T) {l : List (Fin 3)} (h : IsArch (T + 1) l)
    (h' : ¬ IsArch T l) :
    ∃ a b, l = a ++ b ∧ IsBridge (T + 1) a.reverse ∧ IsBridge (T + 1) b := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩ := h
  -- the walk visits the right side of the last column
  obtain ⟨v, hv, hvx, hvt⟩ : ∃ v ∈ trail walkOrigin l, v.x = T + 1 ∧ v.x + v.y + v.z = 0 := by
    by_contra! hno
    refine h' ⟨⟨h₁, fun v hv ↦ ⟨(h₂ v hv).1, ?_⟩⟩, h₃, h₄, h₅⟩
    by_contra hvT
    have hvx : v.x = T + 1 := by
      have := (h₂ v hv).2
      push_cast at this
      omega
    have hvt : v.x + v.y + v.z = 1 := v.sum_eq.resolve_left (hno v hv hvx)
    obtain ⟨i, j, hij, hi, hj⟩ := exists_two_steps h₁ hv
      (by rintro rfl; simp [walkOrigin] at hvx; omega) (by rintro rfl; omega)
    have key (k : Fin 3) (hk : k ≠ 0) : step k v ∉ trail walkOrigin l := fun hmem ↦ by
      refine hno _ hmem ?_ (by rw [sum_step, hvt]; rfl)
      fin_cases k <;> simp [step] at hk ⊢ <;> exact hvx
    by_cases hi₀ : i = 0
    · exact key j (fun h ↦ hij (hi₀.trans h.symm)) hj
    · exact key i hi₀ hi
  obtain ⟨a, b, rfl, rfl⟩ := mem_trail_iff.1 hv
  refine ⟨a, b, rfl, ?_, ?_⟩
  · -- the second part, reversed, starts at the end of the arch
    obtain ⟨e, he⟩ : ∃ e, e = walkEnd (walkEnd walkOrigin b) a := ⟨_, rfl⟩
    rw [walkEnd_append, ← he] at h₄ h₅
    have hf := frame_of_sum_eq_one h₅
    have htr := map_frame_trail e walkOrigin a.reverse
    rw [frame_walkOrigin, he, trail_reverse, ← he] at htr
    have hend := frame_walkEnd e walkOrigin a.reverse
    rw [frame_walkOrigin, he, walkEnd_reverse, ← he] at hend
    refine ⟨⟨h₁.of_append.1.reverse, fun v hv ↦ ?_⟩, ?_, ?_⟩
    · have hv' : frame e v ∈ trail walkOrigin (a ++ b) := by
        refine trail_subset_append_left walkOrigin a b (List.mem_reverse.1 ?_)
        rw [← htr]
        exact List.mem_map_of_mem hv
      have h₆ := h₂ _ hv'
      simp only [strip, Set.mem_ofPred_eq, (hf v).1, h₄] at h₆ ⊢
      omega
    · rw [← hend, (hf _).1] at hvx
      push_cast
      omega
    · rw [← hend, (hf _).1, (hf _).2.1, (hf _).2.2] at hvt
      omega
  · exact ⟨⟨h₁.of_append.2, fun v hv ↦ h₂ v (trail_subset_append_right _ a b hv)⟩,
      by push_cast; exact hvx, hvt⟩

theorem walkSum_isArch_succ_le {T : ℕ} (hT : 1 ≤ T) (x : ℝ≥0∞) :
    walkSum (IsArch (T + 1)) x ≤
      walkSum (IsArch T) x + walkSum (IsBridge (T + 1)) x * walkSum (IsBridge (T + 1)) x := by
  refine (walkSum_mono fun l h ↦ ?_).trans (walkSum_or_le
    (P := IsArch T) (Q := fun l ↦ IsArch (T + 1) l ∧ ¬ IsArch T l)) |>.trans (add_le_add_right ?_ _)
  · by_cases h' : IsArch T l
    · exact .inl h'
    · exact .inr ⟨h, h'⟩
  · refine (walkSum_le_mul fun l h ↦ h.1.exists_bridges hT h.2).trans ?_
    rw [walkSum_reverse (P := IsBridge (T + 1))]

/-- Bridges of different widths are different walks. -/
theorem tsum_walkSum_isBridge_le (x : ℝ≥0∞) :
    ∑' T, walkSum (IsBridge T) x ≤ walkSum IsSelfAvoiding x := by
  simp only [walkSum]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun l ↦ ?_
  by_cases h : ∃ T, IsBridge T l
  · obtain ⟨T, hT⟩ := h
    rw [tsum_eq_single T fun T' hT' ↦ walkTerm_of_neg fun h ↦ hT' ?_, walkTerm_of_pos hT,
      walkTerm_of_pos hT.1.1]
    exact_mod_cast h.2.1.symm.trans hT.2.1
  · push Not at h
    simp [walkTerm_of_neg (h _)]

theorem isBridge_one : IsBridge 1 [1] := by
  refine ⟨⟨by simp [IsSelfAvoiding, trail, walkEnd, step_ne], ?_⟩, ?_, ?_⟩ <;>
    simp [trail, walkEnd, step, walkOrigin, strip]

/-- A sequence that satisfies the inequality for the bridges is not summable. -/
theorem not_summable_of_le_add_sq {b : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K) (h₁ : 0 < b 1)
    (h₀ : ∀ T, 0 ≤ b T) (h : ∀ T, 1 ≤ T → b T ≤ b (T + 1) + K * b (T + 1) ^ 2) :
    ¬ Summable b := by
  obtain ⟨δ, hδ, hδ₁, hδ₂⟩ : ∃ δ > 0, δ ≤ b 1 ∧ K * δ ≤ 1 := by
    refine ⟨min (b 1) (K + 1)⁻¹, lt_min h₁ (by positivity), min_le_left _ _, ?_⟩
    calc K * min (b 1) (K + 1)⁻¹ ≤ (K + 1) * (K + 1)⁻¹ :=
          mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have key : ∀ T : ℕ, 1 ≤ T → δ / T ≤ b T := by
    intro T hT
    induction T, hT using Nat.le_induction with
    | base => simpa using hδ₁
    | succ T hT ih =>
      by_contra! hlt
      have hT₀ : (0 : ℝ) < T := by exact_mod_cast hT
      have h₂ : b (T + 1) ^ 2 ≤ (δ / (T + 1 : ℕ)) ^ 2 := pow_le_pow_left₀ (h₀ _) hlt.le 2
      have h₃ := ih.trans (h T hT)
      have h₄ : δ / T < δ / (T + 1 : ℕ) + K * (δ / (T + 1 : ℕ)) ^ 2 :=
        h₃.trans_lt (add_lt_add_of_lt_of_le hlt (mul_le_mul_of_nonneg_left h₂ hK))
      push_cast at h₄
      have h₅ : δ / T - δ / (T + 1) = δ / (T * (T + 1)) := by field_simp; ring
      have h₆ : K * (δ / (T + 1)) ^ 2 ≤ δ / (T * (T + 1)) := by
        rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        calc K * δ ^ 2 * (T * (T + 1)) = (K * δ) * (δ * (T * (T + 1))) := by ring
          _ ≤ 1 * (δ * (T + 1) ^ 2) := by
              refine mul_le_mul hδ₂ (mul_le_mul_of_nonneg_left ?_ hδ.le) (by positivity) zero_le_one
              nlinarith
          _ = δ * (T + 1) ^ 2 := one_mul _
      linarith
  intro hs
  have h₂ : Summable fun T : ℕ ↦ δ / T := by
    refine (summable_nat_add_iff 1).1 ?_
    exact ((summable_nat_add_iff 1).2 hs).of_nonneg_of_le (fun T ↦ by positivity)
      fun T ↦ key (T + 1) (by omega)
  refine Real.not_summable_natCast_inv ?_
  refine (h₂.mul_left δ⁻¹).congr fun T ↦ ?_
  field_simp

/-- **The generating function of the self-avoiding walks is infinite at the critical fugacity.** -/
theorem walkSum_isSelfAvoiding_eq_top : walkSum IsSelfAvoiding critical = ⊤ := by
  by_contra hZ
  obtain ⟨c, hc⟩ : ∃ c, c = Real.cos (3 * (π / 8)) := ⟨_, rfl⟩
  have hc₀ : 0 < c := hc ▸ Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hx := criticalFugacity_pos
  have hfin {P : List (Fin 3) → Prop} (hP : ∀ l, P l → IsSelfAvoiding l) :
      walkSum P critical ≠ ⊤ := ne_top_of_le_ne_top hZ (walkSum_mono hP)
  have hA (T : ℕ) := hfin (P := IsArch T) fun l h ↦ h.1.1
  have hB (T : ℕ) := hfin (P := IsBridge T) fun l h ↦ h.1.1
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun T ↦ (walkSum (IsArch T) critical).toReal := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, b = fun T ↦ (walkSum (IsBridge T) critical).toReal := ⟨_, rfl⟩
  have h₁ (T : ℕ) (hT : 1 ≤ T) : c * (criticalFugacity * a T) + criticalFugacity * b T = 1 := by
    have := congrArg ENNReal.toReal (arch_add_bridge_eq_one hZ hT)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top critical_ne_top (hA T))) (ENNReal.mul_ne_top critical_ne_top (hB T)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ← hc,
      ENNReal.toReal_ofReal hc₀.le, critical, ENNReal.toReal_ofReal hx.le,
      ENNReal.toReal_one] at this
    simpa [ha, hb, critical] using this
  have h₂ (T : ℕ) (hT : 1 ≤ T) : a (T + 1) ≤ a T + b (T + 1) ^ 2 := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA T, ENNReal.mul_ne_top (hB _) (hB _)⟩)
      (walkSum_isArch_succ_le hT critical)
    rw [ENNReal.toReal_add (hA T) (ENNReal.mul_ne_top (hB _) (hB _)), ENNReal.toReal_mul] at this
    simpa [ha, hb, sq] using this
  refine not_summable_of_le_add_sq (b := b) hc₀.le ?_ (fun T ↦ by rw [hb]; exact toReal_nonneg)
    (fun T hT ↦ ?_) ?_
  · rw [hb]
    refine ENNReal.toReal_pos (fun h ↦ ?_) (hB 1)
    have h₃ := ENNReal.tsum_eq_zero.1 h [1]
    rw [walkTerm_of_pos isBridge_one] at h₃
    exact critical_ne_zero (pow_eq_zero_iff (by simp) |>.1 h₃)
  · have h₃ := h₁ T hT
    have h₄ := h₁ (T + 1) (by omega)
    have h₅ : criticalFugacity * b T ≤
        criticalFugacity * (b (T + 1) + c * b (T + 1) ^ 2) := by
      have := mul_le_mul_of_nonneg_left (h₂ T hT) (mul_nonneg hc₀.le hx.le)
      linarith
    exact le_of_mul_le_mul_left h₅ hx
  · rw [hb]
    exact ENNReal.summable_toReal (ne_top_of_le_ne_top hZ (tsum_walkSum_isBridge_le critical))

end TruthMines.Core.Probability.StatMech.SelfAvoidingWalk
