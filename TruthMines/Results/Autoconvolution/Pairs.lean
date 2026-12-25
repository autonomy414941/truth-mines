module

public import TruthMines.Results.Autoconvolution.Cells

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.Autoconvolution

variable {f g h : ℝ → ℝ} {x R S d M p : ℝ}

open Finset (range)

/-- One feasible exchange. Its two same-side convolutions can be costly,
but the mixed convolution is supported in the central interval. -/
structure Pair (d M : ℝ) (u v : ℝ → ℝ) : Prop where
  gu : Good u
  gv : Good v
  nu : ∀ t, 0 ≤ u t
  nv : ∀ t, 0 ≤ v t
  equal : (∫ t, v t) = ∫ t, u t
  small : (∫ t, u t) ≤ 4*d*M
  mixed : Within (conv v u) d
  outer : ∀ x, selfConv u x + selfConv v x ≤ 4*d*M * (u (x/2) + v (x/2))

/-- The sums of unsigned amplitudes satisfy two independent bounds.
One preserves positivity and the other controls exceptional peaks. -/
structure Family (f : ℝ → ℝ) (d M : ℝ) (n : ℕ) (u v : ℕ → ℝ → ℝ) : Prop where
  pairs : ∀ i, Pair d M (u i) (v i)
  safe : ∀ x, (∑ i ∈ range n, (u i x + v i x)) ≤ f x/2
  cap : ∀ x, (∑ i ∈ range n, (u i x + v i x)) ≤ 4*M
  gain : d/256 ≤ ∑ i ∈ range n, (∫ t, u i t)^2

private def block (d a : ℝ) (i : ℕ) := (cell d i).indicator (fun _ => a)

variable {a : ℝ} {i : ℕ}

private lemma block_good (hd : 0 < d) (a : ℝ) (i : ℕ) : Good (block d a i) := by
  refine ⟨measurable_const.indicator (cell_meas d i), ⟨|a|, abs_nonneg _, ?_⟩,
    (i:ℝ)*d+d, ?_⟩
  · intro t
    by_cases h : t ∈ cell d i <;> simp [block, h]
  · intro x hx
    apply indicator_of_notMem
    intro ht
    rw [abs_of_pos (cell_pos hd ht)] at hx
    exact hx.not_ge ht.2

private lemma block_nn (ha : 0 ≤ a) (d : ℝ) (i : ℕ) (x : ℝ) : 0 ≤ block d a i x :=
  indicator_nonneg (fun _ _ => ha) _

private lemma block_mass (hd : 0 < d) (a : ℝ) (i : ℕ) :
    (∫ t, block d a i t) = d*a := by
  rw [block, integral_indicator_const _ (cell_meas d i), cell_size hd, smul_eq_mul]

private lemma block_side (hd : 0 < d) (ha : 0 ≤ a) (hu : a ≤ 4*M) (i : ℕ) (x : ℝ) :
    selfConv (block d a i) x ≤ 4*d*M * block d a i (x/2) := by
  have hb := block_good hd a i
  have hv : ∀ t, block d a i (x-t) ≤ block d a i (x/2) ∨ block d a i t = 0 := by
    intro t
    by_cases ht : t ∈ cell d i
    · left
      by_cases hs : x-t ∈ cell d i
      · have hm : x/2 ∈ cell d i :=
          ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
        simp [block, hs, hm]
      rw [block, indicator_of_notMem hs]
      exact block_nn ha _ _ _
    right
    exact indicator_of_notMem ht _
  calc
    _ ≤ ∫ t, block d a i t * block d a i (x/2) := by
      apply integral_mono (hb.pair hb x) (hb.int.mul_const _)
      intro t
      change block d a i t * block d a i (x-t) ≤ block d a i t * block d a i (x/2)
      rcases hv t with he|he
      · exact mul_le_mul_of_nonneg_left he (block_nn ha _ _ _)
      rw [he, zero_mul, zero_mul]
    _ ≤ _ := by
      rw [integral_mul_const, block_mass hd]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (block_nn ha _ _ _)

private lemma reflected (hf : Good f) : Good (fun x => f (-x)) := by
  obtain ⟨k, hk, fk⟩ := hf.bd
  obtain ⟨r, hr⟩ := hf.rad
  exact ⟨hf.meas.comp measurable_neg, ⟨k, hk, fun _ => fk _⟩, r,
    fun x hx => hr _ (by simpa only [abs_neg])⟩

private lemma reflect_sc (f : ℝ → ℝ) (x : ℝ) :
    selfConv (fun t => f (-t)) x = selfConv f (-x) := by
  unfold selfConv conv
  rw [← integral_neg_eq_self]
  simp only [neg_neg, neg_add, sub_eq_add_neg]

private lemma block_pair (hd : 0 < d) (ha : 0 ≤ a) (hu : a ≤ 4*M) (i : ℕ) :
    Pair d M (block d a i) (fun x => block d a i (-x)) := by
  have hb := block_good hd a i
  refine ⟨hb, reflected hb, block_nn ha _ _, fun _ => block_nn ha _ _ _,
    integral_neg_eq_self _ volume, ?_, ?_, ?_⟩
  · rw [block_mass hd]
    nlinarith
  · intro x hx
    have hz : ∀ t, block d a i (-t) * block d a i (x-t) = 0 := by
      intro t
      by_cases ht : -t ∈ cell d i
      · have hs : x-t ∉ cell d i := by
          intro hs
          exact hx.not_ge (abs_le.mpr ⟨by linarith [ht.2, hs.1], by linarith [ht.1, hs.2]⟩)
        simp [block, hs]
      simp [block, ht]
    simp [conv, hz]
  · intro x
    rw [reflect_sc, mul_add, ← neg_div]
    exact add_le_add (block_side hd ha hu i x) (block_side hd ha hu i (-x))

private lemma total_bound (hd : 0 < d) (n : ℕ) (b : ℕ → ℝ)
    {q : ℝ → ℝ} (nq : ∀ t, 0 ≤ q t) (eq : Function.Even q)
    (hu : ∀ i t, t ∈ cell d i → b i ≤ q t) (x : ℝ) :
    (∑ i ∈ range n, (block d (b i) i x + block d (b i) i (-x))) ≤ q x := by
  have one (t : ℝ) : ∑ i ∈ range n, block d (b i) i t ≤ q t := by
    by_cases h : ∃ i ∈ range n, t ∈ cell d i
    · obtain ⟨i, hi, ht⟩ := h
      rw [Finset.sum_eq_single_of_mem i hi, block, indicator_of_mem ht]
      · exact hu i t ht
      intro j _ hj
      exact indicator_of_notMem (fun hj' => hj (cell_unique hd hj' ht)) _
    push Not at h
    rw [Finset.sum_eq_zero (f := fun i => block d (b i) i t) (fun i hi => indicator_of_notMem (h i hi) _)]
    exact nq t
  have zero (t : ℝ) (ht : t ≤ 0) : ∑ i ∈ range n, block d (b i) i t = 0 :=
    Finset.sum_eq_zero fun i _ =>
      indicator_of_notMem (fun h => ht.not_gt (cell_pos hd h)) _
  rw [Finset.sum_add_distrib]
  rcases le_total x 0 with h|h
  · rw [zero x h, zero_add, ← eq x]
    exact one _
  rw [zero (-x) (neg_nonpos.mpr h), add_zero]
  exact one _

lemma has_family {n : ℕ} (hf : Prob f 1) (he : Function.Even f) (hd : 0 < d)
    (hn : (n:ℝ)*d = 1) (hM : 0 < M) (hM' : (∫ t, conv f (box d) t ^ 2) = M) :
    ∃ u v, Family (conv f (box d)) d M n u v := by
  let a := amp f d M
  refine ⟨fun i => block d (a i) i, fun i x => block d (a i) i (-x),
    fun i => block_pair hd (amp_nn hf hd hM i) (min_le_right ..) i, ?_, ?_, ?_⟩
  · have ev := conv_even he (box_even d)
    exact total_bound hd n a (q := fun t => conv f (box d) t/2)
      (fun t => div_nonneg ((hf.convolve (box_prob hd)).nn t) (by norm_num))
      (fun t => by simp only [ev t])
      (fun i _ ht => (min_le_left _ _).trans (see_cell hf hd ht))
  · exact total_bound hd n a (q := fun _ => 4*M) (fun _ => by positivity) (fun _ => rfl)
      (fun _ _ _ => min_le_right ..)
  · simp only [block_mass hd]
    exact amp_sq hf he hd hn hM hM'

end TruthMines.Results.Autoconvolution
