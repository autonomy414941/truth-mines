module

public import TruthMines.Results.CirclePolarization.Gaps
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Weighted equilibria in each cyclic order

Maximize the weighted sine product on the closed simplex. Translations
preserve the product, so all coordinate variations are available at the
maximizer even though the compact simplex fixes the first pole. Uniqueness
follows by looking at a pole of maximal displacement.
-/

@[expose] public section

open Filter Set Real Finset Topology

noncomputable section

namespace TruthMines.CirclePolarization

variable {n : ℕ} [NeZero n] {a b w : Fin n → ℝ}

private def product (w a : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ univ.erase i, |sin (a i - a j)| ^ (w i * w j)

private def energy (w a : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * w j * log (sin (a i - a j))

omit [NeZero n] in
private lemma product_continuous (hw : ∀ i, 0 < w i) : Continuous (product w) := by
  refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  have h : Continuous (fun a : Fin n → ℝ => |sin (a i - a j)|) := by fun_prop
  exact h.rpow_const
    fun _ => Or.inr (mul_pos (hw i) (hw j)).le

private lemma Cyclic.product_pos (ha : Cyclic a) (w : Fin n → ℝ) : 0 < product w a :=
  prod_pos fun i _ => prod_pos fun j hj =>
    Real.rpow_pos_of_pos (abs_pos.mpr (ha.separated i j (mem_erase.mp hj).1.symm)) _

private lemma Cyclic.log_product (ha : Cyclic a) (w : Fin n → ℝ) :
    log (product w a) = energy w a := by
  have hn := prod_ne_zero_iff.mp (show (∏ i, ∏ j ∈ univ.erase i,
    |sin (a i - a j)| ^ (w i * w j)) ≠ 0 from (ha.product_pos w).ne')
  unfold product energy
  rw [Real.log_prod hn]
  refine sum_congr rfl fun i hi => ?_
  rw [Real.log_prod (prod_ne_zero_iff.mp (hn i hi))]
  refine Eq.trans ?_ (sum_erase _ (a := i) (by simp))
  refine sum_congr rfl fun j hj => ?_
  rw [Real.log_rpow (abs_pos.mpr (ha.separated i j (mem_erase.mp hj).1.symm)), Real.log_abs]

private def simplex (n : ℕ) [NeZero n] : Set (Fin n → ℝ) :=
  Set.Icc (fun _ => 0) (fun _ => π) ∩ {a | Monotone a} ∩ {a | a 0 = 0}

private lemma simplex_compact : IsCompact (simplex n) := by
  have hclosed : IsClosed {a : Fin n → ℝ | Monotone a} := by
    have H : {a : Fin n → ℝ | Monotone a} = ⋂ i, ⋂ j, ⋂ (_ : i ≤ j), {a | a i ≤ a j} := by
      ext a
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h i j hij => h hij, fun h _ _ hij => h _ _ hij⟩
    rw [H]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply i) (continuous_apply j)
  exact (isCompact_Icc.inter_right hclosed).inter_right
    (isClosed_eq (continuous_apply 0) continuous_const)

private lemma simplex_mem (ha : Cyclic a) (ha0 : a 0 = 0) : a ∈ simplex n := by
  refine ⟨⟨⟨fun i => ?_, fun i => ?_⟩, ha.strict.monotone⟩, ha0⟩
  · simpa only [ha0] using ha.lower i
  · simpa only [ha0, zero_add] using (ha.span i).le

private lemma simplex_cyclic (n : ℕ) [NeZero n] : ∃ a ∈ simplex n, Cyclic a := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let a (i : Fin n) := π / n * i.val
  have ha0 : a 0 = 0 := by simp [a]
  have ha : Cyclic a := by
    constructor
    · exact fun i j h => mul_lt_mul_of_pos_left (by exact_mod_cast (Fin.lt_def.mp h))
        (div_pos pi_pos hn)
    · intro i
      rw [ha0, zero_add]
      calc
        a i < π / n * n := mul_lt_mul_of_pos_left (by exact_mod_cast i.isLt) (div_pos pi_pos hn)
        _ = π := div_mul_cancel₀ _ hn.ne'
  exact ⟨a, simplex_mem ha ha0, ha⟩

private lemma cyclic_of_product_pos (hw : ∀ i, 0 < w i) (ha : a ∈ simplex n)
    (hp : 0 < product w a) : Cyclic a := by
  obtain ⟨⟨⟨_, hu⟩, hm⟩, h0⟩ := ha
  have hs : Separated a := by
    intro i j hij he
    have hp' := prod_ne_zero_iff.mp (prod_ne_zero_iff.mp hp.ne' i (mem_univ i)) j
      (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)
    exact hp' (by rw [he, abs_zero, Real.zero_rpow (mul_pos (hw i) (hw j)).ne'])
  constructor
  · intro i j hij
    exact (hm hij.le).lt_of_ne fun he => hs i j hij.ne (by simp [he])
  · intro i
    by_cases h : i = 0
    · subst i; exact lt_add_of_pos_right _ pi_pos
    · have hle : a i ≤ a 0 + π := by rw [h0, zero_add]; exact hu i
      exact hle.lt_of_ne fun he => hs i 0 h (by rw [he, add_sub_cancel_left, sin_pi])

private lemma energy_max (hw : ∀ i, 0 < w i) :
    ∃ a, Cyclic a ∧ a 0 = 0 ∧ ∀ b, Cyclic b → energy w b ≤ energy w a := by
  obtain ⟨u, hu, huc⟩ := simplex_cyclic n
  obtain ⟨a, ha, hm⟩ := simplex_compact.exists_isMaxOn ⟨u, hu⟩ (product_continuous hw).continuousOn
  have hac := cyclic_of_product_pos hw ha ((huc.product_pos w).trans_le (hm hu))
  refine ⟨a, hac, ha.2, fun b hb => ?_⟩
  let d (i : Fin n) := b i - b 0
  have hd : Cyclic d := ⟨fun _ _ h => sub_lt_sub_right (hb.strict h) _, fun i => by
    change b i - b 0 < b 0 - b 0 + π
    linarith [hb.span i]⟩
  have he : product w d = product w b := by simp [product, d]
  rw [← hb.log_product, ← hac.log_product, ← he]
  exact Real.log_le_log (hd.product_pos w) (hm (simplex_mem hd (sub_self _)))

private def move (a d : Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ := a i + t * d i

omit [NeZero n] in
private lemma move_zero (a d : Fin n → ℝ) : move a d 0 = a := by ext; simp [move]

private lemma Cyclic.near (ha : Cyclic a) (d : Fin n → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Cyclic (move a d t) := by
  have hc (i : Fin n) : ContinuousAt (fun t => move a d t i) 0 := by unfold move; fun_prop
  have hlt : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, i < j → move a d t i < move a d t j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i < j
    · exact ((hc i).eventually_lt (hc j) (by rw [move_zero]; exact ha.strict h)).mono
        fun _ ht _ => ht
    · exact Eventually.of_forall fun _ h' => (h h').elim
  have hspan : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, move a d t i < move a d t 0 + π := by
    refine eventually_all.mpr fun i => (hc i).eventually_lt ((hc 0).add continuousAt_const) ?_
    simpa [move_zero] using ha.span i
  filter_upwards [hlt, hspan] with t ht hs
  exact ⟨fun i j hij => ht i j hij, hs⟩

private lemma energy_deriv (ha : Cyclic a) (w d : Fin n → ℝ) :
    HasDerivAt (fun t => energy w (move a d t)) (2 * ∑ i, d i * (w i * force w a i)) 0 := by
  let D (i j : Fin n) := w i * w j * cot (a i - a j) * (d i - d j)
  have he : (∑ i, ∑ j, D i j) = 2 * ∑ i, d i * (w i * force w a i) := by
    let B (i j : Fin n) := d i * (w i * (w j * cot (a i - a j)))
    have hd (i j : Fin n) : D i j = B i j + B j i := by
      unfold D B
      rw [cot_swap (a i) (a j)]
      ring
    simp only [hd, sum_add_distrib]
    rw [sum_comm (f := fun i j => B j i), ← two_mul]
    congr 1
    simp only [force, mul_sum, B]
  rw [← he]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  by_cases hij : i = j
  · subst j
    simp [D, hasDerivAt_const]
  have hd (k : Fin n) : HasDerivAt (fun t => move a d t k) (d k) 0 := by
    simpa only [one_mul, move] using (((hasDerivAt_id' (0 : ℝ)).mul_const (d k)).const_add (a k))
  have hs := ((hd i).sub (hd j)).sin
  have hn : sin (((fun t => move a d t i) - (fun t => move a d t j)) 0) ≠ 0 := by
    simpa [move_zero] using ha.separated i j hij
  have H := (hs.log hn).const_mul (w i * w j)
  simp only [Pi.sub_apply, move_zero] at H
  convert H using 1
  unfold D
  rw [cot_eq_cos_div_sin]
  ring

/-- All positive mass sequences have a balanced configuration in the prescribed order. -/
theorem exists_balanced (hw : ∀ i, 0 < w i) :
    ∃ a : Fin n → ℝ, Cyclic a ∧ a 0 = 0 ∧ Balanced w a := by
  obtain ⟨a, ha, h0, hm⟩ := energy_max hw
  refine ⟨a, ha, h0, (imbalance_zero_iff hw).mp ?_⟩
  let d := force w a
  have hmax : IsLocalMax (fun t => energy w (move a d t)) 0 := by
    filter_upwards [ha.near d] with t ht
    rw [move_zero]
    exact hm _ ht
  have H := hmax.hasDerivAt_eq_zero (energy_deriv ha w d)
  have he : (∑ i, d i * (w i * force w a i)) = imbalance w a := by
    refine sum_congr rfl fun i _ => ?_
    unfold d
    ring
  rw [he] at H
  linarith

private lemma cot_decreases {x y : ℝ} (hx : x ∈ Set.Ioo 0 π) (hy : y ∈ Set.Ioo 0 π)
    (h : x < y) : cot y < cot x := by
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, div_lt_div_iff₀
    (sin_pos_of_pos_of_lt_pi hy.1 hy.2) (sin_pos_of_pos_of_lt_pi hx.1 hx.2)]
  have hs := sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (by linarith [hx.1, hy.2])
  rw [sin_sub] at hs
  linarith

private lemma Cyclic.difference (ha : Cyclic a) (i j : Fin n) (hij : i ≠ j) :
    a i - a j + (if i < j then π else 0) ∈ Set.Ioo 0 π := by
  split_ifs with h
  · exact ⟨by linarith [ha.span j, ha.lower i], by linarith [ha.strict h]⟩
  · exact ⟨by linarith [ha.strict (lt_of_le_of_ne (le_of_not_gt h) hij.symm)],
      by linarith [ha.span i, ha.lower j]⟩

private lemma larger_gap (ha : Cyclic a) (hb : Cyclic b) (i j : Fin n)
    (h : a j - b j < a i - b i) : cot (a i - a j) < cot (b i - b j) := by
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ h
  have H := cot_decreases (hb.difference i j hij) (ha.difference i j hij) (by linarith)
  split_ifs at H
  · simpa only [cot_eq_cos_div_sin, cos_add_pi, sin_add_pi, neg_div_neg_eq] using H
  · simpa only [add_zero] using H

/-- Two balanced configurations in the same cyclic order differ by one rotation. -/
theorem balanced_unique (hw : ∀ i, 0 < w i) (ha : Cyclic a) (hb : Cyclic b)
    (hfa : Balanced w a) (hfb : Balanced w b) :
    ∀ j, a j - a 0 = b j - b 0 := by
  obtain ⟨i, _, hm⟩ := exists_max_image univ (fun j => a j - b j) univ_nonempty
  have he (j : Fin n) : a j - b j = a i - b i := by
    refine (hm j (mem_univ j)).eq_of_not_lt fun h => ?_
    have hlt : force w a i < force w b i := by
      refine sum_lt_sum (fun k hk => ?_) ⟨j, mem_univ j,
        mul_lt_mul_of_pos_left (larger_gap ha hb i j h) (hw j)⟩
      rcases (hm k hk).lt_or_eq with hk'|hk'
      · exact (mul_lt_mul_of_pos_left (larger_gap ha hb i k hk') (hw k)).le
      · rw [show a i - a k = b i - b k by linarith]
    exact hlt.ne ((hfa i).trans (hfb i).symm)
  exact fun j => by linarith [he j, he 0]

end TruthMines.CirclePolarization
