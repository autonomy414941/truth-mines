module

public import TruthMines.Results.LargeAlphabetDeletion.Markov

/-!
# A uniform boundary correction for the finite Markov trace

The mass of a particular output is bounded by the mass of its prefix
cylinder in the infinite thinned chain. We gain an extra factor strictly
below one from the last input letter. This absorbs the normalization of
the first trace letter for all sufficiently large alphabets.
-/

@[expose] public section

namespace TruthMines.Results.LargeAlphabetDeletion

noncomputable section

open TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real

variable {q n : ℕ} {d : ℝ}

open Filter Topology

/-- Target factor to cancel the initial distribution. -/
def boundary (q : ℕ) (d : ℝ) : ℝ := q / ((q:ℝ) + tilt d)

lemma boundary_pos (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) : 0 < boundary q d := by
  have := tilt_pos hd hd'
  unfold boundary
  positivity

lemma boundary_le (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) : boundary q d ≤ 1 := by
  have := tilt_pos hd hd'
  exact (div_le_one (by positivity : 0 < (q:ℝ)+tilt d)).mpr (by linarith)

lemma boundary_limit (d : ℝ) : Tendsto (fun q : ℕ => boundary q d) atTop (𝓝 1) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (tilt d)
  have lim : Tendsto (fun q : ℕ => (1 + tilt d / q)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add h).inv₀ (by norm_num)
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with q hq
  unfold boundary
  rw [← div_self (by positivity : (q:ℝ) ≠ 0), ← add_div, inv_div]

/-- These two conditions compare the empty trace and the one-letter trace
to the corresponding cylinder masses at blocklength one. -/
def fits (q : ℕ) (d : ℝ) : Prop :=
  d ≤ boundary q d ∧ 1 - d/(1+tilt d) ≤ boundary q d ^ 2

lemma eventually_fits (hd : 0 < d) (hd' : d < 1) :
    ∀ᶠ q : ℕ in atTop, fits q d := by
  have hu := tilt_pos hd hd'
  have l := boundary_limit d
  have l2 : Tendsto (fun q : ℕ => boundary q d ^ 2) atTop (𝓝 1) := by
    simpa using l.pow 2
  have t : 1 - d/(1+tilt d) < 1 := sub_lt_self _ (by positivity)
  filter_upwards [l.eventually (lt_mem_nhds hd'), l2.eventually (lt_mem_nhds t)] with q h k
  exact ⟨le_of_lt h, le_of_lt k⟩

lemma kernel_edge (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (hf : fits q d)
    {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ tilt d) :
    (1-d+c)/q ≤ boundary q d * ((1+c)/(q+tilt d)) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have u := tilt_pos hd hd'
  have l : 1-d+c ≤ (1-d/(1+tilt d))*(1+c) := by
    have e : d/(1+tilt d)*(1+tilt d) = d := div_mul_cancel₀ _ (by positivity)
    linarith only [e, mul_le_mul_of_nonneg_left hu
      (show 0 ≤ d/(1+tilt d) by positivity)]
  have w := l.trans (mul_le_mul_of_nonneg_right hf.2 (by positivity))
  apply (div_le_div_of_nonneg_right w hq'.le).trans
  unfold boundary
  apply le_of_eq
  field_simp

lemma sourceK_edge (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (hf : fits q d)
    (z : State q) (a : Fin q) : (1-d)*sourceK d z a ≤ boundary q d * traceK d z a := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have h := tilt_pos hd hd'
  have hs := sub_pos.mpr hd'
  cases z with
  | none =>
    have t := kernel_edge hq hd hd' hf le_rfl h.le
    rw [add_zero, add_zero] at t
    simp only [sourceK, traceK, kernel, ← mul_div_assoc, mul_one]
    apply t.trans
    have hh := mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le hq' (show (q:ℝ) ≤ q + tilt d by linarith)) (boundary_pos hq hd hd').le
    simpa only [← mul_div_assoc, mul_one] using hh
  | some b =>
    simp only [sourceK, traceK, kernel, one_mul]
    set c := if b = a then tilt d else (0 : ℝ)
    have hc : 0 ≤ c := by unfold c; split <;> linarith
    have hu : c ≤ tilt d := by unfold c; split <;> linarith
    apply le_trans _ (kernel_edge hq hd hd' hf hc hu)
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hq']
    linarith only [mul_nonneg h.le (show 0 ≤ 1-d+c by linarith)]

def cylinder (d : ℝ) : State q → Word q → ℝ
  | _, [] => 1
  | z, b::y => traceK d z b * cylinder d (some b) y

lemma cylinder_pos (hq : 0 < q) (hd : 0 < d) (hd' : d < 1)
    (z : State q) (y : Word q) : 0 < cylinder d z y := by
  induction y generalizing z with
  | nil => simp [cylinder]
  | cons a y ih => exact mul_pos (traceK_pos hq hd hd' z a) (ih (some a))

def emitted (d : ℝ) (z : State q) (n : ℕ) (y : Word q) : ℝ :=
  sourceAvg d z n (fun x => channel d x y)

lemma emitted_succ (z : State q) (n : ℕ) (b : Fin q) (y : Word q) :
    emitted d z (n+1) (b::y) =
      d * (∑ a : Fin q, sourceK d z a * emitted d (some a) n (b::y)) +
      (1-d) * sourceK d z b * emitted d (some b) n y := by
  unfold emitted
  rw [sourceAvg_succ]
  simp only [channel, sourceAvg, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_irrel,
    sum_const_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [mul_sum, mul_assoc]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro x _
  ring
  apply sum_congr rfl
  intro x _
  ring

lemma emitted_le (hq : 0 < q) (hd : 0 < d) (hd' : d < 1) (hf : fits q d)
    (z : State q) (n : ℕ) (y : Word q) :
    emitted d z (n+1) y ≤ boundary q d * cylinder d z y := by
  have hp := boundary_pos hq hd hd'
  have hs := sub_pos.mpr hd'
  induction n generalizing z y with
  | zero =>
    cases y with
    | nil =>
      simp only [emitted, sourceAvg_succ, sourceAvg_zero, channel, mul_one, ← sum_mul,
        sourceK_sum hq hd hd', one_mul, cylinder, hf.1]
    | cons b y =>
      rw [emitted_succ, cylinder]
      cases y with
      | nil =>
        simpa [emitted, channel, cylinder] using sourceK_edge hq hd hd' hf z b
      | cons c y =>
        have hc := cylinder_pos hq hd hd' z (b::c::y)
        simp only [emitted, sourceAvg_zero, channel, mul_zero, sum_const_zero, add_zero]
        exact (mul_pos hp hc).le
  | succ n ih =>
    cases y with
    | nil =>
      have t (a : Fin q) : emitted d (some a) (n+1) [] ≤ boundary q d := by
        simpa only [cylinder, mul_one] using ih (some a) []
      rw [emitted, sourceAvg_succ]
      simp only [channel, sourceAvg_mul, cylinder, mul_one]
      apply le_trans _ (show (∑ a : Fin q, sourceK d z a * (d*boundary q d)) ≤ boundary q d by
        rw [← sum_mul, sourceK_sum hq hd hd', one_mul]
        exact mul_le_of_le_one_left hp.le hd'.le)
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (t a) hd.le) (sourceK_pos hq hd hd' z a).le
    | cons b y =>
      rw [emitted_succ]
      have h := sum_le_sum (s := univ) (fun a _ => mul_le_mul_of_nonneg_left
        (ih (some a) (b::y)) (sourceK_pos hq hd hd' z a).le)
      apply (add_le_add (mul_le_mul_of_nonneg_left h hd.le)
        (mul_le_mul_of_nonneg_left (ih (some b) y)
          (mul_nonneg hs.le (sourceK_pos hq hd hd' z b).le))).trans
      simp only [cylinder]
      conv_rhs => rw [← thinning hq hd hd' z b]
      simp only [mul_left_comm (sourceK d z _) (boundary q d), ← mul_sum,
        ← mul_assoc (sourceK d z _) (traceK d _ _), ← sum_mul]
      exact le_of_eq (by ring)

end

end TruthMines.Results.LargeAlphabetDeletion
