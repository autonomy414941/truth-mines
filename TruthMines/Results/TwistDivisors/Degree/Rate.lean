module

public import TruthMines.Results.TwistDivisors.Selberg.Blocks
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.GammaRatio

/-! # Vertical growth rates measured on the log scale -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Selberg

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

abbrev high : Filter ℝ := comap abs atTop

lemma high_abs (T : ℝ) : ∀ᶠ t in high, T ≤ |t| :=
  (tendsto_comap : Tendsto (abs : ℝ → ℝ) high atTop).eventually (eventually_ge_atTop T)

def H (t : ℝ) := Real.log (1 + |t|)

lemma H_nonneg (t : ℝ) : 0 ≤ H t := Real.log_nonneg (by simp)

lemma H_high : Tendsto H high atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun t => le_add_of_nonneg_left
    (a := |t|) zero_le_one) tendsto_comap)

/-- On either end of the vertical line the logarithm is within bounded
distance of the indicated multiple of log(1+|t|). -/
def Rate (g : ℝ → ℝ) (d : ℝ) := ∃ C : ℝ, ∀ᶠ t in high, |g t - d * H t| ≤ C

namespace Rate

variable {g f : ℝ → ℝ} {d e : ℝ}

lemma const (c : ℝ) : Rate (fun _ => c) 0 :=
  ⟨|c|,.of_forall fun t => by simp⟩

lemma bounded {C : ℝ} (h : ∀ᶠ t in high, |g t| ≤ C) : Rate g 0 :=
  ⟨C,by simpa using h⟩

lemma congr (h : Rate f d) (hf : f =ᶠ[high] g) (he : d = e) : Rate g e := by
  obtain ⟨C,h⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [hf,h] with t ht hu
  rwa [← ht,← he]

lemma add (h : Rate f d) (h' : Rate g e) : Rate (fun t => f t + g t) (d+e) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,h'⟩ := h'
  refine ⟨C+D,?_⟩
  filter_upwards [h,h'] with t ht ht'
  rw [add_mul,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add ht ht')

lemma sub (h : Rate f d) (h' : Rate g e) : Rate (fun t => f t - g t) (d-e) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨D,h'⟩ := h'
  refine ⟨C+D,?_⟩
  filter_upwards [h,h'] with t ht ht'
  rw [sub_mul,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add ht ht')

lemma smul (c : ℝ) (h : Rate f d) : Rate (fun t => c * f t) (c * d) := by
  obtain ⟨C,h⟩ := h
  refine ⟨|c| * C,?_⟩
  filter_upwards [h] with t ht
  rw [mul_assoc,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

lemma unique (h : Rate f d) (h' : Rate f e) : d = e := by
  obtain ⟨C,hc⟩ := h.sub h'
  have he : Tendsto (fun t : ℝ => t) atTop high := by
    rw [high,tendsto_comap_iff]
    exact tendsto_atTop_mono (fun t => le_abs_self t) tendsto_id
  by_contra hne
  have hd := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨t,ht,hu⟩ := ((he.eventually hc).and ((H_high.comp he).eventually
    (eventually_gt_atTop (C / |d-e|)))).exists
  change |f t - f t - (d-e) * H t| ≤ C at ht
  rw [sub_self,zero_sub,abs_neg,abs_mul,abs_of_nonneg (H_nonneg _)] at ht
  exact (not_lt_of_ge ht) ((div_lt_iff₀' hd).mp hu)

lemma affine {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Rate (fun t => H (a*t+b)) 1 := by
  let K := 1+a+(1+|b|)/a+|b|
  have hk : 1 ≤ K := by
    unfold K
    linarith [div_nonneg (by positivity : 0 ≤ 1 + |b|) ha.le,abs_nonneg b]
  have hu : 0 < K := by linarith
  refine ⟨Real.log K,.of_forall fun t => ?_⟩
  change |H (a*t+b) - 1*H t| ≤ _
  unfold H
  rw [one_mul,abs_le]
  have h₁ := abs_add_le (a*t) b
  have h₂ := abs_sub (a*t+b) b
  rw [add_sub_cancel_right,abs_mul,abs_of_pos ha] at h₂
  rw [abs_mul,abs_of_pos ha] at h₁
  constructor
  · rw [neg_le_sub_iff_le_add,add_comm _ (Real.log K), ← Real.log_mul hu.ne' (by positivity)]
    apply Real.log_le_log (by positivity)
    have h₀ : (1+|b|)/a ≤ K := by unfold K;linarith [abs_nonneg b]
    have hm : |t| ≤ K * (1+|a*t+b|) - 1 := by
      have h₃ : |t| ≤ (1+|b|)/a * |a*t+b| + |b|/a := by
        rw [div_mul_eq_mul_div,← add_div, le_div_iff₀ ha]
        nlinarith [mul_nonneg (abs_nonneg b) (abs_nonneg (a*t+b))]
      have h₄ : 1+|b|/a ≤ K := by unfold K; rw [add_div]; linarith [one_div_pos.mpr ha,abs_nonneg b]
      linarith [mul_le_mul_of_nonneg_right h₀ (abs_nonneg (a*t+b))]
    linarith
  · rw [sub_le_iff_le_add,← Real.log_mul hu.ne' (by positivity)]
    apply Real.log_le_log (by positivity)
    have h₀ : 1+a+|b| ≤ K := by unfold K; linarith [div_nonneg (by positivity : 0 ≤ 1+|b|) ha.le]
    nlinarith [abs_nonneg t,abs_nonneg b,mul_nonneg (abs_nonneg b) (abs_nonneg t)]

end Rate

end TruthMines.Results.TwistDivisors.Selberg
