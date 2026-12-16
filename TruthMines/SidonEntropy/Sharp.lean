module

public import TruthMines.SidonEntropy.Threshold

/-!
# The exact set of positive orders for universal uniform optimality
-/

@[expose] public section

noncomputable section

namespace TruthMines.SidonEntropy

open Finset Function Real
open scoped Classical

private def digit (b : Bool) : ℤ := if b then 1 else 0

private theorem digit_sidon : Sidon digit := by
  intro i j k l
  cases i <;> cases j <;> cases k <;> cases l <;> norm_num [digit]

private def bias (t : ℝ) (b : Bool) := if b then (1+t)/2 else (1-t)/2

private theorem bias_mem {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) : bias t ∈ simplex Bool := by
  constructor
  · intro b
    cases b <;> simp only [bias,Bool.false_eq_true,ite_true,ite_false] <;> linarith
  · rw [Fintype.sum_bool]
    simp [bias]
    ring

private theorem eval_binary (a t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (1-a) * moment a digit (bias t) (bias t) = ((1:ℝ)/4)^a * binary a t := by
  have he := sum_scores digit_sidon (score a) (bias t) (bias t)
  have he' : (1-a) * moment a digit (bias t) (bias t) =
      total (score a) (bias t) (bias t) := by
    simpa only [moment,score,← mul_sum] using he
  rw [he',total]
  simp only [Fintype.sum_bool,cell,cross,bias,Bool.false_eq_true,Bool.true_eq_false,
    ite_true,ite_false]
  have h₁ : 0 ≤ 1+t := by linarith
  have h₂ : 0 ≤ 1-t := by linarith
  rw [show (1+t)/2*((1+t)/2) = 1/4*((1+t)^2) by ring,
      show (1-t)/2*((1-t)/2) = 1/4*((1-t)^2) by ring,
      show (1+t)/2*((1-t)/2)+(1-t)/2*((1+t)/2) = 1/4*(2*((1+t)*(1-t))) by ring,
      show (1-t)/2*((1+t)/2)+(1+t)/2*((1-t)/2) = 1/4*(2*((1+t)*(1-t))) by ring]
  rw [binary,score_mul _ (by norm_num : (0 : ℝ) ≤ 1/4) (sq_nonneg _),
    score_mul _ (by norm_num : (0 : ℝ) ≤ 1/4) (sq_nonneg _),
    score_mul _ (by norm_num : (0 : ℝ) ≤ 1/4) (mul_nonneg (by norm_num) (mul_nonneg h₁ h₂))]
  ring

/-- At every excluded order, an identical pair of biased inputs on
a two-element Sidon set gives strictly higher Rényi entropy. -/
theorem binary_witness {a : ℝ} (ha : 1 < a) (hh : 4*a-2 < (2:ℝ)^a) :
    ∃ (v : Bool → ℤ) (p : Bool → ℝ), Sidon v ∧ p ∈ simplex Bool ∧
      renyi a v (uniform Bool) (uniform Bool) < renyi a v p p := by
  obtain ⟨t,ht,hu,he⟩ := beats_binary ha hh
  have hp := bias_mem ht.le hu.le
  refine ⟨digit,bias t,digit_sidon,hp,?_⟩
  have hz : uniform Bool = bias 0 := by
    funext b
    cases b <;> norm_num [uniform,bias]
  have h := mul_lt_mul_of_pos_left he (by positivity : 0 < ((1:ℝ)/4)^a)
  rw [← eval_binary a 0 le_rfl zero_le_one,← eval_binary a t ht.le hu.le,← hz] at h
  have hn := sub_neg.mpr ha
  have hl : moment a digit (bias t) (bias t) < moment a digit (uniform Bool) (uniform Bool) :=
    (mul_lt_mul_iff_right₀ (neg_pos.mpr hn)).mp (by linarith only [h])
  rw [renyi,renyi,ite_eq_right ha.ne',ite_eq_right ha.ne']
  exact div_lt_div_of_neg_of_lt hn (log_lt_log (moment_pos _ _ hp hp) hl)

/-- Uniform optimality on every nonempty finite Sidon set, for
arbitrary independent input laws, holds exactly in the stated range. -/
theorem sharp {a : ℝ} (ha : 0 < a) :
    (∀ {I G : Type} [Fintype I] [Nonempty I] [AddCommGroup G]
      (v : I → G) (p q : I → ℝ), Sidon v → p ∈ simplex I → q ∈ simplex I →
      renyi a v p q ≤ renyi a v (uniform I) (uniform I)) ↔
      a ≤ 1 ∨ (2 : ℝ)^a ≤ 4*a-2 := by
  constructor
  · intro h
    by_contra! h'
    obtain ⟨v,p,hv,hp,he⟩ := binary_witness h'.1 h'.2
    exact he.not_ge (h v p p hv hp hp)
  · intro h _ _ _ _ _ _ _ _ hv hp hq
    exact renyi_le ⟨ha,h⟩ hv hp hq

end TruthMines.SidonEntropy
