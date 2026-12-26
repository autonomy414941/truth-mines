module

public import TruthMines.Results.BernoulliEndpoint.Orthogonal
public import TruthMines.Results.BernoulliEndpoint.Band

/-!
# A weighted Fourier estimate on a family of representatives
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BernoulliEndpoint

open Finset Real TruthMines.Results.FiniteSums
open scoped Classical

open scoped ComplexConjugate

variable {G ι : Type} [AddCommGroup G] [Fintype G]

lemma complex_cauchy {α : Type} (s : Finset α) (f g : α → ℂ) (w : α → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) :
    ‖∑ i ∈ s, f i * g i‖ ^ 2 ≤
      (∑ i ∈ s, ‖f i‖^2 / w i) * ∑ i ∈ s, w i * ‖g i‖^2 := by
  let a i := ‖f i‖ / √(w i)
  let b i := √(w i) * ‖g i‖
  have he : ‖∑ i ∈ s, f i * g i‖ ≤ ∑ i ∈ s, a i * b i := by
    refine (norm_sum_le ..).trans_eq (sum_congr rfl ?_)
    intro i hi
    rw [norm_mul, show a i * b i = _ from (mul_assoc (a i) (√(w i)) ‖g i‖).symm]
    rw [show a i * √(w i) = ‖f i‖ from div_mul_cancel₀ _ (sqrt_pos.mpr (hw i hi)).ne']
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
    ((sum_mul_sq_le_sq_mul_sq s a b).trans_eq ?_)
  congr 1
  · exact sum_congr rfl fun i hi ↦ by
      unfold a; rw [div_pow, sq_sqrt (hw i hi).le]
  · exact sum_congr rfl fun i hi ↦ by
      unfold b; rw [mul_pow, sq_sqrt (hw i hi).le]

def weight (b : ι → ℝ) (T : Finset ι) := ∏ i ∈ T, (32*b i)

lemma prod_exp (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ T ∈ s.powerset, ∏ i ∈ T, f i) ≤ exp (∑ i ∈ s, f i) := by
  rw [← prod_one_add, exp_sum]
  exact prod_le_prod₀ (fun i _ ↦ add_nonneg one_pos.le (hf i)) fun i _ ↦ by
    linarith [add_one_le_exp (f i)]

omit [Fintype G] in
lemma delta_square (χ : ι → AddChar G ℂ) (b : ι → ℝ) (x : G) (T : Finset ι) :
    ‖deltaProd χ x T‖^2 / weight b T = ∏ i ∈ T, loss (χ i) (b i) x := by
  unfold deltaProd weight loss
  rw [norm_prod, ← prod_pow, ← prod_div_distrib]
  exact prod_congr rfl fun i _ ↦ by
    rw [show conj (χ i x) - 1 = conj (χ i x - 1) by simp, Complex.norm_conj]
    rfl

lemma pointwise (χ : ι → AddChar G ℂ) (b : ι → ℝ) (s : Finset ι)
    (U : Finset (Finset ι)) (hs : U ⊆ s.powerset) (hb : ∀ i, 0 < b i) (x : G) :
    (U.card : ℝ)^2 * exp (-(∑ i ∈ s, loss (χ i) (b i) x)) ≤
      ∑ T ∈ s.powerset, weight b T * ‖packet χ U x T‖^2 := by
  have hw (T : Finset ι) : 0 < weight b T :=
    prod_pos fun i _ ↦ mul_pos (by norm_num) (hb i)
  have he := complex_cauchy s.powerset (deltaProd χ x) (packet χ U x)
    (weight b) (fun T _ ↦ hw T)
  rw [expansion χ s U hs, Complex.norm_natCast] at he
  simp only [delta_square] at he
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_comm _ (exp _)]
  have hl (i) : 0 ≤ loss (χ i) (b i) x :=
    div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hb i).le)
  exact he.trans (mul_le_mul_of_nonneg_right (prod_exp s _ hl)
    (sum_nonneg fun T _ ↦ mul_nonneg (hw T).le (sq_nonneg _)))

lemma packet_sum (χ : ι → AddChar G ℂ) (U : Finset (Finset ι))
    (hi : Set.InjOn (label χ) U) (T : Finset ι) :
    ∑ x, ‖packet χ U x T‖^2 ≤ (Fintype.card G : ℝ) * U.card := by
  let V := U.filter fun A ↦ T ⊆ A
  have hv : V ⊆ U := filter_subset ..
  unfold packet
  rw [distinct_moment V (label χ) (hi.mono hv)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hv)) (by positivity)

end TruthMines.Results.BernoulliEndpoint
