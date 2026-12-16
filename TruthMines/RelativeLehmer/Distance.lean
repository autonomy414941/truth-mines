module

public import TruthMines.TotallyPadic.Local

/-!
# Powering contracts p-adic projective distances

For two integral coordinates, the divided difference of X^p agrees
with p times a unit-ball element up to an error bounded by their
distance. A common scaling gives the projective estimate.
-/

@[expose] public noncomputable section

namespace TruthMines.RelativeLehmer

open TotallyPadic Finset

variable {p : ℕ} [hp : Fact p.Prime]

def chord (x y : PadicAlgCl p) := ‖x-y‖ / (max 1 ‖x‖ * max 1 ‖y‖)

lemma chord_nonneg (x y : PadicAlgCl p) : 0 ≤ chord x y := by unfold chord; positivity

lemma chord_le (x y : PadicAlgCl p) : chord x y ≤ 1 := by
  apply div_le_one_of_le₀ _ (by positivity)
  have h := PadicAlgCl.isNonarchimedean p x (-y)
  rw [← sub_eq_add_neg, norm_neg] at h
  exact h.trans (max_le
    ((le_max_right ..).trans (le_mul_of_one_le_right (by positivity) (le_max_left ..)))
    ((le_max_right ..).trans (le_mul_of_one_le_left (by positivity) (le_max_left ..))))

private lemma bound_sum {ι : Type*} (s : Finset ι) (f : ι → PadicAlgCl p)
    {B : ℝ} (hb : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  rcases s.eq_empty_or_nonempty with h|h
  · simpa only [h,sum_empty,norm_zero] using hb
  · exact ((PadicAlgCl.isNonarchimedean p).apply_sum_le_sup h).trans (sup'_le _ _ hf)

private lemma lipschitz {x y : PadicAlgCl p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x^n - y^n‖ ≤ ‖x-y‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  apply bound_sum _ _ zero_le_one
  intro i _
  rw [norm_mul,norm_pow,norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hx)).trans
    (pow_le_one₀ (norm_nonneg _) hy)

private lemma integral_step {x y : PadicAlgCl p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖x^p - y^p‖ ≤ ‖x-y‖ * max (1/(p:ℝ)) ‖x-y‖ := by
  let S := ∑ i ∈ range p, x^i*y^(p-1-i)
  have h : ‖S - p*y^(p-1)‖ ≤ ‖x-y‖ := by
    have hc : ∑ _i ∈ range p, y^(p-1) = p*y^(p-1) := by
      rw [sum_const,card_range,nsmul_eq_mul]
    unfold S
    rw [← hc,← sum_sub_distrib]
    apply bound_sum _ _ (norm_nonneg _)
    intro i hi
    have hi' := mem_range.mp hi
    have he : x^i*y^(p-1-i) - y^(p-1) = (x^i-y^i)*y^(p-1-i) := by
      rw [sub_mul,← pow_add,show i+(p-1-i)=p-1 by omega]
    rw [he,norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy)).trans
      (lipschitz hx hy i)
  have H := PadicAlgCl.isNonarchimedean p ((p:PadicAlgCl p)*y^(p-1)) (S - p*y^(p-1))
  rw [add_sub_cancel, norm_mul,norm_prime,norm_pow] at H
  rw [← geom_sum₂_mul,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (H.trans (max_le_max
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hy)) h)) (norm_nonneg _)

private lemma normalize (x : PadicAlgCl p) : ∃ t : PadicAlgCl p, ‖t‖ = max 1 ‖x‖ := by
  rcases le_total ‖x‖ 1 with h|h
  · exact ⟨1,by rw [max_eq_left h,norm_one]⟩
  · exact ⟨x,(max_eq_right h).symm⟩

private lemma max_power (x : PadicAlgCl p) (n : ℕ) : max 1 ‖x^n‖ = max 1 ‖x‖ ^ n := by
  rw [norm_pow]
  rcases le_total ‖x‖ 1 with h|h
  · rw [max_eq_left h, max_eq_left (pow_le_one₀ (norm_nonneg _) h),one_pow]
  · rw [max_eq_right h,max_eq_right (one_le_pow₀ h)]

theorem chord_step (x y : PadicAlgCl p) :
    chord (x^p) (y^p) ≤ chord x y * max (1/(p:ℝ)) (chord x y) := by
  obtain ⟨a,ha⟩ := normalize x
  obtain ⟨b,hb⟩ := normalize y
  have hn : ‖a*b‖ = max 1 ‖x‖ * max 1 ‖y‖ := by rw [norm_mul,ha,hb]
  have hx : ‖x/(a*b)‖ ≤ 1 := by
    rw [norm_div,hn]
    apply div_le_one_of_le₀ _ (by positivity)
    exact (le_max_right ..).trans (le_mul_of_one_le_right (by positivity) (le_max_left ..))
  have hy : ‖y/(a*b)‖ ≤ 1 := by
    rw [norm_div,hn]
    apply div_le_one_of_le₀ _ (by positivity)
    exact (le_max_right ..).trans (le_mul_of_one_le_left (by positivity) (le_max_left ..))
  have H := integral_step hx hy
  rw [div_pow,div_pow,← sub_div,← sub_div,norm_div,norm_div,norm_pow,hn,mul_pow] at H
  unfold chord
  rw [max_power,max_power]
  exact H

end TruthMines.RelativeLehmer
