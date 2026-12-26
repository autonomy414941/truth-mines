module

public import TruthMines.Results.TorusShaping.Peaks
public import TruthMines.Results.TorusShaping.Cells

/-!
# Near-root rounding in one coordinate

One prime is fixed in advance. A nearby root supplies the fine scale 1/m.
The entire regular polygon supplies the coarser scale 1/q around the
direction of alignment. The norm loss is proportional to their product.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TorusShaping

open Finset Complex

open scoped ComplexConjugate

private lemma cell_close {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (a : ℕ) :
    ‖pt (2*m) (cell m p a) - pt p a‖ ≤ 4 / (m:ℝ) := by
  have hlo : (p:ℝ) * cell m p a ≤ 2 * m * (a:ℝ) := by
    exact_mod_cast (show p * cell m p a ≤ 2*m*a from Nat.mul_div_le _ _)
  have hhi : 2 * m * (a:ℝ) < (p:ℝ) * ((cell m p a : ℝ) + 1) := by
    exact_mod_cast (show 2*m*a < p * (cell m p a + 1) from Nat.lt_mul_div_succ _ hp)
  rw [norm_sub_rev, pt_wave, pt_wave]
  refine (wave_lip _ _).trans ?_
  push_cast
  rw [abs_of_nonneg (sub_nonneg.mpr (by field_simp; linarith))]
  field_simp
  linarith

/-- Choose the prime before any of the affine forms are given. -/
lemma selected_prime {q : ℕ} (hq : 0 < q) (hh : 0 < (primes q).card)
    {z : ℂ} (hz : selected (q * (primes q).card) (marks q) z) :
    ∃ p ∈ primes q, ∃ a : ℕ, ‖z - pt p a‖ ≤ 132 / (q * ((primes q).card:ℝ)) := by
  obtain ⟨j,hj,hd⟩ := hz
  obtain ⟨⟨p,a⟩,hv,rfl⟩ := mem_image.mp hj
  have hp := (mem_product.mp hv).1
  refine ⟨p,hp,a,(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hd (cell_close (Nat.mul_pos hq hh) (mem_primes.mp hp).2.2.pos a)).trans ?_)⟩
  push_cast
  rw [← add_div]
  norm_num

lemma phase (c : ℂ) : ∃ v : ℂ, ‖v‖ = 1 ∧ (‖c‖ : ℂ) * v = c :=
  ⟨exp ((c.arg : ℂ) * I), norm_exp_ofReal_mul_I _, norm_mul_exp_arg_mul_I _⟩

lemma alignment (a b : ℂ) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ x : ℂ, ‖x‖ = 1 →
      ‖a + b*x‖^2 = (‖a‖ + ‖b‖)^2 - ‖a‖*‖b‖*‖v - x‖^2 := by
  obtain ⟨v,hv,he⟩ := phase (a * conj b)
  rw [norm_mul, norm_conj] at he
  refine ⟨v,hv,?_⟩
  intro x hx
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    norm_mul, hx, mul_one, map_mul, ← mul_assoc, ← he, mul_assoc, Complex.mul_re,
    ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.sq_norm (v - x), Complex.normSq_sub,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hv, hx]
  ring

private lemma angular_loss {Q M d e : ℝ} (hQ : 16 ≤ Q) (hM : 132*Q ≤ M)
    (hd : 0 ≤ d) (he : 0 ≤ e) (h₁ : d ≤ 8/Q) (h₂ : e ≤ d + 132/M) :
    e^2 ≤ 1 ∧ e^2 - d^2 ≤ 10000 / (Q*M) := by
  have hq : 0 < Q := by linarith
  have hm : 0 < M := by linarith
  have h : 132/M ≤ 1/Q := by rw [div_le_div_iff₀ hm hq]; linarith
  have he' : e ≤ 9/Q := h₂.trans ((add_le_add h₁ h).trans_eq (by rw [← add_div]; norm_num))
  have hsum : e + d ≤ 17/Q := (add_le_add he' h₁).trans_eq (by rw [← add_div]; norm_num)
  constructor
  · have he₁ : e ≤ 1 := he'.trans (by rw [div_le_iff₀ hq]; linarith)
    nlinarith
  · calc
      _ = (e-d)*(e+d) := by ring
      _ ≤ (132/M)*(17/Q) :=
        mul_le_mul (by linarith) hsum (by linarith) (by positivity)
      _ ≤ _ := by field_simp; norm_num

/-- Rounding one coordinate. The root order p and nearby root index i
are fixed for all forms. The output index can depend on the form. -/
theorem round_one {q p i : ℕ} {m : ℝ} (hq : 16 ≤ q) (hp : q < p)
    (hm : 132 * (q:ℝ) ≤ m) {z : ℂ} (hz : ‖z‖ = 1)
    (hi : ‖z - pt p i‖ ≤ 132/m) (a b : ℂ) :
    ∃ j : ℕ, ‖a + b*z‖ ≤ (1 + 10000 / ((q:ℝ)*m)) * ‖a + b*pt p j‖ := by
  have hq' : (16:ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (q:ℝ) < p := by exact_mod_cast hp
  have hQ : (0:ℝ) < q := by linarith
  have hM : 0 < m := by linarith
  let D := 10000 / ((q:ℝ)*m)
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨v,hv,he⟩ := alignment a b
  obtain ⟨j,hj⟩ := near_pt (p := p) (by omega) hv
  by_cases hc : ‖v - pt p j‖ ≤ ‖v - z‖
  · refine ⟨j, le_trans ?_ (le_mul_of_one_le_left (norm_nonneg _) (by linarith : 1 ≤ 1+D))⟩
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [he z hz, he _ (norm_pt _ _)]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hc 2) (by positivity)) _
  have hdist : ‖v - z‖ ≤ 8 / (q:ℝ) :=
    (le_of_not_ge hc).trans (hj.trans (by gcongr))
  have htri := (norm_sub_le_norm_sub_add_norm_sub v z (pt p i)).trans (add_le_add le_rfl hi)
  obtain ⟨he₁,he₂⟩ := angular_loss hq' hm (norm_nonneg _) (norm_nonneg _) hdist htri
  have hab : 0 ≤ ‖a‖ * ‖b‖ := by positivity
  have hlo : ‖a‖ * ‖b‖ ≤ ‖a + b*pt p i‖^2 := by
    rw [he _ (norm_pt _ _)]
    linarith [mul_le_mul_of_nonneg_left he₁ hab, sq_nonneg ‖a‖, sq_nonneg ‖b‖]
  refine ⟨i, le_of_sq_le_sq ?_ (by positivity)⟩
  calc
    _ ≤ ‖a + b*pt p i‖^2 + D * (‖a‖*‖b‖) := by
      rw [he z hz, he _ (norm_pt _ _)]
      unfold D
      linarith only [mul_le_mul_of_nonneg_right he₂ hab]
    _ ≤ ‖a + b*pt p i‖^2 + D * ‖a + b*pt p i‖^2 := by gcongr
    _ = (1 + D) * ‖a + b*pt p i‖^2 := by ring
    _ ≤ ((1 + D) * ‖a + b*pt p i‖)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)


end TruthMines.Results.TorusShaping

end
