module

public import TruthMines.WalshGrowth.Growth

/-!
# A quadratic times logarithm-squared Bohnenblust–Hille bound
-/

@[expose] public section

noncomputable section

namespace TruthMines.WalshGrowth

open Finset Real
open scoped Classical BigOperators

variable {ι : Type*} [Fintype ι]

/-- Walsh polynomial in the coefficient convention with characters taking
values in {−1,1}. Only the values at sign vectors are used in the theorem. -/
def walsh (a : Finset ι → ℂ) (x : ι → ℝ) :=
  ∑ S, a S * ((∏ i ∈ S, x i : ℝ) : ℂ)

private theorem component {z : ℂ} {M p : ℝ} (hm : 0 < M) (hp : 0 < p) (hu : p ≤ 2) :
    (‖z‖/M)^p ≤ 4 * ((|z.re|/M)^p + (|z.im|/M)^p) := by
  let m := max (|z.re|/M) (|z.im|/M)
  have he : ‖z‖ / M ≤ 2*m := by
    refine (div_le_div_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im z) hm.le).trans ?_
    rw [add_div, two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have hm' : 0 ≤ m := by unfold m; positivity
  apply (Real.rpow_le_rpow (by positivity) he hp.le).trans
  rw [Real.mul_rpow (by norm_num) hm']
  apply mul_le_mul _ _ (by positivity) (by norm_num)
  · exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu).trans_eq
      (by rw [Real.rpow_two]; norm_num)
  · rcases max_choice (|z.re|/M) (|z.im|/M) with h|h
    · unfold m; rw [h]; exact le_add_of_nonneg_right (by positivity)
    · unfold m; rw [h]; exact le_add_of_nonneg_left (by positivity)

private theorem unit_moment {d : ℕ} (hd : 0 < d) {a : Finset ι → ℂ}
    (he : ∀ S, d < S.card → a S = 0)
    (hb : ∀ x : ι → ℝ, (∀ i, |x i| = 1) → ‖walsh a x‖ ≤ 1) :
    (∑ S, (‖a S‖ / envelope d)^pr d) ≤ 16 := by
  have hre : Bdd univ (fun S => (a S).re) 1 := by
    apply bdd_of_signs
    intro y
    simpa [walsh, Complex.re_sum, poly, -Complex.ofReal_prod] using
      (Complex.abs_re_le_norm _).trans (hb (sign ∘ y) (by simp))
  have him : Bdd univ (fun S => (a S).im) 1 := by
    apply bdd_of_signs
    intro y
    simpa [walsh, Complex.im_sum, poly, -Complex.ofReal_prod] using
      (Complex.abs_im_le_norm _).trans (hb (sign ∘ y) (by simp))
  have h1 := real_coefficients hd hre (by intro S _ hs; simp [he _ hs])
  have h2 := real_coefficients hd him (by intro S _ hs; simp [he _ hs])
  rw [powerset_univ] at h1 h2
  have hp : (0:ℝ) < d := by positivity
  apply (sum_le_sum (s := univ) (fun S => fun _ =>
    component (z := a S) (envelope_pos hd) (pr_pos hp) (pr_le_two hp))).trans
  rw [← mul_sum, sum_add_distrib]
  linarith

private theorem positive_bound {d : ℕ} (hd : 0 < d) {a : Finset ι → ℂ}
    (he : ∀ S, d < S.card → a S = 0) {M : ℝ} (hm : 0 < M)
    (hb : ∀ x : ι → ℝ, (∀ i, |x i| = 1) → ‖walsh a x‖ ≤ M) :
    (∑ S, ‖a S‖^pr d)^(pr d)⁻¹ ≤ 16 * envelope d * M := by
  let b (S : Finset ι) := a S / (M:ℂ)
  have hb' (x : ι → ℝ) (hx : ∀ i, |x i| = 1) : ‖walsh b x‖ ≤ 1 := by
    have hh : walsh b x = walsh a x / (M:ℂ) := by
      unfold walsh b
      rw [sum_div]
      exact sum_congr rfl fun _ _ => by ring
    rw [hh, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
    exact (div_le_one hm).mpr (hb _ hx)
  have hh := unit_moment hd (a := b) (by intro S hs; simp [b, he _ hs]) hb'
  have hu := envelope_pos hd
  have hp := pr_pos (show (0:ℝ) < d by positivity)
  have hl := one_le_pr (show (1:ℝ) ≤ d by exact_mod_cast hd)
  simp only [b, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm, div_div,
    Real.div_rpow (norm_nonneg _) (mul_pos hm hu).le, ← sum_div] at hh
  have ht := Real.rpow_le_rpow (by positivity) hh (inv_pos.mpr hp).le
  rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_rpow_inv (by positivity) hp.ne'] at ht
  have hh' : (16:ℝ)^(pr d)⁻¹ ≤ 16 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 16)
      (inv_le_one_of_one_le₀ hl)
  exact ((div_le_iff₀ (by positivity)).mp (ht.trans hh')).trans_eq (by ring)

/-- For every degree d ≥ 1 and every dimension, the complex Boolean
Bohnenblust–Hille constant is at most C d² (1 + log d)².
The supremum is taken over real sign inputs. -/
theorem boolean_bohnenblust_hille :
    ∃ C : ℝ, 0 < C ∧ ∀ (d n : ℕ), 0 < d →
      ∀ (a : Finset (Fin n) → ℂ), (∀ S, d < S.card → a S = 0) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ x : Fin n → ℝ, (∀ i, |x i| = 1) → ‖walsh a x‖ ≤ M) →
      (∑ S, ‖a S‖ ^ (2*(d:ℝ)/(d+1))) ^ (2*(d:ℝ)/(d+1))⁻¹ ≤
        C * (d:ℝ)^2 * (1 + log d)^2 * M := by
  refine ⟨16 * constant, mul_pos (by norm_num) constant_pos, ?_⟩
  intro d n hd a he M hm hb
  have hp := envelope_pos hd
  apply le_of_forall_pos_le_add
  intro ε hε
  let t := ε/(16*envelope d)
  have ht : 0 < t := by unfold t; positivity
  refine (positive_bound hd he (add_pos_of_nonneg_of_pos hm ht)
    (fun x hx => (hb x hx).trans (le_add_of_nonneg_right ht.le))).trans_eq ?_
  rw [mul_add, show 16 * envelope d * t = ε from mul_div_cancel₀ _ (by positivity)]
  unfold envelope width
  ring

end TruthMines.WalshGrowth
