import TruthMines.SquarefulTriples.RectangleMass
import TruthMines.SquarefulTriples.OffAxisVariation

/-!
# Discreteness of the represented counts

When the expected mass is positive but at most one half, the distance
to any nonnegative integer is at least the mass itself. In particular
this argument does not require the absence of represented triples.
-/

open Filter Finset Real

noncomputable section

namespace SquarefulTriples.Rectangles

variable {b : Box} {j : Colour} {X σ : ℝ}

lemma integer_gap {a : ℝ} (ha : a ≤ 1/2) (n : ℕ) : a ≤ |(n:ℝ)-a| := by
  by_cases hn : n = 0
  · simpa [hn] using le_abs_self a
  have ht : (1:ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  exact le_trans (by linarith : a ≤ (n:ℝ)-a) (le_abs_self _)

lemma PrimeBox.gap (h : PrimeBox b) (hx : 0 < X)
    (hu : b.1 ∈ pairs (Gap.block X)) (hv : b.2 ∈ pairs (Gap.block (2*X)))
    (hm : Mono colour j b) :
    1/(262144*π) ≤ h.form.coefficient * √(X^12) ∧ h.form.coefficient * √(X^12) ≤ 1/2 := by
  obtain ⟨hl,hr⟩ := h.mass hm
  obtain ⟨ha,hb⟩ := h.size hx hu hv
  have he (r : ℝ) : √((r^4)^3) = r^6 := by
    rw [← pow_mul,show (4:ℕ)*3 = 6*2 by decide,pow_mul,sqrt_sq (by positivity)]
  have hs : √(X^12) = X^6 := by rw [← he,← pow_mul]
  have hw := h.form.weight_pos
  have h₀ : 0 ≤ h.form.coefficient :=
    nonneg_of_mul_nonneg_left (zero_le_one.trans hl) (by positivity)
  have hc : 64*X^6 ≤ √((h.form.weight:ℝ)^3) := by
    apply le_trans _ (sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) ha 3))
    rw [he,mul_pow]; norm_num
  have hd : √((h.form.weight:ℝ)^3) ≤ 262144*X^6 := by
    apply le_trans (sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) hb 3))
    rw [he,mul_pow]; norm_num
  rw [hs]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    exact hl.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd pi_pos.le)
      h₀).trans_eq (by ring))
  · have hh : h.form.coefficient*(1*(64*X^6)) ≤ 16 := by
      exact le_trans (by gcongr; linarith [Real.pi_gt_three]) hr
    linarith

lemma PrimeBox.off (h : PrimeBox b) : h.form.OffAxis :=
  ⟨fun ht => h.hi.large.ne' ht.1,fun ht => h.lo.large.ne' ht.1⟩

lemma PrimeBox.error_lower (h : PrimeBox b) (hx : 0 < X) (hσ : 0 ≤ σ)
    (hu : b.1 ∈ pairs (Gap.block X)) (hv : b.2 ∈ pairs (Gap.block (2*X)))
    (hm : Mono colour j b) :
    (X^4)^σ * (1/(262144*π)) ≤ error σ (X^12) h.form := by
  obtain ⟨hl,hr⟩ := h.gap hx hu hv hm
  have hw : X^4 ≤ (h.form.weight : ℝ) :=
    (pow_le_pow_left₀ hx.le (show X ≤ 2*X by linarith) 4).trans (h.size hx hu hv).1
  exact mul_le_mul (rpow_le_rpow (by positivity) hw hσ)
    (hl.trans (integer_gap hr _)) (by positivity) (by positivity)

end SquarefulTriples.Rectangles
