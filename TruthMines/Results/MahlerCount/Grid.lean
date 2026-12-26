module

public import TruthMines.Core.NumberTheory.MahlerMeasure.RootFilter
public import TruthMines.Results.MahlerCount.Empirical

/-!
# Rounding the reflected roots before taking a sample
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


abbrev Digit := ℤ × ℤ
def ints (K : ℕ) := Icc (-(K:ℤ)) (K:ℤ)
def alphabet (d : ℕ) := (ints (d^4)) ×ˢ (ints (d^4))

theorem card_ints (K : ℕ) : (ints K).card = 2*K + 1 := by
  rw [ints, Int.card_Icc]
  omega

theorem mem_ints {i : ℤ} {K : ℕ} (h : |(i:ℝ)| ≤ K) : i ∈ ints K := by
  rw [ints, mem_Icc]
  exact_mod_cast abs_le.mp h

def toward (L x : ℝ) : ℤ := if 0 ≤ x then ⌊L*x⌋ else -⌊L*(-x)⌋

private theorem floor_bounds {L : ℝ} (hL : 0 < L) {x : ℝ} (hx : 0 ≤ x) :
    |(⌊L*x⌋:ℝ) / L| ≤ |x| ∧ |x - (⌊L*x⌋:ℝ) / L| ≤ 1/L := by
  have hf : 0 ≤ (⌊L*x⌋:ℝ) := by
    exact_mod_cast (Int.floor_nonneg.mpr (mul_nonneg hL.le hx))
  have hl := Int.floor_le (L*x)
  have hu := Int.lt_floor_add_one (L*x)
  have h : (⌊L*x⌋:ℝ)/L ≤ x := (div_le_iff₀ hL).mpr (by linarith)
  rw [abs_of_nonneg (div_nonneg hf hL.le), abs_of_nonneg hx, abs_of_nonneg (sub_nonneg.mpr h)]
  refine ⟨h, (le_div_iff₀ hL).mpr ?_⟩
  rw [sub_mul, div_mul_cancel₀ _ hL.ne']
  linarith

theorem toward_bounds {L : ℝ} (hL : 0 < L) (x : ℝ) :
    |(toward L x:ℝ) / L| ≤ |x| ∧ |x - (toward L x:ℝ) / L| ≤ 1/L := by
  unfold toward
  split_ifs with hx
  · exact floor_bounds hL hx
  · simpa only [Int.cast_neg, neg_div, abs_neg, neg_sub_left, sub_neg_eq_add, add_comm]
      using floor_bounds hL (neg_nonneg.mpr (le_of_not_ge hx))

def digit (d : ℕ) (z : ℂ) : Digit := (toward ((d:ℝ)^3) z.re, toward ((d:ℝ)^3) z.im)
def point (d : ℕ) (c : Digit) : ℂ :=
  ⟨(c.1:ℝ)/(d:ℝ)^3, (c.2:ℝ)/(d:ℝ)^3⟩

theorem digit_mem {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : ‖z‖ ≤ d) :
    digit d z ∈ alphabet d := by
  have hL : 0 < (d:ℝ)^3 := by positivity
  have h : ∀ x : ℝ, |x| ≤ d → toward ((d:ℝ)^3) x ∈ ints (d^4) := by
    intro x hx
    apply mem_ints
    have hh := (toward_bounds hL x).1.trans hx
    rw [abs_div, abs_of_pos hL, div_le_iff₀ hL] at hh
    push_cast
    exact hh.trans (by ring_nf; exact le_rfl)
  exact mem_product.mpr ⟨h _ ((Complex.abs_re_le_norm z).trans hz),
    h _ ((Complex.abs_im_le_norm z).trans hz)⟩

theorem point_bounds {d : ℕ} (hd : 0 < d) (z : ℂ) :
    ‖point d (digit d z)‖ ≤ ‖z‖ ∧ ‖z - point d (digit d z)‖ ≤ 2/(d:ℝ)^3 := by
  have hL : 0 < (d:ℝ)^3 := by positivity
  obtain ⟨hr, hr'⟩ := toward_bounds hL z.re
  obtain ⟨hi, hi'⟩ := toward_bounds hL z.im
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    have hr2 := sq_le_sq.mpr hr
    have hi2 := sq_le_sq.mpr hi
    simp only [point, digit]
    nlinarith
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im]
    exact (add_le_add hr' hi').trans (by ring_nf; exact le_rfl)

private theorem power_distance (u v : ℂ) (h : ‖v‖ ≤ ‖u‖) (k : ℕ) :
    ‖u^k-v^k‖ ≤ k * ‖u-v‖ * (max 1 ‖u‖)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let M := max 1 ‖u‖
    have hm : 1 ≤ M := le_max_left ..
    have hu : ‖u‖ ≤ M := le_max_right ..
    calc
      _ = ‖(u^k-v^k)*v + u^k*(u-v)‖ := by congr 1; ring
      _ ≤ ‖u^k-v^k‖ * ‖v‖ + ‖u‖^k * ‖u-v‖ := by
        simpa [norm_mul, norm_pow] using norm_add_le ((u^k-v^k)*v) (u^k*(u-v))
      _ ≤ (k * ‖u-v‖ * M^k)*M + M^(k+1) * ‖u-v‖ := by
        have hh : ‖u‖^k ≤ M^(k+1) :=
          (pow_le_pow_left₀ (norm_nonneg _) hu k).trans (pow_le_pow_right₀ hm (by omega))
        have hv := h.trans hu
        have hm0 : 0 ≤ M := zero_le_one.trans hm
        gcongr
      _ = _ := by dsimp [M]; push_cast; ring

theorem grid_error {d S : ℕ} (hd : 0 < d) (hs : S ≤ d)
    (u : Fin d → ℂ) (hu : ∀ i k, k ≤ d → ‖u i‖ ^ k ≤ S) :
    energy d (powers u - powers (fun i => point d (digit d (u i)))) ≤
      ((d:ℝ)+1) * 2^2 := by
  apply norm_each
  intro k hk
  unfold powers
  rw [← sum_sub_distrib, map_sum]
  have h : ∀ i, ‖coeff k (moment (u i) - moment (point d (digit d (u i))))‖ ≤ 2/(d:ℝ) := by
    intro i
    rw [map_sub, coeff_moment, coeff_moment]
    split_ifs with h
    · simp; positivity
    obtain ⟨h1,h2⟩ := point_bounds hd (u i)
    have h4 : (max 1 ‖u i‖)^k ≤ (d:ℝ) := by
      rcases le_total 1 ‖u i‖ with hi|hi
      · rw [max_eq_right hi]; exact (hu i k hk).trans (by exact_mod_cast hs)
      rw [max_eq_left hi, one_pow]; exact_mod_cast hd
    apply (power_distance _ _ h1 _).trans
    calc
      _ ≤ (d:ℝ) * (2/(d:ℝ)^3) * d := by gcongr
      _ = _ := by field_simp
  refine (norm_sum_le _ _).trans ?_
  have hd' : (d:ℝ) ≠ 0 := by positivity
  simpa [nsmul_eq_mul, mul_div_cancel₀ _ hd'] using
    sum_le_card_nsmul univ _ (2/(d:ℝ)) (fun i _ => h i)

end TruthMines.Results.MahlerCount
