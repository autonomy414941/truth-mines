module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Results.CuspidalDensity.Inverse

/-! # Regrouping by integral size for Mellin inversion -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (cutoff band cutoff_vanish poly smoothIntegrand smooth_right)

open Finset Complex
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open MeasureTheory

variable {q : Scale} {u v : ℕ → ℂ} {w : Mode → ℝ} {s f : ℂ}

def grouped (q : Scale) (a : Mode → ℂ) (n : ℕ) : ℂ :=
  ∑' b : q.size ⁻¹' {n}, a b

@[simp] theorem grouped_zero (q : Scale) (a : Mode → ℂ) : grouped q a 0 = 0 := by
  have h (b : q.size ⁻¹' {0}) : a b = 0 :=
    ((q.size_pos b.val).ne' (show q.size b.val = 0 from b.property)).elim
  simp [grouped,h]

theorem grouped_sum {a : Mode → ℂ} {V : ℕ → ℂ}
    (h : HasSum (fun b => a b * V (q.size b)) f) :
    HasSum (fun n => grouped q a n * V n) f := by
  have he (n : ℕ) :
      (∑' b : q.size ⁻¹' {n}, a b * V (q.size b)) = grouped q a n * V n := by
    rw [grouped, ← tsum_mul_right]
    refine tsum_congr fun b => ?_
    rw [show q.size b.val = n from b.property]
  exact (funext he) ▸ (h.tsum_fiberwise q.size)

/-- Values of the smoothed sums on a common set of modes. -/
def mpoly (q : Scale) (a : Mode → ℂ) (Y : ℝ) (V : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑ b ∈ q.box Y, a b * (q.size b : ℂ) ^ (-s) * V (q.size b)

theorem mpoly_band (q : Scale) (a : Mode → ℂ) (X Y : ℝ) (k : ℕ) (s : ℂ) :
    mpoly q a Y (band k X Y) s =
    mpoly q a Y (cutoff k Y) s - mpoly q a Y (cutoff k X) s := by
  simp only [mpoly, band, ofReal_sub, mul_sub, sum_sub_distrib]

def coeff (u v : ℕ → ℂ) (w : Mode → ℝ) (a : Mode) : ℂ :=
  w a * (mass a * (monomial u a * conj (monomial v a)))

theorem coeff_term (q : Scale) (u v : ℕ → ℂ) (w : Mode → ℝ) (s : ℂ) (a : Mode) :
    coeff u v w a * (q.size a : ℂ) ^ (-s) = (w a : ℂ) * pairTerm q u v s a := by
  rw [coeff, mul_assoc, pairTerm]

theorem grouped_L {a : Mode → ℂ}
    (hf : HasSum (fun b => a b * (q.size b : ℂ) ^ (-s)) f) :
    LSeriesHasSum (grouped q a) s f := by
  have he (n : ℕ) : LSeries.term (grouped q a) s n = grouped q a n * (n : ℂ) ^ (-s) := by
    rw [LSeries.term_def₀ (grouped_zero q a)]
  unfold LSeriesHasSum
  rw [funext he]
  exact grouped_sum (V := fun n => (n : ℂ) ^ (-s)) hf

theorem mpoly_eq {a : Mode → ℂ} {Y : ℝ} {V : ℕ → ℝ} {N : ℕ} (hN : Y ≤ N)
    (hv : ∀ n : ℕ, Y ≤ n → V n = 0) :
    mpoly q a Y V s = poly (grouped q a) N V s := by
  let W := fun n : ℕ => (n : ℂ) ^ (-s) * V n
  have h1 : HasSum (fun b => a b * W (q.size b)) (mpoly q a Y V s) := by
    unfold mpoly
    simp_rw [mul_assoc]
    apply hasSum_sum_of_ne_finset_zero
    intro b hb
    rw [q.mem_box, not_le] at hb
    simp [W, hv _ hb.le]
  have h2 : HasSum (fun n => grouped q a n * W n) (poly (grouped q a) N V s) := by
    unfold poly
    simp_rw [mul_assoc]
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn'
    · simp
    have hlt : N < n := lt_of_not_ge fun h => hn (mem_Icc.mpr ⟨by omega, h⟩)
    simp [W, hv _ (hN.trans (by exact_mod_cast hlt.le))]
  exact (grouped_sum h1).unique h2

theorem mpoly_right {a : Mode → ℂ} {F : ℂ → ℂ}
    (hf : ∀ z : ℂ, 1 < z.re → HasSum (fun b => a b * (q.size b : ℂ) ^ (-z)) (F z))
    {k : ℕ} (hk : 2 ≤ k) {X Y : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (hs : 0 ≤ s.re) :
    Integrable (fun t : ℝ => smoothIntegrand F k s X (2 + (t : ℂ) * I)) ∧
    verticalIntegral (smoothIntegrand F k s X) 2 = mpoly q a Y (cutoff k X) s := by
  rw [mpoly_eq (Nat.le_ceil Y)
    (fun n hn => cutoff_vanish (by omega : 1 ≤ k) hX (hXY.trans hn))]
  exact smooth_right (grouped_zero q a) (fun z hz => grouped_L (hf z hz)) hk hX
    (hXY.trans (Nat.le_ceil Y)) hs

theorem mpoly_inverse_short {X Y : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y) {k : ℕ} (hk : 1 ≤ k) :
    mpoly q (coeff u v (mask (cut q X))) Y (cutoff k X) s = (cutoff k X 1 : ℂ) := by
  have h0 : (0 : Mode) ∈ q.box Y := by simpa [q.unit] using hX.trans hXY
  rw [mpoly, sum_eq_single_of_mem 0 h0]
  · rw [coeff_term, mask_cut (show (0 : Mode) ∈ q.box X by simpa [q.unit] using hX), pair_zero]
    simp [q.unit]
  intro b _ hb
  by_cases hh : b ∈ q.box X
  · simp [coeff_term, mask_cut hh, hb]
  rw [q.mem_box, not_le] at hh
  rw [cutoff_vanish hk (by linarith : 0 < X) hh.le, ofReal_zero, mul_zero]

theorem short_series {F : ℂ → ℂ}
    (hf : ∀ z : ℂ, 1 < z.re → HasSum (pairTerm q u v z) (F z)) (X : ℝ)
    (z : ℂ) (hz : 1 < z.re) :
    HasSum (fun b => coeff u v (mask (cut q X)) b * (q.size b : ℂ) ^ (-z))
      (short q u v X z * F z) := by
  simp_rw [coeff_term]
  exact short_product (hf z hz) X

end TruthMines.Results.CuspidalDensity
