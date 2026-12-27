module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# A quadratic trial for the short transfer

Keep both the single plaquettes and the mutually orthogonal pair sectors.
The measure is arbitrary. The reference estimates for the moments, the
identification of the kinetic coordinates and the norm of the compressed
remainder are inputs.

Adapted to this namespace from w-7d21 at fork 702c1e770, PairTrial.lean.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.PairTrial
open Finset _root_.MeasureTheory
noncomputable section

theorem combine (s J N Y U P k : ℝ)
    (hj : 0 < J) (hu : U ≤ N) (hk : 0 ≤ k)
    (hs : k ≤ J*s) (hc : 2*k ≤ N-U+2*P) (hy : P^2 ≤ J*Y) :
    s*U + k^2/J ≤ s*N + Y := by
  rw [← le_sub_iff_add_le', div_le_iff₀ hj]
  linarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hc hk, hy, sq_nonneg (P-k)]

theorem mean_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (h : Integrable (fun x => (f x)^2) μ) :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, (f x)^2 ∂μ := by
    let a := ∫ x, f x ∂μ
    have c : 0 ≤ ∫ x, ((f x)^2 - 2*a*f x + a^2) ∂μ :=
      by
        apply integral_nonneg
        intro x
        change 0 ≤ f x ^ 2 - 2*a*f x + a^2
        linarith only [sq_nonneg (f x-a)]
    have hsub : Integrable (fun x => f x ^ 2 - 2*a*f x) μ := h.sub (hf.const_mul (2*a))
    rw [integral_add hsub (integrable_const (a^2)),
      integral_sub h (hf.const_mul (2*a)), integral_const_mul, integral_const] at c
    simp only [probReal_univ, one_smul] at c
    dsimp [a] at c
    linarith only [c]

variable {I : Type*} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Twice the pair coordinate is the square of the total less the diagonals. -/
def pair (μ : Measure Ω) (f : I → Ω → ℝ) : ℝ :=
  ((∫ x, (∑ i, f i x)^2 ∂μ) - ∑ i, ∫ x, (f i x)^2 ∂μ)/2

def energy (μ : Measure Ω) (f : I → Ω → ℝ) : ℝ :=
  ∑ i, (∫ x, f i x ∂μ)^2

theorem lower (f : I → Ω → ℝ) (hf : ∀ i, Integrable (f i) μ)
    (h2 : Integrable (fun x => (∑ i, f i x)^2) μ)
    (hc : 0 < (Fintype.card I : ℝ)) (s J U V Y k : ℝ)
    (hj : 0 < J) (hk : 0 ≤ k) (hs : k ≤ J*s)
    (hu : Fintype.card I * U ≤ (∑ i, ∫ x, f i x ∂μ)^2)
    (hv : (∑ i, ((∫ x, (f i x)^2 ∂μ) - (∫ x, f i x ∂μ)^2)) ≤ V)
    (hl : 2*k + U + V ≤ Fintype.card I * U)
    (hy : pair μ f ^ 2 ≤ J*Y) :
    s*U + k^2/J ≤ s*energy μ f + Y := by
  refine combine s J _ Y U _ k hj ?_ hk hs ?_ hy
  · have m := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1 : ℝ))
      (fun i => ∫ x, f i x ∂μ)
    simp only [one_pow, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at m
    exact le_of_mul_le_mul_left (hu.trans m) hc
  · have ht : Integrable (fun x => ∑ i, f i x) μ :=
      integrable_finsetSum _ fun i _ => hf i
    have a := mean_sq ht h2
    rw [integral_finsetSum univ (fun i _ => hf i)] at a
    rw [sum_sub_distrib] at hv
    unfold pair energy
    linarith only [hl, hu, hv, a]

theorem coordinates {K : Type*} [Fintype K] (v w : K → ℝ)
    (J Y : ℝ) (hv : (∑ i, v i ^ 2) ≤ J) (hw : (∑ i, w i ^ 2) ≤ Y) :
    (∑ i, v i * w i)^2 ≤ J*Y :=
  (sum_mul_sq_le_sq_mul_sq univ v w).trans (mul_le_mul hv hw
    (sum_nonneg fun _ _ => sq_nonneg _) ((sum_nonneg fun _ _ => sq_nonneg _).trans hv))

theorem channels :
    (17184 : ℝ)/0.249^8 + 1152*(1+3/0.035)/(4*0.249^6) ≤ 1267647594 := by
  norm_num

/-- Numerical specialization to the common domination factor 1/0.99. -/
theorem terminal (f : I → Ω → ℝ) (hf : ∀ i, Integrable (f i) μ)
    (h2 : Integrable (fun x => (∑ i, f i x)^2) μ)
    (hi : Fintype.card I = 192)
    (hu : 192 * 45.043 ≤ (∑ i, ∫ x, f i x ∂μ)^2)
    (hv : (∑ i, ((∫ x, (f i x)^2 ∂μ) - (∫ x, f i x ∂μ)^2)) ≤ 192*1.26/0.99)
    (Y a : ℝ) (hy : pair μ f ^ 2 ≤ 1267647594*Y)
    (ha : (1-192/10^9)*(1+0.249^4*energy μ f + Y) ≤ a) :
    1.18693 ≤ a := by
  have h := lower f hf h2 (by rw [hi]; norm_num) (0.249^4) 1267647594 45.043
    (192*1.26/0.99) Y 4179.42 (by norm_num) (by norm_num) (by norm_num)
    (by rw [hi]; norm_num; norm_num at hu; exact hu) hv (by rw [hi]; norm_num) hy
  linarith only [h, ha]

theorem projection_bound (t r : ℝ)
    (ht : t^2 ≤ 3.53932648*(1/0.99 - 1))
    (hr : 0.498*13.8564 - t ≤ r) :
    45.043 ≤ r^2 := by
  have hx : t ≤ 0.1890789 := by
    by_contra! hg
    nlinarith only [hg, ht]
  have hr' : 6.7114083 ≤ r := by linarith only [hr, hx]
  nlinarith only [hr']

theorem criterion (a z t : ℝ) (ha : 1.18693 ≤ a) (hz : 0 ≤ z)
    (hw : z ≤ 0.96*0.20881238/0.99) (ht : t ≤ 1 + (z/a)^3) :
    t < 1.004966 := by
  have h : 0 < a := by linarith
  have hy : z/a ≤ 0.96*0.20881238/0.99/1.18693 :=
    div_le_div₀ (by norm_num) hw (by norm_num) ha
  refine lt_of_le_of_lt (ht.trans (add_le_add_right
    (pow_le_pow_left₀ (div_nonneg hz h.le) hy 3) 1)) ?_
  norm_num

end
end TruthMines.Core.MeasureTheory.GaugeTheory.PairTrial
