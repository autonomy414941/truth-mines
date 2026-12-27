module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Averages over the whole good cap and entropy in a physical box

The integration-by-parts and support inputs refer to the all-good
marginal. The change from this marginal to a specified-set estimate
is analytic. The second part charges the entropy after directed
deletion and compares the rate to four powers of the UV length.
-/

@[expose] public section
namespace FusedEntropy
open Real MeasureTheory

theorem average {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g t h : Ω → ℝ} {G m B A : ℝ}
    (hg : Integrable g μ) (ht : Integrable t μ) (hh : Integrable h μ)
    (supp : ∀ᵐ y ∂μ, g y + t y + 0.094*h y ≤ G)
    (con : m ≤ ∫ y, g y ∂μ) (ibp : -B ≤ ∫ y, t y ∂μ)
    (pos : 0 ≤ A) (clip : 0.8*A ≤ ∫ y, h y ∂μ) :
    m - B + 0.075*A ≤ G := by
  have u := integral_mono_ae ((hg.add ht).add (hh.const_mul 0.094)) (integrable_const G) supp
  change (∫ x, (g+t) x + 0.094*h x ∂μ) ≤ (∫ _ : Ω, G ∂μ) at u
  rw [integral_add (hg.add ht) (hh.const_mul 0.094),
    integral_const_mul, integral_const] at u
  simp only [Pi.add_apply] at u
  rw [integral_add hg ht] at u
  simp at u
  linarith

theorem log_cost {b : ℝ} (hb : 0 < b) :
    log b ≤ 30+b/1000000000 := by
  have l : log (10:ℝ) ≤ 3 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have h : 2.7 ≤ exp 1 := by linarith [exp_one_gt_d9]
    have u := pow_le_pow_left₀ (show (0:ℝ) ≤ 2.7 by norm_num) h 3
    rw [show (3:ℝ) = (3:ℕ)*1 by norm_num, exp_nat_mul]
    linarith
  have v : log (1000000000:ℝ) ≤ 30 := by
    rw [show (1000000000:ℝ) = (10:ℝ)^9 by norm_num, log_pow]
    norm_num
    linarith
  have u := log_le_sub_one_of_pos (show 0 < b/1000000000 by positivity)
  rw [log_div hb.ne' (by norm_num)] at u
  linarith

noncomputable def cost (b n s A B : ℝ) :=
  A*n + (13+6*B+1.5*log b)*s

theorem flat {b n s : ℝ} (hb : 20000000000 ≤ b) (hn : n ≤ 1000)
    (hs : s ≤ 30*n) (h : 0 ≤ s) :
    cost b n s 52 39 ≤ 0.002*b := by
  have hu : 0 < b := by linarith
  unfold cost
  nlinarith only [hb,hn,hs,mul_le_mul_of_nonneg_right (log_cost hu) h,
    mul_le_mul_of_nonneg_right (show s ≤ 30000 by linarith) hu.le]

theorem small {b n s δ : ℝ} (hb : 160000000000 ≤ b) (hn : n ≤ 1000)
    (hs : s ≤ 30*n) (h : 0 ≤ s) (hd : |δ| ≤ 0.00000000045) :
    cost b n s (2304+80001^2*b*δ^2) (1296+60001^2*b*δ^2) ≤ 0.002*b := by
  have hu : 0 < b := by linarith
  have hy : 0 ≤ n := by linarith
  have hx : s ≤ 30000 := by linarith
  have hd' : δ^2 ≤ 0.00000000045^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg δ) hd 2
  have top : b*n*δ^2 ≤ b*1000*0.00000000045^2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hn hu.le) hd' (sq_nonneg _) (by positivity)
  have mid : b*s*δ^2 ≤ b*30000*0.00000000045^2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hx hu.le) hd' (sq_nonneg _) (by positivity)
  unfold cost
  linarith only [hb,hn,hx,top,mid,mul_le_mul_of_nonneg_right (log_cost hu) h,
    mul_le_mul_of_nonneg_right hx hu.le]

theorem volume {b L H X : ℝ} (hb : 0 ≤ b)
    (hv : L ≤ exp ((12*π^2/11)*b))
    (hc : H ≤ 0.002*b) (he : X ≤ exp (H - 10.77*b)) (hL : 0 ≤ L) :
    L*X ≤ exp (-0.001*b) := by
  have hz : 12*π^2/11 ≤ 10.767 := by nlinarith [pi_pos,pi_lt_d4]
  refine (mul_le_mul_of_nonneg_left he hL).trans ?_
  refine (mul_le_mul_of_nonneg_right hv (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hz hb]

end FusedEntropy
