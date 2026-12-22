module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Upper comparison of two coupled energy observables

Only the actual energies need exponential control. The Gaussian product
is integrated without truncation. This avoids an independence assumption
between the coupling errors and the Gaussian fields.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

private theorem product_error {x y a b d e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) (hu : x ≤ a + d) (hv : y ≤ b + e) :
    x * y ≤ a * b + (d * y + e * x) := by
  rcases le_total a x with h | h
  · nlinarith [mul_le_mul_of_nonneg_right hu hy, mul_le_mul_of_nonneg_left hv ha,
      mul_le_mul_of_nonneg_left h he]
  · nlinarith [mul_le_mul_of_nonneg_left hv hx, mul_le_mul_of_nonneg_right h hb, mul_nonneg hd hy]

private theorem cut_product {x y a b d e s K M : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hxm : x ≤ M) (hym : y ≤ M)
    (hu : x ≤ (1 + s) * a + d) (hv : y ≤ (1 + s) * b + e) :
    x * y ≤ (1 + s) ^ 2 * (a * b) + K * (d + e) +
      (M ^ 2 * Real.exp (-K)) * (Real.exp x + Real.exp y) := by
  by_cases h : x ≤ K ∧ y ≤ K
  · apply le_add_of_le_of_nonneg _ (by positivity)
    have hp := product_error hx hy (by positivity) (by positivity) hd he hu hv
    linarith only [hp, mul_le_mul_of_nonneg_left h.1 he, mul_le_mul_of_nonneg_left h.2 hd]
  · have htail : Real.exp K ≤ Real.exp x + Real.exp y := by
      rw [not_and_or] at h
      rcases h with h | h
      · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (le_of_not_ge h)) (Real.exp_pos _).le
      · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (le_of_not_ge h))
    apply le_add_of_nonneg_of_le (by positivity)
    refine (mul_le_mul hxm hym hy (hx.trans hxm)).trans ?_
    rw [← sq, mul_assoc, Real.exp_neg]
    exact le_mul_of_one_le_right (sq_nonneg _) ((one_le_inv_mul₀ (Real.exp_pos _)).mpr htail)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem mean_lower {X G d : Ω → ℝ} {s D : ℝ} (hX : Integrable X P)
    (hG : Integrable G P) (hd : Integrable d P) (h0 : 0 ≤ s) (ha : (∫ ω, G ω ∂P) ≤ D)
    (he : (∫ ω, d ω ∂P) ≤ s) (h : ∀ ω, G ω ≤ X ω + s * G ω + d ω) :
    (∫ ω, G ω ∂P) ≤ (∫ ω, X ω ∂P) + s * (D + 1) := by
  have hg := integral_mono hG ((hX.add (hG.const_mul s)).add hd) h
  erw [integral_add (hX.add (hG.const_mul s)) hd, integral_add hX (hG.const_mul s),
    integral_const_mul] at hg
  linarith only [hg, he, mul_le_mul_of_nonneg_left ha h0]

private theorem projected_mean_product {a b x y D s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hD : 0 ≤ D) (hs : 0 ≤ s) (haD : a ≤ D) (hbD : b ≤ D) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hax : a ≤ x + s * (D + 1)) (hby : b ≤ y + s * (D + 1)) :
    a * b ≤ x * y + 2 * (D + 1) ^ 2 * s := by
  have h := product_error ha hb hx hy (by positivity) (by positivity) hax hby
  have he : 0 ≤ s * (D + 1) := by positivity
  linarith only [h, mul_le_mul_of_nonneg_left (haD.trans (le_add_of_nonneg_right
    (by norm_num : (0 : ℝ) ≤ 1))) he, mul_le_mul_of_nonneg_left
      (hbD.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))) he]

/-- A coupled pair of errors in the Young bounds, with expected size at most t ≤ s,
controls the upper connected expectation. K is the energy cutoff. -/
theorem covariance_upper
    {X Y A B d e : Ω → ℝ} {s t K M H D : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (ht : t ≤ s) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hX : Integrable X P) (hY : Integrable Y P) (hXY : Integrable (fun ω => X ω * Y ω) P)
    (hA : Integrable A P) (hB : Integrable B P) (hAB : Integrable (fun ω => A ω * B ω) P)
    (hd : Integrable d P) (he : Integrable e P)
    (hmX : Integrable (fun ω => Real.exp (X ω)) P) (hmY : Integrable (fun ω => Real.exp (Y ω)) P)
    (hX₀ : ∀ ω, 0 ≤ X ω) (hY₀ : ∀ ω, 0 ≤ Y ω)
    (hA₀ : ∀ ω, 0 ≤ A ω) (hB₀ : ∀ ω, 0 ≤ B ω)
    (hd₀ : ∀ ω, 0 ≤ d ω) (he₀ : ∀ ω, 0 ≤ e ω)
    (hXM : ∀ ω, X ω ≤ M) (hYM : ∀ ω, Y ω ≤ M)
    (hXA : ∀ ω, X ω ≤ (1 + s) * A ω + d ω) (hYB : ∀ ω, Y ω ≤ (1 + s) * B ω + e ω)
    (hAX : ∀ ω, A ω ≤ X ω + s * A ω + d ω) (hBY : ∀ ω, B ω ≤ Y ω + s * B ω + e ω)
    (hAd : (∫ ω, A ω ∂P) ≤ D) (hBd : (∫ ω, B ω ∂P) ≤ D)
    (hABd : (∫ ω, A ω * B ω ∂P) ≤ (D + 1) ^ 2)
    (hds : (∫ ω, d ω ∂P) ≤ t) (hes : (∫ ω, e ω ∂P) ≤ t)
    (hHX : (∫ ω, Real.exp (X ω) ∂P) ≤ H) (hHY : (∫ ω, Real.exp (Y ω) ∂P) ≤ H) :
    (∫ ω, X ω * Y ω ∂P) - (∫ ω, X ω ∂P) * (∫ ω, Y ω ∂P) ≤
      (∫ ω, A ω * B ω ∂P) - (∫ ω, A ω ∂P) * (∫ ω, B ω ∂P) +
        5 * (D + 1) ^ 2 * s + 2 * K * t + M ^ 2 * Real.exp (-K) * (2 * H) := by
  have hmean := projected_mean_product (integral_nonneg hA₀) (integral_nonneg hB₀)
    hD hs hAd hBd (integral_nonneg hX₀) (integral_nonneg hY₀)
    (mean_lower hX hA hd hs hAd (hds.trans ht) hAX) (mean_lower hY hB he hs hBd (hes.trans ht) hBY)
  have hi := hAB.const_mul ((1 + s) ^ 2)
  have hj := (hd.add he).const_mul K
  have hl := (hmX.add hmY).const_mul (M ^ 2 * Real.exp (-K))
  have hprod := integral_mono hXY ((hi.add hj).add hl) fun ω =>
    cut_product (hX₀ ω) (hY₀ ω) (hA₀ ω) (hB₀ ω) (hd₀ ω) (he₀ ω) hs hK (hXM ω) (hYM ω)
      (hXA ω) (hYB ω)
  erw [integral_add (hi.add hj) hl, integral_add hi hj, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_add hd he, integral_add hmX hmY] at hprod
  have hcoef : 0 ≤ (1 + s) ^ 2 - 1 := by nlinarith
  have htail := mul_le_mul_of_nonneg_left (add_le_add hHX hHY)
    (show 0 ≤ M ^ 2 * Real.exp (-K) from by positivity)
  have hsmall := mul_le_mul_of_nonneg_left (add_le_add hds hes) hK
  have hrem := mul_le_mul_of_nonneg_right (show (1 + s) ^ 2 - 1 ≤ 3 * s from by nlinarith)
    (sq_nonneg (D + 1))
  linarith only [hprod, hmean, htail, hsmall, mul_le_mul_of_nonneg_left hABd hcoef, hrem]

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
