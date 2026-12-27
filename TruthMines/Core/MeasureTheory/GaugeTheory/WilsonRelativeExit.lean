module

public import TruthMines.Core.MeasureTheory.GaugeTheory.MidbandAffinity
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBallBridge

/-!
# Relative sewing tests with a one-sided error budget

For the upper bound on reciprocal purity the relative covariance
need only be bounded from above on the two short sheets and from
below on the long sheet. Each direction takes just one distance on
the separator. Alternatively one may compare the law of the short
sheets with any normalized sheet-invariant density on the separator.
The normalization is never bounded from below by a numerical constant.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonRelativeExit

open _root_.MeasureTheory MidbandAffinity WilsonSlabExit

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {p q r s : X → ℝ} {a b δ : ℝ} {P : Pair}

/-- For a relative upper bound, take a = E(FG), b = EF EG,
p the base, q the joint tilt, r and s the single tilts.
For a relative lower bound exchange the two diagonals. -/
theorem direction (hp : Law μ p) (hq : Law μ q) (hr : Law μ r) (hs : Law μ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ᵐ x ∂μ, a * (p x * q x) = b * (r x * s x))
    (hδ : δ < 1) (ht : tv μ p q ≤ δ) :
    a * (1-δ)^2 ≤ b := by
  have hw := comparison hp hq hr hs ha hb h
  have hf := (mul_le_mul_of_nonneg_left (sub_le_sub_left ht 1) (Real.sqrt_nonneg a)).trans hw
  have he := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg a) (sub_nonneg.mpr hδ.le))
    (Real.sqrt_nonneg b)).mpr hf
  rwa [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb] at he

/-- r is the mass of one long sheet divided by that of two short
sheets. The same three overlaps can be arbitrarily rare. -/
theorem match_lower {r u v t u' v' t' f g : ℝ}
    (hr : 0 < r) (hu' : 0 < u') (hv' : 0 < v')
    (hu : r*u' = u) (hv : r*v' = v) (ht : r*t' = t)
    (hf : 0 ≤ f) (ha : t*f ≤ u*v) (hb : (u'*v')*g ≤ t') : f*g ≤ r := by
  rw [← ht, ← hu, ← hv] at ha
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hr.le) hf
  apply le_of_mul_le_mul_right _ (show 0 < r*u'*v' by positivity)
  linarith only [hm, ha]

theorem matched {u v t u' v' t' x y : ℝ}
    (hu' : 0 < u') (hv' : 0 < v')
    (hu : P.big / P.small^2 * u' = u) (hv : P.big / P.small^2 * v' = v)
    (ht : P.big / P.small^2 * t' = t)
    (ha : t*(1-x)^2 ≤ u*v) (hb : (u'*v')*(1-y)^2 ≤ t')
    (hx : x ≤ 0.004) (hy : y ≤ 0.004) :
    P.excess < 0.0162 := by
  have hp := pow_pos P.s 2
  have hh := match_lower (div_pos P.b hp) hu' hv' hu hv ht (sq_nonneg _) ha hb
  have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.996)
    (by linarith only [hx] : 0.996 ≤ 1-x) 2
  have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.996)
    (by linarith only [hy] : 0.996 ≤ 1-y) 2
  have h3 := (le_div_iff₀ hp).mp
    ((mul_le_mul h1 h2 (by norm_num) (sq_nonneg _)).trans hh)
  have hr : P.small^2 / P.big < 1.0162 := by
    apply (div_lt_iff₀ P.b).mpr
    linarith only [h3,hp]
  exact lt_of_le_of_lt (Real.log_le_sub_one_of_pos (div_pos hp P.b)) (by linarith only [hr])

/-- A sheet-invariant comparison law can be the joint tilt by the
two matched gate insertions. Only one TV is needed and only on
the separator. No product ansatz for that law is required. -/
theorem invariant {σ : X ≃ᵐ X} (hσ : MeasurePreserving σ μ μ)
    (hp : Law μ p) (hq : Law μ q) (hr : Law μ r) (hs : Law μ s)
    (hf : q ∘ σ = q)
    (h : ∀ᵐ x ∂μ, (P.small^2)^2 * (p x * p (σ x)) = P.big^2 * (r x * s x))
    (ht : tv μ p q ≤ δ) :
    P.small^2 * (1-2*δ) ≤ P.big := by
  apply MidbandAffinity.ratio hp (hp.relabel hσ) hr hs (sq_nonneg _) P.b.le h
  have hu : tv μ q (p ∘ σ) = tv μ p q := by
    conv => lhs; rw [← hf]
    unfold tv
    simp only [Function.comp_apply, abs_sub_comm (q _) (p _)]
    rw [hσ.integral_comp' (fun x => |p x - q x|)]
  exact (tv_triangle hp hq (hp.relabel hσ)).trans (by linarith only [ht,hu])

theorem budget (h : P.small^2 * (1-2*δ) ≤ P.big) (hd : δ ≤ 0.0085) :
    P.excess < 0.0173 := by
  have hp := pow_pos P.s 2
  have hr : P.small^2 / P.big < 1.0173 := by
    apply (div_lt_iff₀ P.b).mpr
    linarith only [h, hp, mul_le_mul_of_nonneg_left hd hp.le]
  exact lt_of_le_of_lt (Real.log_le_sub_one_of_pos (div_pos hp P.b)) (by linarith only [hr])

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonRelativeExit
