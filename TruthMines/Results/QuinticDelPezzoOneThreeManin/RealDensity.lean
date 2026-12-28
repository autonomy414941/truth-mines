module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.Results.QuinticDelPezzoOneThreeManin.Torsor

/-!
# Real Tamagawa Density, Separable Cubic Sublevel Bounds, and Bidegree-`(2, 2)` Star-Body Volumes

This module establishes the archimedean properties of Peyre's real Tamagawa density `tauInfty c`
for every non-split `(1, 3)` smooth quintic del Pezzo surface `S_c` (`NoRatRoot c`):

1. **Separable cubic sublevel measure bound (`measure_realCubic_sublevel_le`)**:
   Using the explicit integer Bézout-resultant identity
   `P_c(u) f_c(u, 1) + Q_c(u) f'_c(u, 1) = discCubic c ≠ 0` and monotonicity of `f'_c(u, 1)` on
   `(-∞, -a₁ / 3]` and `[-a₁ / 3, ∞)`, `volume {u ∈ [-M, M] | |f_c(u, 1)| ≤ ε} ≤ C · ε`, giving
   local integrability of `|f_c(u, 1)| ^ (-θ)` for every `0 < θ < 1` as well as quantitative
   archimedean cusp control.
2. **Integrability, bidegree-`(2, 2)` Möbius bridge, and strict positivity (`integrable_pairKernel`,
   `integral_pairKernel_eq_tauInfty`, `tauInfty_pos`)**:
   The affine bidegree-`(2, 2)` kernel
   `pairKernel c u u' = (max (|u' - u| max |u| 1) |u' u² + a₁ u² + a₂ u + a₃| · max |u'| 1)⁻¹`
   is integrable on `ℝ × ℝ`, and for every `u` with `f_c(u, 1) ≠ 0` (hence a.e. `u ∈ ℝ`) the 1D
   Möbius substitution `u₂ = u² + f_c(u, 1) / (u' - u)` equates `∫ u', pairKernel c u u'` to
   `∫ u₂, tauIntegrand c (u, u₂)`, proving `∫ (u, u'), pairKernel c u u' = tauInfty c > 0` (and
   identically in the opposite Fubini order for Chamber 2).
3. **2D fiber star-body volumes (`volume_fiberStarOne`, `volume_fiberStarTwo`)**:
   Whenever `R ≥ 0` and `f_c(u, 1) ≠ 0` (`realCubic c u 1 ≠ 0`), the shear substitution
   `(η₀, η₁) = (η₁ u', η₁)` (`dη₀ dη₁ = |η₁| du' dη₁`) gives Lebesgue measure
   `volume (fiberStarOne c u R) = ENNReal.ofReal (R * ∫ u', pairKernel c u u')` for the Chamber-1
   star body `{η ∈ ℝ² | pairDenom c (u, 1) η ≤ R}`, and symmetrically
   `volume (fiberStarTwo c u' R) = ENNReal.ofReal (R * ∫ u, pairKernel c u u')` whenever `R ≥ 0`
   and `f_c(u', 1) ≠ 0` (`realCubic c u' 1 ≠ 0`) in Chamber 2 (at a real root of `f_c(·, 1)`, the
   corresponding fiber star body has infinite volume for `R > 0`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal Classical

@[expose] public section

noncomputable section

namespace QuinticDelPezzoOneThreeManin

/-- Real binary cubic form `f_c(u, v) = u³ + a₁ u² v + a₂ u v² + a₃ v³`. -/
def realCubic (c : CubicCoeffs) (u v : ℝ) : ℝ :=
  u ^ 3 + (c.a1 : ℝ) * u ^ 2 * v + (c.a2 : ℝ) * u * v ^ 2 + (c.a3 : ℝ) * v ^ 3

/-- Derivative `∂_u f_c(u, 1) = 3 u² + 2 a₁ u + a₂` of `f_c(u, 1)`. -/
def realCubicDeriv (c : CubicCoeffs) (u : ℝ) : ℝ :=
  3 * u ^ 2 + 2 * (c.a1 : ℝ) * u + (c.a2 : ℝ)

/-- Anticanonical real Tamagawa integrand on `ℝ × ℝ` whose integral is `tauInfty c`. -/
def tauIntegrand (c : CubicCoeffs) (u : ℝ × ℝ) : ℝ :=
  (max (1 : ℝ) (max |u.1| |u.2|) *
    max |u.2 - u.1 ^ 2|
      |u.1 * u.2 + (c.a1 : ℝ) * u.1 ^ 2 + (c.a2 : ℝ) * u.1 + (c.a3 : ℝ)|)⁻¹

lemma tauInfty_eq_integral (c : CubicCoeffs) :
    tauInfty c = ∫ u : ℝ × ℝ, tauIntegrand c u := rfl

/-- Continuous bidegree-`(2, 2)` height denominator on `ℝ² × ℝ²`:
`pairDenom c z z' = max (|z'₀ z₁ - z'₁ z₀| · max |z₀| |z₁|) |Q_c(z, z')| · max |z'₀| |z'₁|`. -/
def pairDenom (c : CubicCoeffs) (z z' : ℝ × ℝ) : ℝ :=
  max (|z'.1 * z.2 - z'.2 * z.1| * max |z.1| |z.2|)
    |z'.1 * z.1 ^ 2 + z'.2 * ((c.a1 : ℝ) * z.1 ^ 2 + (c.a2 : ℝ) * z.1 * z.2 + (c.a3 : ℝ) * z.2 ^ 2)| *
    max |z'.1| |z'.2|

/-- Affine `(u, 1) × (u', 1)` kernel `(pairDenom c (u, 1) (u', 1))⁻¹`. -/
def pairKernel (c : CubicCoeffs) (u u' : ℝ) : ℝ :=
  (pairDenom c (u, 1) (u', 1))⁻¹

lemma pairDenom_nonneg (c : CubicCoeffs) (z z' : ℝ × ℝ) : 0 ≤ pairDenom c z z' := by
  unfold pairDenom
  exact mul_nonneg (le_max_of_le_right (abs_nonneg _)) (le_max_of_le_left (abs_nonneg _))

lemma pairKernel_nonneg (c : CubicCoeffs) (u u' : ℝ) : 0 ≤ pairKernel c u u' :=
  inv_nonneg.mpr (pairDenom_nonneg c (u, 1) (u', 1))

private lemma real_mul_max {a b c : ℝ} (ha : 0 ≤ a) :
    a * max b c = max (a * b) (a * c) := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h ha)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h ha)]

/-- Exact bidegree-`(2, 2)` scaling of `pairDenom`:
`pairDenom c (r • z) (s • z') = r² s² · pairDenom c z z'`. -/
lemma pairDenom_smul (c : CubicCoeffs) (r s : ℝ) (z z' : ℝ × ℝ) :
    pairDenom c (r * z.1, r * z.2) (s * z'.1, s * z'.2) =
      r ^ 2 * s ^ 2 * pairDenom c z z' := by
  unfold pairDenom
  have hr2 : 0 ≤ |r| ^ 2 * |s| := by positivity
  have hd1 : |(s * z'.1) * (r * z.2) - (s * z'.2) * (r * z.1)| * max |r * z.1| |r * z.2| =
      (|r| ^ 2 * |s|) * (|z'.1 * z.2 - z'.2 * z.1| * max |z.1| |z.2|) := by
    have hsub : (s * z'.1) * (r * z.2) - (s * z'.2) * (r * z.1) =
        (r * s) * (z'.1 * z.2 - z'.2 * z.1) := by ring
    rw [hsub, abs_mul, abs_mul, abs_mul r z.1, abs_mul r z.2, ← real_mul_max (abs_nonneg r)]
    ring
  have hd2 : |(s * z'.1) * (r * z.1) ^ 2 +
      (s * z'.2) * ((c.a1 : ℝ) * (r * z.1) ^ 2 + (c.a2 : ℝ) * (r * z.1) * (r * z.2) +
        (c.a3 : ℝ) * (r * z.2) ^ 2)| =
      (|r| ^ 2 * |s|) * |z'.1 * z.1 ^ 2 +
        z'.2 * ((c.a1 : ℝ) * z.1 ^ 2 + (c.a2 : ℝ) * z.1 * z.2 + (c.a3 : ℝ) * z.2 ^ 2)| := by
    have hq : (s * z'.1) * (r * z.1) ^ 2 +
        (s * z'.2) * ((c.a1 : ℝ) * (r * z.1) ^ 2 + (c.a2 : ℝ) * (r * z.1) * (r * z.2) +
          (c.a3 : ℝ) * (r * z.2) ^ 2) =
        (r ^ 2 * s) * (z'.1 * z.1 ^ 2 +
          z'.2 * ((c.a1 : ℝ) * z.1 ^ 2 + (c.a2 : ℝ) * z.1 * z.2 + (c.a3 : ℝ) * z.2 ^ 2)) := by
      ring
    rw [hq, abs_mul, abs_mul, abs_pow]
  have hd3 : max |s * z'.1| |s * z'.2| = |s| * max |z'.1| |z'.2| := by
    rw [abs_mul, abs_mul, ← real_mul_max (abs_nonneg s)]
  rw [hd1, hd2, hd3, ← real_mul_max hr2]
  calc ((|r| ^ 2 * |s|) * max (|z'.1 * z.2 - z'.2 * z.1| * max |z.1| |z.2|)
        |z'.1 * z.1 ^ 2 + z'.2 * ((c.a1 : ℝ) * z.1 ^ 2 + (c.a2 : ℝ) * z.1 * z.2 +
          (c.a3 : ℝ) * z.2 ^ 2)|) * (|s| * max |z'.1| |z'.2|)
      = ((|r| ^ 2 * |s|) * |s|) * (max (|z'.1 * z.2 - z'.2 * z.1| * max |z.1| |z.2|)
          |z'.1 * z.1 ^ 2 + z'.2 * ((c.a1 : ℝ) * z.1 ^ 2 + (c.a2 : ℝ) * z.1 * z.2 +
            (c.a3 : ℝ) * z.2 ^ 2)| * max |z'.1| |z'.2|) := by ring
    _ = r ^ 2 * s ^ 2 * (max (|z'.1 * z.2 - z'.2 * z.1| * max |z.1| |z.2|)
          |z'.1 * z.1 ^ 2 + z'.2 * ((c.a1 : ℝ) * z.1 ^ 2 + (c.a2 : ℝ) * z.1 * z.2 +
            (c.a3 : ℝ) * z.2 ^ 2)| * max |z'.1| |z'.2|) := by
        rw [sq_abs r]
        have hs2 : |s| * |s| = s ^ 2 := by rw [← sq, sq_abs]
        rw [mul_assoc (r ^ 2), hs2]

private lemma cast_natAbs_int_real (n : ℤ) : (n.natAbs : ℝ) = |(n : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-- Exact integer bridge: on integer pairs `z, z' ∈ ℤ²`, `pairDenom` equals the unreduced numerator
of `pairHeight c z z'`. -/
lemma pairDenom_intCast (c : CubicCoeffs) (z z' : ℤ × ℤ) :
    pairDenom c (z.1, z.2) (z'.1, z'.2) =
      ((max ((det2 z z').natAbs * height2 z) (rawX2 c z z').natAbs * height2 z' : ℕ) : ℝ) := by
  unfold pairDenom det2 rawX2 height2
  push_cast
  simp only [cast_natAbs_int_real, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow]

/-! ### Section 1: Separable Cubic Sublevel Measure Bound via Explicit Bézout Resultant -/

/-- Explicit Bézout resultant identity:
`P_c(u) f_c(u, 1) + Q_c(u) f'_c(u, 1) = discCubic c` for all `u : ℝ`. -/
lemma cubic_bezout_discriminant (c : CubicCoeffs) (u : ℝ) :
    ((-6 * (c.a1 : ℝ) ^ 2 + 18 * (c.a2 : ℝ)) * u +
        (-4 * (c.a1 : ℝ) ^ 3 + 15 * (c.a1 : ℝ) * (c.a2 : ℝ) - 27 * (c.a3 : ℝ))) *
      realCubic c u 1 +
    (((2 * (c.a1 : ℝ) ^ 2 - 6 * (c.a2 : ℝ)) * u ^ 2 +
        (2 * (c.a1 : ℝ) ^ 3 - 7 * (c.a1 : ℝ) * (c.a2 : ℝ) + 9 * (c.a3 : ℝ)) * u +
        ((c.a1 : ℝ) ^ 2 * (c.a2 : ℝ) + 3 * (c.a1 : ℝ) * (c.a3 : ℝ) - 4 * (c.a2 : ℝ) ^ 2))) *
      realCubicDeriv c u = (discCubic c : ℝ) := by
  unfold realCubic realCubicDeriv discCubic
  push_cast
  ring

private lemma hasDerivAt_realCubic (c : CubicCoeffs) (u : ℝ) :
    HasDerivAt (fun x : ℝ => realCubic c x 1) (realCubicDeriv c u) u := by
  have heq : (fun x : ℝ => realCubic c x 1) =
      fun x : ℝ => x ^ 3 + (c.a1 : ℝ) * x ^ 2 + (c.a2 : ℝ) * x + (c.a3 : ℝ) := by
    ext x; unfold realCubic; ring
  rw [heq]
  unfold realCubicDeriv
  have h1 : HasDerivAt (fun x : ℝ => x ^ 3) (3 * u ^ 2) u := by
    simpa using (hasDerivAt_pow 3 u)
  have h2 : HasDerivAt (fun x : ℝ => (c.a1 : ℝ) * x ^ 2) ((c.a1 : ℝ) * (2 * u ^ 1)) u :=
    (hasDerivAt_pow 2 u).const_mul (c.a1 : ℝ)
  have h3 : HasDerivAt (fun x : ℝ => (c.a2 : ℝ) * x) ((c.a2 : ℝ) * 1) u :=
    (hasDerivAt_id u).const_mul (c.a2 : ℝ)
  have h4 : HasDerivAt (fun _ : ℝ => (c.a3 : ℝ)) 0 u := hasDerivAt_const u _
  convert ((h1.add h2).add h3).add h4 using 1
  ring

private lemma antitoneOn_realCubicDeriv (c : CubicCoeffs) :
    AntitoneOn (realCubicDeriv c) (Iic (-(c.a1 : ℝ) / 3)) := by
  intro x hx y hy hxy
  rw [mem_Iic] at hx hy
  unfold realCubicDeriv
  have hdiff : (3 * x ^ 2 + 2 * (c.a1 : ℝ) * x + (c.a2 : ℝ)) -
      (3 * y ^ 2 + 2 * (c.a1 : ℝ) * y + (c.a2 : ℝ)) =
      (y - x) * (-3 * (x + y) - 2 * (c.a1 : ℝ)) := by ring
  nlinarith

private lemma monotoneOn_realCubicDeriv (c : CubicCoeffs) :
    MonotoneOn (realCubicDeriv c) (Ici (-(c.a1 : ℝ) / 3)) := by
  intro x hx y hy hxy
  rw [mem_Ici] at hx hy
  unfold realCubicDeriv
  have hdiff : (3 * y ^ 2 + 2 * (c.a1 : ℝ) * y + (c.a2 : ℝ)) -
      (3 * x ^ 2 + 2 * (c.a1 : ℝ) * x + (c.a2 : ℝ)) =
      (y - x) * (3 * (x + y) + 2 * (c.a1 : ℝ)) := by ring
  nlinarith

/-- If `f` is differentiable on a convex set `S ⊆ ℝ` with `|f'(x)| ≥ η > 0` on `S` and `f'` cannot
change sign on `S` (either `∀ x ∈ S, η ≤ f'(x)` or `∀ x ∈ S, f'(x) ≤ -η`), then `{x ∈ S | |f(x)| ≤ ε}`
has diameter at most `2 ε / η`, hence measure at most `ENNReal.ofReal (2 * ε / η)`. -/
private lemma measure_sublevel_of_deriv_ge {f f' : ℝ → ℝ} {S : Set ℝ} (hconv : Convex ℝ S)
    (hderiv : ∀ x, HasDerivAt f (f' x) x) {η : ℝ} (hη : 0 < η)
    (hsign : (∀ x ∈ S, η ≤ f' x) ∨ (∀ x ∈ S, f' x ≤ -η)) (ε : ℝ) :
    volume {x ∈ S | |f x| ≤ ε} ≤ ENNReal.ofReal (4 * ε / η) := by
  by_cases hne : ({x ∈ S | |f x| ≤ ε}).Nonempty
  · obtain ⟨x₀, hx₀S, hx₀f⟩ := hne
    have hdiam : ∀ x ∈ ({x ∈ S | |f x| ≤ ε}), |x - x₀| ≤ 2 * ε / η := by
      intro x ⟨hxS, hxf⟩
      rcases eq_or_ne x x₀ with rfl | hxx0
      · have hε_nn : 0 ≤ ε := le_trans (abs_nonneg _) hx₀f
        rw [sub_self, abs_zero]
        exact div_nonneg (by linarith) hη.le
      · have hab : min x x₀ < max x x₀ := by
          rcases lt_or_gt_of_ne hxx0 with hlt | hgt
          · simpa [min_eq_left hlt.le, max_eq_right hlt.le] using hlt
          · simpa [min_eq_right hgt.le, max_eq_left hgt.le] using hgt
        have hIcc_sub : Icc (min x x₀) (max x x₀) ⊆ S := by
          rw [← segment_eq_Icc (le_of_lt hab)]
          rcases le_total x x₀ with hle | hle
          · simpa [min_eq_left hle, max_eq_right hle] using hconv.segment_subset hxS hx₀S
          · simpa [min_eq_right hle, max_eq_left hle] using hconv.segment_subset hx₀S hxS
        obtain ⟨c, hc_mem, hc_mvt⟩ := exists_hasDerivAt_eq_slope f f' hab
          (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
          (fun y _ => hderiv y)
        have hcS : c ∈ S := hIcc_sub (Ioo_subset_Icc_self hc_mem)
        have hderiv_abs : η ≤ |f' c| := by
          rcases hsign with hpos | hneg
          · exact le_trans (hpos c hcS) (le_abs_self _)
          · have := hneg c hcS
            rw [abs_of_nonpos (by linarith)]; linarith
        have hdiff_le : |f (max x x₀) - f (min x x₀)| ≤ 2 * ε := by
          rcases le_total x x₀ with hle | hle
          · rw [min_eq_left hle, max_eq_right hle]
            exact le_trans (abs_sub _ _) (by linarith)
          · rw [min_eq_right hle, max_eq_left hle]
            exact le_trans (abs_sub _ _) (by linarith)
        have hlen_eq : max x x₀ - min x x₀ = |x - x₀| := by
          rcases le_total x x₀ with hle | hle
          · rw [min_eq_left hle, max_eq_right hle, abs_of_nonpos (by linarith)]; ring
          · rw [min_eq_right hle, max_eq_left hle, abs_of_nonneg (by linarith)]
        have hmvt_mul : |f' c| * |x - x₀| = |f (max x x₀) - f (min x x₀)| := by
          rw [hc_mvt, abs_div, abs_of_pos (sub_pos.mpr hab), hlen_eq,
            div_mul_cancel₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr hxx0))]
        rw [le_div_iff₀ hη]
        calc |x - x₀| * η = η * |x - x₀| := mul_comm _ _
          _ ≤ |f' c| * |x - x₀| := mul_le_mul_of_nonneg_right hderiv_abs (abs_nonneg _)
          _ ≤ 2 * ε := by rw [hmvt_mul]; exact hdiff_le
    have hsub4 : {x ∈ S | |f x| ≤ ε} ⊆ Icc (x₀ - 2 * ε / η) (x₀ + 2 * ε / η) := fun x hx => by
      have hd := abs_le.mp (hdiam x hx)
      exact ⟨by linarith, by linarith⟩
    refine (measure_mono hsub4).trans ?_
    rw [Real.volume_Icc]
    have heq : (x₀ + 2 * ε / η) - (x₀ - 2 * ε / η) = 4 * ε / η := by ring
    rw [heq]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact zero_le
/-- Linear sublevel measure bound on any compact interval `[-M, M]`: for `NoRatRoot c` and `M > 0`,
there exists `C > 0` such that `volume {u ∈ [-M, M] | |f_c(u, 1)| ≤ ε} ≤ ENNReal.ofReal (C * ε)`
for every `ε > 0`. -/
theorem measure_realCubic_sublevel_le {c : CubicCoeffs} (hc : NoRatRoot c) {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      volume {u ∈ Icc (-M) M | |realCubic c u 1| ≤ ε} ≤ ENNReal.ofReal (C * ε) := by
  have hdisc_ne : discCubic c ≠ 0 := discCubic_ne_zero hc
  have hdisc_pos : (1 : ℝ) ≤ |(discCubic c : ℝ)| := by
    have : 1 ≤ (discCubic c).natAbs := Int.natAbs_pos.mpr hdisc_ne
    rw [← cast_natAbs_int_real]; exact_mod_cast this
  set D : ℝ := |(discCubic c : ℝ)|
  -- Polynomial upper bounds C_P, C_Q ≥ 1 on [-M, M] for the Bezout multipliers P_c(u), Q_c(u)
  set C_P : ℝ := 1 + (6 * (c.a1 : ℝ) ^ 2 + 18 * |(c.a2 : ℝ)|) * M +
    (4 * |(c.a1 : ℝ)| ^ 3 + 15 * |(c.a1 : ℝ)| * |(c.a2 : ℝ)| + 27 * |(c.a3 : ℝ)|)
  set C_Q : ℝ := 1 + (2 * (c.a1 : ℝ) ^ 2 + 6 * |(c.a2 : ℝ)|) * M ^ 2 +
    (2 * |(c.a1 : ℝ)| ^ 3 + 7 * |(c.a1 : ℝ)| * |(c.a2 : ℝ)| + 9 * |(c.a3 : ℝ)|) * M +
    ((c.a1 : ℝ) ^ 2 * |(c.a2 : ℝ)| + 3 * |(c.a1 : ℝ)| * |(c.a3 : ℝ)| + 4 * (c.a2 : ℝ) ^ 2)
  have hCP_pos : 0 < C_P := by positivity
  have hCQ_pos : 0 < C_Q := by positivity
  set δ₀ : ℝ := D / (2 * C_P)
  set η₀ : ℝ := D / (2 * C_Q)
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hη₀_pos : 0 < η₀ := by positivity
  refine ⟨max (16 / η₀) (2 * M / δ₀), lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun ε hε => ?_⟩
  by_cases hε_small : ε ≤ δ₀
  · -- When |f_c(u, 1)| ≤ ε ≤ δ₀ on [-M, M], Bezout forces |f'_c(u, 1)| ≥ η₀
    have hderiv_big : ∀ u ∈ Icc (-M) M, |realCubic c u 1| ≤ ε → η₀ ≤ |realCubicDeriv c u| := by
      intro u hu hfu
      have hu_abs : |u| ≤ M := abs_le.mpr hu
      have hu_sq : u ^ 2 ≤ M ^ 2 := by simpa [sq_abs] using sq_le_sq.mpr (by rwa [abs_of_pos hM])
      set Pu : ℝ := (-6 * (c.a1 : ℝ) ^ 2 + 18 * (c.a2 : ℝ)) * u +
        (-4 * (c.a1 : ℝ) ^ 3 + 15 * (c.a1 : ℝ) * (c.a2 : ℝ) - 27 * (c.a3 : ℝ))
      set Qu : ℝ := (2 * (c.a1 : ℝ) ^ 2 - 6 * (c.a2 : ℝ)) * u ^ 2 +
        (2 * (c.a1 : ℝ) ^ 3 - 7 * (c.a1 : ℝ) * (c.a2 : ℝ) + 9 * (c.a3 : ℝ)) * u +
        ((c.a1 : ℝ) ^ 2 * (c.a2 : ℝ) + 3 * (c.a1 : ℝ) * (c.a3 : ℝ) - 4 * (c.a2 : ℝ) ^ 2)
      have hP_le : |Pu| ≤ C_P := by
        have h1 : |(-6 * (c.a1 : ℝ) ^ 2 + 18 * (c.a2 : ℝ)) * u| ≤
            (6 * (c.a1 : ℝ) ^ 2 + 18 * |(c.a2 : ℝ)|) * M := by
          rw [abs_mul]
          refine mul_le_mul ?_ hu_abs (abs_nonneg _) (by positivity)
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_pow, sq_abs]
          norm_num
        have h2 : |(-4 * (c.a1 : ℝ) ^ 3 + 15 * (c.a1 : ℝ) * (c.a2 : ℝ) - 27 * (c.a3 : ℝ))| ≤
            4 * |(c.a1 : ℝ)| ^ 3 + 15 * |(c.a1 : ℝ)| * |(c.a2 : ℝ)| + 27 * |(c.a3 : ℝ)| := by
          refine (abs_sub _ _).trans ?_
          have h2a := abs_add_le (-4 * (c.a1 : ℝ) ^ 3) (15 * (c.a1 : ℝ) * (c.a2 : ℝ))
          rw [abs_mul, abs_mul, abs_mul, abs_pow] at h2a
          rw [abs_mul]
          norm_num at h2a ⊢
          linarith
        dsimp only [Pu, C_P]
        linarith [abs_add_le ((-6 * (c.a1 : ℝ) ^ 2 + 18 * (c.a2 : ℝ)) * u)
          (-4 * (c.a1 : ℝ) ^ 3 + 15 * (c.a1 : ℝ) * (c.a2 : ℝ) - 27 * (c.a3 : ℝ))]
      have hQ_le : |Qu| ≤ C_Q := by
        have h1 : |(2 * (c.a1 : ℝ) ^ 2 - 6 * (c.a2 : ℝ)) * u ^ 2| ≤
            (2 * (c.a1 : ℝ) ^ 2 + 6 * |(c.a2 : ℝ)|) * M ^ 2 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
          refine mul_le_mul ?_ hu_sq (sq_nonneg u) (by positivity)
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_pow, sq_abs]
          norm_num
        have h2 : |(2 * (c.a1 : ℝ) ^ 3 - 7 * (c.a1 : ℝ) * (c.a2 : ℝ) + 9 * (c.a3 : ℝ)) * u| ≤
            (2 * |(c.a1 : ℝ)| ^ 3 + 7 * |(c.a1 : ℝ)| * |(c.a2 : ℝ)| + 9 * |(c.a3 : ℝ)|) * M := by
          rw [abs_mul]
          refine mul_le_mul ?_ hu_abs (abs_nonneg _) (by positivity)
          refine (abs_add_le _ _).trans ?_
          have h2a := abs_sub (2 * (c.a1 : ℝ) ^ 3) (7 * (c.a1 : ℝ) * (c.a2 : ℝ))
          rw [abs_mul, abs_mul, abs_mul, abs_pow] at h2a
          rw [abs_mul]
          norm_num at h2a ⊢
          linarith
        have h3 : |((c.a1 : ℝ) ^ 2 * (c.a2 : ℝ) + 3 * (c.a1 : ℝ) * (c.a3 : ℝ) - 4 * (c.a2 : ℝ) ^ 2)| ≤
            (c.a1 : ℝ) ^ 2 * |(c.a2 : ℝ)| + 3 * |(c.a1 : ℝ)| * |(c.a3 : ℝ)| + 4 * (c.a2 : ℝ) ^ 2 := by
          refine (abs_sub _ _).trans ?_
          have h3a := abs_add_le ((c.a1 : ℝ) ^ 2 * (c.a2 : ℝ)) (3 * (c.a1 : ℝ) * (c.a3 : ℝ))
          rw [abs_mul, abs_mul, abs_mul, abs_pow, sq_abs] at h3a
          rw [abs_mul, abs_pow, sq_abs]
          norm_num at h3a ⊢
          linarith
        dsimp only [Qu, C_Q]
        have ht1 := abs_add_le ((2 * (c.a1 : ℝ) ^ 2 - 6 * (c.a2 : ℝ)) * u ^ 2 +
            (2 * (c.a1 : ℝ) ^ 3 - 7 * (c.a1 : ℝ) * (c.a2 : ℝ) + 9 * (c.a3 : ℝ)) * u)
          ((c.a1 : ℝ) ^ 2 * (c.a2 : ℝ) + 3 * (c.a1 : ℝ) * (c.a3 : ℝ) - 4 * (c.a2 : ℝ) ^ 2)
        have ht2 := abs_add_le ((2 * (c.a1 : ℝ) ^ 2 - 6 * (c.a2 : ℝ)) * u ^ 2)
          ((2 * (c.a1 : ℝ) ^ 3 - 7 * (c.a1 : ℝ) * (c.a2 : ℝ) + 9 * (c.a3 : ℝ)) * u)
        linarith
      have hbez : D ≤ |Pu| * |realCubic c u 1| + |Qu| * |realCubicDeriv c u| := by
        have hid := cubic_bezout_discriminant c u
        have hD : D = |Pu * realCubic c u 1 + Qu * realCubicDeriv c u| := by
          dsimp only [D, Pu, Qu]; rw [hid]
        rw [hD, ← abs_mul, ← abs_mul]
        exact abs_add_le _ _
      have hPf_le : |Pu| * |realCubic c u 1| ≤ D / 2 := by
        calc |Pu| * |realCubic c u 1| ≤ C_P * δ₀ :=
              mul_le_mul hP_le (hfu.trans hε_small) (abs_nonneg _) hCP_pos.le
          _ = D / 2 := by dsimp only [δ₀]; field_simp [hCP_pos.ne']
      have hQf_ge : D / 2 ≤ C_Q * |realCubicDeriv c u| := by
        calc D / 2 ≤ |Qu| * |realCubicDeriv c u| := by linarith
          _ ≤ C_Q * |realCubicDeriv c u| :=
              mul_le_mul_of_nonneg_right hQ_le (abs_nonneg _)
      dsimp only [η₀]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * C_Q)]
      linarith
    -- Split into four convex pieces: (Iic u0 ∩ {f' ≥ η₀}), (Iic u0 ∩ {f' ≤ -η₀}),
    -- (Ici u0 ∩ {f' ≥ η₀}), (Ici u0 ∩ {f' ≤ -η₀})!
    set u0 : ℝ := -(c.a1 : ℝ) / 3
    set S1 : Set ℝ := {u ∈ Iic u0 | η₀ ≤ realCubicDeriv c u}
    set S2 : Set ℝ := {u ∈ Iic u0 | realCubicDeriv c u ≤ -η₀}
    set S3 : Set ℝ := {u ∈ Ici u0 | η₀ ≤ realCubicDeriv c u}
    set S4 : Set ℝ := {u ∈ Ici u0 | realCubicDeriv c u ≤ -η₀}
    have hconv_le : ∀ {x y a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → x ≤ y →
        x ≤ a • x + b • y ∧ a • x + b • y ≤ y := by
      intro x y a b ha hb hab hle
      simp only [smul_eq_mul]
      refine ⟨?_, ?_⟩
      · calc x = (a + b) * x := by rw [hab, one_mul]
          _ = a * x + b * x := add_mul a b x
          _ ≤ a * x + b * y := by gcongr
      · calc a * x + b * y ≤ a * y + b * y := by gcongr
          _ = (a + b) * y := (add_mul a b y).symm
          _ = y := by rw [hab, one_mul]
    have hconv1 : Convex ℝ S1 := by
      intro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
      have hxy : a • x + b • y ∈ Iic u0 := (convex_Iic u0) hx1 hy1 ha hb hab
      refine ⟨hxy, ?_⟩
      rcases le_total x y with hle | hle
      · exact hy2.trans (antitoneOn_realCubicDeriv c hxy hy1 (hconv_le ha hb hab hle).2)
      · exact hx2.trans (antitoneOn_realCubicDeriv c hxy hx1
          (by rw [add_comm (a • x)]; exact (hconv_le hb ha (by linarith) hle).2))
    have hconv2 : Convex ℝ S2 := by
      intro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
      have hxy : a • x + b • y ∈ Iic u0 := (convex_Iic u0) hx1 hy1 ha hb hab
      refine ⟨hxy, ?_⟩
      rcases le_total x y with hle | hle
      · exact (antitoneOn_realCubicDeriv c hx1 hxy (hconv_le ha hb hab hle).1).trans hx2
      · exact (antitoneOn_realCubicDeriv c hy1 hxy
          (by rw [add_comm (a • x)]; exact (hconv_le hb ha (by linarith) hle).1)).trans hy2
    have hconv3 : Convex ℝ S3 := by
      intro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
      have hxy : a • x + b • y ∈ Ici u0 := (convex_Ici u0) hx1 hy1 ha hb hab
      refine ⟨hxy, ?_⟩
      rcases le_total x y with hle | hle
      · exact hx2.trans (monotoneOn_realCubicDeriv c hx1 hxy (hconv_le ha hb hab hle).1)
      · exact hy2.trans (monotoneOn_realCubicDeriv c hy1 hxy
          (by rw [add_comm (a • x)]; exact (hconv_le hb ha (by linarith) hle).1))
    have hconv4 : Convex ℝ S4 := by
      intro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
      have hxy : a • x + b • y ∈ Ici u0 := (convex_Ici u0) hx1 hy1 ha hb hab
      refine ⟨hxy, ?_⟩
      rcases le_total x y with hle | hle
      · exact (monotoneOn_realCubicDeriv c hxy hy1 (hconv_le ha hb hab hle).2).trans hy2
      · exact (monotoneOn_realCubicDeriv c hxy hx1
          (by rw [add_comm (a • x)]; exact (hconv_le hb ha (by linarith) hle).2)).trans hx2
    have hcover : {u ∈ Icc (-M) M | |realCubic c u 1| ≤ ε} ⊆
        {u ∈ S1 | |realCubic c u 1| ≤ ε} ∪ {u ∈ S2 | |realCubic c u 1| ≤ ε} ∪
        {u ∈ S3 | |realCubic c u 1| ≤ ε} ∪ {u ∈ S4 | |realCubic c u 1| ≤ ε} := by
      intro u ⟨huM, hfu⟩
      have hd_ge := hderiv_big u huM hfu
      have hsign : η₀ ≤ realCubicDeriv c u ∨ realCubicDeriv c u ≤ -η₀ := by
        rcases le_or_gt 0 (realCubicDeriv c u) with hnn | hneg
        · rw [abs_of_nonneg hnn] at hd_ge; exact Or.inl hd_ge
        · rw [abs_of_neg hneg] at hd_ge; exact Or.inr (by linarith)
      rcases le_total u u0 with hu0 | hu0
      · rcases hsign with hs | hs
        · exact Or.inl (Or.inl (Or.inl ⟨⟨hu0, hs⟩, hfu⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨⟨hu0, hs⟩, hfu⟩))
      · rcases hsign with hs | hs
        · exact Or.inl (Or.inr ⟨⟨hu0, hs⟩, hfu⟩)
        · exact Or.inr ⟨⟨hu0, hs⟩, hfu⟩
    have hm1 := measure_sublevel_of_deriv_ge hconv1 (hasDerivAt_realCubic c) hη₀_pos
      (Or.inl fun _ hx => hx.2) ε
    have hm2 := measure_sublevel_of_deriv_ge hconv2 (hasDerivAt_realCubic c) hη₀_pos
      (Or.inr fun _ hx => hx.2) ε
    have hm3 := measure_sublevel_of_deriv_ge hconv3 (hasDerivAt_realCubic c) hη₀_pos
      (Or.inl fun _ hx => hx.2) ε
    have hm4 := measure_sublevel_of_deriv_ge hconv4 (hasDerivAt_realCubic c) hη₀_pos
      (Or.inr fun _ hx => hx.2) ε
    have hnn : 0 ≤ 4 * ε / η₀ := by positivity
    calc volume {u ∈ Icc (-M) M | |realCubic c u 1| ≤ ε}
        ≤ volume ({u ∈ S1 | |realCubic c u 1| ≤ ε} ∪ {u ∈ S2 | |realCubic c u 1| ≤ ε} ∪
            {u ∈ S3 | |realCubic c u 1| ≤ ε} ∪ {u ∈ S4 | |realCubic c u 1| ≤ ε}) :=
          measure_mono hcover
      _ ≤ volume {u ∈ S1 | |realCubic c u 1| ≤ ε} + volume {u ∈ S2 | |realCubic c u 1| ≤ ε} +
            volume {u ∈ S3 | |realCubic c u 1| ≤ ε} + volume {u ∈ S4 | |realCubic c u 1| ≤ ε} := by
          refine (measure_union_le _ _).trans (add_le_add_left ?_ _)
          refine (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ ≤ ENNReal.ofReal (4 * ε / η₀) + ENNReal.ofReal (4 * ε / η₀) +
            ENNReal.ofReal (4 * ε / η₀) + ENNReal.ofReal (4 * ε / η₀) :=
          add_le_add (add_le_add (add_le_add hm1 hm2) hm3) hm4
      _ = ENNReal.ofReal ((16 / η₀) * ε) := by
          rw [← ENNReal.ofReal_add hnn hnn, ← ENNReal.ofReal_add (by positivity) hnn,
            ← ENNReal.ofReal_add (by positivity) hnn]
          congr 1; ring
      _ ≤ ENNReal.ofReal (max (16 / η₀) (2 * M / δ₀) * ε) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le)
  · push Not at hε_small
    have hsub : {u ∈ Icc (-M) M | |realCubic c u 1| ≤ ε} ⊆ Icc (-M) M := fun _ h => h.1
    calc volume {u ∈ Icc (-M) M | |realCubic c u 1| ≤ ε}
        ≤ volume (Icc (-M) M) := measure_mono hsub
      _ = ENNReal.ofReal (2 * M) := by rw [Real.volume_Icc]; ring_nf
      _ ≤ ENNReal.ofReal ((2 * M / δ₀) * ε) := by
          apply ENNReal.ofReal_le_ofReal
          have : 1 ≤ ε / δ₀ := (one_le_div hδ₀_pos).mpr hε_small.le
          calc 2 * M = 2 * M * 1 := (mul_one _).symm
            _ ≤ 2 * M * (ε / δ₀) := mul_le_mul_of_nonneg_left this (by positivity)
            _ = (2 * M / δ₀) * ε := by ring
      _ ≤ ENNReal.ofReal (max (16 / η₀) (2 * M / δ₀) * ε) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le)

/-- The real zero set `{u : ℝ | f_c(u, 1) = 0}` has Lebesgue measure `0` under `NoRatRoot c`. -/
lemma volume_realCubic_eq_zero {c : CubicCoeffs} (hc : NoRatRoot c) :
    volume {u : ℝ | realCubic c u 1 = 0} = 0 := by
  set R : ℝ := 2 * (1 + |(c.a1 : ℝ)| + |(c.a2 : ℝ)| + |(c.a3 : ℝ)|)
  have hR_pos : 0 < R := by positivity
  have hsub_R : {u : ℝ | realCubic c u 1 = 0} ⊆ Icc (-R) R := by
    intro u hu
    change realCubic c u 1 = 0 at hu
    by_contra hnot
    have habs : R < |u| := by
      rw [mem_Icc, not_and_or] at hnot
      rcases hnot with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hR_ge1 : 1 ≤ R := by
      have : 0 ≤ |(c.a1 : ℝ)| + |(c.a2 : ℝ)| + |(c.a3 : ℝ)| := by positivity
      dsimp only [R]; linarith
    have hu1 : 1 < |u| := lt_of_le_of_lt hR_ge1 habs
    have hrem : |(c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u + (c.a3 : ℝ)| ≤
        (|(c.a1 : ℝ)| + |(c.a2 : ℝ)| + |(c.a3 : ℝ)|) * |u| ^ 2 := by
      have ht1 := abs_add_le ((c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u) (c.a3 : ℝ)
      have ht2 := abs_add_le ((c.a1 : ℝ) * u ^ 2) ((c.a2 : ℝ) * u)
      rw [abs_mul, abs_mul, abs_pow] at ht2
      have hu_le2 : |u| ≤ |u| ^ 2 := by nlinarith
      have h1_le2 : (1 : ℝ) ≤ |u| ^ 2 := by nlinarith
      nlinarith [abs_nonneg (c.a1 : ℝ), abs_nonneg (c.a2 : ℝ), abs_nonneg (c.a3 : ℝ)]
    have hcube : |u| ^ 3 = |(c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u + (c.a3 : ℝ)| := by
      have : u ^ 3 = -((c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u + (c.a3 : ℝ)) := by
        unfold realCubic at hu; linarith
      rw [← abs_pow, this, abs_neg]
    have hpos2 : 0 < |u| ^ 2 := by positivity
    have hcontra : |u| ≤ |(c.a1 : ℝ)| + |(c.a2 : ℝ)| + |(c.a3 : ℝ)| := by
      have : |u| * |u| ^ 2 ≤ (|(c.a1 : ℝ)| + |(c.a2 : ℝ)| + |(c.a3 : ℝ)|) * |u| ^ 2 := by
        calc |u| * |u| ^ 2 = |u| ^ 3 := by ring
          _ ≤ (|(c.a1 : ℝ)| + |(c.a2 : ℝ)| + |(c.a3 : ℝ)|) * |u| ^ 2 := by rw [hcube]; exact hrem
      exact le_of_mul_le_mul_right this hpos2
    dsimp only [R] at habs
    linarith [abs_nonneg (c.a1 : ℝ), abs_nonneg (c.a2 : ℝ), abs_nonneg (c.a3 : ℝ)]
  obtain ⟨C, hC_pos, hmeas⟩ := measure_realCubic_sublevel_le hc hR_pos
  apply le_antisymm _ zero_le
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ _
  rw [zero_add]
  have hδ_real : 0 < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  set ε : ℝ := min 1 ((δ : ℝ) / (2 * C))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hsub_ε : {u : ℝ | realCubic c u 1 = 0} ⊆ {u ∈ Icc (-R) R | |realCubic c u 1| ≤ ε} :=
    fun u hu => ⟨hsub_R hu, by change realCubic c u 1 = 0 at hu; rw [hu, abs_zero]; exact hε_pos.le⟩
  calc volume {u : ℝ | realCubic c u 1 = 0}
      ≤ volume {u ∈ Icc (-R) R | |realCubic c u 1| ≤ ε} := measure_mono hsub_ε
    _ ≤ ENNReal.ofReal (C * ε) := hmeas ε hε_pos
    _ ≤ ENNReal.ofReal ((δ : ℝ) / 2) := by
        apply ENNReal.ofReal_le_ofReal
        calc C * ε ≤ C * ((δ : ℝ) / (2 * C)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
          _ = (δ : ℝ) / 2 := by field_simp [hC_pos.ne']
    _ ≤ ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ↑δ := ENNReal.ofReal_coe_nnreal
/-- Local integrability of `|f_c(u, 1)| ^ (-θ)` on `[-M, M]` for every `0 < θ < 1` under
`NoRatRoot c`. -/
theorem integrableOn_realCubic_rpow_neg {c : CubicCoeffs} (hc : NoRatRoot c)
    {M θ : ℝ} (hM : 0 < M) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    IntegrableOn (fun u : ℝ => |realCubic c u 1| ^ (-θ)) (Icc (-M) M) := by
  have hcont_f : Continuous (fun u : ℝ => realCubic c u 1) := by
    unfold realCubic; fun_prop
  have hmeas : Measurable (fun u : ℝ => |realCubic c u 1| ^ (-θ)) :=
    (continuous_abs.measurable.comp hcont_f.measurable).pow_const (-θ)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  obtain ⟨C, hC_pos, hsub_meas⟩ := measure_realCubic_sublevel_le hc hM
  set A : ℕ → Set ℝ := fun n => {u ∈ Icc (-M) M | |realCubic c u 1| ≤ ((1 / 2 : ℝ) ^ n)}
  have hmeas_A : ∀ n : ℕ, MeasurableSet (A n) := fun n =>
    measurableSet_Icc.inter (isClosed_le (continuous_abs.comp hcont_f) continuous_const).measurableSet
  -- Pointwise dyadic majorant on Icc (-M) M \ {f = 0}
  have hae_zero : ∀ᵐ u ∂(volume.restrict (Icc (-M) M)), realCubic c u 1 ≠ 0 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have h0 : volume {u : ℝ | ¬ (u ∈ Icc (-M) M → realCubic c u 1 ≠ 0)} = 0 := by
      refine measure_mono_null (fun u hu => ?_) (volume_realCubic_eq_zero hc)
      push Not at hu; exact hu.2
    exact ae_iff.mpr h0
  have hpt_le' : ∀ᵐ u ∂(volume.restrict (Icc (-M) M)),
      ‖|realCubic c u 1| ^ (-θ)‖ₑ ≤
        1 + ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (θ * (n + 1 : ℝ))) *
          (A n).indicator (fun _ => (1 : ENNReal)) u := by
    filter_upwards [hae_zero, ae_restrict_mem measurableSet_Icc] with u hfu_ne hu_mem
    have hfu_pos : 0 < |realCubic c u 1| := abs_pos.mpr hfu_ne
    rw [Real.enorm_eq_ofReal (Real.rpow_nonneg hfu_pos.le _)]
    by_cases hgt1 : 1 < |realCubic c u 1|
    · have hle1 : |realCubic c u 1| ^ (-θ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hgt1.le (by linarith)
      calc ENNReal.ofReal (|realCubic c u 1| ^ (-θ)) ≤ ENNReal.ofReal 1 :=
            ENNReal.ofReal_le_ofReal hle1
        _ = 1 := ENNReal.ofReal_one
        _ ≤ 1 + _ := le_self_add
    · push Not at hgt1
      have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) < |realCubic c u 1| := by
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hfu_pos (by norm_num : (1 / 2 : ℝ) < 1)
        exact ⟨n, lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)) hn⟩
      classical
      let n₀ : ℕ := Nat.find hex
      have hn₀_gt : (1 / 2 : ℝ) ^ (n₀ + 1) < |realCubic c u 1| := Nat.find_spec hex
      have hn₀_le : |realCubic c u 1| ≤ (1 / 2 : ℝ) ^ n₀ := by
        rcases eq_zero_or_pos n₀ with hn0 | hn0_pos
        · rw [hn0]; simpa using hgt1
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0_pos.ne'
          have hk_lt : k < Nat.find hex := by change k < n₀; omega
          have hnot := not_lt.mp (Nat.find_min hex hk_lt)
          rw [hk]; exact hnot
      have hu_An : u ∈ A n₀ := ⟨hu_mem, hn₀_le⟩
      have hrpow_le : |realCubic c u 1| ^ (-θ) ≤ (2 : ℝ) ^ (θ * (n₀ + 1 : ℝ)) := by
        have hhalf : (1 / 2 : ℝ) ^ (n₀ + 1) = (2 : ℝ) ^ (-(n₀ + 1 : ℝ)) := by
          rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
          push_cast; rfl
        have hanti : |realCubic c u 1| ^ (-θ) ≤ ((1 / 2 : ℝ) ^ (n₀ + 1)) ^ (-θ) := by
          rw [Real.rpow_neg hfu_pos.le, Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) θ)
            (Real.rpow_le_rpow (by positivity) hn₀_gt.le hθ0.le)
        refine hanti.trans_eq ?_
        rw [hhalf, ← Real.rpow_mul zero_le_two]
        congr 1; ring
      set fterm : ℕ → ENNReal := fun n =>
        ENNReal.ofReal ((2 : ℝ) ^ (θ * (n + 1 : ℝ))) * (A n).indicator (fun _ => (1 : ENNReal)) u
      calc ENNReal.ofReal (|realCubic c u 1| ^ (-θ))
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (θ * (n₀ + 1 : ℝ))) := ENNReal.ofReal_le_ofReal hrpow_le
        _ = fterm n₀ := by dsimp only [fterm]; rw [Set.indicator_of_mem hu_An, mul_one]
        _ ≤ ∑' n : ℕ, fterm n := ENNReal.le_tsum n₀
        _ ≤ 1 + _ := le_add_self
  refine lt_of_le_of_lt (lintegral_mono_ae hpt_le') ?_
  have hmeas_term : ∀ n : ℕ, AEMeasurable
      (fun u => ENNReal.ofReal ((2 : ℝ) ^ (θ * (n + 1 : ℝ))) *
        (A n).indicator (fun _ => (1 : ENNReal)) u)
      (volume.restrict (Icc (-M) M)) := fun n =>
    (measurable_const.mul (measurable_const.indicator (hmeas_A n))).aemeasurable
  rw [lintegral_add_left measurable_const, lintegral_const, one_mul,
    lintegral_tsum hmeas_term]
  have hvol_fin : (volume.restrict (Icc (-M) M)) univ < ⊤ := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  refine ENNReal.add_lt_top.mpr ⟨hvol_fin, ?_⟩
  set r : ℝ := (2 : ℝ) ^ (θ - 1)
  have hr_pos : 0 ≤ r := Real.rpow_nonneg zero_le_two _
  have hr_lt1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hterm_le : ∀ n : ℕ,
      ∫⁻ u in Icc (-M) M, ENNReal.ofReal ((2 : ℝ) ^ (θ * (n + 1 : ℝ))) *
        (A n).indicator (fun _ => (1 : ENNReal)) u ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ θ * r ^ n) := by
    intro n
    have hsubA : A n ⊆ Icc (-M) M := fun _ h => h.1
    rw [lintegral_const_mul _ (measurable_const.indicator (hmeas_A n)),
      lintegral_indicator (hmeas_A n), lintegral_const, one_mul,
      Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.restrict_apply (hmeas_A n), inter_eq_self_of_subset_left hsubA]
    have hAn_le : volume (A n) ≤ ENNReal.ofReal (C * (1 / 2 : ℝ) ^ n) :=
      hsub_meas ((1 / 2 : ℝ) ^ n) (by positivity)
    refine (mul_le_mul_of_nonneg_left hAn_le zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hhalf_n : (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
    have hr_n : r ^ n = (2 : ℝ) ^ ((θ - 1) * (n : ℝ)) := by
      dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    rw [hhalf_n, hr_n]
    have hexp : (2 : ℝ) ^ (θ * (n + 1 : ℝ)) * (C * (2 : ℝ) ^ (-(n : ℝ))) =
        C * ((2 : ℝ) ^ (θ * (n + 1 : ℝ)) * (2 : ℝ) ^ (-(n : ℝ))) := by ring
    rw [hexp, ← Real.rpow_add two_pos, mul_assoc C, ← Real.rpow_add two_pos]
    have hexp2 : θ * (↑n + 1) + -↑n = θ + (θ - 1) * ↑n := by ring
    rw [hexp2]
  have hsum_real : Summable (fun n : ℕ => C * (2 : ℝ) ^ θ * r ^ n) :=
    (summable_geometric_of_lt_one hr_pos hr_lt1).mul_left _
  calc (∑' n : ℕ, ∫⁻ u in Icc (-M) M,
          ENNReal.ofReal ((2 : ℝ) ^ (θ * (n + 1 : ℝ))) *
            (A n).indicator (fun _ => (1 : ENNReal)) u)
      ≤ ∑' n : ℕ, ENNReal.ofReal (C * (2 : ℝ) ^ θ * r ^ n) := ENNReal.tsum_le_tsum hterm_le
    _ = ENNReal.ofReal (∑' n : ℕ, C * (2 : ℝ) ^ θ * r ^ n) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum_real).symm
    _ < ⊤ := ENNReal.ofReal_lt_top
/-! ### Section 2: 1D Möbius Substitution, Integrability of `pairKernel`, and `tauInfty_pos` -/

private lemma hasDerivAt_mobius_shift (u₀ u κ : ℝ) {x : ℝ} (hx : x ≠ u) :
    HasDerivAt (fun t : ℝ => u₀ + κ / (t - u)) (-κ / (x - u) ^ 2) x := by
  have hsub : HasDerivAt (fun t : ℝ => t - u) 1 x := (hasDerivAt_id x).sub_const u
  have hinv : HasDerivAt (fun t : ℝ => (t - u)⁻¹) (-(1 : ℝ) / (x - u) ^ 2) x :=
    hsub.inv (sub_ne_zero.mpr hx)
  have hmul : HasDerivAt (fun t : ℝ => κ * (t - u)⁻¹) (κ * (-(1 : ℝ) / (x - u) ^ 2)) x :=
    hinv.const_mul κ
  have hadd : HasDerivAt (fun t : ℝ => u₀ + κ * (t - u)⁻¹)
      (0 + κ * (-(1 : ℝ) / (x - u) ^ 2)) x :=
    (hasDerivAt_const x u₀).add hmul
  convert hadd using 1
  · ext t; rw [div_eq_mul_inv]
  · ring

private lemma injOn_mobius_shift (u₀ u : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (s : Set ℝ) (hus : u ∉ s) :
    InjOn (fun t : ℝ => u₀ + κ / (t - u)) s := by
  intro x hx y hy hxy
  have hxu : x - u ≠ 0 := sub_ne_zero.mpr fun h => hus (h ▸ hx)
  have hyu : y - u ≠ 0 := sub_ne_zero.mpr fun h => hus (h ▸ hy)
  have hdiv : κ / (x - u) = κ / (y - u) := add_left_cancel hxy
  have hinv : (x - u)⁻¹ = (y - u)⁻¹ := mul_left_cancel₀ hκ (by simpa [div_eq_mul_inv] using hdiv)
  have hsub : x - u = y - u := inv_injective hinv
  linarith

private lemma image_mobius_shift_Ioi_of_pos (u₀ u : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    (fun t : ℝ => u₀ + κ / (t - u)) '' Ioi u = Ioi u₀ := by
  ext y
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have : 0 < κ / (x - u) := div_pos hκ (sub_pos.mpr hx)
    linarith
  · intro hy
    refine ⟨u + κ / (y - u₀), ?_, ?_⟩
    · have : 0 < κ / (y - u₀) := div_pos hκ (sub_pos.mpr hy)
      linarith
    · have hy0 : y - u₀ ≠ 0 := (sub_pos.mpr hy).ne'
      field_simp [hy0, hκ.ne']
      ring

private lemma image_mobius_shift_Iio_of_pos (u₀ u : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    (fun t : ℝ => u₀ + κ / (t - u)) '' Iio u = Iio u₀ := by
  ext y
  simp only [mem_image, mem_Iio]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have : κ / (x - u) < 0 := div_neg_of_pos_of_neg hκ (sub_neg.mpr hx)
    linarith
  · intro hy
    refine ⟨u + κ / (y - u₀), ?_, ?_⟩
    · have : κ / (y - u₀) < 0 := div_neg_of_pos_of_neg hκ (sub_neg.mpr hy)
      linarith
    · have hy0 : y - u₀ ≠ 0 := (sub_neg.mpr hy).ne
      field_simp [hy0, hκ.ne']
      ring

private lemma image_mobius_shift_Ioi_of_neg (u₀ u : ℝ) {κ : ℝ} (hκ : κ < 0) :
    (fun t : ℝ => u₀ + κ / (t - u)) '' Ioi u = Iio u₀ := by
  ext y
  simp only [mem_image, mem_Ioi, mem_Iio]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have : κ / (x - u) < 0 := div_neg_of_neg_of_pos hκ (sub_pos.mpr hx)
    linarith
  · intro hy
    refine ⟨u + κ / (y - u₀), ?_, ?_⟩
    · have : 0 < κ / (y - u₀) := div_pos_of_neg_of_neg hκ (sub_neg.mpr hy)
      linarith
    · have hy0 : y - u₀ ≠ 0 := (sub_neg.mpr hy).ne
      field_simp [hy0, hκ.ne]
      ring

private lemma image_mobius_shift_Iio_of_neg (u₀ u : ℝ) {κ : ℝ} (hκ : κ < 0) :
    (fun t : ℝ => u₀ + κ / (t - u)) '' Iio u = Ioi u₀ := by
  ext y
  simp only [mem_image, mem_Iio, mem_Ioi]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have : 0 < κ / (x - u) := div_pos_of_neg_of_neg hκ (sub_neg.mpr hx)
    linarith
  · intro hy
    refine ⟨u + κ / (y - u₀), ?_, ?_⟩
    · have : κ / (y - u₀) < 0 := div_neg_of_neg_of_pos hκ (sub_pos.mpr hy)
      linarith
    · have hy0 : y - u₀ ≠ 0 := (sub_pos.mpr hy).ne'
      field_simp [hy0, hκ.ne]
      ring

private lemma univ_ae_eq_Iio_union_Ioi (v : ℝ) :
    (Iio v ∪ Ioi v : Set ℝ) =ᵐ[volume] (univ : Set ℝ) := by
  have hcompl : (univ \ (Iio v ∪ Ioi v) : Set ℝ) = {v} := by
    ext x
    simp only [Set.mem_sdiff, mem_univ, mem_union, mem_Iio, mem_Ioi, true_and, not_or, not_lt,
      mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => ⟨h.ge, h.le⟩⟩
  change ∀ᵐ x ∂volume, (x ∈ Iio v ∪ Ioi v) = (x ∈ (univ : Set ℝ))
  rw [ae_iff]
  have hsub : {x : ℝ | ¬ ((x ∈ Iio v ∪ Ioi v) = (x ∈ (univ : Set ℝ)))} ⊆ {v} := by
    intro x hx
    rw [← hcompl]
    simp only [eq_iff_iff, mem_univ, iff_true] at hx
    exact ⟨trivial, hx⟩
  exact measure_mono_null hsub (measure_singleton v)

private lemma integral_mobius_shift_one_dim (u₀ u : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (g : ℝ → ℝ) :
    (Integrable (fun t : ℝ => (|κ| / (t - u) ^ 2) * g (u₀ + κ / (t - u))) ↔ Integrable g) ∧
      ∫ t : ℝ, (|κ| / (t - u) ^ 2) * g (u₀ + κ / (t - u)) = ∫ y : ℝ, g y := by
  let f : ℝ → ℝ := fun t => u₀ + κ / (t - u)
  let F : ℝ → ℝ := fun t => |-κ / (t - u) ^ 2| • g (f t)
  have hF_eq : (fun t : ℝ => (|κ| / (t - u) ^ 2) * g (u₀ + κ / (t - u))) = F := by
    ext t; dsimp [F, f]; rw [abs_div, abs_neg, abs_pow, sq_abs]
  rw [hF_eq]
  have hdisj_u : Disjoint (Iio u) (Ioi u) :=
    disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr (le_of_lt (mem_Iio.mp hx1)) (mem_Ioi.mp hx2)
  have hdisj_0 : Disjoint (Iio u₀) (Ioi u₀) :=
    disjoint_left.mpr fun x hx1 hx2 => not_lt.mpr (le_of_lt (mem_Iio.mp hx1)) (mem_Ioi.mp hx2)
  have hae_u : (Iio u ∪ Ioi u : Set ℝ) =ᵐ[volume] univ := univ_ae_eq_Iio_union_Ioi u
  have hae_0 : (Iio u₀ ∪ Ioi u₀ : Set ℝ) =ᵐ[volume] univ := univ_ae_eq_Iio_union_Ioi u₀
  have hint_Ioi := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun t ht => (hasDerivAt_mobius_shift u₀ u κ (ne_of_gt ht)).hasDerivWithinAt)
    (injOn_mobius_shift u₀ u hκ (Ioi u) (fun h => lt_irrefl u h)) g
  have hint_Iio := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Iio
    (fun t ht => (hasDerivAt_mobius_shift u₀ u κ (ne_of_lt ht)).hasDerivWithinAt)
    (injOn_mobius_shift u₀ u hκ (Iio u) (fun h => lt_irrefl u h)) g
  have heq_Ioi := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t ht => (hasDerivAt_mobius_shift u₀ u κ (ne_of_gt ht)).hasDerivWithinAt)
    (injOn_mobius_shift u₀ u hκ (Ioi u) (fun h => lt_irrefl u h)) g
  have heq_Iio := integral_image_eq_integral_abs_deriv_smul measurableSet_Iio
    (fun t ht => (hasDerivAt_mobius_shift u₀ u κ (ne_of_lt ht)).hasDerivWithinAt)
    (injOn_mobius_shift u₀ u hκ (Iio u) (fun h => lt_irrefl u h)) g
  rcases lt_trichotomy κ 0 with hneg | rfl | hpos
  · rw [image_mobius_shift_Ioi_of_neg u₀ u hneg] at hint_Ioi heq_Ioi
    rw [image_mobius_shift_Iio_of_neg u₀ u hneg] at hint_Iio heq_Iio
    have hiff : Integrable F ↔ Integrable g := by
      rw [← integrableOn_univ, ← integrableOn_univ (f := g),
        ← integrableOn_congr_set_ae hae_u, ← integrableOn_congr_set_ae hae_0,
        integrableOn_union, integrableOn_union]
      exact ⟨fun ⟨h1, h2⟩ => ⟨hint_Ioi.mpr h2, hint_Iio.mpr h1⟩,
        fun ⟨h1, h2⟩ => ⟨hint_Iio.mp h2, hint_Ioi.mp h1⟩⟩
    refine ⟨hiff, ?_⟩
    by_cases hg : Integrable g
    · have hF : Integrable F := hiff.mpr hg
      rw [← setIntegral_univ, ← setIntegral_univ (f := g),
        ← setIntegral_congr_set hae_u, ← setIntegral_congr_set hae_0,
        setIntegral_union hdisj_u measurableSet_Ioi (hF.integrableOn) (hF.integrableOn),
        setIntegral_union hdisj_0 measurableSet_Ioi (hg.integrableOn) (hg.integrableOn),
        ← heq_Iio, ← heq_Ioi, add_comm]
    · have hF : ¬ Integrable F := fun h => hg (hiff.mp h)
      rw [integral_undef hF, integral_undef hg]
  · exact (hκ rfl).elim
  · rw [image_mobius_shift_Ioi_of_pos u₀ u hpos] at hint_Ioi heq_Ioi
    rw [image_mobius_shift_Iio_of_pos u₀ u hpos] at hint_Iio heq_Iio
    have hiff : Integrable F ↔ Integrable g := by
      rw [← integrableOn_univ, ← integrableOn_univ (f := g),
        ← integrableOn_congr_set_ae hae_u, ← integrableOn_congr_set_ae hae_0,
        integrableOn_union, integrableOn_union]
      exact ⟨fun ⟨h1, h2⟩ => ⟨hint_Iio.mpr h1, hint_Ioi.mpr h2⟩,
        fun ⟨h1, h2⟩ => ⟨hint_Iio.mp h1, hint_Ioi.mp h2⟩⟩
    refine ⟨hiff, ?_⟩
    by_cases hg : Integrable g
    · have hF : Integrable F := hiff.mpr hg
      rw [← setIntegral_univ, ← setIntegral_univ (f := g),
        ← setIntegral_congr_set hae_u, ← setIntegral_congr_set hae_0,
        setIntegral_union hdisj_u measurableSet_Ioi (hF.integrableOn) (hF.integrableOn),
        setIntegral_union hdisj_0 measurableSet_Ioi (hg.integrableOn) (hg.integrableOn),
        ← heq_Iio, ← heq_Ioi]
    · have hF : ¬ Integrable F := fun h => hg (hiff.mp h)
      rw [integral_undef hF, integral_undef hg]

/-- Exact pointwise Jacobian identity linking `pairKernel c u u'` to `tauIntegrand c (u, u₂)` under
`u₂ = u² + f_c(u, 1) / (u' - u)` whenever `u' ≠ u` and `f_c(u, 1) ≠ 0`. -/
lemma pairKernel_eq_mobius_tauIntegrand (c : CubicCoeffs) {u u' : ℝ}
    (hu' : u' ≠ u) (hf : realCubic c u 1 ≠ 0) :
    pairKernel c u u' =
      (|realCubic c u 1| / (u' - u) ^ 2) *
        tauIntegrand c (u, u ^ 2 + realCubic c u 1 / (u' - u)) := by
  have hsub_ne : u' - u ≠ 0 := sub_ne_zero.mpr hu'
  have habs_sub : 0 < |u' - u| := abs_pos.mpr hsub_ne
  have habs_f : 0 < |realCubic c u 1| := abs_pos.mpr hf
  unfold pairKernel tauIntegrand pairDenom
  dsimp only
  set κ : ℝ := realCubic c u 1
  set u₂ : ℝ := u ^ 2 + κ / (u' - u)
  have hu₂_num : u₂ = (u' * u ^ 2 + ((c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u + (c.a3 : ℝ))) / (u' - u) := by
    dsimp [u₂, κ]; unfold realCubic; field_simp [hsub_ne]; ring
  have hQ0 : u₂ - u ^ 2 = κ / (u' - u) := by dsimp [u₂]; ring
  have hQ1 : u * u₂ + (c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u + (c.a3 : ℝ) = u' * κ / (u' - u) := by
    dsimp [u₂, κ]; unfold realCubic; field_simp [hsub_ne]; ring
  rw [hQ0, hQ1]
  have hmax_Q : max |κ / (u' - u)| |u' * κ / (u' - u)| = (|κ| / |u' - u|) * max |u'| 1 := by
    rw [abs_div, abs_div, abs_mul]
    have h1 : |κ| / |u' - u| = (|κ| / |u' - u|) * 1 := (mul_one _).symm
    have h2 : |u'| * |κ| / |u' - u| = (|κ| / |u' - u|) * |u'| := by ring
    conv_lhs => lhs; rw [h1]
    conv_lhs => rhs; rw [h2]
    rw [← real_mul_max (by positivity), max_comm]
  have hmax_u : max (1 : ℝ) (max |u| |u₂|) =
      |u' - u|⁻¹ * max (|u' - u| * max |u| 1)
        |u' * u ^ 2 + ((c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u + (c.a3 : ℝ))| := by
    rw [hu₂_num, abs_div]
    set N : ℝ := |u' * u ^ 2 + ((c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u + (c.a3 : ℝ))|
    rw [real_mul_max (inv_nonneg.mpr habs_sub.le),
      inv_mul_cancel_left₀ habs_sub.ne',
      div_eq_inv_mul,
      ← max_assoc, max_comm (1 : ℝ) |u|]
  rw [hmax_Q, hmax_u]
  set M1 : ℝ := max (|u' - u| * max |u| 1)
    |u' * u ^ 2 + ((c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u + (c.a3 : ℝ))|
  set M2 : ℝ := max |u'| 1
  have hcleanup :
      |u' * 1 - 1 * u| * max |u| |1| = |u' - u| * max |u| 1 ∧
      |u' * u ^ 2 + 1 * ((c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u * 1 + (c.a3 : ℝ) * 1 ^ 2)| =
        |u' * u ^ 2 + ((c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u + (c.a3 : ℝ))| ∧
      max |u'| |1| = M2 := by
    refine ⟨by simp, by ring_nf, by dsimp [M2]; simp⟩
  rw [hcleanup.1, hcleanup.2.1, hcleanup.2.2]
  change (M1 * M2)⁻¹ = (|κ| / (u' - u) ^ 2) * ((|u' - u|⁻¹ * M1) * ((|κ| / |u' - u|) * M2))⁻¹
  have hsq : (u' - u) ^ 2 = |u' - u| * |u' - u| := by rw [← sq, sq_abs]
  rw [hsq]
  have hpos_k : |κ| ≠ 0 := habs_f.ne'
  have hpos_s : |u' - u| ≠ 0 := habs_sub.ne'
  by_cases hM : M1 * M2 = 0
  · rcases mul_eq_zero.mp hM with hM1 | hM2
    · simp [hM1]
    · simp [hM2]
  · have hM1 : M1 ≠ 0 := left_ne_zero_of_mul hM
    have hM2 : M2 ≠ 0 := right_ne_zero_of_mul hM
    field_simp [hpos_k, hpos_s, hM1, hM2]

/-- Slice equivalence: for every `u ∈ ℝ` with `f_c(u, 1) ≠ 0`, `u' ↦ pairKernel c u u'` is
integrable if and only if `u₂ ↦ tauIntegrand c (u, u₂)` is integrable, with equal integrals. -/
theorem pairKernel_slice_eq_tauIntegrand_slice (c : CubicCoeffs) {u : ℝ}
    (hf : realCubic c u 1 ≠ 0) :
    (Integrable (fun u' : ℝ => pairKernel c u u') ↔
        Integrable (fun u₂ : ℝ => tauIntegrand c (u, u₂))) ∧
      (∫ u' : ℝ, pairKernel c u u') = ∫ u₂ : ℝ, tauIntegrand c (u, u₂) := by
  have hm := integral_mobius_shift_one_dim (u ^ 2) u hf (fun u₂ => tauIntegrand c (u, u₂))
  have hae : (fun u' : ℝ => pairKernel c u u') =ᵐ[volume]
      (fun u' : ℝ => (|realCubic c u 1| / (u' - u) ^ 2) *
        tauIntegrand c (u, u ^ 2 + realCubic c u 1 / (u' - u))) := by
    have hcompl : ∀ᵐ u' ∂volume, u' ≠ u := by
      rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hcompl] with u' hu'
    exact pairKernel_eq_mobius_tauIntegrand c hu' hf
  exact ⟨(integrable_congr hae).trans hm.1, (integral_congr_ae hae).trans hm.2⟩


/-! ### Section 3: Integrability of `pairKernel` on `ℝ × ℝ`, Fubini Equivalence, and `tauInfty_pos` -/

private lemma subadditive_rpow_two_thirds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (2 / 3 : ℝ) ≤ a ^ (2 / 3 : ℝ) + b ^ (2 / 3 : ℝ) := by
  set x : ℝ := a ^ (1 / 3 : ℝ)
  set y : ℝ := b ^ (1 / 3 : ℝ)
  have hx0 : 0 ≤ x := Real.rpow_nonneg ha _
  have hy0 : 0 ≤ y := Real.rpow_nonneg hb _
  have hx3 : x ^ 3 = a := by
    dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have hy3 : y ^ 3 = b := by
    dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
  have hx2 : x ^ 2 = a ^ (2 / 3 : ℝ) := by
    dsimp [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have hy2 : y ^ 2 = b ^ (2 / 3 : ℝ) := by
    dsimp [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb]; norm_num
  rw [← hx2, ← hy2]
  have h1 : ((a + b) ^ (2 / 3 : ℝ)) ^ 3 = (x ^ 3 + y ^ 3) ^ 2 := by
    rw [hx3, hy3, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity),
      show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hle3 : ((a + b) ^ (2 / 3 : ℝ)) ^ 3 ≤ (x ^ 2 + y ^ 2) ^ 3 := by
    rw [h1]
    have hdiff : (x ^ 2 + y ^ 2) ^ 3 - (x ^ 3 + y ^ 3) ^ 2 =
        x ^ 2 * y ^ 2 * (2 * x ^ 2 + 2 * y ^ 2 + (x - y) ^ 2) := by ring
    have hnn : 0 ≤ x ^ 2 * y ^ 2 * (2 * x ^ 2 + 2 * y ^ 2 + (x - y) ^ 2) := by positivity
    linarith
  by_contra hlt
  push Not at hlt
  have hgt3 : (x ^ 2 + y ^ 2) ^ 3 < ((a + b) ^ (2 / 3 : ℝ)) ^ 3 :=
    pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  linarith

private lemma pairDenom_affine_lower_bound (c : CubicCoeffs) (u u' : ℝ) :
    let U := max |u| 1
    let U' := max |u'| 1
    (|realCubic c u 1| / (2 * U) + |u' - u| * U) * U' ≤
      4 * pairDenom c (u, 1) (u', 1) := by
  intro U U'
  have hU1 : 1 ≤ U := le_max_right _ _
  have hU'1 : 1 ≤ U' := le_max_right _ _
  unfold pairDenom
  have hsimp1 : |u' * 1 - 1 * u| * max |u| |1| = |u' - u| * U := by
    dsimp [U]; simp
  have hsimp2 : max |u'| |1| = U' := by dsimp [U']; simp
  rw [hsimp1, hsimp2]
  set A : ℝ := (c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u * 1 + (c.a3 : ℝ) * 1 ^ 2
  set M1 : ℝ := max (|u' - u| * U) |u' * u ^ 2 + 1 * A|
  have hM1_1 : |u' - u| * U ≤ M1 := le_max_left _ _
  have hM1_2 : |u' * u ^ 2 + 1 * A| ≤ M1 := le_max_right _ _
  have hf_eq : realCubic c u 1 = (u' * u ^ 2 + 1 * A) - u ^ 2 * (u' - u) := by
    dsimp [A]; unfold realCubic; ring
  have hu2_le : u ^ 2 ≤ U ^ 2 := by
    rw [← sq_abs]
    have : |u| ≤ U := le_max_left _ _
    nlinarith [abs_nonneg u]
  have hf_le : |realCubic c u 1| ≤ 2 * U * M1 := by
    rw [hf_eq]
    calc |(u' * u ^ 2 + 1 * A) - u ^ 2 * (u' - u)|
        ≤ |u' * u ^ 2 + 1 * A| + |u ^ 2 * (u' - u)| := abs_sub _ _
      _ = |u' * u ^ 2 + 1 * A| + u ^ 2 * |u' - u| := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg u)]
      _ ≤ 1 * M1 + U ^ 2 * |u' - u| := by
          have : u ^ 2 * |u' - u| ≤ U ^ 2 * |u' - u| :=
            mul_le_mul_of_nonneg_right hu2_le (abs_nonneg _)
          linarith
      _ ≤ U * M1 + U * (|u' - u| * U) := by
          have hM1_nn : 0 ≤ M1 := le_trans (by positivity) hM1_1
          have : 1 * M1 ≤ U * M1 := mul_le_mul_of_nonneg_right hU1 hM1_nn
          linarith
      _ ≤ U * M1 + U * M1 := by
          have : U * (|u' - u| * U) ≤ U * M1 := mul_le_mul_of_nonneg_left hM1_1 (by positivity)
          linarith
      _ = 2 * U * M1 := by ring
  have hα_le : |realCubic c u 1| / (2 * U) ≤ M1 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hsum_le : |realCubic c u 1| / (2 * U) + |u' - u| * U ≤ 4 * M1 := by
    have hM1_nn : 0 ≤ M1 := le_trans (by positivity) hM1_1
    linarith
  calc (|realCubic c u 1| / (2 * U) + |u' - u| * U) * U'
      ≤ (4 * M1) * U' := mul_le_mul_of_nonneg_right hsum_le (by positivity)
    _ = 4 * (M1 * U') := by ring

private lemma rpow_one_third_mul_inv_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    x ^ (-1 / 3 : ℝ) * y⁻¹ ≤ x ^ (-4 / 3 : ℝ) + y ^ (-4 / 3 : ℝ) := by
  have hx_pos : 0 < x := by positivity
  have hy_pos : 0 < y := by positivity
  have hy_rpow : y⁻¹ = y ^ (-1 : ℝ) := (Real.rpow_neg_one y).symm
  rcases le_total x y with hxy | hyx
  · have h1 : y⁻¹ ≤ x⁻¹ := inv_anti₀ hx_pos hxy
    have h2 : x ^ (-1 / 3 : ℝ) * y⁻¹ ≤ x ^ (-4 / 3 : ℝ) := by
      calc x ^ (-1 / 3 : ℝ) * y⁻¹
          ≤ x ^ (-1 / 3 : ℝ) * x⁻¹ := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx_pos.le _)
        _ = x ^ (-1 / 3 : ℝ) * x ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
        _ = x ^ (-4 / 3 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
    linarith [Real.rpow_nonneg hy_pos.le (-4 / 3 : ℝ)]
  · have h1 : x ^ (-1 / 3 : ℝ) ≤ y ^ (-1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hy_pos hyx (by norm_num)
    have h2 : x ^ (-1 / 3 : ℝ) * y⁻¹ ≤ y ^ (-4 / 3 : ℝ) := by
      calc x ^ (-1 / 3 : ℝ) * y⁻¹
          ≤ y ^ (-1 / 3 : ℝ) * y⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = y ^ (-1 / 3 : ℝ) * y ^ (-1 : ℝ) := by rw [hy_rpow]
        _ = y ^ (-4 / 3 : ℝ) := by rw [← Real.rpow_add hy_pos]; norm_num
    linarith [Real.rpow_nonneg hx_pos.le (-4 / 3 : ℝ)]

private lemma integrable_max_abs_one_rpow_neg {p : ℝ} (hp : p < -1) :
    Integrable (fun t : ℝ => (max |t| 1) ^ p) := by
  have hcont : Continuous (fun t : ℝ => (max |t| 1) ^ p) := by
    refine Continuous.rpow_const (continuous_abs.max continuous_const) (fun t => Or.inl ?_)
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hIcc : IntegrableOn (fun t : ℝ => (max |t| 1) ^ p) (Icc (-1) 1) :=
    hcont.integrableOn_Icc
  have hIoi : IntegrableOn (fun t : ℝ => (max |t| 1) ^ p) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt hp zero_lt_one).congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht1 : 1 < t := ht
    rw [abs_of_pos (by linarith), max_eq_left ht1.le]
  have hIio : IntegrableOn (fun t : ℝ => (max |t| 1) ^ p) (Iio (-1)) := by
    have hneg : IntegrableOn (fun t : ℝ => ((-t) ^ p)) (Iio (-1)) := by
      have himg : (- ·) '' (Ioi (1 : ℝ)) = Iio (-1 : ℝ) := by
        ext x; simp only [mem_image, mem_Ioi, mem_Iio]
        exact ⟨fun ⟨y, hy, hyx⟩ => by linarith, fun hx => ⟨-x, by linarith, neg_neg x⟩⟩
      rw [← himg]
      refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn
        (fun t : ℝ => (-t) ^ p)).mpr ?_
      simpa using integrableOn_Ioi_rpow_of_lt hp zero_lt_one
    refine hneg.congr_fun (fun t ht => ?_) measurableSet_Iio
    have ht1 : t < -1 := ht
    rw [abs_of_neg (by linarith), max_eq_left (by linarith)]
  have huniv : (Iio (-1 : ℝ) ∪ Icc (-1) 1 ∪ Ioi 1 : Set ℝ) = univ := by
    ext t; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
    rcases lt_or_ge t (-1) with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt t 1 with h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr h2
  rw [← integrableOn_univ, ← huniv]
  exact (hIio.union hIcc).union hIoi

private lemma pairKernel_slice_integrable_and_bound (c : CubicCoeffs) {u : ℝ}
    (hf : realCubic c u 1 ≠ 0) :
    let U := max |u| 1
    Integrable (fun u' : ℝ => pairKernel c u u') ∧
      (∫ u' : ℝ, pairKernel c u u') ≤
        160 * |realCubic c u 1| ^ (-2 / 3 : ℝ) * U ^ (1 / 3 : ℝ) := by
  intro U
  have hU_pos : 0 < U := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hU1 : 1 ≤ U := le_max_right _ _
  set α : ℝ := |realCubic c u 1| / (2 * U)
  have hα_pos : 0 < α := div_pos (abs_pos.mpr hf) (by positivity)
  set Φ : ℝ → ℝ := fun u' =>
    4 * α ^ (-2 / 3 : ℝ) * U ^ (-1 / 3 : ℝ) *
      (max (α / U + |u' - u|) 1 ^ (-4 / 3 : ℝ) +
        (max |u'| 1) ^ (-4 / 3 : ℝ) +
        (Icc (u - 1) (u + 1)).indicator (fun t => (α / U + |t - u|) ^ (-1 / 3 : ℝ)) u')
  have hpt : ∀ u' : ℝ, pairKernel c u u' ≤ Φ u' := by
    intro u'
    set U' : ℝ := max |u'| 1
    have hU'1 : 1 ≤ U' := le_max_right _ _
    have hlb := pairDenom_affine_lower_bound c u u'
    change (α + |u' - u| * U) * U' ≤ 4 * pairDenom c (u, 1) (u', 1) at hlb
    have hS_pos : 0 < (α + |u' - u| * U) * U' := by positivity
    have hD_pos : 0 < pairDenom c (u, 1) (u', 1) := by linarith
    have hk_le1 : pairKernel c u u' ≤ 4 * ((α + |u' - u| * U) * U')⁻¹ := by
      unfold pairKernel
      rw [← div_eq_mul_inv]
      rw [le_div_iff₀ hS_pos]
      calc (pairDenom c (u, 1) (u', 1))⁻¹ * ((α + |u' - u| * U) * U')
          ≤ (pairDenom c (u, 1) (u', 1))⁻¹ * (4 * pairDenom c (u, 1) (u', 1)) :=
            mul_le_mul_of_nonneg_left hlb (inv_nonneg.mpr hD_pos.le)
        _ = 4 := by field_simp [hD_pos.ne']
    have hsplit : α + |u' - u| * U ≥
        α ^ (2 / 3 : ℝ) * U ^ (1 / 3 : ℝ) * (α / U + |u' - u|) ^ (1 / 3 : ℝ) := by
      have heq1 : α + |u' - u| * U =
          (α + |u' - u| * U) ^ (2 / 3 : ℝ) * (α + |u' - u| * U) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      have hge1 : α ^ (2 / 3 : ℝ) ≤ (α + |u' - u| * U) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow hα_pos.le (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hU_pos.le))
          (by norm_num)
      have heq2 : (α + |u' - u| * U) ^ (1 / 3 : ℝ) =
          U ^ (1 / 3 : ℝ) * (α / U + |u' - u|) ^ (1 / 3 : ℝ) := by
        have hnn_rhs : 0 ≤ α / U + |u' - u| :=
          add_nonneg (div_nonneg hα_pos.le hU_pos.le) (abs_nonneg _)
        rw [← Real.mul_rpow hU_pos.le hnn_rhs]
        congr 1; field_simp [hU_pos.ne']
      rw [heq1, heq2, ← mul_assoc]
      have hnn_tail : 0 ≤ U ^ (1 / 3 : ℝ) * (α / U + |u' - u|) ^ (1 / 3 : ℝ) :=
        mul_nonneg (Real.rpow_nonneg hU_pos.le _)
          (Real.rpow_nonneg (add_nonneg (div_nonneg hα_pos.le hU_pos.le) (abs_nonneg _)) _)
      calc α ^ (2 / 3 : ℝ) * U ^ (1 / 3 : ℝ) * (α / U + |u' - u|) ^ (1 / 3 : ℝ)
          = α ^ (2 / 3 : ℝ) * (U ^ (1 / 3 : ℝ) * (α / U + |u' - u|) ^ (1 / 3 : ℝ)) := by ring
        _ ≤ (α + |u' - u| * U) ^ (2 / 3 : ℝ) * (U ^ (1 / 3 : ℝ) * (α / U + |u' - u|) ^ (1 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right hge1 hnn_tail
        _ = (α + |u' - u| * U) ^ (2 / 3 : ℝ) * U ^ (1 / 3 : ℝ) * (α / U + |u' - u|) ^ (1 / 3 : ℝ) := by
            ring
    have hk_le2 : pairKernel c u u' ≤
        4 * α ^ (-2 / 3 : ℝ) * U ^ (-1 / 3 : ℝ) *
          ((α / U + |u' - u|) ^ (-1 / 3 : ℝ) * U'⁻¹) := by
      have hnn_div : 0 ≤ α / U + |u' - u| :=
        add_nonneg (div_nonneg hα_pos.le hU_pos.le) (abs_nonneg _)
      have hpos_div : 0 < α / U + |u' - u| :=
        add_pos_of_pos_of_nonneg (div_pos hα_pos hU_pos) (abs_nonneg _)
      have hprod_pos : 0 < α ^ (2 / 3 : ℝ) * U ^ (1 / 3 : ℝ) *
          (α / U + |u' - u|) ^ (1 / 3 : ℝ) * U' := by positivity
      have hinv_le : ((α + |u' - u| * U) * U')⁻¹ ≤
          (α ^ (2 / 3 : ℝ) * U ^ (1 / 3 : ℝ) *
            (α / U + |u' - u|) ^ (1 / 3 : ℝ) * U')⁻¹ :=
        inv_anti₀ hprod_pos (mul_le_mul_of_nonneg_right hsplit (by positivity))
      refine hk_le1.trans ((mul_le_mul_of_nonneg_left hinv_le (by norm_num)).trans ?_)
      rw [mul_inv, mul_inv, mul_inv,
        ← Real.rpow_neg hα_pos.le, ← Real.rpow_neg hU_pos.le,
        ← Real.rpow_neg hnn_div]
      norm_num
      ring_nf
      exact le_rfl
    refine hk_le2.trans ?_
    dsimp only [Φ]
    gcongr
    by_cases hmem : u' ∈ Icc (u - 1) (u + 1)
    · rw [indicator_of_mem hmem]
      have hU'inv : U'⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hU'1
      have h1 : (α / U + |u' - u|) ^ (-1 / 3 : ℝ) * U'⁻¹ ≤
          (α / U + |u' - u|) ^ (-1 / 3 : ℝ) := by
        calc (α / U + |u' - u|) ^ (-1 / 3 : ℝ) * U'⁻¹
            ≤ (α / U + |u' - u|) ^ (-1 / 3 : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left hU'inv (Real.rpow_nonneg (by positivity) _)
          _ = (α / U + |u' - u|) ^ (-1 / 3 : ℝ) := mul_one _
      have hnn1 : 0 ≤ max (α / U + |u' - u|) 1 ^ (-4 / 3 : ℝ) :=
        Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
      have hnn2 : 0 ≤ U' ^ (-4 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
      dsimp only [U'] at hnn2
      linarith
    · rw [indicator_of_notMem hmem, add_zero]
      have hgt1 : 1 < |u' - u| := by
        rw [mem_Icc, not_and_or] at hmem
        rcases hmem with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hge1 : 1 ≤ α / U + |u' - u| := by linarith [div_pos hα_pos hU_pos]
      have hmax_eq : max (α / U + |u' - u|) 1 = α / U + |u' - u| := max_eq_left hge1
      rw [hmax_eq]
      exact rpow_one_third_mul_inv_le hge1 hU'1
  -- Integrability and explicit upper bound on ∫ Φ
  set β : ℝ := α / U
  have hβ_pos : 0 < β := div_pos hα_pos hU_pos
  have hint_max0 := integrable_max_abs_one_rpow_neg (by norm_num : (-4 / 3 : ℝ) < -1)
  have hint_term1 : Integrable (fun u' : ℝ => max (β + |u' - u|) 1 ^ (-4 / 3 : ℝ)) := by
    have hshift : Integrable (fun u' : ℝ => (max |u' - u| 1) ^ (-4 / 3 : ℝ)) :=
      hint_max0.comp_sub_right u
    refine hshift.mono'
      ((Continuous.rpow_const
        (((continuous_const.add (continuous_id.sub continuous_const).abs).max continuous_const))
        (fun _ => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u' => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _)]
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (max_le_max (by linarith) le_rfl) (by norm_num)
  have hint_term2 : Integrable (fun u' : ℝ => (max |u'| 1) ^ (-4 / 3 : ℝ)) := hint_max0
  have hcont_t3 : Continuous (fun t : ℝ => (β + |t - u|) ^ (-1 / 3 : ℝ)) :=
    Continuous.rpow_const (continuous_const.add (continuous_id.sub continuous_const).abs)
      (fun _ => Or.inl (ne_of_gt (by positivity)))
  have hint_term3 : Integrable
      ((Icc (u - 1) (u + 1)).indicator (fun t => (β + |t - u|) ^ (-1 / 3 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr hcont_t3.integrableOn_Icc
  have hint_Φ : Integrable Φ := by
    dsimp only [Φ]
    change Integrable (fun u' => (4 * α ^ (-2 / 3 : ℝ) * U ^ (-1 / 3 : ℝ)) *
      (max (β + |u' - u|) 1 ^ (-4 / 3 : ℝ) + (max |u'| 1) ^ (-4 / 3 : ℝ) +
        (Icc (u - 1) (u + 1)).indicator (fun t => (β + |t - u|) ^ (-1 / 3 : ℝ)) u'))
    exact ((hint_term1.add hint_term2).add hint_term3).const_mul _
  have hmeas_pk : AEStronglyMeasurable (fun u' : ℝ => pairKernel c u u') volume := by
    unfold pairKernel
    have hc_den : Continuous (fun u' : ℝ => pairDenom c (u, 1) (u', 1)) := by
      unfold pairDenom; fun_prop
    exact hc_den.measurable.inv.aestronglyMeasurable
  have hint_pk : Integrable (fun u' : ℝ => pairKernel c u u') :=
    hint_Φ.mono' hmeas_pk (Filter.Eventually.of_forall fun u' => by
      rw [Real.norm_of_nonneg (pairKernel_nonneg c u u')]
      exact hpt u')
  refine ⟨hint_pk, ?_⟩
  -- Bound each of the three integrals by explicit constants (8, 8, 3)!
  have hI0_le : (∫ t : ℝ, (max |t| 1) ^ (-4 / 3 : ℝ)) ≤ 8 := by
    have huniv : (Iio (-1 : ℝ) ∪ Icc (-1) 1 ∪ Ioi 1 : Set ℝ) = univ := by
      ext t; simp only [mem_union, mem_Iio, mem_Icc, mem_Ioi, mem_univ, iff_true]
      rcases lt_or_ge t (-1) with h1 | h1
      · exact Or.inl (Or.inl h1)
      · rcases le_or_gt t 1 with h2 | h2
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr h2
    have hdisj1 : Disjoint (Iio (-1 : ℝ)) (Icc (-1) 1) :=
      disjoint_left.mpr fun t ht1 ht2 => by linarith [mem_Iio.mp ht1, (mem_Icc.mp ht2).1]
    have hdisj2 : Disjoint (Iio (-1 : ℝ) ∪ Icc (-1) 1) (Ioi 1) :=
      disjoint_left.mpr fun t ht1 ht2 => by
        rcases ht1 with h | h
        · linarith [mem_Iio.mp h, mem_Ioi.mp ht2]
        · linarith [(mem_Icc.mp h).2, mem_Ioi.mp ht2]
    rw [← setIntegral_univ, ← huniv,
      setIntegral_union hdisj2 measurableSet_Ioi hint_max0.integrableOn hint_max0.integrableOn,
      setIntegral_union hdisj1 measurableSet_Icc hint_max0.integrableOn hint_max0.integrableOn]
    have hmid : (∫ t in Icc (-1 : ℝ) 1, (max |t| 1) ^ (-4 / 3 : ℝ)) ≤ 2 := by
      have hle1 : ∀ t ∈ Icc (-1 : ℝ) 1, (max |t| 1) ^ (-4 / 3 : ℝ) ≤ 1 := fun t _ =>
        Real.rpow_le_one_of_one_le_of_nonpos (le_max_right _ _) (by norm_num)
      have hfin : volume (Icc (-1 : ℝ) 1) ≠ ⊤ := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      calc (∫ t in Icc (-1 : ℝ) 1, (max |t| 1) ^ (-4 / 3 : ℝ))
          ≤ ∫ _ in Icc (-1 : ℝ) 1, (1 : ℝ) :=
            setIntegral_mono_on hint_max0.integrableOn (integrableOn_const hfin) measurableSet_Icc hle1
        _ = 2 := by simp; norm_num
    have hright : (∫ t in Ioi (1 : ℝ), (max |t| 1) ^ (-4 / 3 : ℝ)) = 3 := by
      have heq : EqOn (fun t : ℝ => (max |t| 1) ^ (-4 / 3 : ℝ)) (fun t : ℝ => t ^ (-4 / 3 : ℝ)) (Ioi 1) :=
        fun t ht => by
          have ht1 : 1 < t := ht
          dsimp only
          rw [abs_of_pos (by linarith), max_eq_left ht1.le]
      rw [setIntegral_congr_fun measurableSet_Ioi heq,
        integral_Ioi_rpow_of_lt (by norm_num : (-4 / 3 : ℝ) < -1) zero_lt_one]
      norm_num
    have hleft : (∫ t in Iio (-1 : ℝ), (max |t| 1) ^ (-4 / 3 : ℝ)) = 3 := by
      have himg : (- ·) '' (Ioi (1 : ℝ)) = Iio (-1 : ℝ) := by
        ext x; simp only [mem_image, mem_Ioi, mem_Iio]
        exact ⟨fun ⟨y, hy, hyx⟩ => by linarith, fun hx => ⟨-x, by linarith, neg_neg x⟩⟩
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
      simpa using hright
    linarith
  have hI1_le : (∫ u' : ℝ, max (β + |u' - u|) 1 ^ (-4 / 3 : ℝ)) ≤ 8 := by
    calc (∫ u' : ℝ, max (β + |u' - u|) 1 ^ (-4 / 3 : ℝ))
        ≤ ∫ u' : ℝ, (max |u' - u| 1) ^ (-4 / 3 : ℝ) := by
          refine integral_mono hint_term1 (hint_max0.comp_sub_right u) fun u' => ?_
          exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
            (max_le_max (by linarith) le_rfl) (by norm_num)
      _ = ∫ t : ℝ, (max |t| 1) ^ (-4 / 3 : ℝ) :=
          integral_sub_right_eq_self (fun t : ℝ => (max |t| 1) ^ (-4 / 3 : ℝ)) u
      _ ≤ 8 := hI0_le
  have hI3_le : (∫ u' : ℝ,
      (Icc (u - 1) (u + 1)).indicator (fun t => (β + |t - u|) ^ (-1 / 3 : ℝ)) u') ≤ 3 := by
    rw [integral_indicator measurableSet_Icc]
    -- Translate by u to [-1, 1], split into [-1, 0] and [0, 1], and apply FTC on [0, 1]!
    have himg_shift : (· + u) '' (Icc (-1 : ℝ) 1) = Icc (u - 1) (u + 1) := by
      ext x; simp only [mem_image, mem_Icc]
      exact ⟨fun ⟨y, ⟨h1, h2⟩, hyx⟩ => ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ => ⟨x - u, ⟨by linarith, by linarith⟩, sub_add_cancel x u⟩⟩
    rw [← himg_shift, integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
      (fun x _ => ((hasDerivAt_id' x).add_const u).hasDerivWithinAt) (add_left_injective u).injOn]
    simp only [abs_one, one_smul, add_sub_cancel_right]
    have hcont0 : Continuous (fun x : ℝ => (β + |x|) ^ (-1 / 3 : ℝ)) :=
      Continuous.rpow_const (continuous_const.add continuous_abs)
        (fun _ => Or.inl (ne_of_gt (by positivity)))
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont0.intervalIntegrable (-1) 0) (hcont0.intervalIntegrable 0 1)]
    have hsym_half : (∫ x in (-1 : ℝ)..0, (β + |x|) ^ (-1 / 3 : ℝ)) =
        ∫ x in (0 : ℝ)..1, (β + |x|) ^ (-1 / 3 : ℝ) := by
      simpa [abs_neg] using (intervalIntegral.integral_comp_neg (fun x => (β + |x|) ^ (-1 / 3 : ℝ))
        (a := -1) (b := 0))
    rw [hsym_half]
    have hpos_half : (∫ x in (0 : ℝ)..1, (β + |x|) ^ (-1 / 3 : ℝ)) =
        (3 / 2) * ((β + 1) ^ (2 / 3 : ℝ) - β ^ (2 / 3 : ℝ)) := by
      have hcongr : Set.EqOn (fun x : ℝ => (β + |x|) ^ (-1 / 3 : ℝ))
          (fun x : ℝ => (β + x) ^ (-1 / 3 : ℝ)) (Set.uIcc 0 1) := by
        intro x hx; rw [Set.uIcc_of_le zero_le_one] at hx
        dsimp only
        rw [abs_of_nonneg hx.1]
      rw [intervalIntegral.integral_congr hcongr]
      have hF_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => (3 / 2 : ℝ) * (β + t) ^ (2 / 3 : ℝ))
            ((β + x) ^ (-1 / 3 : ℝ)) x := by
        intro x hx
        rw [Set.uIcc_of_le zero_le_one] at hx
        have hnn_x : 0 ≤ x := hx.1
        have hpos_bx : 0 < β + x := by linarith
        have hd := (((hasDerivAt_id' x).const_add β).rpow_const (p := (2 / 3 : ℝ))
          (Or.inl hpos_bx.ne')).const_mul (3 / 2 : ℝ)
        have hd_val : (3 / 2 : ℝ) * (1 * (2 / 3 : ℝ) * (β + x) ^ ((2 / 3 : ℝ) - 1)) =
            (β + x) ^ (-1 / 3 : ℝ) := by
          rw [show (2 / 3 : ℝ) - 1 = -1 / 3 by norm_num]; ring
        rwa [hd_val] at hd
      have hint_pos : IntervalIntegrable (fun x : ℝ => (β + x) ^ (-1 / 3 : ℝ)) volume 0 1 := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le zero_le_one]
        intro x hx
        have hnn_x : 0 ≤ x := hx.1
        exact (ContinuousAt.rpow_const (continuousAt_const.add continuousAt_id)
          (Or.inl (by linarith : β + x ≠ 0))).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_pos, add_zero]
      ring
    rw [hpos_half]
    have hsubadd := subadditive_rpow_two_thirds hβ_pos.le zero_le_one
    rw [Real.one_rpow] at hsubadd
    linarith
  -- Combine ∫ pairKernel ≤ ∫ Φ ≤ 4 * α^(-2/3) * U^(-1/3) * (8 + 8 + 3) ≤ 128 * |f|^(-2/3) * U^(1/3)
  have hI_pk_le : (∫ u' : ℝ, pairKernel c u u') ≤
      (4 * α ^ (-2 / 3 : ℝ) * U ^ (-1 / 3 : ℝ)) * 19 := by
    calc (∫ u' : ℝ, pairKernel c u u')
        ≤ ∫ u' : ℝ, Φ u' := integral_mono hint_pk hint_Φ hpt
      _ = (4 * α ^ (-2 / 3 : ℝ) * U ^ (-1 / 3 : ℝ)) *
            ((∫ u', max (β + |u' - u|) 1 ^ (-4 / 3 : ℝ)) +
              (∫ u', (max |u'| 1) ^ (-4 / 3 : ℝ)) +
              (∫ u', (Icc (u - 1) (u + 1)).indicator (fun t => (β + |t - u|) ^ (-1 / 3 : ℝ)) u')) := by
          have hΦ_eq : Φ = fun u' => (4 * α ^ (-2 / 3 : ℝ) * U ^ (-1 / 3 : ℝ)) *
              ((max (β + |u' - u|) 1 ^ (-4 / 3 : ℝ) + (max |u'| 1) ^ (-4 / 3 : ℝ)) +
                (Icc (u - 1) (u + 1)).indicator (fun t => (β + |t - u|) ^ (-1 / 3 : ℝ)) u') := by
            ext u'; dsimp [Φ, β]
          rw [hΦ_eq, integral_const_mul,
            integral_add (f := fun u' => max (β + |u' - u|) 1 ^ (-4 / 3 : ℝ) + (max |u'| 1) ^ (-4 / 3 : ℝ))
              (hint_term1.add hint_term2) hint_term3,
            integral_add hint_term1 hint_term2]
      _ ≤ (4 * α ^ (-2 / 3 : ℝ) * U ^ (-1 / 3 : ℝ)) * (8 + 8 + 3) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (4 * α ^ (-2 / 3 : ℝ) * U ^ (-1 / 3 : ℝ)) * 19 := by ring
  refine hI_pk_le.trans ?_
  have hα_rpow : α ^ (-2 / 3 : ℝ) =
      (2 : ℝ) ^ (2 / 3 : ℝ) * |realCubic c u 1| ^ (-2 / 3 : ℝ) * U ^ (2 / 3 : ℝ) := by
    dsimp [α]
    rw [div_eq_mul_inv, Real.mul_rpow (abs_nonneg _) (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      show -(-2 / 3 : ℝ) = 2 / 3 by norm_num,
      Real.mul_rpow zero_le_two hU_pos.le]
    ring
  have h2_le : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  rw [hα_rpow]
  have hU_comb : U ^ (2 / 3 : ℝ) * U ^ (-1 / 3 : ℝ) = U ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hU_pos]; norm_num
  calc 4 * ((2 : ℝ) ^ (2 / 3 : ℝ) * |realCubic c u 1| ^ (-2 / 3 : ℝ) * U ^ (2 / 3 : ℝ)) *
        U ^ (-1 / 3 : ℝ) * 19
      = (76 * (2 : ℝ) ^ (2 / 3 : ℝ)) * |realCubic c u 1| ^ (-2 / 3 : ℝ) *
          (U ^ (2 / 3 : ℝ) * U ^ (-1 / 3 : ℝ)) := by ring
    _ = (76 * (2 : ℝ) ^ (2 / 3 : ℝ)) * |realCubic c u 1| ^ (-2 / 3 : ℝ) * U ^ (1 / 3 : ℝ) := by
        rw [hU_comb]
    _ ≤ 160 * |realCubic c u 1| ^ (-2 / 3 : ℝ) * U ^ (1 / 3 : ℝ) := by
        have hpos_rhs : 0 ≤ |realCubic c u 1| ^ (-2 / 3 : ℝ) * U ^ (1 / 3 : ℝ) := by positivity
        nlinarith

/-- Global integrability of `(u, u') ↦ pairKernel c u u'` on `ℝ × ℝ` for every `NoRatRoot c`. -/
theorem integrable_pairKernel {c : CubicCoeffs} (hc : NoRatRoot c) :
    Integrable (fun p : ℝ × ℝ => pairKernel c p.1 p.2) := by
  have hmeas_2d : AEStronglyMeasurable (fun p : ℝ × ℝ => pairKernel c p.1 p.2)
      (volume.prod volume) := by
    unfold pairKernel pairDenom
    have hc1 : Continuous (fun p : ℝ × ℝ => p.1) := continuous_fst
    have hc2 : Continuous (fun p : ℝ × ℝ => p.2) := continuous_snd
    have hcont_denom : Continuous (fun p : ℝ × ℝ =>
        max (|p.2 * 1 - 1 * p.1| * max |p.1| |1|)
          |p.2 * p.1 ^ 2 + 1 * ((c.a1 : ℝ) * p.1 ^ 2 + (c.a2 : ℝ) * p.1 * 1 + (c.a3 : ℝ) * 1 ^ 2)| *
        max |p.2| |1|) := by fun_prop
    exact hcont_denom.measurable.inv.aestronglyMeasurable
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    MeasureTheory.integrable_prod_iff hmeas_2d]
  have hae_nz : ∀ᵐ u : ℝ ∂volume, realCubic c u 1 ≠ 0 := by
    rw [ae_iff]; simpa [not_not] using volume_realCubic_eq_zero hc
  refine ⟨?_, ?_⟩
  · filter_upwards [hae_nz] with u hu
    exact (pairKernel_slice_integrable_and_bound c hu).1
  · -- Dominate u ↦ ∫ u', ‖pairKernel c u u'‖ by 160 * |f(u)|^(-2/3) * (max |u| 1)^(1/3)
    set R : ℝ := 2 * (1 + |(c.a1 : ℝ)| + |(c.a2 : ℝ)| + |(c.a3 : ℝ)|)
    have hR1 : 2 ≤ R := by
      dsimp [R]; linarith [abs_nonneg (c.a1 : ℝ), abs_nonneg (c.a2 : ℝ), abs_nonneg (c.a3 : ℝ)]
    have hR_pos : 0 < R := by linarith
    set Ψ : ℝ → ℝ := fun u =>
      (Icc (-R) R).indicator (fun t => 160 * R ^ (1 / 3 : ℝ) * |realCubic c t 1| ^ (-2 / 3 : ℝ)) u +
      320 * (max |u| 1) ^ (-5 / 3 : ℝ)
    have hint_Ψ1 : Integrable
        ((Icc (-R) R).indicator (fun t => 160 * R ^ (1 / 3 : ℝ) * |realCubic c t 1| ^ (-2 / 3 : ℝ))) := by
      rw [integrable_indicator_iff measurableSet_Icc,
        show (-2 / 3 : ℝ) = -(2 / 3 : ℝ) by ring]
      exact (integrableOn_realCubic_rpow_neg hc hR_pos
        (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)).const_mul _
    have hint_Ψ2 : Integrable (fun u : ℝ => 320 * (max |u| 1) ^ (-5 / 3 : ℝ)) :=
      (integrable_max_abs_one_rpow_neg (by norm_num : (-5 / 3 : ℝ) < -1)).const_mul _
    have hint_Ψ : Integrable Ψ := hint_Ψ1.add hint_Ψ2
    have hmeas_slice : AEStronglyMeasurable
        (fun u : ℝ => ∫ u' : ℝ, ‖pairKernel c u u'‖) volume :=
      hmeas_2d.norm.integral_prod_right'
    refine hint_Ψ.mono' hmeas_slice ?_
    filter_upwards [hae_nz] with u hu
    have hnorm_eq : (∫ u' : ℝ, ‖pairKernel c u u'‖) = ∫ u' : ℝ, pairKernel c u u' := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u' => ?_)
      exact Real.norm_of_nonneg (pairKernel_nonneg c u u')
    have hslice_nn : 0 ≤ ∫ u' : ℝ, pairKernel c u u' :=
      integral_nonneg fun u' => pairKernel_nonneg c u u'
    rw [hnorm_eq, Real.norm_of_nonneg hslice_nn]
    refine (pairKernel_slice_integrable_and_bound c hu).2.trans ?_
    dsimp only [Ψ]
    by_cases hmem : u ∈ Icc (-R) R
    · rw [indicator_of_mem hmem]
      have hU_le_R : max |u| 1 ≤ R := max_le (abs_le.mpr hmem) (by linarith)
      have hU_rpow : (max |u| 1) ^ (1 / 3 : ℝ) ≤ R ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hU_le_R (by norm_num)
      have h1 : 160 * |realCubic c u 1| ^ (-2 / 3 : ℝ) * (max |u| 1) ^ (1 / 3 : ℝ) ≤
          160 * R ^ (1 / 3 : ℝ) * |realCubic c u 1| ^ (-2 / 3 : ℝ) := by
        have hnn : 0 ≤ 160 * |realCubic c u 1| ^ (-2 / 3 : ℝ) := by positivity
        calc 160 * |realCubic c u 1| ^ (-2 / 3 : ℝ) * (max |u| 1) ^ (1 / 3 : ℝ)
            ≤ 160 * |realCubic c u 1| ^ (-2 / 3 : ℝ) * R ^ (1 / 3 : ℝ) :=
              mul_le_mul_of_nonneg_left hU_rpow hnn
          _ = 160 * R ^ (1 / 3 : ℝ) * |realCubic c u 1| ^ (-2 / 3 : ℝ) := by ring
      have h2 : 0 ≤ 320 * (max |u| 1) ^ (-5 / 3 : ℝ) := by positivity
      linarith
    · rw [indicator_of_notMem hmem, zero_add]
      have habs_gt : R < |u| := by
        rw [mem_Icc, not_and_or] at hmem
        rcases hmem with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hu1 : 2 < |u| := lt_of_le_of_lt hR1 habs_gt
      have hU_eq : max |u| 1 = |u| := max_eq_left (by linarith)
      rw [hU_eq]
      -- For |u| > R = 2(1 + |a1| + |a2| + |a3|), |realCubic c u 1| ≥ |u|^3 / 2!
      have hf_ge : |u| ^ 3 / 2 ≤ |realCubic c u 1| := by
        have hrem_le : |(c.a1 : ℝ) * u ^ 2 * 1 + (c.a2 : ℝ) * u * 1 ^ 2 + (c.a3 : ℝ) * 1 ^ 3| ≤
            (|(c.a1 : ℝ)| + |(c.a2 : ℝ)| + |(c.a3 : ℝ)|) * |u| ^ 2 := by
          have h1 : |(c.a1 : ℝ) * u ^ 2 * 1 + (c.a2 : ℝ) * u * 1 ^ 2 + (c.a3 : ℝ) * 1 ^ 3| ≤
              |(c.a1 : ℝ)| * |u| ^ 2 + |(c.a2 : ℝ)| * |u| + |(c.a3 : ℝ)| := by
            calc |(c.a1 : ℝ) * u ^ 2 * 1 + (c.a2 : ℝ) * u * 1 ^ 2 + (c.a3 : ℝ) * 1 ^ 3|
                ≤ |(c.a1 : ℝ) * u ^ 2 * 1 + (c.a2 : ℝ) * u * 1 ^ 2| + |(c.a3 : ℝ) * 1 ^ 3| :=
                  abs_add_le _ _
              _ ≤ |(c.a1 : ℝ) * u ^ 2 * 1| + |(c.a2 : ℝ) * u * 1 ^ 2| + |(c.a3 : ℝ) * 1 ^ 3| := by
                  linarith [abs_add_le ((c.a1 : ℝ) * u ^ 2 * 1) ((c.a2 : ℝ) * u * 1 ^ 2)]
              _ = |(c.a1 : ℝ)| * |u| ^ 2 + |(c.a2 : ℝ)| * |u| + |(c.a3 : ℝ)| := by
                  simp [abs_mul, abs_pow]
          have hu_le2 : |u| ≤ |u| ^ 2 := by nlinarith
          have h1_le2 : 1 ≤ |u| ^ 2 := by nlinarith
          nlinarith [abs_nonneg (c.a1 : ℝ), abs_nonneg (c.a2 : ℝ), abs_nonneg (c.a3 : ℝ)]
        have hrem_half : (|(c.a1 : ℝ)| + |(c.a2 : ℝ)| + |(c.a3 : ℝ)|) * |u| ^ 2 ≤ |u| ^ 3 / 2 := by
          have hcoeff : |(c.a1 : ℝ)| + |(c.a2 : ℝ)| + |(c.a3 : ℝ)| ≤ |u| / 2 := by
            dsimp [R] at habs_gt; linarith
          have hpos2 : 0 ≤ |u| ^ 2 := sq_nonneg _
          calc (|(c.a1 : ℝ)| + |(c.a2 : ℝ)| + |(c.a3 : ℝ)|) * |u| ^ 2
              ≤ (|u| / 2) * |u| ^ 2 := mul_le_mul_of_nonneg_right hcoeff hpos2
            _ = |u| ^ 3 / 2 := by ring
        have htri : |u ^ 3| -
            |(c.a1 : ℝ) * u ^ 2 * 1 + (c.a2 : ℝ) * u * 1 ^ 2 + (c.a3 : ℝ) * 1 ^ 3| ≤
            |realCubic c u 1| := by
          unfold realCubic
          set rem : ℝ := (c.a1 : ℝ) * u ^ 2 * 1 + (c.a2 : ℝ) * u * 1 ^ 2 + (c.a3 : ℝ) * 1 ^ 3
          have heq : u ^ 3 + (c.a1 : ℝ) * u ^ 2 * 1 + (c.a2 : ℝ) * u * 1 ^ 2 + (c.a3 : ℝ) * 1 ^ 3 =
              u ^ 3 - (-rem) := by dsimp [rem]; ring
          rw [heq]
          have hsub_abs := abs_sub_abs_le_abs_sub (u ^ 3) (-rem)
          rw [abs_neg] at hsub_abs
          exact hsub_abs
        rw [abs_pow] at htri
        linarith
      have hf_rpow : |realCubic c u 1| ^ (-2 / 3 : ℝ) ≤
          (2 : ℝ) ^ (2 / 3 : ℝ) * |u| ^ (-2 : ℝ) := by
        have hpos_lhs : 0 < |u| ^ 3 / 2 := by positivity
        calc |realCubic c u 1| ^ (-2 / 3 : ℝ)
            ≤ (|u| ^ 3 / 2) ^ (-2 / 3 : ℝ) :=
              Real.rpow_le_rpow_of_nonpos hpos_lhs hf_ge (by norm_num)
          _ = (|u| ^ 3) ^ (-2 / 3 : ℝ) * ((2 : ℝ)⁻¹) ^ (-2 / 3 : ℝ) := by
              rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity)]
          _ = (2 : ℝ) ^ (2 / 3 : ℝ) * |u| ^ (-2 : ℝ) := by
              rw [← Real.rpow_natCast |u| 3, ← Real.rpow_mul (by positivity),
                Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
              norm_num; ring
      have h2_le : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hu_comb : |u| ^ (-2 : ℝ) * |u| ^ (1 / 3 : ℝ) = |u| ^ (-5 / 3 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      calc 160 * |realCubic c u 1| ^ (-2 / 3 : ℝ) * |u| ^ (1 / 3 : ℝ)
          ≤ 160 * ((2 : ℝ) ^ (2 / 3 : ℝ) * |u| ^ (-2 : ℝ)) * |u| ^ (1 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf_rpow (by norm_num))
              (by positivity)
        _ = (160 * (2 : ℝ) ^ (2 / 3 : ℝ)) * (|u| ^ (-2 : ℝ) * |u| ^ (1 / 3 : ℝ)) := by ring
        _ = (160 * (2 : ℝ) ^ (2 / 3 : ℝ)) * |u| ^ (-5 / 3 : ℝ) := by rw [hu_comb]
        _ ≤ 320 * |u| ^ (-5 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Global integrability of Peyre's anticanonical real integrand `tauIntegrand c` on `ℝ × ℝ`. -/
theorem integrable_tauIntegrand {c : CubicCoeffs} (hc : NoRatRoot c) :
    Integrable (tauIntegrand c) := by
  have hmeas_tau : AEStronglyMeasurable (tauIntegrand c) (volume.prod volume) := by
    unfold tauIntegrand
    have hcont : Continuous (fun u : ℝ × ℝ =>
        max (1 : ℝ) (max |u.1| |u.2|) *
          max |u.2 - u.1 ^ 2|
            |u.1 * u.2 + (c.a1 : ℝ) * u.1 ^ 2 + (c.a2 : ℝ) * u.1 + (c.a3 : ℝ)|) := by fun_prop
    exact hcont.measurable.inv.aestronglyMeasurable
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    MeasureTheory.integrable_prod_iff hmeas_tau]
  have hae_nz : ∀ᵐ u : ℝ ∂volume, realCubic c u 1 ≠ 0 := by
    rw [ae_iff]; simpa [not_not] using volume_realCubic_eq_zero hc
  have hint_pk := integrable_pairKernel hc
  refine ⟨?_, ?_⟩
  · filter_upwards [hae_nz] with u hu
    exact (pairKernel_slice_eq_tauIntegrand_slice c hu).1.mp
      (pairKernel_slice_integrable_and_bound c hu).1
  · have hpk_outer : Integrable (fun u : ℝ => ∫ u' : ℝ, pairKernel c u u') :=
      hint_pk.integral_prod_left
    refine hpk_outer.congr ?_
    filter_upwards [hae_nz] with u hu
    have hnorm_tau : (∫ u₂ : ℝ, ‖tauIntegrand c (u, u₂)‖) = ∫ u₂ : ℝ, tauIntegrand c (u, u₂) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u₂ => ?_)
      have hnn : 0 ≤ tauIntegrand c (u, u₂) := by
        unfold tauIntegrand
        exact inv_nonneg.mpr (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
          (le_max_of_le_left (abs_nonneg _)))
      exact Real.norm_of_nonneg hnn
    rw [hnorm_tau, ← (pairKernel_slice_eq_tauIntegrand_slice c hu).2]

/-- Both Fubini orders of `pairKernel c u u'` equal Peyre's real Tamagawa density `tauInfty c`:
Chamber 1 (`∫ u, ∫ u', pairKernel c u u'`) and Chamber 2 (`∫ u', ∫ u, pairKernel c u u'`). -/
theorem integral_pairKernel_eq_tauInfty {c : CubicCoeffs} (hc : NoRatRoot c) :
    (∫ p : ℝ × ℝ, pairKernel c p.1 p.2) = tauInfty c ∧
      (∫ u : ℝ, ∫ u' : ℝ, pairKernel c u u') = tauInfty c ∧
      (∫ u' : ℝ, ∫ u : ℝ, pairKernel c u u') = tauInfty c := by
  have hint_pk := integrable_pairKernel hc
  have hint_tau := integrable_tauIntegrand hc
  have hae_nz : ∀ᵐ u : ℝ ∂volume, realCubic c u 1 ≠ 0 := by
    rw [ae_iff]; simpa [not_not] using volume_realCubic_eq_zero hc
  have h1 : (∫ u : ℝ, ∫ u' : ℝ, pairKernel c u u') = tauInfty c := by
    rw [tauInfty_eq_integral,
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      MeasureTheory.integral_prod _ hint_tau]
    refine integral_congr_ae ?_
    filter_upwards [hae_nz] with u hu
    exact (pairKernel_slice_eq_tauIntegrand_slice c hu).2
  have h0 : (∫ p : ℝ × ℝ, pairKernel c p.1 p.2) = ∫ u : ℝ, ∫ u' : ℝ, pairKernel c u u' :=
    MeasureTheory.integral_prod _ hint_pk
  have h2 : (∫ p : ℝ × ℝ, pairKernel c p.1 p.2) = ∫ u' : ℝ, ∫ u : ℝ, pairKernel c u u' :=
    MeasureTheory.integral_prod_symm _ hint_pk
  exact ⟨h0.trans h1, h1, h2.symm.trans (h0.trans h1)⟩

/-- Strict positivity of Peyre's real Tamagawa density `0 < tauInfty c` for every `NoRatRoot c`. -/
theorem tauInfty_pos {c : CubicCoeffs} (hc : NoRatRoot c) : 0 < tauInfty c := by
  rw [← (integral_pairKernel_eq_tauInfty hc).1]
  set M : ℝ := 2 + |(c.a1 : ℝ)| + |(c.a2 : ℝ)| + |(c.a3 : ℝ)|
  have hM_pos : 0 < M := by
    dsimp [M]; linarith [abs_nonneg (c.a1 : ℝ), abs_nonneg (c.a2 : ℝ), abs_nonneg (c.a3 : ℝ)]
  set B : Set (ℝ × ℝ) := Icc 0 (1 / 3) ×ˢ Icc (2 / 3) 1
  have hmeasB : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hB_lb : ∀ p ∈ B, M⁻¹ ≤ pairKernel c p.1 p.2 := by
    intro ⟨u, u'⟩ ⟨⟨hu0, hu1⟩, ⟨hu'0, hu'1⟩⟩
    unfold pairKernel pairDenom
    dsimp only
    have hU : max |u| |1| = 1 := by
      rw [abs_of_nonneg hu0, abs_one, max_eq_right (by linarith)]
    have hU' : max |u'| |1| = 1 := by
      rw [abs_of_nonneg (by linarith), abs_one, max_eq_right hu'1]
    rw [hU, hU', mul_one, mul_one]
    have h1 : |u' * 1 - 1 * u| ≤ M := by
      rw [show u' * 1 - 1 * u = u' - u by ring, abs_of_pos (by linarith)]
      dsimp [M]; linarith [abs_nonneg (c.a1 : ℝ), abs_nonneg (c.a2 : ℝ), abs_nonneg (c.a3 : ℝ)]
    have h2 : |u' * u ^ 2 + 1 * ((c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u * 1 + (c.a3 : ℝ) * 1 ^ 2)| ≤ M := by
      have hu2 : u ^ 2 ≤ 1 := by nlinarith
      have htri : |u' * u ^ 2 + 1 * ((c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u * 1 + (c.a3 : ℝ) * 1 ^ 2)| ≤
          |u' * u ^ 2| + |(c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u * 1 + (c.a3 : ℝ) * 1 ^ 2| := by
        calc |u' * u ^ 2 + 1 * ((c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u * 1 + (c.a3 : ℝ) * 1 ^ 2)|
            = |u' * u ^ 2 + ((c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u * 1 + (c.a3 : ℝ) * 1 ^ 2)| := by
              rw [one_mul]
          _ ≤ |u' * u ^ 2| + |(c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u * 1 + (c.a3 : ℝ) * 1 ^ 2| :=
              abs_add_le _ _
      have htri2 : |(c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u * 1 + (c.a3 : ℝ) * 1 ^ 2| ≤
          |(c.a1 : ℝ)| * u ^ 2 + |(c.a2 : ℝ)| * u + |(c.a3 : ℝ)| := by
        calc |(c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u * 1 + (c.a3 : ℝ) * 1 ^ 2|
            ≤ |(c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u * 1| + |(c.a3 : ℝ) * 1 ^ 2| := abs_add_le _ _
          _ ≤ |(c.a1 : ℝ) * u ^ 2| + |(c.a2 : ℝ) * u * 1| + |(c.a3 : ℝ) * 1 ^ 2| := by
              linarith [abs_add_le ((c.a1 : ℝ) * u ^ 2) ((c.a2 : ℝ) * u * 1)]
          _ = |(c.a1 : ℝ)| * u ^ 2 + |(c.a2 : ℝ)| * u + |(c.a3 : ℝ)| := by
              simp [abs_mul, abs_of_nonneg (sq_nonneg u), abs_of_nonneg hu0]
      have hterm0 : |u' * u ^ 2| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (sq_nonneg u)]
        nlinarith
      dsimp [M]; nlinarith [abs_nonneg (c.a1 : ℝ), abs_nonneg (c.a2 : ℝ), abs_nonneg (c.a3 : ℝ)]
    have hpos : 0 < max |u' * 1 - 1 * u|
        |u' * u ^ 2 + 1 * ((c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u * 1 + (c.a3 : ℝ) * 1 ^ 2)| := by
      refine lt_of_lt_of_le ?_ (le_max_left _ _)
      rw [show u' * 1 - 1 * u = u' - u by ring, abs_of_pos (by linarith)]
      linarith
    exact inv_anti₀ hpos (max_le h1 h2)
  have hvolB : volume B = ENNReal.ofReal (1 / 9 : ℝ) := by
    dsimp [B]
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hint_pk := integrable_pairKernel hc
  have hvolB_fin : volume B < ⊤ := by rw [hvolB]; exact ENNReal.ofReal_lt_top
  calc (0 : ℝ) < (1 / 9 : ℝ) * M⁻¹ := by positivity
    _ = (∫ _ in B, M⁻¹) := by
        rw [setIntegral_const, Measure.real, hvolB, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    _ ≤ ∫ p in B, pairKernel c p.1 p.2 :=
        setIntegral_mono_on (integrableOn_const hvolB_fin.ne) hint_pk.integrableOn hmeasB hB_lb
    _ ≤ ∫ p : ℝ × ℝ, pairKernel c p.1 p.2 :=
        setIntegral_le_integral hint_pk (Filter.Eventually.of_forall fun p => pairKernel_nonneg c p.1 p.2)

/-! ### Section 4: 2D Fiber Star-Body Volumes for Chamber 1 and Chamber 2 -/

/-- Chamber-1 2D continuous fiber star body `{η ∈ ℝ² | pairDenom c (u, 1) η ≤ R}`. -/
def fiberStarOne (c : CubicCoeffs) (u R : ℝ) : Set (ℝ × ℝ) :=
  {η : ℝ × ℝ | pairDenom c (u, 1) η ≤ R}

/-- Chamber-2 2D continuous fiber star body `{ξ ∈ ℝ² | pairDenom c ξ (u', 1) ≤ R}`. -/
def fiberStarTwo (c : CubicCoeffs) (u' R : ℝ) : Set (ℝ × ℝ) :=
  {ξ : ℝ × ℝ | pairDenom c ξ (u', 1) ≤ R}

private lemma lintegral_abs_mul_indicator_sq_le {L : ℝ} (hL : 0 ≤ L) :
    (∫⁻ t : ℝ, ENNReal.ofReal |t| *
      {x : ℝ | x ^ 2 ≤ L ^ 2}.indicator (fun _ => (1 : ENNReal)) t) =
      ENNReal.ofReal (L ^ 2) := by
  have hset : {x : ℝ | x ^ 2 ≤ L ^ 2} = Icc (-L) L := by
    ext x
    change x ^ 2 ≤ L ^ 2 ↔ x ∈ Icc (-L) L
    rw [mem_Icc, sq_le_sq, abs_of_nonneg hL]
    exact abs_le
  rw [hset]
  have hfn : (fun t : ℝ => ENNReal.ofReal |t| *
      (Icc (-L) L).indicator (fun _ => (1 : ENNReal)) t) =
      (Icc (-L) L).indicator (fun t => ENNReal.ofReal |t|) := by
    ext t; by_cases ht : t ∈ Icc (-L) L
    · simp [indicator_of_mem ht]
    · simp [indicator_of_notMem ht]
  rw [hfn, lintegral_indicator measurableSet_Icc]
  have hint : IntegrableOn (fun t : ℝ => |t|) (Icc (-L) L) :=
    continuous_abs.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun t => abs_nonneg t)]
  congr 1
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -L ≤ L),
    ← intervalIntegral.integral_add_adjacent_intervals
      (continuous_abs.intervalIntegrable (-L) 0) (continuous_abs.intervalIntegrable 0 L)]
  have hsym : (∫ t in (-L)..0, |t|) = ∫ t in (0 : ℝ)..L, |t| := by
    simpa [abs_neg] using (intervalIntegral.integral_comp_neg (fun t : ℝ => |t|) (a := -L) (b := 0))
  rw [hsym]
  have hcongr : Set.EqOn (fun t : ℝ => |t|) (fun t : ℝ => t) (Set.uIcc 0 L) := by
    intro t ht; rw [Set.uIcc_of_le hL] at ht; exact abs_of_nonneg ht.1
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L, HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
    intro x _
    convert ((hasDerivAt_pow 2 x).div_const (2 : ℝ)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable 0 L)]
  ring

private lemma pairDenom_affine_pos_of_cubic_ne_zero (c : CubicCoeffs) {u u' : ℝ}
    (h : realCubic c u 1 ≠ 0 ∨ realCubic c u' 1 ≠ 0) :
    0 < pairDenom c (u, 1) (u', 1) := by
  by_contra hle
  push Not at hle
  have hzero : pairDenom c (u, 1) (u', 1) = 0 :=
    le_antisymm hle (pairDenom_nonneg c (u, 1) (u', 1))
  unfold pairDenom at hzero
  have hU' : 0 < max |u'| |1| := lt_of_lt_of_le (by simp) (le_max_right _ _)
  have hM0 : max (|u' * 1 - 1 * u| * max |u| |1|)
      |u' * u ^ 2 + 1 * ((c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u * 1 + (c.a3 : ℝ) * 1 ^ 2)| = 0 := by
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact h1
    · exact absurd h2 hU'.ne'
  have hsub : u' = u := by
    have h1 : |u' * 1 - 1 * u| * max |u| |1| ≤ 0 := by rw [← hM0]; exact le_max_left _ _
    have hU : 0 < max |u| |1| := lt_of_lt_of_le (by simp) (le_max_right _ _)
    have h2 : |u' * 1 - 1 * u| = 0 := by
      nlinarith [abs_nonneg (u' * 1 - 1 * u)]
    have h3 : u' * 1 - 1 * u = 0 := abs_eq_zero.mp h2
    linarith
  have hq : u' * u ^ 2 + 1 * ((c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u * 1 + (c.a3 : ℝ) * 1 ^ 2) = 0 := by
    have h1 : |u' * u ^ 2 + 1 * ((c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u * 1 + (c.a3 : ℝ) * 1 ^ 2)| ≤ 0 := by
      rw [← hM0]; exact le_max_right _ _
    exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
  subst hsub
  have hfc : realCubic c u' 1 = 0 := by unfold realCubic; linarith
  rcases h with h1 | h2
  · exact h1 hfc
  · exact h2 hfc

/-- Exact Lebesgue volume of the Chamber-1 2D fiber star body:
`volume (fiberStarOne c u R) = ENNReal.ofReal (R * ∫ u', pairKernel c u u')` whenever `R ≥ 0`
and `f_c(u, 1) ≠ 0`. -/
theorem volume_fiberStarOne (c : CubicCoeffs) {u R : ℝ}
    (hf : realCubic c u 1 ≠ 0) (hR : 0 ≤ R) :
    volume (fiberStarOne c u R) = ENNReal.ofReal (R * ∫ u' : ℝ, pairKernel c u u') := by
  have hcontD : Continuous (fun η : ℝ × ℝ => pairDenom c (u, 1) η) := by
    unfold pairDenom; fun_prop
  have hmeasS : MeasurableSet (fiberStarOne c u R) :=
    isClosed_le hcontD continuous_const |>.measurableSet
  rw [← lintegral_indicator_one hmeasS,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    MeasureTheory.lintegral_prod _ (measurable_one.indicator hmeasS).aemeasurable,
    MeasureTheory.lintegral_lintegral_swap
      (by
        have hm : Measurable (fun p : ℝ × ℝ => (fiberStarOne c u R).indicator (1 : (ℝ × ℝ) → ENNReal) p) :=
          measurable_one.indicator hmeasS
        exact hm.aemeasurable)]
  -- Wait: before swapping, substitute η₀ = η₁ * u' for η₁ ≠ 0!
  have hae_η1 : ∀ᵐ η₁ : ℝ ∂volume, η₁ ≠ 0 := by
    rw [ae_iff]; simp [measure_singleton]
  have hslice_η1 : ∀ᵐ η₁ : ℝ ∂volume,
      (∫⁻ η₀ : ℝ, (fiberStarOne c u R).indicator 1 (η₀, η₁)) =
        ∫⁻ u' : ℝ, ENNReal.ofReal |η₁| *
          {t : ℝ | t ^ 2 ≤ R / pairDenom c (u, 1) (u', 1)}.indicator (fun _ => (1 : ENNReal)) η₁ := by
    filter_upwards [hae_η1] with η₁ hη₁
    have hset_eq : {η₀ : ℝ | (η₀, η₁) ∈ fiberStarOne c u R} =
        (fun x => η₁⁻¹ * x) ⁻¹' {u' : ℝ | η₁ ^ 2 * pairDenom c (u, 1) (u', 1) ≤ R} := by
      ext η₀
      change pairDenom c (u, 1) (η₀, η₁) ≤ R ↔ η₁ ^ 2 * pairDenom c (u, 1) (η₁⁻¹ * η₀, 1) ≤ R
      have heq : (η₀, η₁) = (η₁ * (η₁⁻¹ * η₀), η₁ * 1) := by
        ext <;> [exact (mul_inv_cancel_left₀ hη₁ η₀).symm; exact (mul_one η₁).symm]
      conv_lhs => rw [heq, show ((u, (1 : ℝ)) : ℝ × ℝ) = (1 * u, 1 * 1) by simp]
      rw [pairDenom_smul c 1 η₁ (u, 1) (η₁⁻¹ * η₀, 1), one_pow, one_mul]
    have hmeas_pre : MeasurableSet {η₀ : ℝ | (η₀, η₁) ∈ fiberStarOne c u R} :=
      hmeasS.preimage (continuous_id.prodMk continuous_const).measurable
    have hmeas_u' : MeasurableSet {u' : ℝ | η₁ ^ 2 * pairDenom c (u, 1) (u', 1) ≤ R} := by
      have hc_u' : Continuous (fun u' : ℝ => η₁ ^ 2 * pairDenom c (u, 1) (u', 1)) := by
        unfold pairDenom; fun_prop
      exact (isClosed_le hc_u' continuous_const).measurableSet
    have hind1 : (fun η₀ : ℝ => (fiberStarOne c u R).indicator (1 : (ℝ × ℝ) → ENNReal) (η₀, η₁)) =
        {η₀ : ℝ | (η₀, η₁) ∈ fiberStarOne c u R}.indicator 1 := by
      ext η₀; by_cases h : (η₀, η₁) ∈ fiberStarOne c u R <;> simp [h]
    rw [hind1, lintegral_indicator_one hmeas_pre, hset_eq,
      Real.volume_preimage_mul_left (inv_ne_zero hη₁), inv_inv,
      ← lintegral_indicator_one hmeas_u', ← lintegral_const_mul _ (measurable_one.indicator hmeas_u')]
    congr 1; ext u'
    have hD_pos : 0 < pairDenom c (u, 1) (u', 1) :=
      pairDenom_affine_pos_of_cubic_ne_zero c (Or.inl hf)
    have hiff : η₁ ^ 2 * pairDenom c (u, 1) (u', 1) ≤ R ↔
        η₁ ^ 2 ≤ R / pairDenom c (u, 1) (u', 1) := (le_div_iff₀ hD_pos).symm
    by_cases h : η₁ ^ 2 ≤ R / pairDenom c (u, 1) (u', 1)
    · have h' : u' ∈ {u' : ℝ | η₁ ^ 2 * pairDenom c (u, 1) (u', 1) ≤ R} := hiff.mpr h
      have hm : η₁ ∈ {t : ℝ | t ^ 2 ≤ R / pairDenom c (u, 1) (u', 1)} := h
      rw [indicator_of_mem h', indicator_of_mem hm, Pi.one_apply]
    · have h' : u' ∉ {u' : ℝ | η₁ ^ 2 * pairDenom c (u, 1) (u', 1) ≤ R} := fun hh => h (hiff.mp hh)
      have hm : η₁ ∉ {t : ℝ | t ^ 2 ≤ R / pairDenom c (u, 1) (u', 1)} := h
      rw [indicator_of_notMem h', indicator_of_notMem hm, mul_zero]
  rw [lintegral_congr_ae hslice_η1]
  have hmeas_K : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal |p.1| *
        {t : ℝ | t ^ 2 ≤ R / pairDenom c (u, 1) (p.2, 1)}.indicator (fun _ => (1 : ENNReal)) p.1) := by
    have hmeas_setK : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 * pairDenom c (u, 1) (p.2, 1) ≤ R} := by
      have hcK : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 * pairDenom c (u, 1) (p.2, 1)) := by
        unfold pairDenom; fun_prop
      exact (isClosed_le hcK continuous_const).measurableSet
    have hfnK : (fun p : ℝ × ℝ =>
        ENNReal.ofReal |p.1| *
          {t : ℝ | t ^ 2 ≤ R / pairDenom c (u, 1) (p.2, 1)}.indicator (fun _ => (1 : ENNReal)) p.1) =
        {p : ℝ × ℝ | p.1 ^ 2 * pairDenom c (u, 1) (p.2, 1) ≤ R}.indicator
          (fun p => ENNReal.ofReal |p.1|) := by
      ext ⟨η₁, u'⟩
      have hiff : η₁ ^ 2 ≤ R / pairDenom c (u, 1) (u', 1) ↔
          η₁ ^ 2 * pairDenom c (u, 1) (u', 1) ≤ R :=
        le_div_iff₀ (pairDenom_affine_pos_of_cubic_ne_zero c (Or.inl hf))
      by_cases h : η₁ ^ 2 ≤ R / pairDenom c (u, 1) (u', 1)
      · have h' : (η₁, u') ∈ {p : ℝ × ℝ | p.1 ^ 2 * pairDenom c (u, 1) (p.2, 1) ≤ R} := hiff.mp h
        have hm : η₁ ∈ {t : ℝ | t ^ 2 ≤ R / pairDenom c (u, 1) (u', 1)} := h
        dsimp only
        rw [indicator_of_mem hm, indicator_of_mem h', mul_one]
      · have h' : (η₁, u') ∉ {p : ℝ × ℝ | p.1 ^ 2 * pairDenom c (u, 1) (p.2, 1) ≤ R} :=
          fun hh => h (hiff.mpr hh)
        have hm : η₁ ∉ {t : ℝ | t ^ 2 ≤ R / pairDenom c (u, 1) (u', 1)} := h
        dsimp only
        rw [indicator_of_notMem hm, indicator_of_notMem h', mul_zero]
    rw [hfnK]
    exact (ENNReal.measurable_ofReal.comp continuous_fst.abs.measurable).indicator hmeas_setK
  rw [MeasureTheory.lintegral_lintegral_swap hmeas_K.aemeasurable]
  have hinner : ∀ u' : ℝ,
      (∫⁻ η₁ : ℝ, ENNReal.ofReal |η₁| *
        {t : ℝ | t ^ 2 ≤ R / pairDenom c (u, 1) (u', 1)}.indicator (fun _ => (1 : ENNReal)) η₁) =
        ENNReal.ofReal (R * pairKernel c u u') := by
    intro u'
    have hD_pos : 0 < pairDenom c (u, 1) (u', 1) :=
      pairDenom_affine_pos_of_cubic_ne_zero c (Or.inl hf)
    set L : ℝ := Real.sqrt (R / pairDenom c (u, 1) (u', 1))
    have hL_nn : 0 ≤ L := Real.sqrt_nonneg _
    have hL_sq : L ^ 2 = R / pairDenom c (u, 1) (u', 1) :=
      Real.sq_sqrt (div_nonneg hR hD_pos.le)
    rw [← hL_sq, lintegral_abs_mul_indicator_sq_le hL_nn, hL_sq]
    unfold pairKernel; rw [div_eq_mul_inv]
  simp_rw [hinner]
  have hint_pk : Integrable (fun u' : ℝ => R * pairKernel c u u') :=
    (pairKernel_slice_integrable_and_bound c hf).1.const_mul R
  rw [← ofReal_integral_eq_lintegral_ofReal hint_pk
    (Filter.Eventually.of_forall fun u' => mul_nonneg hR (pairKernel_nonneg c u u')),
    integral_const_mul]

/-- Slice integrability in Chamber 2 (`u ↦ pairKernel c u u'`) whenever `f_c(u', 1) ≠ 0`. -/
lemma integrable_pairKernel_left (c : CubicCoeffs) {u' : ℝ}
    (hf' : realCubic c u' 1 ≠ 0) :
    Integrable (fun u : ℝ => pairKernel c u u') := by
  have hcont_pk : Continuous (fun u : ℝ => pairKernel c u u') := by
    unfold pairKernel pairDenom
    refine Continuous.inv₀ (by fun_prop) (fun u => ?_)
    exact (pairDenom_affine_pos_of_cubic_ne_zero c (Or.inr hf')).ne'
  set M : ℝ := 2 * max |u'| 1
  have hM1 : 2 ≤ M := by
    have : (1 : ℝ) ≤ max |u'| 1 := le_max_right _ _
    dsimp [M]; linarith
  have hIcc : IntegrableOn (fun u : ℝ => pairKernel c u u') (Icc (-M) M) :=
    hcont_pk.integrableOn_Icc
  have htail_bound : ∀ u : ℝ, M < |u| → pairKernel c u u' ≤ 2 * (max |u| 1) ^ (-2 : ℝ) := by
    intro u huM
    have hu1 : 1 ≤ |u| := by linarith
    have hmax_u : max |u| 1 = |u| := max_eq_left hu1
    have hu'_le : |u'| ≤ |u| / 2 := by
      have : |u'| ≤ max |u'| 1 := le_max_left _ _
      dsimp [M] at huM; linarith
    have hdiff_ge : |u| / 2 ≤ |u' - u| := by
      have htri := abs_sub_abs_le_abs_sub u u'
      rw [abs_sub_comm] at htri
      linarith
    have hD_ge : |u| ^ 2 / 2 ≤ pairDenom c (u, 1) (u', 1) := by
      unfold pairDenom
      have hU' : 1 ≤ max |u'| |1| := by simp
      have hU : max |u| |1| = |u| := by simpa using hmax_u
      calc |u| ^ 2 / 2 = (|u| / 2 * |u|) * 1 := by ring
        _ ≤ (|u' * 1 - 1 * u| * max |u| |1|) * 1 := by
            rw [show u' * 1 - 1 * u = u' - u by ring, hU]
            gcongr
        _ ≤ max (|u' * 1 - 1 * u| * max |u| |1|)
              |u' * u ^ 2 + 1 * ((c.a1 : ℝ) * u ^ 2 + (c.a2 : ℝ) * u * 1 + (c.a3 : ℝ) * 1 ^ 2)| *
            max |u'| |1| :=
            mul_le_mul (le_max_left _ _) hU' zero_le_one (le_max_of_le_left (by positivity))
    have hpos_lhs : 0 < |u| ^ 2 / 2 := by positivity
    unfold pairKernel
    calc (pairDenom c (u, 1) (u', 1))⁻¹
        ≤ (|u| ^ 2 / 2)⁻¹ := inv_anti₀ hpos_lhs hD_ge
      _ = 2 * (|u| ^ 2)⁻¹ := by field_simp [hu1]
      _ = 2 * (max |u| 1) ^ (-2 : ℝ) := by
          rw [hmax_u, ← Real.rpow_natCast |u| 2, ← Real.rpow_neg (by positivity)]
          norm_num
  have hint_dom : Integrable (fun u : ℝ =>
      (Icc (-M) M).indicator (fun t => pairKernel c t u') u + 2 * (max |u| 1) ^ (-2 : ℝ)) := by
    refine ((integrable_indicator_iff measurableSet_Icc).mpr hIcc).add ?_
    exact (integrable_max_abs_one_rpow_neg (by norm_num : (-2 : ℝ) < -1)).const_mul 2
  refine hint_dom.mono' hcont_pk.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (pairKernel_nonneg c u u')]
  by_cases hmem : u ∈ Icc (-M) M
  · rw [indicator_of_mem hmem]
    have : 0 ≤ 2 * (max |u| 1) ^ (-2 : ℝ) := by positivity
    linarith
  · rw [indicator_of_notMem hmem, zero_add]
    have huM : M < |u| := by
      rw [mem_Icc, not_and_or] at hmem
      rcases hmem with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact htail_bound u huM

/-- Exact Lebesgue volume of the Chamber-2 2D fiber star body:
`volume (fiberStarTwo c u' R) = ENNReal.ofReal (R * ∫ u, pairKernel c u u')` whenever `R ≥ 0`
and `f_c(u', 1) ≠ 0`. -/
theorem volume_fiberStarTwo (c : CubicCoeffs) {u' R : ℝ}
    (hf' : realCubic c u' 1 ≠ 0) (hR : 0 ≤ R) :
    volume (fiberStarTwo c u' R) = ENNReal.ofReal (R * ∫ u : ℝ, pairKernel c u u') := by
  have hcontD : Continuous (fun ξ : ℝ × ℝ => pairDenom c ξ (u', 1)) := by
    unfold pairDenom; fun_prop
  have hmeasS : MeasurableSet (fiberStarTwo c u' R) :=
    isClosed_le hcontD continuous_const |>.measurableSet
  rw [← lintegral_indicator_one hmeasS,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    MeasureTheory.lintegral_prod _ (measurable_one.indicator hmeasS).aemeasurable,
    MeasureTheory.lintegral_lintegral_swap
      (by
        have hm : Measurable (fun p : ℝ × ℝ => (fiberStarTwo c u' R).indicator (1 : (ℝ × ℝ) → ENNReal) p) :=
          measurable_one.indicator hmeasS
        exact hm.aemeasurable)]
  have hae_ξ1 : ∀ᵐ ξ₁ : ℝ ∂volume, ξ₁ ≠ 0 := by
    rw [ae_iff]; simp [measure_singleton]
  have hslice_ξ1 : ∀ᵐ ξ₁ : ℝ ∂volume,
      (∫⁻ ξ₀ : ℝ, (fiberStarTwo c u' R).indicator 1 (ξ₀, ξ₁)) =
        ∫⁻ u : ℝ, ENNReal.ofReal |ξ₁| *
          {t : ℝ | t ^ 2 ≤ R / pairDenom c (u, 1) (u', 1)}.indicator (fun _ => (1 : ENNReal)) ξ₁ := by
    filter_upwards [hae_ξ1] with ξ₁ hξ₁
    have hset_eq : {ξ₀ : ℝ | (ξ₀, ξ₁) ∈ fiberStarTwo c u' R} =
        (fun x => ξ₁⁻¹ * x) ⁻¹' {u : ℝ | ξ₁ ^ 2 * pairDenom c (u, 1) (u', 1) ≤ R} := by
      ext ξ₀
      change pairDenom c (ξ₀, ξ₁) (u', 1) ≤ R ↔ ξ₁ ^ 2 * pairDenom c (ξ₁⁻¹ * ξ₀, 1) (u', 1) ≤ R
      have heq : (ξ₀, ξ₁) = (ξ₁ * (ξ₁⁻¹ * ξ₀), ξ₁ * 1) := by
        ext <;> [exact (mul_inv_cancel_left₀ hξ₁ ξ₀).symm; exact (mul_one ξ₁).symm]
      conv_lhs => rw [heq, show ((u', (1 : ℝ)) : ℝ × ℝ) = (1 * u', 1 * 1) by simp]
      rw [pairDenom_smul c ξ₁ 1 (ξ₁⁻¹ * ξ₀, 1) (u', 1), one_pow, mul_one]
    have hmeas_pre : MeasurableSet {ξ₀ : ℝ | (ξ₀, ξ₁) ∈ fiberStarTwo c u' R} :=
      hmeasS.preimage (continuous_id.prodMk continuous_const).measurable
    have hmeas_u : MeasurableSet {u : ℝ | ξ₁ ^ 2 * pairDenom c (u, 1) (u', 1) ≤ R} := by
      have hc_u : Continuous (fun u : ℝ => ξ₁ ^ 2 * pairDenom c (u, 1) (u', 1)) := by
        unfold pairDenom; fun_prop
      exact (isClosed_le hc_u continuous_const).measurableSet
    have hind1 : (fun ξ₀ : ℝ => (fiberStarTwo c u' R).indicator (1 : (ℝ × ℝ) → ENNReal) (ξ₀, ξ₁)) =
        {ξ₀ : ℝ | (ξ₀, ξ₁) ∈ fiberStarTwo c u' R}.indicator 1 := by
      ext ξ₀; by_cases h : (ξ₀, ξ₁) ∈ fiberStarTwo c u' R <;> simp [h]
    rw [hind1, lintegral_indicator_one hmeas_pre, hset_eq,
      Real.volume_preimage_mul_left (inv_ne_zero hξ₁), inv_inv,
      ← lintegral_indicator_one hmeas_u, ← lintegral_const_mul _ (measurable_one.indicator hmeas_u)]
    congr 1; ext u
    have hD_pos : 0 < pairDenom c (u, 1) (u', 1) :=
      pairDenom_affine_pos_of_cubic_ne_zero c (Or.inr hf')
    have hiff : ξ₁ ^ 2 * pairDenom c (u, 1) (u', 1) ≤ R ↔
        ξ₁ ^ 2 ≤ R / pairDenom c (u, 1) (u', 1) := (le_div_iff₀ hD_pos).symm
    by_cases h : ξ₁ ^ 2 ≤ R / pairDenom c (u, 1) (u', 1)
    · have h' : u ∈ {u : ℝ | ξ₁ ^ 2 * pairDenom c (u, 1) (u', 1) ≤ R} := hiff.mpr h
      have hm : ξ₁ ∈ {t : ℝ | t ^ 2 ≤ R / pairDenom c (u, 1) (u', 1)} := h
      rw [indicator_of_mem h', indicator_of_mem hm, Pi.one_apply]
    · have h' : u ∉ {u : ℝ | ξ₁ ^ 2 * pairDenom c (u, 1) (u', 1) ≤ R} := fun hh => h (hiff.mp hh)
      have hm : ξ₁ ∉ {t : ℝ | t ^ 2 ≤ R / pairDenom c (u, 1) (u', 1)} := h
      rw [indicator_of_notMem h', indicator_of_notMem hm, mul_zero]
  rw [lintegral_congr_ae hslice_ξ1]
  have hmeas_K : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal |p.1| *
        {t : ℝ | t ^ 2 ≤ R / pairDenom c (p.2, 1) (u', 1)}.indicator (fun _ => (1 : ENNReal)) p.1) := by
    have hmeas_setK : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 * pairDenom c (p.2, 1) (u', 1) ≤ R} := by
      have hcK : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 * pairDenom c (p.2, 1) (u', 1)) := by
        unfold pairDenom; fun_prop
      exact (isClosed_le hcK continuous_const).measurableSet
    have hfnK : (fun p : ℝ × ℝ =>
        ENNReal.ofReal |p.1| *
          {t : ℝ | t ^ 2 ≤ R / pairDenom c (p.2, 1) (u', 1)}.indicator (fun _ => (1 : ENNReal)) p.1) =
        {p : ℝ × ℝ | p.1 ^ 2 * pairDenom c (p.2, 1) (u', 1) ≤ R}.indicator
          (fun p => ENNReal.ofReal |p.1|) := by
      ext ⟨ξ₁, u⟩
      have hiff : ξ₁ ^ 2 ≤ R / pairDenom c (u, 1) (u', 1) ↔
          ξ₁ ^ 2 * pairDenom c (u, 1) (u', 1) ≤ R :=
        le_div_iff₀ (pairDenom_affine_pos_of_cubic_ne_zero c (Or.inr hf'))
      by_cases h : ξ₁ ^ 2 ≤ R / pairDenom c (u, 1) (u', 1)
      · have h' : (ξ₁, u) ∈ {p : ℝ × ℝ | p.1 ^ 2 * pairDenom c (p.2, 1) (u', 1) ≤ R} := hiff.mp h
        have hm : ξ₁ ∈ {t : ℝ | t ^ 2 ≤ R / pairDenom c (u, 1) (u', 1)} := h
        dsimp only
        rw [indicator_of_mem hm, indicator_of_mem h', mul_one]
      · have h' : (ξ₁, u) ∉ {p : ℝ × ℝ | p.1 ^ 2 * pairDenom c (p.2, 1) (u', 1) ≤ R} :=
          fun hh => h (hiff.mpr hh)
        have hm : ξ₁ ∉ {t : ℝ | t ^ 2 ≤ R / pairDenom c (u, 1) (u', 1)} := h
        dsimp only
        rw [indicator_of_notMem hm, indicator_of_notMem h', mul_zero]
    rw [hfnK]
    exact (ENNReal.measurable_ofReal.comp continuous_fst.abs.measurable).indicator hmeas_setK
  rw [MeasureTheory.lintegral_lintegral_swap hmeas_K.aemeasurable]
  have hinner : ∀ u : ℝ,
      (∫⁻ ξ₁ : ℝ, ENNReal.ofReal |ξ₁| *
        {t : ℝ | t ^ 2 ≤ R / pairDenom c (u, 1) (u', 1)}.indicator (fun _ => (1 : ENNReal)) ξ₁) =
        ENNReal.ofReal (R * pairKernel c u u') := by
    intro u
    have hD_pos : 0 < pairDenom c (u, 1) (u', 1) :=
      pairDenom_affine_pos_of_cubic_ne_zero c (Or.inr hf')
    set L : ℝ := Real.sqrt (R / pairDenom c (u, 1) (u', 1))
    have hL_nn : 0 ≤ L := Real.sqrt_nonneg _
    have hL_sq : L ^ 2 = R / pairDenom c (u, 1) (u', 1) :=
      Real.sq_sqrt (div_nonneg hR hD_pos.le)
    rw [← hL_sq, lintegral_abs_mul_indicator_sq_le hL_nn, hL_sq]
    unfold pairKernel; rw [div_eq_mul_inv]
  simp_rw [hinner]
  have hint_pk : Integrable (fun u : ℝ => R * pairKernel c u u') :=
    (integrable_pairKernel_left c hf').const_mul R
  rw [← ofReal_integral_eq_lintegral_ofReal hint_pk
    (Filter.Eventually.of_forall fun u => mul_nonneg hR (pairKernel_nonneg c u u')),
    integral_const_mul]

end QuinticDelPezzoOneThreeManin

end
