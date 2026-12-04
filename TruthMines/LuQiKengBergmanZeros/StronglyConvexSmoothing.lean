import TruthMines.LuQiKengBergmanZeros.BergmanProps
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Real-Analytic Strongly Convex Smoothing `D_{e,t}` of `D_e` (Theorem 1.3(i)–(iii))

This module defines the real-analytic strongly convex smoothing family `D_{a,e,t} = {ρ_t < 1}`
stated in Section 1 (`thm:smooth`) and proved in Section 6 of
`papers/lu-qi-keng-bergman-kernel-zeros/main.tex`, and proves parts (i)–(iii) of Theorem 1.3:

* `euclidSq (z, w) := ‖z‖² + ‖w‖²`,
* `smoothU t (z, w) := √(‖z‖² + t²) + √(‖w‖² + t²)`,
* `smoothV a e t (z, w) := a e + (1 - e) √((Im z)² + t²) + √(‖w‖² + t²)`,
* `smoothMax t p q := (1 / 2) * (p + q + √((p - q)² + t²))`,
* `smoothDefining a e t (z, w) := t * euclidSq (z, w) + smoothMax t (smoothU t (z, w)) (smoothV a e t (z, w))`,
* `smoothDomain a e t := {p : ℂ × ℂ | smoothDefining a e t p < 1}`, and `boasSmoothDomain e t := smoothDomain (3 / 4) e t`.

Main results proved here:
1. **Real analyticity, strong convexity, real Hessian lower bound, and conjugation symmetry**
   (`analyticOnNhd_smoothDefining`, `convexOn_smoothCore`, `hessian_smoothDefining_ge`,
   `smoothDefining_conjProd`): `ρ_t` is real-analytic on all of `ℂ × ℂ ≃ ℝ⁴`, `ρ_t - t R` is
   convex, its second real Fréchet derivative satisfies `D² ρ_t(p)[v, v] ≥ 2 t (|v₁|² + |v₂|²)`,
   and `ρ_t(conj z, conj w) = ρ_t(z, w)`.
2. **Monotonicity and quantitative enclosure** (`smoothDefining_mono_t`, `rawDefining_le_smoothDefining`,
   `smoothDefining_le_rawDefining_add`): `ρ_t` increases with `t` and satisfies
   `ρ_0 ≤ ρ_t ≤ ρ_0 + t (R + 5 / 2)`.
3. **Domain geometry, boundary regularity, and exhaustion** (`isOpen_smoothDomain`,
   `isBounded_smoothDomain`, `convex_smoothDomain`, `isConnected_smoothDomain`,
   `frontier_smoothDomain_eq`, `fderiv_smoothDefining_ne_zero_on_level`,
   `smoothDomain_antitone`, `iUnion_smoothDomain_eq`): for `0 < t < (1 - a e) / 3`, `D_{a,e,t}`
   is a bounded open connected convex domain with regular real-analytic boundary
   `∂ D_{a,e,t} = {ρ_t = 1}` where `D ρ_t ≠ 0`, and `D_{a,e,t} ↑ D_{a,e}` as `t ↓ 0`.
-/

open MeasureTheory Complex Filter Topology
open scoped Real

namespace TruthMines.LuQiKengBergmanZeros

/-! ### Core definitions for the real-analytic strongly convex smoothing -/

/-- Squared Euclidean norm `R(z, w) = |z|² + |w|²` on `ℂ × ℂ ≃ ℝ⁴`. -/
noncomputable def euclidSq (p : ℂ × ℂ) : ℝ :=
  ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2

/-- Unsmoothed defining function `ρ₀(z, w) = max(|z| + |w|, a e + (1 - e)|Im z| + |w|)`. -/
noncomputable def rawDefining (a e : ℝ) (p : ℂ × ℂ) : ℝ :=
  max (‖p.1‖ + ‖p.2‖) (a * e + (1 - e) * |p.1.im| + ‖p.2‖)

/-- Smoothed first defining function `u_t(z, w) = √(|z|² + t²) + √(|w|² + t²)`. -/
noncomputable def smoothU (t : ℝ) (p : ℂ × ℂ) : ℝ :=
  Real.sqrt (‖p.1‖ ^ 2 + t ^ 2) + Real.sqrt (‖p.2‖ ^ 2 + t ^ 2)

/-- Smoothed second defining function `v_t(z, w) = a e + (1 - e) √((Im z)² + t²) + √(|w|² + t²)`. -/
noncomputable def smoothV (a e t : ℝ) (p : ℂ × ℂ) : ℝ :=
  a * e + (1 - e) * Real.sqrt (p.1.im ^ 2 + t ^ 2) + Real.sqrt (‖p.2‖ ^ 2 + t ^ 2)

/-- Smooth maximum `M_t(p, q) = (1 / 2) (p + q + √((p - q)² + t²))`. -/
noncomputable def smoothMax (t p q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (p + q + Real.sqrt ((p - q) ^ 2 + t ^ 2))

/-- Convex part `ρ_t - t R = M_t(u_t, v_t)` of the smoothed defining function. -/
noncomputable def smoothCore (a e t : ℝ) (p : ℂ × ℂ) : ℝ :=
  smoothMax t (smoothU t p) (smoothV a e t p)

/-- Strongly convex real-analytic defining function `ρ_t(z, w) = t R(z, w) + M_t(u_t, v_t)`. -/
noncomputable def smoothDefining (a e t : ℝ) (p : ℂ × ℂ) : ℝ :=
  t * euclidSq p + smoothCore a e t p

/-- Smoothed domain `D_{a,e,t} = {(z, w) ∈ ℂ² : ρ_{a,e,t}(z, w) < 1}`. -/
def smoothDomain (a e t : ℝ) : Set (ℂ × ℂ) :=
  {p : ℂ × ℂ | smoothDefining a e t p < 1}

/-- Specialized strongly convex real-analytic smoothing `D_{e,t} = D_{3/4, e, t}`. -/
def boasSmoothDomain (e t : ℝ) : Set (ℂ × ℂ) :=
  smoothDomain (3 / 4) e t

lemma euclidSq_eq_coords (p : ℂ × ℂ) :
    euclidSq p = p.1.re ^ 2 + p.1.im ^ 2 + p.2.re ^ 2 + p.2.im ^ 2 := by
  unfold euclidSq
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  ring

lemma euclidSq_nonneg (p : ℂ × ℂ) : 0 ≤ euclidSq p := by
  unfold euclidSq; positivity

lemma euclidSq_zero : euclidSq (0 : ℂ × ℂ) = 0 := by
  simp [euclidSq]

lemma mem_bergmanDomain_iff_rawDefining {a e : ℝ} {p : ℂ × ℂ} :
    p ∈ bergmanDomain a e ↔ rawDefining a e p < 1 := by
  unfold bergmanDomain rawDefining
  simp only [Set.mem_ofPred_eq, max_lt_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩

/-! ### Elementary algebraic inequalities for `√(x² + t²)` and `smoothMax` -/

lemma sqrt_sq_add_sq_convex_comb {t x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Real.sqrt ((a * x + b * y) ^ 2 + t ^ 2) ≤
      a * Real.sqrt (x ^ 2 + t ^ 2) + b * Real.sqrt (y ^ 2 + t ^ 2) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hcs : x * y + t ^ 2 ≤ Real.sqrt (x ^ 2 + t ^ 2) * Real.sqrt (y ^ 2 + t ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    rcases le_or_gt (x * y + t ^ 2) 0 with hle | hpos
    · exact hle.trans (Real.sqrt_nonneg _)
    · rw [Real.le_sqrt hpos.le (by positivity)]
      nlinarith [sq_nonneg (x * t - y * t)]
  have h1 : Real.sqrt (x ^ 2 + t ^ 2) ^ 2 = x ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (y ^ 2 + t ^ 2) ^ 2 = y ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hexp : (a * Real.sqrt (x ^ 2 + t ^ 2) + b * Real.sqrt (y ^ 2 + t ^ 2)) ^ 2 =
      a ^ 2 * (x ^ 2 + t ^ 2) + b ^ 2 * (y ^ 2 + t ^ 2) +
        2 * a * b * (Real.sqrt (x ^ 2 + t ^ 2) * Real.sqrt (y ^ 2 + t ^ 2)) := by
    calc (a * Real.sqrt (x ^ 2 + t ^ 2) + b * Real.sqrt (y ^ 2 + t ^ 2)) ^ 2
        = a ^ 2 * Real.sqrt (x ^ 2 + t ^ 2) ^ 2 + b ^ 2 * Real.sqrt (y ^ 2 + t ^ 2) ^ 2 +
            2 * a * b * (Real.sqrt (x ^ 2 + t ^ 2) * Real.sqrt (y ^ 2 + t ^ 2)) := by ring
      _ = _ := by rw [h1, h2]
  have hlhs : (a * x + b * y) ^ 2 + t ^ 2 =
      a ^ 2 * (x ^ 2 + t ^ 2) + b ^ 2 * (y ^ 2 + t ^ 2) + 2 * a * b * (x * y + t ^ 2) := by
    have ht : t ^ 2 = (a + b) ^ 2 * t ^ 2 := by rw [hab, one_pow, one_mul]
    linarith [show (a + b) ^ 2 * t ^ 2 = a ^ 2 * t ^ 2 + b ^ 2 * t ^ 2 + 2 * a * b * t ^ 2 by ring,
      show (a * x + b * y) ^ 2 = a ^ 2 * x ^ 2 + b ^ 2 * y ^ 2 + 2 * a * b * (x * y) by ring]
  rw [hexp, hlhs]
  have hab_nn : 0 ≤ 2 * a * b := by positivity
  nlinarith

lemma abs_sqrt_sq_add_sq_sub_le (t x y : ℝ) :
    |Real.sqrt (x ^ 2 + t ^ 2) - Real.sqrt (y ^ 2 + t ^ 2)| ≤ |x - y| := by
  have hcs : x * y + t ^ 2 ≤ Real.sqrt (x ^ 2 + t ^ 2) * Real.sqrt (y ^ 2 + t ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    rcases le_or_gt (x * y + t ^ 2) 0 with hle | hpos
    · exact hle.trans (Real.sqrt_nonneg _)
    · rw [Real.le_sqrt hpos.le (by positivity)]
      nlinarith [sq_nonneg (x * t - y * t)]
  have h1 : Real.sqrt (x ^ 2 + t ^ 2) ^ 2 = x ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (y ^ 2 + t ^ 2) ^ 2 = y ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hsq : (Real.sqrt (x ^ 2 + t ^ 2) - Real.sqrt (y ^ 2 + t ^ 2)) ^ 2 ≤ (x - y) ^ 2 := by
    nlinarith
  have hsq_abs : |Real.sqrt (x ^ 2 + t ^ 2) - Real.sqrt (y ^ 2 + t ^ 2)| ^ 2 ≤ |x - y| ^ 2 := by
    simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (Real.sqrt (x ^ 2 + t ^ 2) - Real.sqrt (y ^ 2 + t ^ 2)), abs_nonneg (x - y)]

lemma smoothMax_symm (t p q : ℝ) : smoothMax t p q = smoothMax t q p := by
  unfold smoothMax
  rw [add_comm p q, show (p - q) ^ 2 = (q - p) ^ 2 by ring]

lemma smoothMax_mono_left {t p₁ p₂ q : ℝ} (hp : p₁ ≤ p₂) :
    smoothMax t p₁ q ≤ smoothMax t p₂ q := by
  unfold smoothMax
  have hlip := abs_sqrt_sq_add_sq_sub_le t (p₁ - q) (p₂ - q)
  have hdiff : (p₁ - q) - (p₂ - q) = -(p₂ - p₁) := by ring
  rw [hdiff, abs_neg, abs_of_nonneg (sub_nonneg.mpr hp)] at hlip
  have h1 := (abs_le.mp hlip).2
  linarith

lemma smoothMax_mono_right {t p q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) :
    smoothMax t p q₁ ≤ smoothMax t p q₂ := by
  rw [smoothMax_symm t p q₁, smoothMax_symm t p q₂]
  exact smoothMax_mono_left hq

lemma smoothMax_mono {t₁ t₂ p₁ p₂ q₁ q₂ : ℝ} (ht1 : 0 ≤ t₁) (ht : t₁ ≤ t₂)
    (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    smoothMax t₁ p₁ q₁ ≤ smoothMax t₂ p₂ q₂ := by
  have h1 : smoothMax t₁ p₁ q₁ ≤ smoothMax t₁ p₂ q₂ :=
    (smoothMax_mono_left hp).trans (smoothMax_mono_right hq)
  refine h1.trans ?_
  unfold smoothMax
  have hsq : (p₂ - q₂) ^ 2 + t₁ ^ 2 ≤ (p₂ - q₂) ^ 2 + t₂ ^ 2 := by nlinarith
  linarith [Real.sqrt_le_sqrt hsq]

lemma max_le_smoothMax (t p q : ℝ) : max p q ≤ smoothMax t p q := by
  unfold smoothMax
  have h1 : |p - q| ≤ Real.sqrt ((p - q) ^ 2 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
  rcases le_total p q with h | h
  · rw [max_eq_right h]
    have : |p - q| = q - p := by rw [abs_of_nonpos (by linarith)]; ring
    linarith
  · rw [max_eq_left h]
    have : |p - q| = p - q := abs_of_nonneg (by linarith)
    linarith

lemma smoothMax_le_max_add {t : ℝ} (ht : 0 ≤ t) (p q : ℝ) :
    smoothMax t p q ≤ max p q + t / 2 := by
  unfold smoothMax
  have hsq : Real.sqrt ((p - q) ^ 2 + t ^ 2) ≤ |p - q| + t := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [add_sq, sq_abs]
    nlinarith [abs_nonneg (p - q)]
  rcases le_total p q with h | h
  · rw [max_eq_right h]
    have : |p - q| = q - p := by rw [abs_of_nonpos (by linarith)]; ring
    linarith
  · rw [max_eq_left h]
    have : |p - q| = p - q := abs_of_nonneg (by linarith)
    linarith

lemma sqrt_sq_add_sq_le_abs_add {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    Real.sqrt (x ^ 2 + t ^ 2) ≤ |x| + t := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [add_sq, sq_abs]
  nlinarith [abs_nonneg x]

lemma abs_le_sqrt_sq_add_sq (t x : ℝ) : |x| ≤ Real.sqrt (x ^ 2 + t ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])

/-! ### Real analyticity (`AnalyticOnNhd ℝ`) of `smoothDefining` on `ℂ × ℂ` -/

/-- `Real.sqrt` is real-analytic at every strictly positive real number. -/
lemma analyticAt_real_sqrt {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have hEq : (fun y : ℝ ↦ Real.exp ((1 / 2 : ℝ) * Real.log y)) =ᶠ[𝓝 x] Real.sqrt := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy, mul_comm]
  exact (analyticAt_rexp.comp (analyticAt_const.mul (analyticAt_log hx))).congr hEq

lemma analyticAt_fst_re (p : ℂ × ℂ) : AnalyticAt ℝ (fun q : ℂ × ℂ ↦ q.1.re) p :=
  (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).analyticAt p

lemma analyticAt_fst_im (p : ℂ × ℂ) : AnalyticAt ℝ (fun q : ℂ × ℂ ↦ q.1.im) p :=
  (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).analyticAt p

lemma analyticAt_snd_re (p : ℂ × ℂ) : AnalyticAt ℝ (fun q : ℂ × ℂ ↦ q.2.re) p :=
  (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).analyticAt p

lemma analyticAt_snd_im (p : ℂ × ℂ) : AnalyticAt ℝ (fun q : ℂ × ℂ ↦ q.2.im) p :=
  (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).analyticAt p

lemma analyticAt_fst_norm_sq (p : ℂ × ℂ) : AnalyticAt ℝ (fun q : ℂ × ℂ ↦ ‖q.1‖ ^ 2) p := by
  have hEq : (fun q : ℂ × ℂ ↦ q.1.re ^ 2 + q.1.im ^ 2) = (fun q : ℂ × ℂ ↦ ‖q.1‖ ^ 2) := by
    ext q; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [← hEq]
  exact ((analyticAt_fst_re p).pow 2).add ((analyticAt_fst_im p).pow 2)

lemma analyticAt_snd_norm_sq (p : ℂ × ℂ) : AnalyticAt ℝ (fun q : ℂ × ℂ ↦ ‖q.2‖ ^ 2) p := by
  have hEq : (fun q : ℂ × ℂ ↦ q.2.re ^ 2 + q.2.im ^ 2) = (fun q : ℂ × ℂ ↦ ‖q.2‖ ^ 2) := by
    ext q; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [← hEq]
  exact ((analyticAt_snd_re p).pow 2).add ((analyticAt_snd_im p).pow 2)

lemma analyticAt_euclidSq (p : ℂ × ℂ) : AnalyticAt ℝ euclidSq p :=
  (analyticAt_fst_norm_sq p).add (analyticAt_snd_norm_sq p)

lemma analyticAt_smoothU {t : ℝ} (ht : 0 < t) (p : ℂ × ℂ) : AnalyticAt ℝ (smoothU t) p := by
  unfold smoothU
  have h1 : AnalyticAt ℝ (fun q : ℂ × ℂ ↦ ‖q.1‖ ^ 2 + t ^ 2) p :=
    (analyticAt_fst_norm_sq p).add analyticAt_const
  have h2 : AnalyticAt ℝ (fun q : ℂ × ℂ ↦ ‖q.2‖ ^ 2 + t ^ 2) p :=
    (analyticAt_snd_norm_sq p).add analyticAt_const
  exact (analyticAt_real_sqrt (by positivity)).comp h1 |>.add
    ((analyticAt_real_sqrt (by positivity)).comp h2)

lemma analyticAt_smoothV {a e t : ℝ} (ht : 0 < t) (p : ℂ × ℂ) :
    AnalyticAt ℝ (smoothV a e t) p := by
  unfold smoothV
  have h1 : AnalyticAt ℝ (fun q : ℂ × ℂ ↦ q.1.im ^ 2 + t ^ 2) p :=
    ((analyticAt_fst_im p).pow 2).add analyticAt_const
  have h2 : AnalyticAt ℝ (fun q : ℂ × ℂ ↦ ‖q.2‖ ^ 2 + t ^ 2) p :=
    (analyticAt_snd_norm_sq p).add analyticAt_const
  exact (analyticAt_const.add (analyticAt_const.mul ((analyticAt_real_sqrt (by positivity)).comp h1))).add
    ((analyticAt_real_sqrt (by positivity)).comp h2)

lemma analyticAt_smoothCore {a e t : ℝ} (ht : 0 < t) (p : ℂ × ℂ) :
    AnalyticAt ℝ (smoothCore a e t) p := by
  unfold smoothCore smoothMax
  have hu := analyticAt_smoothU ht p
  have hv := analyticAt_smoothV (a := a) (e := e) ht p
  have hdiff : AnalyticAt ℝ (fun q : ℂ × ℂ ↦ (smoothU t q - smoothV a e t q) ^ 2 + t ^ 2) p :=
    ((hu.sub hv).pow 2).add analyticAt_const
  exact analyticAt_const.mul ((hu.add hv).add ((analyticAt_real_sqrt (by positivity)).comp hdiff))

/-- **Theorem 1.3(i), real analyticity**: for every `t > 0`, `ρ_t = smoothDefining a e t` is
real-analytic everywhere on `ℂ × ℂ ≃ ℝ⁴`. -/
theorem analyticOnNhd_smoothDefining {a e t : ℝ} (ht : 0 < t) :
    AnalyticOnNhd ℝ (smoothDefining a e t) Set.univ := fun p _ ↦
  (analyticAt_const.mul (analyticAt_euclidSq p)).add (analyticAt_smoothCore ht p)

theorem analyticOnNhd_smoothCore {a e t : ℝ} (ht : 0 < t) :
    AnalyticOnNhd ℝ (smoothCore a e t) Set.univ := fun p _ ↦
  analyticAt_smoothCore ht p

lemma contDiff_smoothCore {a e t : ℝ} (ht : 0 < t) (n : WithTop ℕ∞) :
    ContDiff ℝ n (smoothCore a e t) :=
  (analyticOnNhd_smoothCore ht).contDiff

lemma contDiff_smoothDefining {a e t : ℝ} (ht : 0 < t) (n : WithTop ℕ∞) :
    ContDiff ℝ n (smoothDefining a e t) :=
  (analyticOnNhd_smoothDefining ht).contDiff

/-! ### Convexity of `smoothCore`, strong convexity, and real Hessian `∇² ρ_t ≥ 2 t I₄` -/

lemma convexOn_sqrt_norm_sq_add_sq (t : ℝ) :
    ConvexOn ℝ Set.univ (fun z : ℂ ↦ Real.sqrt (‖z‖ ^ 2 + t ^ 2)) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : ‖c₁ • z₁ + c₂ • z₂‖ ≤ c₁ * ‖z₁‖ + c₂ * ‖z₂‖ := by
    calc ‖c₁ • z₁ + c₂ • z₂‖ ≤ ‖c₁ • z₁‖ + ‖c₂ • z₂‖ := norm_add_le _ _
      _ = c₁ * ‖z₁‖ + c₂ * ‖z₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
  have hsq : ‖c₁ • z₁ + c₂ • z₂‖ ^ 2 + t ^ 2 ≤ (c₁ * ‖z₁‖ + c₂ * ‖z₂‖) ^ 2 + t ^ 2 := by
    have hnn : 0 ≤ ‖c₁ • z₁ + c₂ • z₂‖ := norm_nonneg _
    nlinarith
  exact (Real.sqrt_le_sqrt hsq).trans (sqrt_sq_add_sq_convex_comb hc₁ hc₂ hsum)

lemma convexOn_smoothU (t : ℝ) : ConvexOn ℝ Set.univ (smoothU t) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  unfold smoothU
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  have h1 := (convexOn_sqrt_norm_sq_add_sq t).2 (Set.mem_univ p₁.1) (Set.mem_univ p₂.1) hc₁ hc₂ hsum
  have h2 := (convexOn_sqrt_norm_sq_add_sq t).2 (Set.mem_univ p₁.2) (Set.mem_univ p₂.2) hc₁ hc₂ hsum
  simp only [smul_eq_mul] at h1 h2
  linarith

lemma convexOn_smoothV {a e t : ℝ} (he : e ≤ 1) : ConvexOn ℝ Set.univ (smoothV a e t) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  unfold smoothV
  have him : (c₁ • p₁.1 + c₂ • p₂.1).im = c₁ * p₁.1.im + c₂ * p₂.1.im := by
    simp [Complex.real_smul]
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, him, smul_eq_mul]
  have h1 := sqrt_sq_add_sq_convex_comb (t := t) (x := p₁.1.im) (y := p₂.1.im) hc₁ hc₂ hsum
  have h2 := (convexOn_sqrt_norm_sq_add_sq t).2 (Set.mem_univ p₁.2) (Set.mem_univ p₂.2) hc₁ hc₂ hsum
  simp only [smul_eq_mul] at h2
  have h1e : 0 ≤ 1 - e := sub_nonneg.mpr he
  have hscale : (1 - e) * Real.sqrt ((c₁ * p₁.1.im + c₂ * p₂.1.im) ^ 2 + t ^ 2) ≤
      (1 - e) * (c₁ * Real.sqrt (p₁.1.im ^ 2 + t ^ 2) + c₂ * Real.sqrt (p₂.1.im ^ 2 + t ^ 2)) :=
    mul_le_mul_of_nonneg_left h1 h1e
  have hconst : a * e = c₁ * (a * e) + c₂ * (a * e) := by
    calc a * e = (c₁ + c₂) * (a * e) := by rw [hsum, one_mul]
      _ = c₁ * (a * e) + c₂ * (a * e) := by ring
  linarith

/-- `ρ_t - t R = smoothCore a e t` is convex on `ℂ × ℂ` whenever `e ≤ 1`. -/
theorem convexOn_smoothCore {a e t : ℝ} (he : e ≤ 1) :
    ConvexOn ℝ Set.univ (smoothCore a e t) := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  unfold smoothCore
  have hu := (convexOn_smoothU t).2 (Set.mem_univ p₁) (Set.mem_univ p₂) hc₁ hc₂ hsum
  have hv := (convexOn_smoothV (a := a) he (t := t)).2 (Set.mem_univ p₁) (Set.mem_univ p₂) hc₁ hc₂ hsum
  simp only [smul_eq_mul] at hu hv ⊢
  have hmono : smoothMax t (smoothU t (c₁ • p₁ + c₂ • p₂)) (smoothV a e t (c₁ • p₁ + c₂ • p₂)) ≤
      smoothMax t (c₁ * smoothU t p₁ + c₂ * smoothU t p₂) (c₁ * smoothV a e t p₁ + c₂ * smoothV a e t p₂) :=
    (smoothMax_mono_left hu).trans (smoothMax_mono_right hv)
  refine hmono.trans ?_
  unfold smoothMax
  have hdiff : (c₁ * smoothU t p₁ + c₂ * smoothU t p₂) - (c₁ * smoothV a e t p₁ + c₂ * smoothV a e t p₂) =
      c₁ * (smoothU t p₁ - smoothV a e t p₁) + c₂ * (smoothU t p₂ - smoothV a e t p₂) := by ring
  rw [hdiff]
  have hsq := sqrt_sq_add_sq_convex_comb (t := t)
    (x := smoothU t p₁ - smoothV a e t p₁) (y := smoothU t p₂ - smoothV a e t p₂) hc₁ hc₂ hsum
  linarith

lemma convexOn_euclidSq : ConvexOn ℝ Set.univ euclidSq := by
  refine ⟨convex_univ, fun p₁ _ p₂ _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  simp only [euclidSq_eq_coords, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, smul_eq_mul]
  have hsq : ∀ x y : ℝ, (c₁ * x + c₂ * y) ^ 2 ≤ c₁ * x ^ 2 + c₂ * y ^ 2 := by
    intro x y
    have hdiff : c₁ * x ^ 2 + c₂ * y ^ 2 - (c₁ * x + c₂ * y) ^ 2 = c₁ * c₂ * (x - y) ^ 2 := by
      have : c₁ = c₁ * (c₁ + c₂) := by rw [hsum, mul_one]
      have : c₂ = c₂ * (c₁ + c₂) := by rw [hsum, mul_one]
      nlinarith
    have : 0 ≤ c₁ * c₂ * (x - y) ^ 2 := by positivity
    linarith
  linarith [hsq p₁.1.re p₂.1.re, hsq p₁.1.im p₂.1.im, hsq p₁.2.re p₂.2.re, hsq p₁.2.im p₂.2.im]

theorem convexOn_smoothDefining {a e t : ℝ} (he : e ≤ 1) (ht : 0 ≤ t) :
    ConvexOn ℝ Set.univ (smoothDefining a e t) :=
  (convexOn_euclidSq.smul ht).add (convexOn_smoothCore he)

/-- Explicit real Fréchet derivative of `euclidSq (z, w) = |z|² + |w|²` at `p`. -/
noncomputable def euclidSqDeriv (p : ℂ × ℂ) : (ℂ × ℂ) →L[ℝ] ℝ :=
  (2 * p.1.re) • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
  (2 * p.1.im) • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
  (2 * p.2.re) • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) +
  (2 * p.2.im) • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

lemma euclidSqDeriv_apply (p v : ℂ × ℂ) :
    euclidSqDeriv p v =
      2 * (p.1.re * v.1.re + p.1.im * v.1.im + p.2.re * v.2.re + p.2.im * v.2.im) := by
  simp [euclidSqDeriv]
  ring

lemma hasFDerivAt_euclidSq (p : ℂ × ℂ) : HasFDerivAt euclidSq (euclidSqDeriv p) p := by
  have h1 : HasFDerivAt (fun q : ℂ × ℂ ↦ q.1.re ^ 2)
      ((2 * p.1.re) • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) p := by
    have hf : HasFDerivAt (fun q : ℂ × ℂ ↦ q.1.re)
        (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) p :=
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * p.1.re) p.1.re := by
      simpa using hasDerivAt_pow 2 p.1.re
    exact hsq.comp_hasFDerivAt p hf
  have h2 : HasFDerivAt (fun q : ℂ × ℂ ↦ q.1.im ^ 2)
      ((2 * p.1.im) • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) p := by
    have hf : HasFDerivAt (fun q : ℂ × ℂ ↦ q.1.im)
        (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) p :=
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * p.1.im) p.1.im := by
      simpa using hasDerivAt_pow 2 p.1.im
    exact hsq.comp_hasFDerivAt p hf
  have h3 : HasFDerivAt (fun q : ℂ × ℂ ↦ q.2.re ^ 2)
      ((2 * p.2.re) • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) p := by
    have hf : HasFDerivAt (fun q : ℂ × ℂ ↦ q.2.re)
        (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) p :=
      (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * p.2.re) p.2.re := by
      simpa using hasDerivAt_pow 2 p.2.re
    exact hsq.comp_hasFDerivAt p hf
  have h4 : HasFDerivAt (fun q : ℂ × ℂ ↦ q.2.im ^ 2)
      ((2 * p.2.im) • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) p := by
    have hf : HasFDerivAt (fun q : ℂ × ℂ ↦ q.2.im)
        (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) p :=
      (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * p.2.im) p.2.im := by
      simpa using hasDerivAt_pow 2 p.2.im
    exact hsq.comp_hasFDerivAt p hf
  have hsum := ((h1.fun_add h2).fun_add h3).fun_add h4
  have hEq : (fun q : ℂ × ℂ ↦ q.1.re ^ 2 + q.1.im ^ 2 + q.2.re ^ 2 + q.2.im ^ 2) = euclidSq := by
    ext q; exact (euclidSq_eq_coords q).symm
  rwa [hEq] at hsum

lemma hasFDerivAt_euclidSqDeriv_apply (v p : ℂ × ℂ) :
    HasFDerivAt (fun q : ℂ × ℂ ↦ euclidSqDeriv q v) (euclidSqDeriv v) p := by
  have hEq : (fun q : ℂ × ℂ ↦ euclidSqDeriv q v) = fun q ↦ euclidSqDeriv v q := by
    ext q; rw [euclidSqDeriv_apply, euclidSqDeriv_apply]; ring
  rw [hEq]
  exact (euclidSqDeriv v).hasFDerivAt

/-- For any `C²` convex function `g : ℂ × ℂ → ℝ`, its second directional derivative along `v` is
nonnegative: `0 ≤ D² g(p)[v, v]`. -/
lemma second_fderiv_nonneg_of_convex {g : (ℂ × ℂ) → ℝ} (hC2 : ContDiff ℝ 2 g)
    (hconv : ConvexOn ℝ Set.univ g) (p v : ℂ × ℂ) :
    0 ≤ fderiv ℝ (fun q : ℂ × ℂ ↦ fderiv ℝ g q v) p v := by
  let γ : ℝ → ℂ × ℂ := fun s ↦ p + s • v
  have hγ : ∀ s : ℝ, HasDerivAt γ v s := fun s ↦ by
    have h1 := (hasDerivAt_const s p).fun_add ((hasDerivAt_id s).smul_const v)
    simpa [γ] using h1
  have hg_diff : Differentiable ℝ g := hC2.differentiable (by norm_num)
  have hφ_conv : ConvexOn ℝ Set.univ (fun s : ℝ ↦ g (γ s)) := by
    refine ⟨convex_univ, fun s₁ _ s₂ _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
    have hcomb : γ (c₁ * s₁ + c₂ * s₂) = c₁ • γ s₁ + c₂ • γ s₂ := by
      simp only [γ, smul_add, smul_smul]
      have hp : p = c₁ • p + c₂ • p := by rw [← add_smul, hsum, one_smul]
      conv_lhs => rw [hp]
      rw [add_smul]
      abel
    simp only [smul_eq_mul]
    rw [hcomb]
    exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) hc₁ hc₂ hsum
  have hφ_deriv : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ g (γ t)) (fderiv ℝ g (γ s) v) s := fun s ↦
    (hg_diff (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)
  have hmono : Monotone (fun s : ℝ ↦ fderiv ℝ g (γ s) v) := by
    have hmonoOn := hφ_conv.monotoneOn_deriv (fun s _ ↦ (hφ_deriv s).differentiableAt)
    intro s₁ s₂ hs
    have h1 := hmonoOn (Set.mem_univ s₁) (Set.mem_univ s₂) hs
    rwa [(hφ_deriv s₁).deriv, (hφ_deriv s₂).deriv] at h1
  have hdf_diff : Differentiable ℝ (fun q : ℂ × ℂ ↦ fderiv ℝ g q) :=
    (hC2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hdir_diff : DifferentiableAt ℝ (fun q : ℂ × ℂ ↦ fderiv ℝ g q v) p :=
    (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp p (hdf_diff p)
  have hderiv2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ g (γ s) v)
      (fderiv ℝ (fun q : ℂ × ℂ ↦ fderiv ℝ g q v) p v) 0 := by
    have hfd0 : HasFDerivAt (fun q : ℂ × ℂ ↦ fderiv ℝ g q v)
        (fderiv ℝ (fun q : ℂ × ℂ ↦ fderiv ℝ g q v) p) (γ 0) := by
      simpa [γ] using hdir_diff.hasFDerivAt
    exact hfd0.comp_hasDerivAt 0 (hγ 0)
  have htend := hderiv2.tendsto_slope_zero_right
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : (0 : ℝ) < s := hs
  rw [smul_eq_mul, zero_add]
  exact mul_nonneg (inv_nonneg.mpr hs0.le) (sub_nonneg.mpr (hmono hs0.le))

/-- **Theorem 1.3(i), real Hessian lower bound `∇² ρ_t ≥ 2 t I₄`**: for `e ≤ 1` and `t > 0`,
every `p, v ∈ ℂ × ℂ` satisfies `2 t (|v₁|² + |v₂|²) ≤ D² ρ_t(p)[v, v]`. -/
theorem hessian_smoothDefining_ge {a e t : ℝ} (he : e ≤ 1) (ht : 0 < t) (p v : ℂ × ℂ) :
    2 * t * euclidSq v ≤
      fderiv ℝ (fun q : ℂ × ℂ ↦ fderiv ℝ (smoothDefining a e t) q v) p v := by
  have hC2_core : ContDiff ℝ 2 (smoothCore a e t) := contDiff_smoothCore ht 2
  have hcore_diff : Differentiable ℝ (smoothCore a e t) := hC2_core.differentiable (by norm_num)
  have hcore_fderiv_diff : Differentiable ℝ (fun q : ℂ × ℂ ↦ fderiv ℝ (smoothCore a e t) q) :=
    (hC2_core.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hcore_dir_diff : DifferentiableAt ℝ (fun q : ℂ × ℂ ↦ fderiv ℝ (smoothCore a e t) q v) p :=
    (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp p (hcore_fderiv_diff p)
  have hfd_eq : (fun q : ℂ × ℂ ↦ fderiv ℝ (smoothDefining a e t) q v) =
      fun q : ℂ × ℂ ↦ t * euclidSqDeriv q v + fderiv ℝ (smoothCore a e t) q v := by
    ext q
    have h1 : HasFDerivAt (fun x ↦ t * euclidSq x) (t • euclidSqDeriv q) q :=
      (hasFDerivAt_euclidSq q).const_mul t
    have h2 : HasFDerivAt (smoothCore a e t) (fderiv ℝ (smoothCore a e t) q) q :=
      (hcore_diff q).hasFDerivAt
    have hsum : HasFDerivAt (smoothDefining a e t)
        (t • euclidSqDeriv q + fderiv ℝ (smoothCore a e t) q) q := h1.fun_add h2
    rw [hsum.fderiv]
    simp [smul_eq_mul]
  rw [hfd_eq]
  have hd1 : HasFDerivAt (fun q : ℂ × ℂ ↦ t * euclidSqDeriv q v) (t • euclidSqDeriv v) p :=
    (hasFDerivAt_euclidSqDeriv_apply v p).const_mul t
  have hd2 : HasFDerivAt (fun q : ℂ × ℂ ↦ fderiv ℝ (smoothCore a e t) q v)
      (fderiv ℝ (fun q : ℂ × ℂ ↦ fderiv ℝ (smoothCore a e t) q v) p) p :=
    hcore_dir_diff.hasFDerivAt
  rw [(hd1.fun_add hd2).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, euclidSqDeriv_apply]
  have heq_v : 2 * (v.1.re * v.1.re + v.1.im * v.1.im + v.2.re * v.2.re + v.2.im * v.2.im) =
      2 * euclidSq v := by
    rw [euclidSq_eq_coords]; ring
  rw [heq_v]
  have hcore_nn := second_fderiv_nonneg_of_convex hC2_core (convexOn_smoothCore he) p v
  linarith

/-- **Theorem 1.3(i), conjugation symmetry**: `ρ_t(conj z, conj w) = ρ_t(z, w)`. -/
theorem smoothDefining_conjProd (a e t : ℝ) (p : ℂ × ℂ) :
    smoothDefining a e t (conjProd p) = smoothDefining a e t p := by
  unfold smoothDefining euclidSq smoothCore smoothMax smoothU smoothV conjProd
  simp only [Complex.norm_conj, Complex.conj_im, neg_sq]

/-! ### Part (ii): Monotonicity in `t` and quantitative enclosure `ρ₀ ≤ ρ_t ≤ ρ₀ + t(R + 5/2)` -/

/-- **Theorem 1.3(ii), monotonicity in `t`**: for `e ≤ 1` and `0 ≤ t' ≤ t`, `ρ_{t'}(p) ≤ ρ_t(p)`. -/
theorem smoothDefining_mono_t {a e t' t : ℝ} (he : e ≤ 1) (ht' : 0 ≤ t') (ht : t' ≤ t)
    (p : ℂ × ℂ) :
    smoothDefining a e t' p ≤ smoothDefining a e t p := by
  unfold smoothDefining smoothCore
  have hR : t' * euclidSq p ≤ t * euclidSq p :=
    mul_le_mul_of_nonneg_right ht (euclidSq_nonneg p)
  have ht_sq : t' ^ 2 ≤ t ^ 2 := by nlinarith
  have hu : smoothU t' p ≤ smoothU t p := by
    unfold smoothU
    exact add_le_add (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
  have hv : smoothV a e t' p ≤ smoothV a e t p := by
    unfold smoothV
    have h1e : 0 ≤ 1 - e := sub_nonneg.mpr he
    exact add_le_add
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) h1e))
      (Real.sqrt_le_sqrt (by linarith))
  exact add_le_add hR (smoothMax_mono ht' ht hu hv)

/-- **Theorem 1.3(ii), lower bound**: for `e ≤ 1` and `0 ≤ t`, `ρ₀(p) ≤ ρ_t(p)`. -/
theorem rawDefining_le_smoothDefining {a e t : ℝ} (he : e ≤ 1) (ht : 0 ≤ t) (p : ℂ × ℂ) :
    rawDefining a e p ≤ smoothDefining a e t p := by
  unfold rawDefining smoothDefining smoothCore
  have hR : 0 ≤ t * euclidSq p := mul_nonneg ht (euclidSq_nonneg p)
  have hu : ‖p.1‖ + ‖p.2‖ ≤ smoothU t p := by
    unfold smoothU
    have h1 : ‖p.1‖ ≤ Real.sqrt (‖p.1‖ ^ 2 + t ^ 2) := by
      simpa [abs_of_nonneg (norm_nonneg p.1)] using abs_le_sqrt_sq_add_sq t ‖p.1‖
    have h2 : ‖p.2‖ ≤ Real.sqrt (‖p.2‖ ^ 2 + t ^ 2) := by
      simpa [abs_of_nonneg (norm_nonneg p.2)] using abs_le_sqrt_sq_add_sq t ‖p.2‖
    linarith
  have hv : a * e + (1 - e) * |p.1.im| + ‖p.2‖ ≤ smoothV a e t p := by
    unfold smoothV
    have h1 : |p.1.im| ≤ Real.sqrt (p.1.im ^ 2 + t ^ 2) := abs_le_sqrt_sq_add_sq t p.1.im
    have h2 : ‖p.2‖ ≤ Real.sqrt (‖p.2‖ ^ 2 + t ^ 2) := by
      simpa [abs_of_nonneg (norm_nonneg p.2)] using abs_le_sqrt_sq_add_sq t ‖p.2‖
    have h1e : 0 ≤ 1 - e := sub_nonneg.mpr he
    have hm := mul_le_mul_of_nonneg_left h1 h1e
    linarith
  have hmax : max (‖p.1‖ + ‖p.2‖) (a * e + (1 - e) * |p.1.im| + ‖p.2‖) ≤
      max (smoothU t p) (smoothV a e t p) := max_le_max hu hv
  linarith [hmax.trans (max_le_smoothMax t (smoothU t p) (smoothV a e t p))]

/-- **Theorem 1.3(ii), upper bound**: for `0 ≤ e ≤ 1` and `0 ≤ t`, `ρ_t(p) ≤ ρ₀(p) + t(R(p) + 5/2)`. -/
theorem smoothDefining_le_rawDefining_add {a e t : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (ht : 0 ≤ t)
    (p : ℂ × ℂ) :
    smoothDefining a e t p ≤ rawDefining a e p + t * (euclidSq p + 5 / 2) := by
  unfold smoothDefining smoothCore rawDefining
  have hu : smoothU t p ≤ ‖p.1‖ + ‖p.2‖ + 2 * t := by
    unfold smoothU
    have h1 : Real.sqrt (‖p.1‖ ^ 2 + t ^ 2) ≤ ‖p.1‖ + t := by
      simpa [abs_of_nonneg (norm_nonneg p.1)] using sqrt_sq_add_sq_le_abs_add ht ‖p.1‖
    have h2 : Real.sqrt (‖p.2‖ ^ 2 + t ^ 2) ≤ ‖p.2‖ + t := by
      simpa [abs_of_nonneg (norm_nonneg p.2)] using sqrt_sq_add_sq_le_abs_add ht ‖p.2‖
    linarith
  have hv : smoothV a e t p ≤ a * e + (1 - e) * |p.1.im| + ‖p.2‖ + 2 * t := by
    unfold smoothV
    have h1 : Real.sqrt (p.1.im ^ 2 + t ^ 2) ≤ |p.1.im| + t := sqrt_sq_add_sq_le_abs_add ht p.1.im
    have h2 : Real.sqrt (‖p.2‖ ^ 2 + t ^ 2) ≤ ‖p.2‖ + t := by
      simpa [abs_of_nonneg (norm_nonneg p.2)] using sqrt_sq_add_sq_le_abs_add ht ‖p.2‖
    have h1e : 0 ≤ 1 - e := sub_nonneg.mpr he1
    have hm : (1 - e) * Real.sqrt (p.1.im ^ 2 + t ^ 2) ≤ (1 - e) * (|p.1.im| + t) :=
      mul_le_mul_of_nonneg_left h1 h1e
    nlinarith
  have hM := smoothMax_le_max_add ht (smoothU t p) (smoothV a e t p)
  have hmax_le : max (smoothU t p) (smoothV a e t p) ≤
      max (‖p.1‖ + ‖p.2‖) (a * e + (1 - e) * |p.1.im| + ‖p.2‖) + 2 * t := by
    refine max_le ?_ ?_
    · linarith [le_max_left (‖p.1‖ + ‖p.2‖) (a * e + (1 - e) * |p.1.im| + ‖p.2‖)]
    · linarith [le_max_right (‖p.1‖ + ‖p.2‖) (a * e + (1 - e) * |p.1.im| + ‖p.2‖)]
  linarith

/-! ### Part (iii): Domain geometry, boundary regularity, and monotone exhaustion -/

lemma smoothDomain_subset_bergmanDomain {a e t : ℝ} (he : e ≤ 1) (ht : 0 ≤ t) :
    smoothDomain a e t ⊆ bergmanDomain a e := by
  intro p hp
  rw [mem_bergmanDomain_iff_rawDefining]
  exact lt_of_le_of_lt (rawDefining_le_smoothDefining he ht p) hp

lemma isOpen_smoothDomain {a e t : ℝ} (ht : 0 < t) : IsOpen (smoothDomain a e t) :=
  isOpen_lt (contDiff_smoothDefining ht 0).continuous continuous_const

lemma isBounded_smoothDomain {a e t : ℝ} (he : e ≤ 1) (ht : 0 ≤ t) :
    Bornology.IsBounded (smoothDomain a e t) :=
  (isBounded_bergmanDomain a e).subset (smoothDomain_subset_bergmanDomain he ht)

lemma convex_smoothDomain {a e t : ℝ} (he : e ≤ 1) (ht : 0 ≤ t) :
    Convex ℝ (smoothDomain a e t) := by
  have hsub := (convexOn_smoothDefining (a := a) he ht).convex_lt 1
  simpa [smoothDomain] using hsub

lemma smoothDefining_zero_lt_one {a e t : ℝ} (ha0 : 0 ≤ a) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (ht0 : 0 ≤ t) (ht : t < (1 - a * e) / 3) :
    smoothDefining a e t 0 < 1 := by
  have hub := smoothDefining_le_rawDefining_add (a := a) he0 he1 ht0 0
  have hraw0 : rawDefining a e 0 = a * e := by
    unfold rawDefining
    simp only [Prod.fst_zero, Prod.snd_zero, norm_zero, Complex.zero_im, abs_zero,
      mul_zero, add_zero]
    exact max_eq_right (mul_nonneg ha0 he0)
  rw [hraw0, euclidSq_zero, zero_add] at hub
  linarith

lemma zero_mem_smoothDomain {a e t : ℝ} (ha0 : 0 ≤ a) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (ht0 : 0 ≤ t) (ht : t < (1 - a * e) / 3) :
    (0 : ℂ × ℂ) ∈ smoothDomain a e t :=
  smoothDefining_zero_lt_one ha0 he0 he1 ht0 ht

lemma isConnected_smoothDomain {a e t : ℝ} (ha0 : 0 ≤ a) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (ht0 : 0 ≤ t) (ht : t < (1 - a * e) / 3) :
    IsConnected (smoothDomain a e t) :=
  ⟨⟨0, zero_mem_smoothDomain ha0 he0 he1 ht0 ht⟩, (convex_smoothDomain he1 ht0).isPreconnected⟩

lemma smoothDomain_conj_inv {a e t : ℝ} {p : ℂ × ℂ} (hp : p ∈ smoothDomain a e t) :
    conjProd p ∈ smoothDomain a e t := by
  change smoothDefining a e t (conjProd p) < 1
  rwa [smoothDefining_conjProd]

/-- **Theorem 1.3(iii), boundary regularity**: `1` is a regular value of `ρ_t`, witnessed by the
radial derivative bound `(D ρ_t(p))(p) ≥ 1 - ρ_t(0) > 0` for every `p` with `ρ_t(p) = 1`. -/
theorem fderiv_smoothDefining_apply_self_pos {a e t : ℝ} (ha0 : 0 ≤ a) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (ht0 : 0 < t) (ht : t < (1 - a * e) / 3) {p : ℂ × ℂ} (hp : smoothDefining a e t p = 1) :
    0 < fderiv ℝ (smoothDefining a e t) p p := by
  have hρ0 : smoothDefining a e t 0 < 1 := smoothDefining_zero_lt_one ha0 he0 he1 ht0.le ht
  have hdiff : Differentiable ℝ (smoothDefining a e t) :=
    (contDiff_smoothDefining ht0 1).differentiable (by norm_num)
  have hconv : ConvexOn ℝ Set.univ (smoothDefining a e t) := convexOn_smoothDefining he1 ht0.le
  let φ : ℝ → ℝ := fun s ↦ smoothDefining a e t (s • p)
  have hφ_deriv : HasDerivAt φ (fderiv ℝ (smoothDefining a e t) p p) 1 := by
    have hline : HasDerivAt (fun s : ℝ ↦ s • p) p (1 : ℝ) := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const p
    have hfd1 : HasFDerivAt (smoothDefining a e t) (fderiv ℝ (smoothDefining a e t) p) ((1 : ℝ) • p) := by
      simpa using (hdiff p).hasFDerivAt
    exact hfd1.comp_hasDerivAt (1 : ℝ) hline
  have hsecant : ∀ s ∈ Set.Iio (1 : ℝ), 0 ≤ s →
      1 - smoothDefining a e t 0 ≤ (φ 1 - φ s) / (1 - s) := by
    intro s hs1 hs0
    have hsub : 0 < 1 - s := sub_pos.mpr hs1
    have hcv := hconv.2 (Set.mem_univ (0 : ℂ × ℂ)) (Set.mem_univ p) hsub.le hs0 (by ring)
    simp only [smul_zero, zero_add, smul_eq_mul] at hcv
    have hφ1 : φ 1 = 1 := by simp [φ, hp]
    rw [hφ1]
    rw [le_div_iff₀ hsub]
    change (1 - smoothDefining a e t 0) * (1 - s) ≤ 1 - smoothDefining a e t (s • p)
    rw [hp] at hcv
    linarith
  have htend : Tendsto (fun s : ℝ ↦ (φ 1 - φ s) / (1 - s)) (𝓝[<] 1)
      (𝓝 (fderiv ℝ (smoothDefining a e t) p p)) := by
    have h1 := hφ_deriv.tendsto_slope_zero_left
    have hcomp : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[<] (1 : ℝ)) (𝓝[<] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun s : ℝ ↦ s - (1 : ℝ)) := continuous_id.sub continuous_const
        have h1' : Tendsto (fun s : ℝ ↦ s - (1 : ℝ)) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) - 1)) :=
          hc.continuousAt.tendsto
        rw [sub_self] at h1'
        exact h1'.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact sub_neg.mpr (Set.mem_Iio.mp hs)
    have h2 := h1.comp hcomp
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Function.comp_apply, add_sub_cancel, smul_eq_mul, inv_mul_eq_div]
    have hneg : 1 - s = -(s - 1) := by ring
    rw [hneg, div_neg, ← neg_div, neg_sub]
  have hge : 1 - smoothDefining a e t 0 ≤ fderiv ℝ (smoothDefining a e t) p p := by
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with s hs
    exact hsecant s hs.2 hs.1.le
  linarith

/-- Nonvanishing gradient on `{ρ_t = 1}`: `1` is a regular value of `ρ_t`. -/
theorem fderiv_smoothDefining_ne_zero_on_level {a e t : ℝ} (ha0 : 0 ≤ a) (he0 : 0 ≤ e)
    (he1 : e ≤ 1) (ht0 : 0 < t) (ht : t < (1 - a * e) / 3) {p : ℂ × ℂ}
    (hp : smoothDefining a e t p = 1) :
    fderiv ℝ (smoothDefining a e t) p ≠ 0 := by
  intro hzero
  have hpos := fderiv_smoothDefining_apply_self_pos ha0 he0 he1 ht0 ht hp
  rw [hzero] at hpos
  simp at hpos

/-- Exact boundary characterization: `∂ D_{a,e,t} = {p ∈ ℂ² : ρ_t(p) = 1}`. -/
theorem frontier_smoothDomain_eq {a e t : ℝ} (ha0 : 0 ≤ a) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (ht0 : 0 < t) (ht : t < (1 - a * e) / 3) :
    frontier (smoothDomain a e t) = {p : ℂ × ℂ | smoothDefining a e t p = 1} := by
  have hcont : Continuous (smoothDefining a e t) := (contDiff_smoothDefining ht0 0).continuous
  have hopen : IsOpen (smoothDomain a e t) := isOpen_smoothDomain ht0
  have hρ0 : smoothDefining a e t 0 < 1 := smoothDefining_zero_lt_one ha0 he0 he1 ht0.le ht
  have hconv : ConvexOn ℝ Set.univ (smoothDefining a e t) := convexOn_smoothDefining he1 ht0.le
  ext p
  rw [frontier, hopen.interior_eq, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hclos, hnot⟩
    have hle : smoothDefining a e t p ≤ 1 := by
      have hsub : smoothDomain a e t ⊆ {q : ℂ × ℂ | smoothDefining a e t q ≤ 1} :=
        fun _ (hq : smoothDefining a e t _ < 1) ↦ le_of_lt hq
      have hclosed : IsClosed {q : ℂ × ℂ | smoothDefining a e t q ≤ 1} :=
        isClosed_le hcont continuous_const
      exact closure_minimal hsub hclosed hclos
    have hge : 1 ≤ smoothDefining a e t p := not_lt.mp hnot
    exact le_antisymm hle hge
  · intro hp
    refine ⟨?_, by simp [smoothDomain, hp]⟩
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ ↦ (1 - (1 / ((n : ℝ) + 2))) • p, ?_, ?_⟩
    · intro n
      have hn : 0 < (n : ℝ) + 2 := by positivity
      have hs0 : 0 ≤ 1 - (1 / ((n : ℝ) + 2)) := by
        have : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one hn]; linarith
        linarith
      have h1s : 0 < 1 / ((n : ℝ) + 2) := by positivity
      have hcv := hconv.2 (Set.mem_univ (0 : ℂ × ℂ)) (Set.mem_univ p) h1s.le hs0 (by ring)
      simp only [smul_zero, zero_add, smul_eq_mul, hp, mul_one] at hcv
      change smoothDefining a e t ((1 - 1 / ((n : ℝ) + 2)) • p) < 1
      have hlt : 1 / ((n : ℝ) + 2) * smoothDefining a e t 0 < 1 / ((n : ℝ) + 2) * 1 :=
        mul_lt_mul_of_pos_left hρ0 h1s
      linarith
    · have htend_coeff : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
            ring
        simpa using tendsto_const_nhds.sub h0
      simpa using htend_coeff.smul_const p

/-- **Theorem 1.3(iii), monotone nesting**: `D_{a,e,t} ⊆ D_{a,e,t'}` for `0 ≤ t' ≤ t`. -/
theorem smoothDomain_antitone {a e t' t : ℝ} (he : e ≤ 1) (ht' : 0 ≤ t') (ht : t' ≤ t) :
    smoothDomain a e t ⊆ smoothDomain a e t' := fun p hp ↦
  lt_of_le_of_lt (smoothDefining_mono_t he ht' ht p) hp

/-- Every point `p ∈ D_{a,e}` belongs to `D_{a,e,t}` for all sufficiently small `t > 0`. -/
theorem eventually_mem_smoothDomain {a e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    {p : ℂ × ℂ} (hp : p ∈ bergmanDomain a e) :
    ∃ t₀ > 0, ∀ t : ℝ, 0 ≤ t → t < t₀ → p ∈ smoothDomain a e t := by
  have hraw : rawDefining a e p < 1 := mem_bergmanDomain_iff_rawDefining.mp hp
  have hden : 0 < euclidSq p + 5 / 2 := by linarith [euclidSq_nonneg p]
  refine ⟨(1 - rawDefining a e p) / (euclidSq p + 5 / 2), div_pos (sub_pos.mpr hraw) hden, ?_⟩
  intro t ht0 htt
  have hub := smoothDefining_le_rawDefining_add (a := a) he0 he1 ht0 p
  have hmul : t * (euclidSq p + 5 / 2) < 1 - rawDefining a e p := (lt_div_iff₀ hden).mp htt
  change smoothDefining a e t p < 1
  linarith

/-- **Theorem 1.3(iii), exhaustion**: `⋃_{t > 0} D_{a,e,t} = D_{a,e}`. -/
theorem iUnion_smoothDomain_eq {a e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    (⋃ t : {t : ℝ // 0 < t}, smoothDomain a e t.1) = bergmanDomain a e := by
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨⟨t, ht⟩, hp⟩
    exact smoothDomain_subset_bergmanDomain he1 ht.le hp
  · intro hp
    obtain ⟨t₀, ht₀, hmem⟩ := eventually_mem_smoothDomain he0 he1 hp
    exact ⟨⟨t₀ / 2, half_pos ht₀⟩, hmem (t₀ / 2) (half_pos ht₀).le (half_lt_self ht₀)⟩

/-- Sequential exhaustion: for any positive sequence `t n → 0`, `⋃ n, D_{a,e,t n} = D_{a,e}`. -/
theorem iUnion_smoothDomain_seq_eq {a e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    {t : ℕ → ℝ} (ht_pos : ∀ n, 0 < t n) (ht_zero : Tendsto t atTop (𝓝 0)) :
    (⋃ n : ℕ, smoothDomain a e (t n)) = bergmanDomain a e := by
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨n, hp⟩
    exact smoothDomain_subset_bergmanDomain he1 (ht_pos n).le hp
  · intro hp
    obtain ⟨t₀, ht₀, hmem⟩ := eventually_mem_smoothDomain he0 he1 hp
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht_zero) t₀ ht₀
    have hlt : t N < t₀ := by
      have hdist := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_pos (ht_pos N)] at hdist
      exact hdist
    exact ⟨N, hmem (t N) (ht_pos N).le hlt⟩

end TruthMines.LuQiKengBergmanZeros
