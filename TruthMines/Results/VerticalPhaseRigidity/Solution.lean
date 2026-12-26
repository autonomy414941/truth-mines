module

public import TruthMines.Results.VerticalPhaseRigidity.Statement
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Kernel
import Mathlib.Order.Filter.Curry
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Proof of the uniform phase gap

We first work with arbitrary positive distinct frequencies. Take the Gaussian
Fourier coefficient of the phase difference at a small displacement. The
linear term detects one coefficient. The integrated quadratic error, divided
by the displacement, tends to zero by a weighted diagonal moment. The center
does not enter the bounds. We can thus rule out even a sequence of improving
fits with varying slopes and centers.

For Euler logarithms the off-diagonal bound comes from the periodic sum of the
Gaussian interval weight and the Chebyshev estimate for prime powers.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ArithmeticFunction.vonMangoldt Real
open scoped ComplexConjugate NNReal Topology
open Complex (I)

namespace TruthMines.Results.VerticalPhaseRigidity

@[simp] lemma norm_wave (x t : ℝ) : ‖wave x t‖ = 1 := by
  simp [wave, Complex.norm_exp]

lemma wave_add (x t h : ℝ) :
    wave x (t + h) = wave x t * wave x h := by
  simp [wave, mul_add, Complex.exp_add]

lemma wave_mul (x y t : ℝ) :
    wave x t * wave y t = wave (x + y) t := by
  simp [wave, mul_add, add_mul, Complex.exp_add]

lemma wave_conj (x t : ℝ) : conj (wave x t) = wave (-x) t := by
  simp [wave, ← Complex.exp_conj]

@[simp] lemma norm_phase (w : ℂ) : ‖phase w‖ = 1 := by
  simp [phase, Complex.norm_exp]

lemma phase_sub (z w : ℂ) : phase (z - w) = phase z * conj (phase w) := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_sub, starRingEnd_self_apply]
  congr 1
  ring

lemma phase_remainder (z : ℂ) :
    ‖phase z - 1 - (z - conj z)‖ ≤ 12 * ‖z‖ ^ 2 := by
  have hb : ‖z - conj z‖ ≤ 2 * ‖z‖ := by
    simpa [two_mul] using norm_sub_le z (conj z)
  by_cases h : ‖z - conj z‖ ≤ 1
  · have hh := Complex.norm_exp_sub_one_sub_id_le h
    calc
      _ ≤ ‖z - conj z‖ ^ 2 := hh
      _ ≤ (2 * ‖z‖) ^ 2 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg ‖z‖]
  · have h1 := norm_sub_le (phase z) 1
    rw [norm_phase, norm_one] at h1
    have h2 := norm_sub_le (phase z - 1) (z - conj z)
    have h3 : (1 : ℝ) ≤ 2 * ‖z‖ := (le_of_not_ge h).trans hb
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (by positivity : 0 ≤ 1 + 3 * ‖z‖)]

/-! ## Gaussian Fourier coefficients and the absolute double sum -/

def pairWeight (d : ℝ) : ℝ := Real.exp (-(d ^ 2) / 2)

variable {τ : Type*}

def overlap (y : τ → ℝ) (a : τ → ℂ) (v : τ × τ) : ℝ :=
  ‖a v.1‖ * ‖a v.2‖ * pairWeight (y v.1 - y v.2)

def test (y : τ → ℝ) (a : τ → ℂ) (σ x : ℝ) (v : ℝ≥0) (h : ℝ) (m : τ) : ℂ :=
  ∫ t, (quotientPhase y a σ (t + h) * conj (quotientPhase y a σ t) - 1) *
    wave (-(y m)) t ∂gaussianReal x v

def bell (x : ℝ) (v : ℝ≥0) (u : ℝ) : ℂ :=
  Complex.exp ((u : ℂ) * x * I - (v : ℝ) * (u : ℂ)^2 / 2)

lemma wave_integral (x : ℝ) (v : ℝ≥0) (u : ℝ) :
    (∫ t, wave u t ∂gaussianReal x v) = bell x v u := by
  have ha := charFun_gaussianReal (μ := x) (v := v) u
  rw [charFun_apply_real] at ha
  refine Eq.trans (integral_congr_ae ?_) ha
  filter_upwards with t
  unfold wave
  congr 1
  ring

lemma bell_norm (x : ℝ) (v : ℝ≥0) (u : ℝ) :
    ‖bell x v u‖ = Real.exp (- (v : ℝ) * u^2 / 2) := by
  rw [bell, Complex.norm_exp]
  simp [pow_two, Complex.div_ofNat_re]
  ring

@[simp] lemma bell_zero (x : ℝ) (v : ℝ≥0) : bell x v 0 = 1 := by simp [bell]

lemma bell_norm_le (x : ℝ) {v : ℝ≥0} (hv : 1 ≤ (v : ℝ)) (u : ℝ) :
    ‖bell x v u‖ ≤ pairWeight u := by
  rw [bell_norm, pairWeight, Real.exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg u)]

lemma bell_tendsto {α : Type*} {l : Filter α} (x : α → ℝ) (v : α → ℝ≥0)
    (hv : Tendsto (fun i => (v i : ℝ)) l atTop) {u : ℝ} (hu : u ≠ 0) :
    Tendsto (fun i => bell (x i) (v i) u) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [bell_norm, neg_mul, neg_div]
  exact Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp ((hv.atTop_mul_const (by positivity : 0 < u^2)).atTop_div_const
      (by norm_num : (0 : ℝ) < 2)))

lemma sum_waves_integral {ι : Type*} [Countable ι] (x : ℝ) (v : ℝ≥0)
    (u : ι → ℝ) (c : ι → ℂ) (hc : Summable fun n => ‖c n‖) :
    (∫ t, ∑' n, c n * wave (u n) t ∂gaussianReal x v) =
      ∑' n, c n * bell x v (u n) := by
  have hi (n : ι) : Integrable (fun t => c n * wave (u n) t) (gaussianReal x v) := by
    refine (integrable_const ‖c n‖).mono' (by unfold wave; fun_prop) ?_
    filter_upwards with t
    simp
  have hs : Summable fun n => ∫ t, ‖c n * wave (u n) t‖ ∂gaussianReal x v := by
    simpa using hc
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  simp_rw [integral_const_mul, wave_integral]

lemma series_fourier [Countable τ] (x : ℝ) (v : ℝ≥0) (y : τ → ℝ) (c : τ → ℂ) (u : ℝ)
    (hc : Summable fun n => ‖c n‖) :
    (∫ t, series y c t * wave (-u) t ∂gaussianReal x v) =
      ∑' n, c n * bell x v (y n - u) := by
  rw [← sum_waves_integral x v (fun n => y n - u) c hc]
  refine integral_congr_ae ?_
  filter_upwards with t
  simp only [series, ← tsum_mul_right, mul_assoc, wave_mul, sub_eq_add_neg]

lemma series_square [Countable τ] (x : ℝ) (v : ℝ≥0) (y : τ → ℝ) (c : τ → ℂ)
    (hc : Summable fun n => ‖c n‖) :
    ((∫ t, ‖series y c t‖^2 ∂gaussianReal x v : ℝ) : ℂ) =
      ∑' k : τ × τ, c k.1 * conj (c k.2) * bell x v (y k.1 - y k.2) := by
  have hcc : Summable fun n => ‖conj (c n)‖ := by simpa
  rw [← sum_waves_integral x v (fun k : τ × τ => y k.1 - y k.2)
        (fun k => c k.1 * conj (c k.2)) (hc.mul_norm hcc), ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards with t
  have hs : Summable fun n => ‖c n * wave (y n) t‖ := by simpa
  have hs' : Summable fun n => ‖conj (c n * wave (y n) t)‖ := by simpa
  rw [Complex.ofReal_pow, ← Complex.mul_conj', series, Complex.conj_tsum,
      tsum_mul_tsum_of_summable_norm hs hs']
  refine tsum_congr fun k => ?_
  rw [map_mul, wave_conj, sub_eq_add_neg, ← wave_mul]
  ring

lemma row_summable {a : τ → ℂ} {y : τ → ℝ}
    (he : Summable fun n => ‖attenuate y a 1 n‖) (u : ℝ) :
    Summable (fun n => ‖a n‖ * pairWeight (y n - u)) := by
  refine Summable.of_nonneg_of_le (fun _ => by unfold pairWeight; positivity) ?_
    (he.mul_right (Real.exp (u+1)))
  intro n
  rw [attenuate, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_assoc, ← Real.exp_add, pairWeight]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  nlinarith [sq_nonneg (y n - u - 1)]

lemma tendsto_pair_series {ι Ω : Type*} {l : Filter Ω}
    (u : ι → ℝ) (x : Ω → ℝ) (v : Ω → ℝ≥0) (hv : Tendsto (fun i => (v i : ℝ)) l atTop)
    (b : Ω → ι → ℂ) (c : ι → ℂ) (w : ι → ℝ)
    (hw : Summable (fun n => w n * pairWeight (u n)))
    (hb : ∀ᶠ i in l, ∀ n, ‖b i n‖ ≤ w n)
    (hc : ∀ n, Tendsto (fun i => b i n) l (𝓝 (c n))) :
    Tendsto (fun i => ∑' n, b i n * bell (x i) (v i) (u n)) l
      (𝓝 (∑' n, if u n = 0 then c n else 0)) := by
  apply tendsto_tsum_of_dominated_convergence hw
  · intro n
    by_cases h : u n = 0
    · simpa [h] using (hc n)
    · simpa [h] using ((hc n).mul (bell_tendsto x v hv h))
  · filter_upwards [hb, hv.eventually (eventually_ge_atTop 1)] with i hi hvi n
    rw [norm_mul]
    exact mul_le_mul (hi n) (bell_norm_le (x i) hvi (u n)) (norm_nonneg _)
      ((norm_nonneg _).trans (hi n))

/-- As the variance increases only the diagonal remains in the mean square.
The coefficients may vary with the parameter of the limit. -/
lemma square_tendsto [Countable τ] {Ω : Type*} {l : Filter Ω} {y : τ → ℝ} (hy : Function.Injective y)
    (x : Ω → ℝ) (v : Ω → ℝ≥0) (hv : Tendsto (fun i => (v i : ℝ)) l atTop)
    (b : Ω → τ → ℂ) (c a : τ → ℂ)
    (he : Summable (overlap y a))
    (hs : ∀ᶠ i in l, Summable fun n => ‖b i n‖)
    (hb : ∀ᶠ i in l, ∀ n, ‖b i n‖ ≤ ‖a n‖)
    (hc : ∀ n, Tendsto (fun i => b i n) l (𝓝 (c n))) :
    Tendsto (fun i => ∫ t, ‖series y (b i) t‖^2 ∂gaussianReal (x i) (v i)) l
      (𝓝 (∑' n, ‖c n‖^2)) := by
  let g (k : τ × τ) : ℂ := if y k.1 - y k.2 = 0 then c k.1 * conj (c k.2) else 0
  have hlim : Tendsto
      (fun i => ((∫ t, ‖series y (b i) t‖^2 ∂gaussianReal (x i) (v i) : ℝ) : ℂ)) l
      (𝓝 (∑' k, g k)) := by
    refine Tendsto.congr' (f₁ := fun i => ∑' k : τ × τ, b i k.1 * conj (b i k.2) *
      bell (x i) (v i) (y k.1 - y k.2)) ?_ ?_
    · filter_upwards [hs] with i hi
      exact (series_square _ _ _ _ hi).symm
    · refine tendsto_pair_series (fun k : τ × τ => y k.1 - y k.2) x v hv
        (fun i k => b i k.1 * conj (b i k.2)) (fun k => c k.1 * conj (c k.2))
        (fun k => ‖a k.1‖ * ‖a k.2‖) he ?_ ?_
      · filter_upwards [hb] with i hi k
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (hi _) (hi _) (norm_nonneg _) (norm_nonneg _)
      · exact fun k => (hc k.1).mul ((Complex.continuous_conj.tendsto _).comp (hc k.2))
  have heq : (∑' k, g k) = ((∑' n, ‖c n‖^2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    let diag (k : τ) := (k,k)
    have hi : Function.Injective diag := fun i j h => congrArg Prod.fst h
    rw [← hi.tsum_eq (f := g)]
    · refine tsum_congr fun n => ?_
      simp [g, diag, Complex.mul_conj']
    · intro k hk
      refine ⟨k.1, Prod.ext rfl ?_⟩
      change k.1 = k.2
      exact hy (sub_eq_zero.mp (by by_contra h; exact hk (by simp [g, h])))
  rw [heq] at hlim
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp hlim

lemma linear_tendsto [Countable τ] {Ω : Type*} {l : Filter Ω} (y : τ → ℝ) (u : ℝ)
    (x : Ω → ℝ) (v : Ω → ℝ≥0) (hv : Tendsto (fun i => (v i : ℝ)) l atTop)
    (b : Ω → τ → ℂ) (c a : τ → ℂ)
    (he : Summable fun n => ‖a n‖ * pairWeight (y n - u))
    (hs : ∀ᶠ i in l, Summable fun n => ‖b i n‖)
    (hb : ∀ᶠ i in l, ∀ n, ‖b i n‖ ≤ ‖a n‖)
    (hc : ∀ n, Tendsto (fun i => b i n) l (𝓝 (c n))) :
    Tendsto (fun i => ∫ t, series y (b i) t * wave (-u) t ∂gaussianReal (x i) (v i)) l
      (𝓝 (∑' n, if y n - u = 0 then c n else 0)) := by
  refine (tendsto_pair_series (fun n => y n - u) x v hv b c (fun n => ‖a n‖) he hb hc).congr' ?_
  filter_upwards [hs] with i hi
  exact (series_fourier _ _ _ _ _ hi).symm

lemma series_cont (y : τ → ℝ) (b : τ → ℂ) (hs : Summable fun n => ‖b n‖) :
    Continuous (series y b) := by
  apply continuous_tsum (u := fun n => ‖b n‖)
  · intro n; unfold wave; fun_prop
  · exact hs
  · exact fun n t => by simp

lemma series_bound (y : τ → ℝ) (b : τ → ℂ) (hs : Summable fun n => ‖b n‖) (t : ℝ) :
    ‖series y b t‖ ≤ ∑' n, ‖b n‖ := by
  simpa [series] using (norm_tsum_le_tsum_norm
    (show Summable fun n => ‖b n * wave (y n) t‖ by simpa))

lemma series_integrable (y : τ → ℝ) (b : τ → ℂ) (hs : Summable fun n => ‖b n‖)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (series y b) μ := by
  exact (integrable_const _).mono' (series_cont y b hs).aestronglyMeasurable
    (Eventually.of_forall (series_bound y b hs))

lemma series_wave_integrable (y : τ → ℝ) (b : τ → ℂ) (hs : Summable fun n => ‖b n‖)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (u : ℝ) :
    Integrable (fun t => series y b t * wave u t) μ := by
  have hcont := series_cont y b hs
  refine (series_integrable y b hs μ).norm.mono' (by unfold wave; fun_prop) ?_
  filter_upwards with t
  simp

lemma conj_integrable {f : ℝ → ℂ} {μ : Measure ℝ} (hf : Integrable f μ) :
    Integrable (fun t => conj (f t)) μ := by
  refine hf.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable) ?_
  filter_upwards with t
  simp

lemma asymmetric_tendsto [Countable τ] {Ω : Type*} {l : Filter Ω} {y : τ → ℝ}
    (hy : Function.Injective y) (hp : ∀ n, 0 < y n)
    (x : Ω → ℝ) (v : Ω → ℝ≥0) (hv : Tendsto (fun i => (v i : ℝ)) l atTop)
    (b : Ω → τ → ℂ) (c a : τ → ℂ)
    (he : Summable fun n => ‖attenuate y a 1 n‖)
    (hs : ∀ᶠ i in l, Summable fun n => ‖b i n‖)
    (hb : ∀ᶠ i in l, ∀ n, ‖b i n‖ ≤ ‖a n‖)
    (hc : ∀ n, Tendsto (fun i => b i n) l (𝓝 (c n)))
    (m : τ) :
    Tendsto (fun i => ∫ t, (series y (b i) t - conj (series y (b i) t)) *
      wave (-y m) t ∂gaussianReal (x i) (v i)) l (𝓝 (c m)) := by
  classical
  have hrow := row_summable he (y m)
  have hneg := row_summable he (-y m)
  have ha := linear_tendsto y (y m) x v hv b c a hrow hs hb hc
  have hz := linear_tendsto y (-y m) x v hv b c a hneg hs hb hc
  have hne (n : τ) : y n - -y m ≠ 0 := by linarith [hp n, hp m]
  simp only [sub_eq_zero, hy.eq_iff] at ha
  rw [tsum_eq_single m (fun n hn => by simp [hn]), ite_eq_left rfl] at ha
  simp only [ite_eq_right (hne _), tsum_zero, neg_neg] at hz
  have hf := ha.sub ((Complex.continuous_conj.tendsto _).comp hz)
  rw [map_zero, sub_zero] at hf
  refine hf.congr' ?_
  filter_upwards [hs] with i hi
  have h1 := series_wave_integrable y (b i) hi (gaussianReal (x i) (v i)) (-y m)
  have h2 := series_wave_integrable y (b i) hi (gaussianReal (x i) (v i)) (y m)
  simp only [Function.comp_apply, ← integral_conj]
  rw [← integral_sub h1 (conj_integrable h2)]
  refine integral_congr_ae ?_
  filter_upwards with t
  simp only [sub_mul, map_mul, wave_conj]

/-! ## Linearization of a phase increment -/

/-- Coefficients of the difference of the log series at arguments `t + h` and `t`. -/
def kick (y : τ → ℝ) (a : τ → ℂ) (h : ℝ) (n : τ) :=
  a n * (wave (y n) h - 1)

lemma kick_bound (y : τ → ℝ) (a : τ → ℂ) (h : ℝ) (n : τ) :
    ‖kick y a h n‖ ≤ 2 * ‖a n‖ := by
  rw [kick, norm_mul, mul_comm]
  have h1 := norm_sub_le (wave (y n) h) 1
  rw [norm_wave, norm_one, one_add_one_eq_two] at h1
  gcongr

lemma kick_summable (y : τ → ℝ) (b : τ → ℂ) (h : ℝ)
    (hs : Summable fun n => ‖b n‖) :
    Summable fun n => ‖kick y b h n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (kick_bound y b h) (hs.mul_left 2)

lemma series_kick (y : τ → ℝ) (b : τ → ℂ) (h t : ℝ)
    (hs : Summable fun n => ‖b n‖) :
    series y (kick y b h) t = series y b (t + h) - series y b t := by
  have hs' (t : ℝ) : Summable fun n => b n * wave (y n) t :=
    Summable.of_norm (by simpa)
  rw [series, series, series, ← (hs' _).tsum_sub (hs' _)]
  refine tsum_congr fun n => ?_
  rw [wave_add, kick]
  ring

lemma square_integrable (y : τ → ℝ) (b : τ → ℂ) (hs : Summable fun n => ‖b n‖)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun t => ‖series y b t‖^2) μ := by
  have ht := series_cont y b hs
  refine (integrable_const ((∑' n, ‖b n‖)^2)).mono' (by fun_prop) ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  exact series_bound y b hs t

lemma phase_integrable (y : τ → ℝ) (b : τ → ℂ) (hs : Summable fun n => ‖b n‖)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (u : ℝ) :
    Integrable (fun t => (phase (series y b t) - 1) * wave u t) μ := by
  have ht := series_cont y b hs
  refine (integrable_const (2 : ℝ)).mono' (by unfold phase wave; fun_prop) ?_
  filter_upwards with t
  rw [norm_mul, norm_wave, mul_one]
  simpa [one_add_one_eq_two] using norm_sub_le (phase (series y b t)) 1

def linear (y : τ → ℝ) (b : τ → ℂ) (x : ℝ) (v : ℝ≥0) (m : τ) : ℂ :=
  ∫ t, (series y b t - conj (series y b t)) * wave (-y m) t ∂gaussianReal x v

lemma test_remainder (y : τ → ℝ) (a : τ → ℂ) (σ x : ℝ) (v : ℝ≥0) (h : ℝ) (m : τ)
    (hs : Summable fun n => ‖attenuate y a σ n‖) :
    let b := kick y (attenuate y a σ) h
    ‖test y a σ x v h m - linear y b x v m‖ ≤
      12 * ∫ t, ‖series y b t‖^2 ∂gaussianReal x v := by
  intro b
  have hb : Summable (fun n => ‖b n‖) := kick_summable y _ h hs
  let μ := gaussianReal x v
  have si := square_integrable y b hb μ
  have H := phase_integrable y b hb μ (-y m)
  have heq : test y a σ x v h m = ∫ t, (phase (series y b t) - 1) * wave (-y m) t ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards with t
    dsimp only [b, quotientPhase]
    rw [series_kick _ _ _ _ hs, phase_sub]
  have hl : Integrable (fun t => (series y b t - conj (series y b t)) * wave (-y m) t) μ := by
    have h1 := series_wave_integrable y b hb μ (-y m)
    have h2 := series_wave_integrable y b hb μ (y m)
    have ha := h1.sub (conj_integrable h2)
    simp only [sub_mul, map_mul, wave_conj] at ha ⊢
    exact ha
  rw [heq, linear, ← integral_sub H hl, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_ae (H.sub hl).norm (si.const_mul _) ?_
  filter_upwards with t
  rw [← sub_mul, norm_mul, norm_wave, mul_one]
  exact phase_remainder _

lemma wave_small (u h : ℝ) :
    ‖wave u h - 1‖ ≤ ‖u * h‖ := by
  simpa [wave, mul_assoc] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := u * h)

lemma wave_slope (u : ℝ) :
    Tendsto (fun h : ℝ => (wave u h - 1) / (h : ℂ)) (𝓝[>] 0) (𝓝 (I * u)) := by
  have hd : HasDerivAt (fun z : ℂ => Complex.exp (I * (u : ℂ) * z)) (I * u) ↑(0 : ℝ) := by
    simpa using (((hasDerivAt_id' (0 : ℂ)).const_mul (I * (u : ℂ))).cexp)
  simpa [wave, Complex.real_smul, div_eq_mul_inv, mul_comm] using
    hd.comp_ofReal.tendsto_slope_zero_right

lemma kick_slope (y : τ → ℝ) (a : τ → ℂ) (m : τ) :
    Tendsto (fun h => kick y a h m / (h : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (a m * (I * y m))) := by
  simpa only [kick, mul_div_assoc] using (wave_slope (y m)).const_mul (a m)

def movement (y : τ → ℝ) (a : τ → ℂ) (h : ℝ) : ℝ := ∑' n, ‖kick y a h n‖^2

/-- The spectral moment makes the quadratic error little-oh of the displacement. -/
lemma movement_small {y : τ → ℝ} {a : τ → ℂ}
    (hp : ∀ n, 0 < y n) (hs : Summable fun n => ‖a n‖^2 * y n) :
    Tendsto (fun h => movement y a h / h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let f (h : ℝ) (n : τ) := ‖kick y a h n‖^2 / h
  have hf (n : τ) : Tendsto (fun h => f h n) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ha := ((kick_slope y a n).norm.pow 2).mul
      (show Tendsto (fun h => h) (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
    rw [mul_zero] at ha
    refine ha.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    simp only [f, norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le]
    field_simp
  have hb : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n, ‖f h n‖ ≤ 2 * (‖a n‖^2 * y n) := by
    filter_upwards [self_mem_nhdsWithin] with h hh n
    change 0 < h at hh
    have hk : ‖kick y a h n‖ ≤ ‖a n‖ * (y n*h) := by
      rw [kick, norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((wave_small _ _).trans_eq (Real.norm_of_nonneg (mul_pos (hp n) hh).le)) (norm_nonneg _)
    dsimp only [f]
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hh, sq]
    exact (mul_le_mul (kick_bound _ _ _ _) hk (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have ht := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => (0 : ℝ))
    (hs.mul_left 2) hf hb
  simpa only [f, tsum_div_const, tsum_zero, movement] using ht

lemma twice_summable {y : τ → ℝ} {a : τ → ℂ} (he : Summable (overlap y a)) :
    Summable (overlap y (fun n => 2 * a n)) := by
  refine (he.mul_left 4).congr fun k => ?_
  simp only [overlap, norm_mul, Complex.norm_ofNat]
  ring

lemma twice_regular {y : τ → ℝ} {a : τ → ℂ} (hs : regular y a) :
    regular y fun n => 2 * a n := by
  intro σ hσ
  refine ((hs σ hσ).mul_left 2).congr fun k => ?_
  simp [attenuate, mul_assoc]

lemma tendsto_nested {α β E : Type*} [PseudoMetricSpace E] {l : Filter α} {s : Filter β}
    {f : α × β → E} {g : α → E} {y : E}
    (h : Tendsto g l (𝓝 y))
    (hf : ∀ᶠ x in l, Tendsto (fun t => f (x,t)) s (𝓝 (g x))) :
    Tendsto f (l.curry s) (𝓝 y) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_curry_iff]
  filter_upwards [hf, (Metric.tendsto_nhds.mp h _ (half_pos hε))] with x hx ha
  filter_upwards [Metric.tendsto_nhds.mp hx _ (half_pos hε)] with t ht
  exact (dist_triangle _ (g x) _).trans_lt (by linarith)

lemma damped_kick_le {y : τ → ℝ} (hp : ∀ n, 0 < y n)
    (a : τ → ℂ) {σ : ℝ} (hσ : 0 < σ) (h : ℝ) (n : τ) :
    ‖kick y (attenuate y a σ) h n‖ ≤ ‖2 * a n‖ := by
  apply (kick_bound _ _ _ _).trans
  rw [attenuate, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Complex.norm_ofNat]
  have he : Real.exp (-σ * y n) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hp n).le)
  gcongr
  exact mul_le_of_le_one_right (norm_nonneg _) he

lemma damped_kick_tendsto {Ω : Type*} {l : Filter Ω} (y : τ → ℝ) (a : τ → ℂ)
    {σ : Ω → ℝ} (hσ : Tendsto σ l (𝓝[>] 0)) (h : ℝ) (n : τ) :
    Tendsto (fun i => kick y (attenuate y a (σ i)) h n) l (𝓝 (kick y a h n)) := by
  have hl := hσ.mono_right nhdsWithin_le_nhds
  have hc : Continuous (fun z : ℝ => kick y (attenuate y a z) h n) := by
    unfold kick attenuate
    fun_prop
  simpa [Function.comp_def, kick, attenuate] using (hc.tendsto 0).comp hl

/-- Recover a coefficient from the phase. First take a sufficiently small positive
displacement. For each such displacement take small damping and large variance
in any relative order, with no condition on the center. The curried filter does
not assert existence of a limit for each fixed displacement. -/
lemma recover [Countable τ] {Ω : Type*} {l : Filter Ω} {y : τ → ℝ} {a : τ → ℂ}
    (hy : Function.Injective y) (hp : ∀ n, 0 < y n)
    (hs : regular y a) (he : Summable (overlap y a))
    (hk : Summable fun n => ‖a n‖^2 * y n)
    (x : Ω → ℝ) (v : Ω → ℝ≥0) (hv : Tendsto (fun i => (v i : ℝ)) l atTop)
    (σ : Ω → ℝ) (hσ : Tendsto σ l (𝓝[>] 0)) (m : τ) :
    Tendsto (fun p : ℝ × Ω => test y a (σ p.2) (x p.2) (v p.2) p.1 m / (p.1 : ℂ))
      ((𝓝[>] (0 : ℝ)).curry l) (𝓝 (a m * (I * y m))) := by
  let b (h : ℝ) (j : Ω) := kick y (attenuate y a (σ j)) h
  let lin (p : ℝ × Ω) := linear y (b p.1 p.2) (x p.2) (v p.2) m
  let err (p : ℝ × Ω) := ∫ t, ‖series y (b p.1 p.2) t‖^2 ∂gaussianReal (x p.2) (v p.2)
  have hsp : ∀ᶠ j in l, 0 < σ j := hσ.eventually (self_mem_nhdsWithin)
  have hs' (h : ℝ) : ∀ᶠ j in l, Summable (fun n => ‖b h j n‖) := by
    filter_upwards [hsp] with j hj
    exact kick_summable y _ h (hs _ hj)
  have hb (h : ℝ) : ∀ᶠ j in l, ∀ n, ‖b h j n‖ ≤ ‖2 * a n‖ := by
    filter_upwards [hsp] with j hj n
    exact damped_kick_le hp a hj h n
  have hc (h : ℝ) (n : τ) := damped_kick_tendsto y a hσ h n
  have ht : Tendsto (fun p : ℝ × Ω => lin p / (p.1 : ℂ))
      ((𝓝[>] (0 : ℝ)).curry l) (𝓝 (a m * (I * y m))) := by
    refine tendsto_nested (kick_slope y a m) (.of_forall fun h => ?_)
    exact (asymmetric_tendsto hy hp x v hv (b h) (kick y a h) (fun n => 2 * a n)
      (twice_regular hs 1 one_pos) (hs' h) (hb h) (hc h) m).div_const _
  have herr : Tendsto (fun p : ℝ × Ω => err p / p.1)
      ((𝓝[>] (0 : ℝ)).curry l) (𝓝 0) := by
    refine tendsto_nested (movement_small hp hk) (.of_forall fun h => ?_)
    exact (square_tendsto hy x v hv (b h) (kick y a h) (fun n => 2 * a n)
      (twice_summable he) (hs' h) (hb h) (hc h)).div_const _
  let w (p : ℝ × Ω) := test y a (σ p.2) (x p.2) (v p.2) p.1 m
  have ht' : Tendsto (fun p : ℝ × Ω => w p / (p.1 : ℂ) - lin p / (p.1 : ℂ))
      ((𝓝[>] (0 : ℝ)).curry l) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto (fun p : ℝ × Ω => 12 * (err p / p.1))
      ((𝓝[>] (0 : ℝ)).curry l) (𝓝 0) by simpa using herr.const_mul 12)
    rw [eventually_curry_iff]
    filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    filter_upwards [hsp] with j hj
    simp only [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hh.le, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (test_remainder y a (σ j) (x j) (v j) h m (hs _ hj)) hh.le
  simpa only [sub_add_cancel, zero_add] using ht'.add ht

/-! ## Moving centers and slopes -/

def increment (y : τ → ℝ) (a : τ → ℂ) (σ h t : ℝ) : ℂ :=
  quotientPhase y a σ (t + h) * conj (quotientPhase y a σ t)

@[simp] lemma increment_norm (y : τ → ℝ) (a : τ → ℂ) (σ h t : ℝ) :
    ‖increment y a σ h t‖ = 1 := by simp [increment, quotientPhase]

lemma increment_cont {y : τ → ℝ} {a : τ → ℂ} (hs : regular y a)
    {σ : ℝ} (hσ : 0 < σ) (h : ℝ) : Continuous (increment y a σ h) := by
  have hc := series_cont y _ (hs σ hσ)
  unfold increment quotientPhase phase
  fun_prop

/-- Translate the Gaussian to the origin before using dominated convergence. -/
lemma residual_shift {y : τ → ℝ} {a : τ → ℂ} (hs : regular y a)
    {σ : ℝ} (hσ : 0 < σ) (h x : ℝ) (v : ℝ≥0) (C : ℂ) (m : τ) :
    test y a σ x v h m - (C - 1) * bell x v (-y m) =
      ∫ t, (increment y a σ h (t + x) - C) * wave (-y m) (t + x) ∂gaussianReal 0 v := by
  have hc := increment_cont hs hσ h
  let μ := gaussianReal x v
  have hi (c : ℂ) : Integrable (fun t => (increment y a σ h t - c) * wave (-y m) t) μ := by
    refine (integrable_const (1 + ‖c‖)).mono' (by unfold wave; fun_prop) ?_
    filter_upwards with t
    rw [norm_mul, norm_wave, mul_one]
    simpa only [increment_norm] using norm_sub_le (increment y a σ h t) c
  have hw : Integrable (fun t => (C - 1) * wave (-y m) t) μ := by
    refine (integrable_const ‖C - 1‖).mono' (by unfold wave; fun_prop) ?_
    filter_upwards with t
    simp
  have hmap : (gaussianReal 0 v).map (· + x) = μ := by
    simp [μ, gaussianReal_map_add_const]
  have hr := integral_map (μ := gaussianReal 0 v) (φ := fun t : ℝ => t + x)
    (f := fun t => (increment y a σ h t - C) * wave (-y m) t)
    (by fun_prop) (by unfold wave; fun_prop)
  rw [hmap] at hr
  rw [← hr, ← wave_integral, ← integral_const_mul, test]
  change (∫ t, (increment y a σ h t - 1) * wave (-y m) t ∂μ) - _ = _
  rw [← integral_sub (hi 1) hw]
  refine integral_congr_ae ?_
  filter_upwards with t
  ring

lemma residual_limit {y : τ → ℝ} {a : τ → ℂ} (hs : regular y a)
    {σ x : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝[>] 0))
    {h : ℝ} {C : ℕ → ℂ} (hC : ∀ n, ‖C n‖ = 1)
    (hb : ∀ᵐ t : ℝ, Tendsto (fun n => increment y a (σ n) h (t + x n) - C n)
      atTop (𝓝 0)) {v : ℝ≥0} (hv : v ≠ 0) (m : τ) :
    Tendsto (fun n => test y a (σ n) (x n) v h m - (C n - 1) * bell (x n) v (-y m))
      atTop (𝓝 0) := by
  have hsp : ∀ᶠ n in atTop, 0 < σ n := hσ.eventually self_mem_nhdsWithin
  refine Tendsto.congr' (f₁ := fun n => ∫ t,
    (increment y a (σ n) h (t + x n) - C n) * wave (-y m) (t + x n) ∂gaussianReal 0 v) ?_ ?_
  · filter_upwards [hsp] with n hn
    exact (residual_shift hs hn _ _ _ _ _).symm
  rw [← integral_zero (μ := gaussianReal 0 v) (G := ℂ)]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2 : ℝ))
  · filter_upwards [hsp] with n hn
    have hc := increment_cont hs hn h
    unfold wave
    fun_prop
  · filter_upwards with n
    filter_upwards with t
    rw [norm_mul, norm_wave, mul_one]
    simpa only [increment_norm, hC, one_add_one_eq_two] using
      norm_sub_le (increment y a (σ n) h (t + x n)) (C n)
  · exact integrable_const _
  · filter_upwards [(gaussianReal_absolutelyContinuous 0 hv).ae_le hb] with t ht
    rw [tendsto_zero_iff_norm_tendsto_zero] at ht ⊢
    simpa only [norm_mul, norm_wave, mul_one] using ht
lemma nebot_curried {A B : Type*} (l : Filter A) (s : Filter B)
    [l.NeBot] [s.NeBot] : (l.curry s).NeBot := by
  constructor
  intro he
  have h : ∀ᶠ _ in l.curry s, False := by simp [he]
  obtain ⟨i, hi⟩ := (eventually_curry_iff.mp h).exists
  exact hi.exists.choose_spec

/-- An increment asymptotically constant in the vertical variable cannot hide
a nonzero coefficient, even if the constant changes from window to window. -/
lemma no_windows [Countable τ] {y : τ → ℝ} {a : τ → ℂ}
    (hy : Function.Injective y) (hp : ∀ n, 0 < y n)
    (hs : regular y a) (he : Summable (overlap y a))
    (hk : Summable fun n => ‖a n‖^2 * y n)
    {σ x : ℕ → ℝ} (hσ : Tendsto σ atTop (𝓝[>] 0))
    (hb : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ C : ℕ → ℂ, (∀ n, ‖C n‖ = 1) ∧
      ∀ᵐ t : ℝ, Tendsto (fun n => increment y a (σ n) h (t + x n) - C n) atTop (𝓝 0)) :
    ∀ m, a m = 0 := by
  intro m
  let v (n : ℕ) : ℝ≥0 := (n:ℝ≥0) + 1
  let l := (atTop : Filter ℕ).curry (atTop : Filter ℕ)
  have : l.NeBot := nebot_curried _ _
  have : ((𝓝[>] (0 : ℝ)).curry l).NeBot := nebot_curried _ _
  have hv : Tendsto (fun n => (v n : ℝ)) atTop atTop := by
    simp only [v, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    exact tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) (by intro n; linarith)
      tendsto_natCast_atTop_atTop
  have hfst : Tendsto (fun q : ℕ × ℕ => q.1) l atTop :=
    tendsto_fst.mono_left curry_le_prod
  have hsnd : Tendsto (fun q : ℕ × ℕ => q.2) l atTop :=
    tendsto_snd.mono_left curry_le_prod
  have hvt : Tendsto (fun q : ℕ × ℕ => (v q.1 : ℝ)) l atTop := hv.comp (f := Prod.fst) hfst
  have hrec := recover hy hp hs he hk (fun q : ℕ × ℕ => x q.2) (fun q => v q.1)
    hvt (fun q => σ q.2) (hσ.comp hsnd) m
  have hz : Tendsto (fun p : ℝ × ℕ × ℕ =>
      test y a (σ p.2.2) (x p.2.2) (v p.2.1) p.1 m / (p.1 : ℂ))
      ((𝓝[>] (0 : ℝ)).curry l) (𝓝 0) := by
    refine tendsto_nested (g := fun _ => (0 : ℂ)) tendsto_const_nhds ?_
    filter_upwards [hb] with h hh
    obtain ⟨C, hC, hB⟩ := hh
    let z (q : ℕ × ℕ) := (C q.2 - 1) * bell (x q.2) (v q.1) (-y m)
    have hz' : Tendsto z l (𝓝 0) := by
      have hw := bell_tendsto (l := l) (fun q : ℕ × ℕ => x q.2) (fun q => v q.1) hvt
        (neg_ne_zero.mpr (hp m).ne')
      refine squeeze_zero_norm' ?_ (show Tendsto
        (fun q : ℕ × ℕ => 2 * ‖bell (x q.2) (v q.1) (-y m)‖) l (𝓝 0) by
          simpa using hw.norm.const_mul 2)
      filter_upwards with q
      unfold z
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (by
        simpa [hC, one_add_one_eq_two] using norm_sub_le (C q.2) 1) (norm_nonneg _)
    have hq : Tendsto (fun q : ℕ × ℕ => test y a (σ q.2) (x q.2) (v q.1) h m - z q)
        l (𝓝 0) := tendsto_nested (g := fun _ => (0 : ℂ)) tendsto_const_nhds
          (.of_forall fun n => residual_limit (v := v n) (x := x) hs hσ hC hB (by unfold v; positivity) m)
    simpa only [sub_add_cancel, zero_add, zero_div] using (hq.add hz').div_const (h : ℂ)
  have ha := tendsto_nhds_unique hrec hz
  exact (mul_eq_zero.mp ha).resolve_right
    (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hp m).ne'))

lemma affine_increment_le {z w c : ℂ} (hw : ‖w‖ = 1) (hc : ‖c‖ = 1) (u t h : ℝ) :
    ‖z * conj w - wave u h‖ ≤ ‖z - c * wave u (t + h)‖ + ‖w - c * wave u t‖ := by
  let b := c * wave u (t + h)
  let d := c * wave u t
  have ht : b * conj d = wave u h := by
    dsimp only [b, d]
    rw [wave_add, map_mul]
    calc
      _ = c * conj c * wave u h * (wave u t * conj (wave u t)) := by ring
      _ = _ := by simp [Complex.mul_conj', hc]
  have h1 : ‖b‖ = 1 := by simp [b, hc]
  have heq : z * conj w - wave u h = (z - b) * conj w + b * conj (w - d) := by
    rw [← ht, map_sub]
    ring
  rw [heq]
  refine (norm_add_le _ _).trans_eq ?_
  simp only [norm_mul, RCLike.norm_conj, hw, h1, mul_one, one_mul]
  rfl

lemma no_affine_windows [Countable τ] {y : τ → ℝ} {a : τ → ℂ}
    (hy : Function.Injective y) (hp : ∀ n, 0 < y n)
    (hs : regular y a) (he : Summable (overlap y a))
    (hk : Summable fun n => ‖a n‖^2 * y n)
    {σ x u : ℕ → ℝ} {c : ℕ → ℂ} (hσ : Tendsto σ atTop (𝓝[>] 0))
    (hc : ∀ n, ‖c n‖ = 1)
    (hb : ∀ᵐ t : ℝ, Tendsto (fun n =>
      quotientPhase y a (σ n) (t + x n) - c n * wave (u n) t) atTop (𝓝 0)) :
    ∀ m, a m = 0 := by
  refine no_windows hy hp hs he hk (x := x) hσ ?_
  filter_upwards with h
  refine ⟨fun n => wave (u n) h, fun n => norm_wave _ _, ?_⟩
  have h' := (measurePreserving_add_right (volume : Measure ℝ) h).quasiMeasurePreserving.ae hb
  filter_upwards [hb, h'] with t ht ht'
  refine squeeze_zero_norm' ?_ (show Tendsto
    (fun n => ‖quotientPhase y a (σ n) (t + h + x n) - c n * wave (u n) (t + h)‖ +
      ‖quotientPhase y a (σ n) (t + x n) - c n * wave (u n) t‖) atTop (𝓝 0) by
        simpa using ht'.norm.add ht.norm)
  filter_upwards with n
  unfold increment
  rw [add_right_comm t (x n) h]
  exact affine_increment_le (norm_phase _) (hc n) (u n) t h

/-! ## Unit intervals in the frequency variable -/

open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

def block (y : τ → ℝ) (n : τ) : ℕ := ⌊y n⌋₊

def massBound (y : τ → ℝ) (a : τ → ℂ) (M : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, ∀ s : Finset τ, (∑ n ∈ s with block y n = j, ‖a n‖) ≤ M j

def boundConst : ℝ := Real.exp 2 * Real.sqrt (2 * π * 2)

def cell (j k : ℕ) := weight 1 2 ((j : ℝ) - k)

lemma cell_nonneg (j k : ℕ) : 0 ≤ cell j k := weight_nonneg zero_le_one _ _

lemma cell_rows (s : Finset ℕ) (j : ℕ) : (∑ k ∈ s, cell j k) ≤ 1 := by
  have hi : Function.Injective (fun n : ℕ => -(n : ℤ)) := by intro x y; simp
  have h := weight_periodic_sum (b := 1) (v := 2) zero_le_one (by norm_num)
    (j : ℝ) (s.image fun k : ℕ => -(k : ℤ))
  rw [Finset.sum_image hi.injOn] at h
  simpa [cell, sub_eq_add_neg] using h

lemma cell_cols (s : Finset ℕ) (k : ℕ) : (∑ j ∈ s, cell j k) ≤ 1 := by
  have hi : Function.Injective (fun n : ℕ => (n : ℤ)) := by intro x y; simp
  have h := weight_periodic_sum (b := 1) (v := 2) zero_le_one (by norm_num)
    (-(k : ℝ)) (s.image fun j : ℕ => (j : ℤ))
  rw [Finset.sum_image hi.injOn] at h
  simpa [cell, sub_eq_add_neg, add_comm] using h

/-- Dominate the continuous kernel by a matrix whose row and column sums are bounded. -/
lemma pair_le_cell {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    pairWeight (x - y) ≤ boundConst * cell ⌊x⌋₊ ⌊y⌋₊ := by
  let z : ℝ := (⌊x⌋₊ : ℝ) - ⌊y⌋₊
  have hc : Continuous (fun t : ℝ => boundConst * density 2 (z - t)) :=
    continuous_const.mul ((continuous_density _).comp (continuous_const.sub continuous_id))
  change _ ≤ boundConst * (∫ t : ℝ in 0..1, density 2 (z - t))
  rw [← intervalIntegral.integral_const_mul]
  have h1 : (∫ _ : ℝ in 0..1, pairWeight (x - y)) = pairWeight (x - y) := by simp
  refine h1.ge.trans <| intervalIntegral.integral_mono_on zero_le_one
    intervalIntegrable_const (hc.intervalIntegrable _ _) ?_
  intro t ht
  have hA : -2 ≤ z - t - (x - y) := by
    unfold z
    linarith [ht.2, Nat.lt_floor_add_one x, Nat.floor_le hy]
  have hB : z - t - (x - y) ≤ 2 := by
    unfold z
    linarith [ht.1, Nat.floor_le hx, Nat.lt_floor_add_one y]
  have hC : (z - t)^2 ≤ 2 * (x - y)^2 + 8 := by
    nlinarith [sq_nonneg (z - t - 2 * (x - y)),
      mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]
  have hn : Real.sqrt (2 * π * 2) ≠ 0 := by positivity
  unfold boundConst density pairWeight
  rw [mul_assoc, mul_div_cancel₀ _ hn, ← Real.exp_add, Real.exp_le_exp]
  linarith

lemma cell_bound {M : ℕ → ℝ} (hM : Summable fun j => M j ^ 2) (s t : Finset ℕ) :
    (∑ j ∈ s, ∑ k ∈ t, M j * M k * cell j k) ≤ 2 * ∑' j, M j^2 := by
  have ha : (∑ j ∈ s, ∑ k ∈ t, M j^2 * cell j k) ≤ ∑' j, M j^2 := by
    refine le_trans ?_ (hM.sum_le_tsum s (fun _ _ => sq_nonneg _))
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (cell_rows t j)
  have hb : (∑ j ∈ s, ∑ k ∈ t, M k^2 * cell j k) ≤ ∑' j, M j^2 := by
    rw [Finset.sum_comm]
    refine le_trans ?_ (hM.sum_le_tsum t (fun _ _ => sq_nonneg _))
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (cell_cols s k)
  rw [two_mul]
  refine le_trans ?_ (add_le_add ha hb)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (M j - M k)]) (cell_nonneg _ _)

lemma mass_nonneg {y : τ → ℝ} {a : τ → ℂ} {M : ℕ → ℝ} (hm : massBound y a M)
    (j : ℕ) : 0 ≤ M j := by simpa using hm j ∅

lemma grouped_bound {y : τ → ℝ} {a : τ → ℂ} {M : ℕ → ℝ} (hm : massBound y a M)
    (s : Finset τ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    (∑ n ∈ s, ‖a n‖ * f (block y n)) ≤ ∑ j ∈ s.image (block y), M j * f j := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun n hn => Finset.mem_image_of_mem (block y) (s := s) hn)]
  refine Finset.sum_le_sum fun j _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm j s) (hf j))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun n hn => ?_
  exact le_of_eq (by rw [(Finset.mem_filter.mp hn).2])

lemma shell_overlap {y : τ → ℝ} {a : τ → ℂ} {M : ℕ → ℝ} (hp : ∀ n, 0 < y n)
    (hm : massBound y a M) (hM : Summable fun j => M j ^ 2) : Summable (overlap y a) := by
  classical
  have h0 : 0 ≤ overlap y a := by intro v; unfold overlap pairWeight; positivity
  have hc : 0 ≤ boundConst := by unfold boundConst; positivity
  apply summable_of_sum_le (c := boundConst * (2 * ∑' j, M j^2)) h0
  intro u
  let s := u.image Prod.fst
  let t := u.image Prod.snd
  have hu : u ⊆ s ×ˢ t := fun q hq => Finset.mem_product.mpr
    ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hq⟩
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hu (fun q _ _ => h0 q)) ?_
  rw [Finset.sum_product]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (cell_bound hM (s.image (block y)) (t.image (block y))) hc)
  let F (j : ℕ) := ∑ k ∈ t.image (block y), M k * cell j k
  have hF (j : ℕ) : 0 ≤ F j := Finset.sum_nonneg fun k _ =>
    mul_nonneg (mass_nonneg hm k) (cell_nonneg j k)
  simp_rw [mul_assoc, ← Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (grouped_bound hm s F hF) hc)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (grouped_bound hm t (cell (block y n)) (cell_nonneg _)) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  calc
    _ ≤ ‖a n‖ * ‖a m‖ * (boundConst * cell (block y n) (block y m)) :=
      mul_le_mul_of_nonneg_left (pair_le_cell (hp n).le (hp m).le) (by positivity)
    _ = _ := by ring

lemma geom_sum {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun k : ℕ => Real.exp (-σ * k)) := by
  simpa only [← Real.exp_nat_mul, mul_comm] using
    summable_geometric_of_lt_one (Real.exp_pos (-σ)).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hσ))

lemma shell_regular {y : τ → ℝ} {a : τ → ℂ} {M : ℕ → ℝ} (hp : ∀ n, 0 < y n)
    (hm : massBound y a M) (hM : Summable fun j => M j ^ 2) : regular y a := by
  intro σ hσ
  let g (j : ℕ) := Real.exp (-σ * j)
  have hg : ∀ j, 0 ≤ g j := fun j => (Real.exp_pos _).le
  have hs : Summable fun j => M j * g j := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (mass_nonneg hm j) (hg j))
      ?_ (hM.add (geom_sum (show 0 < σ + σ by linarith)))
    intro j
    rw [show -(σ + σ) * (j : ℝ) = -σ * j + -σ * j by ring, Real.exp_add]
    unfold g
    nlinarith [sq_nonneg (M j - Real.exp (-σ * j))]
  refine summable_of_sum_le (c := ∑' j, M j * g j) (fun _ => norm_nonneg _) fun s => ?_
  refine le_trans ?_ (hs.sum_le_tsum (s.image (block y)) fun j _ =>
    mul_nonneg (mass_nonneg hm j) (hg j))
  refine le_trans ?_ (grouped_bound hm s g hg)
  refine Finset.sum_le_sum fun n _ => ?_
  rw [attenuate, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (Nat.floor_le (hp n).le) (neg_nonpos.mpr hσ.le))) (norm_nonneg _)

lemma shell_moment {y : τ → ℝ} {a : τ → ℂ} {C : ℝ} (hp : ∀ n, 0 < y n)
    (hs : regular y a) (hC : 0 ≤ C) (ha : ∀ n, ‖a n‖ ≤ C * Real.exp (-y n / 2)) :
    Summable fun n => ‖a n‖^2 * y n := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (hp n).le)
    ?_ ((hs (1/4) (by norm_num)).mul_left (4 * C))
  intro n
  rw [attenuate, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), pow_two]
  have hu : y n ≤ 4 * Real.exp (y n / 4) := by linarith [Real.add_one_le_exp (y n / 4)]
  calc
    _ ≤ ‖a n‖ * (C * Real.exp (-y n / 2)) * (4 * Real.exp (y n / 4)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (ha n) (norm_nonneg _)) hu (hp n).le (by positivity)
    _ = 4 * C * (‖a n‖ * (Real.exp (-y n / 2) * Real.exp (y n / 4))) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-! ## Passage to the arithmetic hypothesis -/

lemma logFreq_pos (n : ℕ) : 0 < logFreq n :=
  Real.log_pos (by exact_mod_cast (show 1 < n + 2 by omega))

lemma logFreq_inj : Function.Injective logFreq := by
  intro n m h
  have hu : (↑(n + 2) : ℝ) = ↑(m + 2) :=
    Real.log_injOn_pos (by simp; positivity) (by simp; positivity) h
  exact Nat.add_right_cancel (Nat.cast_injective hu)

lemma amp_norm (b : ℕ → ℂ) (n : ℕ) :
    ‖logAmp b n‖ = ‖b (n + 2)‖ * Real.exp (-logFreq n / 2) := by
  rw [logAmp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

lemma amp_le {b : ℕ → ℂ} {D : ℝ} (hD : 0 ≤ D) (hb : tempered b D) (n : ℕ) :
    ‖logAmp b n‖ ≤ D * Real.exp (-logFreq n / 2) := by
  rw [amp_norm]
  refine mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right ?_ (logFreq_pos n)) (by positivity)
  exact (hb (n + 2) (by omega)).trans
    (mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log hD)

lemma block_bounds {n j : ℕ} (hj : block logFreq n = j) :
    (j : ℝ) ≤ logFreq n ∧ n + 2 ≤ ⌊Real.exp (j + 1)⌋₊ := by
  subst j
  refine ⟨Nat.floor_le (logFreq_pos n).le,
    Nat.le_floor ((Real.log_le_iff_le_exp (by positivity)).mp ?_)⟩
  exact (Nat.lt_floor_add_one (logFreq n)).le

lemma primary_sum (b : ℕ → ℂ) (j : ℕ) (s : Finset ℕ)
    (hj : ∀ n ∈ s, block logFreq n = j) (hp : ∀ n ∈ s, Nat.Prime (n + 2)) :
    (∑ n ∈ s, ‖logAmp b n‖) ≤ primeMass b j := by
  rw [primeMass, Finset.mul_sum]
  refine Finset.sum_le_sum_of_injOn (fun n => n + 2) (fun _ _ _ _ h => Nat.add_right_cancel h)
    ?_ ?_ (fun _ _ _ => by positivity)
  · intro p h
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h
    exact Nat.mem_primesLE.mpr ⟨(block_bounds (hj n hn)).2, hp n hn⟩
  · intro n hn
    rw [amp_norm, mul_comm]
    gcongr
    exact (block_bounds (hj n hn)).1

lemma power_damping {b : ℕ → ℂ} {D : ℝ} (hD : 0 ≤ D) (hb : tempered b D)
    {n j : ℕ} (hj : block logFreq n = j) :
    ‖logAmp b n‖ ≤ (3 * D / (j + 1) * Real.exp (-(j : ℝ) / 2)) * Λ (n + 2) := by
  have h1 : (j : ℝ) ≤ logFreq n := (block_bounds hj).1
  have h2 : Real.log 2 ≤ logFreq n := Real.log_le_log (by norm_num)
    (by exact_mod_cast (show 2 ≤ n + 2 by omega))
  have h3 : ‖b (n + 2)‖ ≤ 3 * D / (j + 1) * Λ (n + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc
      _ ≤ ‖b (n + 2)‖ * (3 * logFreq n) := mul_le_mul_of_nonneg_left
        (by linarith [Real.log_two_gt_d9]) (norm_nonneg _)
      _ = 3 * (‖b (n + 2)‖ * Real.log ↑(n + 2)) := by unfold logFreq; ring
      _ ≤ _ := by linarith [hb (n + 2) (by omega)]
  rw [amp_norm, mul_right_comm _ (Real.exp _) (Λ _)]
  exact mul_le_mul h3 (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)

/-- The absolute mass from all exponents at least two in the j-th log interval
is bounded by a constant divided by j+1. -/
lemma power_sum {b : ℕ → ℂ} {D C : ℝ} (hD : 0 ≤ D) (hb : tempered b D)
    (hC : ∀ x, Chebyshev.psi x - Chebyshev.theta x ≤ C * Real.sqrt x)
    (j : ℕ) (s : Finset ℕ) (hj : ∀ n ∈ s, block logFreq n = j)
    (hp : ∀ n ∈ s, ¬Nat.Prime (n + 2)) : (∑ n ∈ s, ‖logAmp b n‖) ≤
      3 * D * C * Real.exp (1/2) / (j + 1) := by
  let x := Real.exp ((j : ℝ) + 1)
  let A := 3 * D / (j + 1) * Real.exp (-(j : ℝ) / 2)
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    _ ≤ A * (Chebyshev.psi x - Chebyshev.theta x) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.mul_sum]
      refine Finset.sum_le_sum_of_injOn (fun n => n + 2)
        (fun _ _ _ _ h => Nat.add_right_cancel h) ?_
        (fun n hn => power_damping hD hb (hj n hn)) (fun _ _ _ => by positivity)
      intro p h
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨by omega, (block_bounds (hj n hn)).2⟩, hp n hn⟩
    _ ≤ A * (C * Real.sqrt x) := mul_le_mul_of_nonneg_left (hC x) hA
    _ = _ := by
      unfold A x
      rw [← Real.exp_half, show (1 / 2 : ℝ) = -(j : ℝ) / 2 + (j + 1) / 2 by ring,
        Real.exp_add]
      ring

lemma power_series_bound {M : ℕ → ℝ} (hM : Summable fun j => M j ^ 2) (A : ℝ) :
    Summable fun j : ℕ => (M j + A / (j + 1))^2 := by
  have hg : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1)^2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  refine Summable.of_nonneg_of_le (fun j => sq_nonneg _)
    ?_ ((hM.mul_left 2).add (hg.mul_left (2 * A^2)))
  intro j
  have h : 2 * A^2 * (1 / ((j : ℝ) + 1)^2) = 2 * (A / (j + 1))^2 := by
    rw [div_pow]; ring
  rw [h]
  nlinarith [sq_nonneg (M j - A / (j + 1))]

lemma power_mass {b : ℕ → ℂ} {D : ℝ} (hD : 0 ≤ D) (hb : tempered b D)
    (hs : Summable fun j => primeMass b j ^ 2) :
    ∃ M, massBound logFreq (logAmp b) M ∧ Summable fun j => M j ^ 2 := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨_, ?_, power_series_bound hs (3 * D * C * Real.exp (1/2))⟩
  intro j s
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun n => Nat.Prime (n + 2))]
  refine add_le_add (primary_sum b j _ ?_ ?_) (power_sum hD hb hC j _ ?_ ?_) <;>
    intro n hn <;> simp only [Finset.mem_filter] at hn <;> tauto

lemma no_quotient {b : ℕ → ℂ} {D : ℝ} (hD : 0 ≤ D) (hb : tempered b D)
    (hs : Summable fun j => primeMass b j ^ 2)
    {σ x u : ℕ → ℝ} {c : ℕ → ℂ} (hσ : Tendsto σ atTop (𝓝[>] 0))
    (hc : ∀ n, ‖c n‖ = 1)
    (ha : ∀ᵐ t : ℝ, Tendsto (fun n =>
      quotientPhase logFreq (logAmp b) (σ n) (t + x n) - c n * wave (u n) t) atTop (𝓝 0)) :
    ∀ m, 2 ≤ m → b m = 0 := by
  obtain ⟨M, hm, hM⟩ := power_mass hD hb hs
  have hr := shell_regular logFreq_pos hm hM
  have he := shell_overlap logFreq_pos hm hM
  have hk := shell_moment logFreq_pos hr hD (amp_le hD hb)
  have hz := no_affine_windows logFreq_inj logFreq_pos hr he hk hσ hc ha
  intro m h
  have h0 := hz (m - 2)
  rw [logAmp, Nat.sub_add_cancel h] at h0
  exact (mul_eq_zero.mp h0).resolve_right (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

/-! ## The lower bound on a fixed interval -/

open scoped ENNReal

/-- A choice of summable errors on expanding intervals gives almost everywhere
convergence, even though no common rate of pointwise convergence is assumed. -/
lemma expanding_windows {f : ℕ → ℝ → ℂ} (hf : ∀ n, Continuous (f n))
    (hs : ∀ n : ℕ, (∫ t in Set.Icc (-((n : ℝ) + 1)) (n + 1), ‖f n t‖) < (1/2 : ℝ)^n) :
    ∀ᵐ t : ℝ, Tendsto (fun n => f n t) atTop (𝓝 0) := by
  let A (n : ℕ) := Set.Icc (-((n : ℝ) + 1)) (n + 1)
  let g (n : ℕ) := (A n).indicator (f n)
  have hi (n : ℕ) : Integrable (g n) := (hf n).integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hg (n : ℕ) : (∫ t, ‖g n t‖) ≤ (1/2 : ℝ)^n := by
    have hx : (fun t => ‖g n t‖) = (A n).indicator (fun t => ‖f n t‖) := by
      ext t
      by_cases h : t ∈ A n <;> simp [g, h]
    rw [hx, integral_indicator measurableSet_Icc]
    exact (hs n).le
  have hsum : ∀ᵐ t : ℝ, (∑' n, ‖g n t‖ₑ) < ⊤ := by
    refine ae_lt_top' (AEMeasurable.tsum (fun n => (hi n).aemeasurable.enorm)) ?_
    rw [lintegral_tsum (fun n => (hi n).aemeasurable.enorm)]
    have hgeo := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := ∑' n : ℕ, (1/2 : ℝ)^n)))
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hgeo]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
    exact ENNReal.ofReal_le_ofReal (hg n)
  filter_upwards [hsum] with t ht
  have ha := tsum_enorm_ne_top_iff_summable_norm.mp ht.ne
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine ha.tendsto_atTop_zero.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |t|)] with n hn
  have h : t ∈ A n := ⟨by linarith [(abs_le.mp hn).1], by linarith [(abs_le.mp hn).2]⟩
  simp [g, h]

lemma separate {b : ℕ → ℂ} {D : ℝ} (hD : 0 ≤ D) (hb : tempered b D)
    (hs : Summable fun j => primeMass b j ^ 2) (h₀ : ∃ m, 2 ≤ m ∧ b m ≠ 0) :
    ∃ R > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ σ : ℝ, 0 < σ → σ < ε →
      ∀ x u : ℝ, ∀ c : ℂ, ‖c‖ = 1 →
        ε ≤ ∫ t in Set.Icc (-R) R,
          ‖quotientPhase logFreq (logAmp b) σ (t + x) - c * wave u t‖ := by
  by_contra! H
  choose σ hσ hσ' x u c hc h using fun n : ℕ =>
    H ((n : ℝ) + 1) (by positivity) ((1/2 : ℝ)^n) (by positivity)
  have hlim : Tendsto σ atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨squeeze_zero (fun n => (hσ n).le) (fun n => (hσ' n).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)),
      Eventually.of_forall hσ⟩
  obtain ⟨M, hm, hM⟩ := power_mass hD hb hs
  have hr := shell_regular logFreq_pos hm hM
  have hcont (n : ℕ) : Continuous (fun t =>
      quotientPhase logFreq (logAmp b) (σ n) (t + x n) - c n * wave (u n) t) := by
    have hc' := series_cont logFreq _ (hr _ (hσ n))
    unfold quotientPhase phase wave
    fun_prop
  have ha := expanding_windows hcont h
  obtain ⟨m, hm', hm₀⟩ := h₀
  exact hm₀ (no_quotient hD hb hs (x := x) (u := u) hlim hc ha m hm')

public theorem uniformPhaseGap : Claim.uniformPhaseGap := by
  intro b D hD hb hs
  obtain ⟨M, hm, hM⟩ := power_mass hD hb hs
  exact ⟨shell_regular logFreq_pos hm hM, separate hD hb hs⟩

end TruthMines.Results.VerticalPhaseRigidity
