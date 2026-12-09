import TruthMines.RealGrothendieckConstant.ArcsinSeriesAndKrivine
import TruthMines.RealGrothendieckConstant.HermiteMehlerCompleteness

/-!
# Multi-Stream Hermite-Mehler Kernel Series and Preprocessed Scalar Power Series

Using the complete orthonormal `HilbertBasis` `tensorHermiteBasis` from
`HermiteMehlerCompleteness.lean` and the multi-stream Mehler covariance identity
`integral_tensorHermite_multiStreamBivarGaussian` from `HermiteMehlerExpansion.lean`,
this module proves:

1. **Parseval Identity and Odd-Parity Vanishing** (`hasSum_hermiteSignCoeff_sq`,
   `hermiteSignCoeff_eq_zero_of_even`):
   For any Borel-measurable threshold shift `Φ : (Fin mAux → ℝ) → ℝ`, the Hermite coefficients
   `hermiteSignCoeff Φ jb` satisfy `∑'_{jb} (hermiteSignCoeff Φ jb)^2 = 1`, and vanish whenever
   `Φ` is odd and `jb.1 + ∑_r jb.2 r` is even.

2. **Universal Mehler Bivariate Power Series on `[-1, 1]²`** (`hasSum_multiGaussianSignKernel`):
   For all `τ, σ ∈ [-1, 1]` (including `±1`),
   `multiGaussianSignKernel Φ τ σ = ∑'_{jb} (hermiteSignCoeff Φ jb)^2 * (τ^{jb.1} * σ^{∑ jb.2})`.

3. **Preprocessed Scalar Power-Series Transfer** (`multiGaussianPolyChannel_series`):
   For any zero-constant polynomial `P(t) = ∑_d p_d t^{deg d}` (`deg d ≥ 1`, `∑_d |p_d| ≤ 1`),
   the scalar coefficients `multiGaussianPolyCoeff Φ P n` satisfy `c_0 = 0`,
   `∑' n, |c_n| ≤ π / 2`, and `∑' n, c_n t^n = (π / 2) * multiGaussianSignKernel Φ (P.eval t) (-t)`
   on `[-1, 1]`, yielding a sign-realizable kernel `(2 / π) * H(t)` directly compatible with
   `realGrothendieckConstant_lt_of_mixtureBudgets`.
-/

set_option autoImplicit false

namespace TruthMines.RealGrothendieckConstant

open MeasureTheory ProbabilityTheory Polynomial Filter Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

noncomputable section

/-! ## Shifted Sign `L²` Element, Parseval Identity, and Odd Parity -/

/-- Shifted Gaussian sign function `(w, x) ↦ realSign (w + Φ x)`. -/
def shiftedSign {mAux : ℕ} (Φ : (Fin mAux → ℝ) → ℝ) (wx : ℝ × (Fin mAux → ℝ)) : ℝ :=
  realSign (wx.1 + Φ wx.2)

lemma measurable_shiftedSign {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ} (hΦ : Measurable Φ) :
    Measurable (shiftedSign Φ) :=
  measurable_realSign.comp (measurable_fst.add (hΦ.comp measurable_snd))

lemma memLp_shiftedSign {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ} (hΦ : Measurable Φ) :
    MemLp (shiftedSign Φ) 2 (multiStreamStdGaussian mAux) := by
  refine MemLp.of_bound (measurable_shiftedSign hΦ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun wx => ?_)
  rw [Real.norm_eq_abs]
  exact abs_realSign_le_one _

/-- Element of `Lp ℝ 2 (multiStreamStdGaussian mAux)` attached to `shiftedSign Φ`. -/
def shiftedSignLp {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ} (hΦ : Measurable Φ) :
    Lp ℝ 2 (multiStreamStdGaussian mAux) :=
  (memLp_shiftedSign hΦ).toLp (shiftedSign Φ)

/-- Tensor Hermite expansion coefficient of `realSign (w + Φ x)`:
`A_{j, β} = ∫ (w, x), realSign (w + Φ x) * Ψ_{j, β}(w, x) ∂(multiStreamStdGaussian mAux)`. -/
def hermiteSignCoeff {mAux : ℕ} (Φ : (Fin mAux → ℝ) → ℝ)
    (jb : ℕ × (Fin mAux → ℕ)) : ℝ :=
  ∫ wx, shiftedSign Φ wx * tensorHermite jb wx ∂(multiStreamStdGaussian mAux)

lemma inner_shiftedSignLp_tensorHermiteBasis {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ}
    (hΦ : Measurable Φ) (jb : ℕ × (Fin mAux → ℕ)) :
    ⟪shiftedSignLp hΦ, tensorHermiteBasis mAux jb⟫ = hermiteSignCoeff Φ jb := by
  have hb : tensorHermiteBasis mAux jb = (@tensorHermiteLp mAux) jb := by
    unfold tensorHermiteBasis
    exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) jb
  rw [hb, L2.inner_def]
  unfold shiftedSignLp tensorHermiteLp hermiteSignCoeff
  refine integral_congr_ae ?_
  filter_upwards [(memLp_shiftedSign hΦ).coeFn_toLp, (memLp_tensorHermite jb).coeFn_toLp]
    with wx hw1 hw2
  rw [hw1, hw2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
  ring

private lemma shiftedSign_mul_self_ae {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ} (hΦ : Measurable Φ) :
    (fun wx => shiftedSign Φ wx * shiftedSign Φ wx) =ᵐ[multiStreamStdGaussian mAux]
      fun _ => (1 : ℝ) := by
  let S : Set (ℝ × (Fin mAux → ℝ)) := {wx | wx.1 + Φ wx.2 = 0}
  have hS_meas : MeasurableSet S :=
    (measurable_fst.add (hΦ.comp measurable_snd)) (measurableSet_singleton 0)
  have hnull : NullSingletonClass (gaussianReal 0 (1 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal (by norm_num)
  have hS_zero : (multiStreamStdGaussian mAux) S = 0 := by
    unfold multiStreamStdGaussian
    rw [Measure.prod_apply_symm hS_meas]
    have hslice : ∀ x : Fin mAux → ℝ,
        (gaussianReal 0 (1 : ℝ≥0)) ((fun w : ℝ => (w, x)) ⁻¹' S) = 0 := by
      intro x
      have heq : ((fun w : ℝ => (w, x)) ⁻¹' S) = ({-Φ x} : Set ℝ) := by
        ext w
        change w + Φ x = 0 ↔ w = -Φ x
        constructor <;> intro h <;> linarith
      rw [heq]
      exact @measure_singleton _ _ _ hnull (-Φ x)
    simp [hslice]
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun wx hwx => ?_) hS_zero
  change ¬(shiftedSign Φ wx * shiftedSign Φ wx = 1) at hwx
  change wx.1 + Φ wx.2 = 0
  by_contra hne
  exact hwx (realSign_mul_self_of_ne_zero hne)

lemma inner_shiftedSignLp_self {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ} (hΦ : Measurable Φ) :
    ⟪shiftedSignLp hΦ, shiftedSignLp hΦ⟫ = 1 := by
  rw [L2.inner_def]
  have hae :
      (fun wx => ⟪shiftedSignLp hΦ wx, shiftedSignLp hΦ wx⟫) =ᵐ[multiStreamStdGaussian mAux]
        fun _ => (1 : ℝ) := by
    unfold shiftedSignLp
    filter_upwards [(memLp_shiftedSign hΦ).coeFn_toLp, shiftedSign_mul_self_ae hΦ] with wx hw h1
    rw [hw, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, h1]
  rw [integral_congr_ae hae, integral_const]
  have huniv : (multiStreamStdGaussian mAux).real Set.univ = 1 := by simp
  rw [huniv, smul_eq_mul, mul_one]

/-- **Parseval Identity for Multi-Stream Shifted Sign Rounding**:
`∑'_{j, β} (hermiteSignCoeff Φ (j, β))^2 = 1`. -/
theorem hasSum_hermiteSignCoeff_sq {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ} (hΦ : Measurable Φ) :
    HasSum (fun jb : ℕ × (Fin mAux → ℕ) => (hermiteSignCoeff Φ jb) ^ 2) 1 := by
  have hpars :=
    (tensorHermiteBasis mAux).hasSum_inner_mul_inner (shiftedSignLp hΦ) (shiftedSignLp hΦ)
  rw [inner_shiftedSignLp_self hΦ] at hpars
  convert hpars using 1
  ext jb
  rw [inner_shiftedSignLp_tensorHermiteBasis hΦ jb,
    real_inner_comm (shiftedSignLp hΦ) (tensorHermiteBasis mAux jb),
    inner_shiftedSignLp_tensorHermiteBasis hΦ jb, sq]

lemma summable_hermiteSignCoeff_sq {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ} (hΦ : Measurable Φ) :
    Summable (fun jb : ℕ × (Fin mAux → ℕ) => (hermiteSignCoeff Φ jb) ^ 2) :=
  (hasSum_hermiteSignCoeff_sq hΦ).summable

private lemma map_neg_gaussianReal_std :
    (gaussianReal 0 (1 : ℝ≥0)).map Neg.neg = gaussianReal 0 1 := by
  have hcomp : (Prod.snd ∘ bivarShear (-1)) = (Neg.neg ∘ Prod.fst) := by
    ext ⟨z₁, z₂⟩
    simp [bivarShear]
  have hsnd := map_snd_bivarStdGaussian (t := -1) (by norm_num)
  unfold bivarStdGaussian at hsnd
  rw [Measure.map_map measurable_snd (by fun_prop : Measurable (bivarShear (-1))),
    hcomp, ← Measure.map_map measurable_neg measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul] at hsnd
  exact hsnd

private lemma map_neg_multiStreamStdGaussian (mAux : ℕ) :
    (multiStreamStdGaussian mAux).map Neg.neg = multiStreamStdGaussian mAux := by
  have hneg_eq : (Neg.neg : ℝ × (Fin mAux → ℝ) → ℝ × (Fin mAux → ℝ)) =
      Prod.map Neg.neg (fun (x : Fin mAux → ℝ) (r : Fin mAux) => -x r) := by
    ext wx <;> rfl
  have hpi_meas : Measurable (fun (x : Fin mAux → ℝ) (r : Fin mAux) => -x r) :=
    Measurable.of_eval fun r => measurable_neg.comp (measurable_pi_apply r)
  have hpi :
      (Measure.pi fun _ : Fin mAux => gaussianReal 0 (1 : ℝ≥0)).map
          (fun (x : Fin mAux → ℝ) (r : Fin mAux) => -x r) =
        Measure.pi fun _ : Fin mAux => gaussianReal 0 (1 : ℝ≥0) := by
    rw [Measure.pi_map_pi (fun _ => measurable_neg.aemeasurable)]
    simp [map_neg_gaussianReal_std]
  unfold multiStreamStdGaussian
  rw [hneg_eq, ← Measure.map_prod_map _ _ measurable_neg hpi_meas,
    map_neg_gaussianReal_std, hpi]

lemma tensorHermite_neg {mAux : ℕ} (jb : ℕ × (Fin mAux → ℕ)) (wx : ℝ × (Fin mAux → ℝ)) :
    tensorHermite jb (-wx) = (-1 : ℝ) ^ (jb.1 + ∑ r : Fin mAux, jb.2 r) * tensorHermite jb wx := by
  unfold tensorHermite
  change normHermite jb.1 (-wx.1) * (∏ r : Fin mAux, normHermite (jb.2 r) (-wx.2 r)) = _
  rw [normHermite_neg]
  have hprod : (∏ r : Fin mAux, normHermite (jb.2 r) (-wx.2 r)) =
      ((-1 : ℝ) ^ ∑ r : Fin mAux, jb.2 r) * ∏ r : Fin mAux, normHermite (jb.2 r) (wx.2 r) := by
    simp_rw [normHermite_neg]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod, pow_add]
  ring

/-- **Odd-Parity Vanishing of Multi-Stream Hermite Coefficients**:
When `Φ(-x) = -Φ(x)` and the total degree `jb.1 + ∑_r jb.2 r` is even,
`hermiteSignCoeff Φ jb = 0`. -/
theorem hermiteSignCoeff_eq_zero_of_even {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ}
    (hΦ : Measurable Φ) (hodd : ∀ x, Φ (-x) = -Φ x)
    (jb : ℕ × (Fin mAux → ℕ)) (heven : Even (jb.1 + ∑ r : Fin mAux, jb.2 r)) :
    hermiteSignCoeff Φ jb = 0 := by
  let F : ℝ × (Fin mAux → ℝ) → ℝ := fun wx => shiftedSign Φ wx * tensorHermite jb wx
  have hF_meas : Measurable F := (measurable_shiftedSign hΦ).mul (measurable_tensorHermite jb)
  have hmap : ∫ wx, F wx ∂(multiStreamStdGaussian mAux) =
      ∫ wx, F (-wx) ∂(multiStreamStdGaussian mAux) := by
    conv_lhs => rw [← map_neg_multiStreamStdGaussian mAux]
    rw [integral_map measurable_neg.aemeasurable hF_meas.aestronglyMeasurable]
  have hpow : (-1 : ℝ) ^ (jb.1 + ∑ r : Fin mAux, jb.2 r) = 1 := heven.neg_one_pow
  have hneg : ∀ wx, F (-wx) = -F wx := by
    intro wx
    dsimp [F, shiftedSign]
    rw [hodd wx.2, tensorHermite_neg, hpow, one_mul]
    have harg : -wx.1 + -Φ wx.2 = -(wx.1 + Φ wx.2) := by ring
    rw [harg, realSign_neg]
    ring
  simp_rw [hneg] at hmap
  rw [integral_neg] at hmap
  change ∫ wx, F wx ∂(multiStreamStdGaussian mAux) = 0
  linarith

/-! ## Universal Mehler Bivariate Series Expansion on `[-1, 1]²` -/

private lemma abs_integral_mul_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u v : Ω → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    |∫ ω, u ω * v ω ∂μ| ≤ √(∫ ω, u ω ^ 2 ∂μ) * √(∫ ω, v ω ^ 2 ∂μ) := by
  let uLp := hu.toLp u
  let vLp := hv.toLp v
  have hinner : ⟪uLp, vLp⟫ = ∫ ω, u ω * v ω ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with ω h1 h2
    rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    ring
  have hnorm_u : ‖uLp‖ = √(∫ ω, u ω ^ 2 ∂μ) := by
    rw [norm_eq_sqrt_real_inner, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with ω h1
    rw [h1, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, sq]
  have hnorm_v : ‖vLp‖ = √(∫ ω, v ω ^ 2 ∂μ) := by
    rw [norm_eq_sqrt_real_inner, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hv.coeFn_toLp] with ω h2
    rw [h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, sq]
  rw [← hinner, ← hnorm_u, ← hnorm_v]
  exact abs_real_inner_le_norm uLp vLp

private lemma coeFn_finset_sum_lp {mAux : ℕ}
    (s : Finset (ℕ × (Fin mAux → ℕ))) (c : ℕ × (Fin mAux → ℕ) → ℝ) :
    (↑(∑ jb ∈ s, c jb • (@tensorHermiteLp mAux) jb) : ℝ × (Fin mAux → ℝ) → ℝ)
      =ᵐ[multiStreamStdGaussian mAux]
    fun wx => ∑ jb ∈ s, c jb * tensorHermite jb wx := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℝ 2 (multiStreamStdGaussian mAux)] with wx h0
      exact h0
  | @insert jb₀ s hnot ih =>
      rw [Finset.sum_insert hnot]
      have hadd := Lp.coeFn_add (c jb₀ • (@tensorHermiteLp mAux) jb₀)
        (∑ jb ∈ s, c jb • (@tensorHermiteLp mAux) jb)
      have hsmul := Lp.coeFn_smul (c jb₀) ((@tensorHermiteLp mAux) jb₀)
      have hcoe : (↑((@tensorHermiteLp mAux) jb₀) : ℝ × (Fin mAux → ℝ) → ℝ)
          =ᵐ[multiStreamStdGaussian mAux] tensorHermite jb₀ :=
        (memLp_tensorHermite jb₀).coeFn_toLp
      filter_upwards [hadd, hsmul, hcoe, ih] with wx h1 h2 h3 h4
      rw [Finset.sum_insert hnot, h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]

/-- **Universal Multi-Stream Mehler Bivariate Power Series** (for all `τ, σ ∈ [-1, 1]`,
including `±1`):
`multiGaussianSignKernel Φ τ σ = ∑'_{j, β} (hermiteSignCoeff Φ (j, β))^2 * (τ^j * σ^{∑_r β_r})`. -/
theorem hasSum_multiGaussianSignKernel {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ}
    (hΦ : Measurable Φ) {τ σ : ℝ} (hτ : |τ| ≤ 1) (hσ : |σ| ≤ 1) :
    HasSum
      (fun jb : ℕ × (Fin mAux → ℕ) =>
        (hermiteSignCoeff Φ jb) ^ 2 * (τ ^ jb.1 * σ ^ (∑ r : Fin mAux, jb.2 r)))
      (multiGaussianSignKernel Φ τ σ) := by
  let partLp : Finset (ℕ × (Fin mAux → ℕ)) → Lp ℝ 2 (multiStreamStdGaussian mAux) :=
    fun s => ∑ jb ∈ s, hermiteSignCoeff Φ jb • (@tensorHermiteLp mAux) jb
  let partFn : Finset (ℕ × (Fin mAux → ℕ)) → ℝ × (Fin mAux → ℝ) → ℝ :=
    fun s wx => ∑ jb ∈ s, hermiteSignCoeff Φ jb * tensorHermite jb wx
  have hpartFn_meas : ∀ s, Measurable (partFn s) := fun s =>
    Finset.measurable_sum s fun jb _ => (measurable_tensorHermite jb).const_mul _
  have hpartFn_memLp : ∀ s, MemLp (partFn s) 2 (multiStreamStdGaussian mAux) := fun s =>
    memLp_finsetSum s fun jb _ => (memLp_tensorHermite jb).const_mul _
  have hrepr : HasSum
      (fun jb : ℕ × (Fin mAux → ℕ) =>
        hermiteSignCoeff Φ jb • (@tensorHermiteLp mAux) jb)
      (shiftedSignLp hΦ) := by
    have h0 := (tensorHermiteBasis mAux).hasSum_repr (shiftedSignLp hΦ)
    have hcongr :
        (fun jb : ℕ × (Fin mAux → ℕ) =>
          ((tensorHermiteBasis mAux).repr (shiftedSignLp hΦ) jb) • tensorHermiteBasis mAux jb) =
        fun jb => hermiteSignCoeff Φ jb • (@tensorHermiteLp mAux) jb := by
      ext jb : 1
      rw [(tensorHermiteBasis mAux).repr_apply_apply,
        real_inner_comm (shiftedSignLp hΦ) (tensorHermiteBasis mAux jb),
        inner_shiftedSignLp_tensorHermiteBasis hΦ jb]
      congr 1
      unfold tensorHermiteBasis
      exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) jb
    rwa [← hcongr]
  have htend_lp : Tendsto partLp atTop (𝓝 (shiftedSignLp hΦ)) := hrepr
  have hdiff_sq : ∀ s,
      (∫ wx, (shiftedSign Φ wx - partFn s wx) ^ 2 ∂(multiStreamStdGaussian mAux)) =
        ‖shiftedSignLp hΦ - partLp s‖ ^ 2 := by
    intro s
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    have hsub := Lp.coeFn_sub (shiftedSignLp hΦ) (partLp s)
    have hcoe_f : (↑(shiftedSignLp hΦ) : ℝ × (Fin mAux → ℝ) → ℝ)
        =ᵐ[multiStreamStdGaussian mAux] shiftedSign Φ :=
      (memLp_shiftedSign hΦ).coeFn_toLp
    filter_upwards [hsub, hcoe_f, coeFn_finset_sum_lp s (hermiteSignCoeff Φ)] with wx h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, real_inner_eq_re_inner, RCLike.inner_apply,
      conj_trivial, RCLike.re_to_real, sq]
  have hpart_sq : ∀ s,
      (∫ wx, (partFn s wx) ^ 2 ∂(multiStreamStdGaussian mAux)) = ‖partLp s‖ ^ 2 := by
    intro s
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_finset_sum_lp s (hermiteSignCoeff Φ)] with wx h1
    rw [h1, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, sq]
  have hsign_sq :
      (∫ wx, (shiftedSign Φ wx) ^ 2 ∂(multiStreamStdGaussian mAux)) = 1 := by
    rw [← inner_shiftedSignLp_self hΦ, L2.inner_def]
    refine integral_congr_ae ?_
    unfold shiftedSignLp
    filter_upwards [(memLp_shiftedSign hΦ).coeFn_toLp] with wx h1
    rw [h1, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, sq]
  have hpart_bivar : ∀ s : Finset (ℕ × (Fin mAux → ℕ)),
      (∫ q, partFn s (multiStreamLeftProj q) * partFn s (multiStreamRightProj q)
        ∂(multiStreamBivarGaussian mAux τ σ)) =
      ∑ jb ∈ s, (hermiteSignCoeff Φ jb) ^ 2 * (τ ^ jb.1 * σ ^ (∑ r : Fin mAux, jb.2 r)) := by
    intro s
    have hexp :
        (fun q => partFn s (multiStreamLeftProj q) * partFn s (multiStreamRightProj q)) =
        fun q => ∑ jb₁ ∈ s, ∑ jb₂ ∈ s,
          (hermiteSignCoeff Φ jb₁ * hermiteSignCoeff Φ jb₂) *
            (tensorHermite jb₁ (multiStreamLeftProj q) *
              tensorHermite jb₂ (multiStreamRightProj q)) := by
      ext q
      dsimp [partFn]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun jb₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun jb₂ _ => by ring
    have hint_pair : ∀ jb₁ jb₂,
        Integrable
          (fun q =>
            (hermiteSignCoeff Φ jb₁ * hermiteSignCoeff Φ jb₂) *
              (tensorHermite jb₁ (multiStreamLeftProj q) *
                tensorHermite jb₂ (multiStreamRightProj q)))
          (multiStreamBivarGaussian mAux τ σ) := by
      intro jb₁ jb₂
      have hm1 : MemLp (fun q => tensorHermite jb₁ (multiStreamLeftProj q)) 2
          (multiStreamBivarGaussian mAux τ σ) := by
        have h := memLp_tensorHermite jb₁
        rw [← map_leftProj_multiStreamBivarGaussian mAux τ σ] at h
        exact h.comp_of_map (measurable_multiStreamLeftProj mAux).aemeasurable
      have hm2 : MemLp (fun q => tensorHermite jb₂ (multiStreamRightProj q)) 2
          (multiStreamBivarGaussian mAux τ σ) := by
        have h := memLp_tensorHermite jb₂
        rw [← map_rightProj_multiStreamBivarGaussian mAux hτ hσ] at h
        exact h.comp_of_map (measurable_multiStreamRightProj mAux).aemeasurable
      exact ((hm1.integrable_mul hm2).const_mul _)
    rw [hexp, integral_finsetSum s fun jb₁ _ => integrable_finsetSum s fun jb₂ _ => hint_pair jb₁ jb₂]
    refine Finset.sum_congr rfl fun jb₁ hjb₁ => ?_
    rw [integral_finsetSum s fun jb₂ _ => hint_pair jb₁ jb₂]
    simp_rw [integral_const_mul, integral_tensorHermite_multiStreamBivarGaussian hτ hσ]
    rw [Finset.sum_eq_single jb₁]
    · rw [ite_eq_left rfl, sq]
    · intro jb₂ _ hne
      rw [ite_eq_right hne.symm, mul_zero]
    · intro hnot; exact False.elim (hnot hjb₁)
  change Tendsto
    (fun s : Finset (ℕ × (Fin mAux → ℕ)) =>
      ∑ jb ∈ s, (hermiteSignCoeff Φ jb) ^ 2 * (τ ^ jb.1 * σ ^ (∑ r : Fin mAux, jb.2 r)))
    atTop (𝓝 (multiGaussianSignKernel Φ τ σ))
  simp_rw [← hpart_bivar]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hzero : Tendsto
      (fun s => ‖shiftedSignLp hΦ - partLp s‖ * (1 + ‖partLp s‖))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun s => ‖shiftedSignLp hΦ - partLp s‖) atTop (𝓝 0) := by
      simpa only [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp htend_lp
    have h2 : Tendsto (fun s => 1 + ‖partLp s‖) atTop (𝓝 (1 + ‖shiftedSignLp hΦ‖)) :=
      tendsto_const_nhds.add htend_lp.norm
    simpa using h1.mul h2
  rw [Metric.tendsto_nhds] at hzero
  filter_upwards [hzero ε hε] with s hs
  rw [Real.dist_eq, sub_zero] at hs
  rw [Real.dist_eq]
  have hnonneg : 0 ≤ ‖shiftedSignLp hΦ - partLp s‖ * (1 + ‖partLp s‖) := by positivity
  rw [abs_of_nonneg hnonneg] at hs
  refine lt_of_le_of_lt ?_ hs
  have hK_eq : multiGaussianSignKernel Φ τ σ =
      ∫ q, shiftedSign Φ (multiStreamLeftProj q) * shiftedSign Φ (multiStreamRightProj q)
        ∂(multiStreamBivarGaussian mAux τ σ) := rfl
  rw [hK_eq, abs_sub_comm]
  have hmL_f : MemLp (fun q => shiftedSign Φ (multiStreamLeftProj q)) 2
      (multiStreamBivarGaussian mAux τ σ) := by
    have h := memLp_shiftedSign hΦ
    rw [← map_leftProj_multiStreamBivarGaussian mAux τ σ] at h
    exact h.comp_of_map (measurable_multiStreamLeftProj mAux).aemeasurable
  have hmR_f : MemLp (fun q => shiftedSign Φ (multiStreamRightProj q)) 2
      (multiStreamBivarGaussian mAux τ σ) := by
    have h := memLp_shiftedSign hΦ
    rw [← map_rightProj_multiStreamBivarGaussian mAux hτ hσ] at h
    exact h.comp_of_map (measurable_multiStreamRightProj mAux).aemeasurable
  have hmL_p : MemLp (fun q => partFn s (multiStreamLeftProj q)) 2
      (multiStreamBivarGaussian mAux τ σ) := by
    have h := hpartFn_memLp s
    rw [← map_leftProj_multiStreamBivarGaussian mAux τ σ] at h
    exact h.comp_of_map (measurable_multiStreamLeftProj mAux).aemeasurable
  have hmR_p : MemLp (fun q => partFn s (multiStreamRightProj q)) 2
      (multiStreamBivarGaussian mAux τ σ) := by
    have h := hpartFn_memLp s
    rw [← map_rightProj_multiStreamBivarGaussian mAux hτ hσ] at h
    exact h.comp_of_map (measurable_multiStreamRightProj mAux).aemeasurable
  have hmL_d : MemLp
      (fun q => shiftedSign Φ (multiStreamLeftProj q) - partFn s (multiStreamLeftProj q))
      2 (multiStreamBivarGaussian mAux τ σ) := hmL_f.sub hmL_p
  have hmR_d : MemLp
      (fun q => shiftedSign Φ (multiStreamRightProj q) - partFn s (multiStreamRightProj q))
      2 (multiStreamBivarGaussian mAux τ σ) := hmR_f.sub hmR_p
  have hint_ff : Integrable
      (fun q => shiftedSign Φ (multiStreamLeftProj q) * shiftedSign Φ (multiStreamRightProj q))
      (multiStreamBivarGaussian mAux τ σ) := hmL_f.integrable_mul hmR_f
  have hint_pp : Integrable
      (fun q => partFn s (multiStreamLeftProj q) * partFn s (multiStreamRightProj q))
      (multiStreamBivarGaussian mAux τ σ) := hmL_p.integrable_mul hmR_p
  have hint_df : Integrable
      (fun q => (shiftedSign Φ (multiStreamLeftProj q) - partFn s (multiStreamLeftProj q)) *
        shiftedSign Φ (multiStreamRightProj q))
      (multiStreamBivarGaussian mAux τ σ) := hmL_d.integrable_mul hmR_f
  have hint_pd : Integrable
      (fun q => partFn s (multiStreamLeftProj q) *
        (shiftedSign Φ (multiStreamRightProj q) - partFn s (multiStreamRightProj q)))
      (multiStreamBivarGaussian mAux τ σ) := hmL_p.integrable_mul hmR_d
  have hsub_int :
      (∫ q, shiftedSign Φ (multiStreamLeftProj q) * shiftedSign Φ (multiStreamRightProj q)
          ∂(multiStreamBivarGaussian mAux τ σ)) -
        (∫ q, partFn s (multiStreamLeftProj q) * partFn s (multiStreamRightProj q)
          ∂(multiStreamBivarGaussian mAux τ σ)) =
      (∫ q, (shiftedSign Φ (multiStreamLeftProj q) - partFn s (multiStreamLeftProj q)) *
          shiftedSign Φ (multiStreamRightProj q) ∂(multiStreamBivarGaussian mAux τ σ)) +
        (∫ q, partFn s (multiStreamLeftProj q) *
          (shiftedSign Φ (multiStreamRightProj q) - partFn s (multiStreamRightProj q))
          ∂(multiStreamBivarGaussian mAux τ σ)) := by
    rw [← integral_sub hint_ff hint_pp, ← integral_add hint_df hint_pd]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => by dsimp; ring)
  rw [hsub_int]
  refine (abs_add_le _ _).trans ?_
  have hcs1 := abs_integral_mul_le_sqrt_integral_sq hmL_d hmR_f
  have hcs2 := abs_integral_mul_le_sqrt_integral_sq hmL_p hmR_d
  have hi1 :
      (∫ q, (shiftedSign Φ (multiStreamLeftProj q) - partFn s (multiStreamLeftProj q)) ^ 2
        ∂(multiStreamBivarGaussian mAux τ σ)) = ‖shiftedSignLp hΦ - partLp s‖ ^ 2 := by
    have hm := integral_map (μ := multiStreamBivarGaussian mAux τ σ)
      (measurable_multiStreamLeftProj mAux).aemeasurable
      (f := fun wx => (shiftedSign Φ wx - partFn s wx) ^ 2)
      (((measurable_shiftedSign hΦ).sub (hpartFn_meas s)).pow_const 2).aestronglyMeasurable
    rw [map_leftProj_multiStreamBivarGaussian mAux τ σ, hdiff_sq s] at hm
    exact hm.symm
  have hi2 :
      (∫ q, (shiftedSign Φ (multiStreamRightProj q)) ^ 2
        ∂(multiStreamBivarGaussian mAux τ σ)) = 1 := by
    have hm := integral_map (μ := multiStreamBivarGaussian mAux τ σ)
      (measurable_multiStreamRightProj mAux).aemeasurable
      (f := fun wx => (shiftedSign Φ wx) ^ 2)
      ((measurable_shiftedSign hΦ).pow_const 2).aestronglyMeasurable
    rw [map_rightProj_multiStreamBivarGaussian mAux hτ hσ, hsign_sq] at hm
    exact hm.symm
  have hi3 :
      (∫ q, (partFn s (multiStreamLeftProj q)) ^ 2
        ∂(multiStreamBivarGaussian mAux τ σ)) = ‖partLp s‖ ^ 2 := by
    have hm := integral_map (μ := multiStreamBivarGaussian mAux τ σ)
      (measurable_multiStreamLeftProj mAux).aemeasurable
      (f := fun wx => (partFn s wx) ^ 2)
      ((hpartFn_meas s).pow_const 2).aestronglyMeasurable
    rw [map_leftProj_multiStreamBivarGaussian mAux τ σ, hpart_sq s] at hm
    exact hm.symm
  have hi4 :
      (∫ q, (shiftedSign Φ (multiStreamRightProj q) - partFn s (multiStreamRightProj q)) ^ 2
        ∂(multiStreamBivarGaussian mAux τ σ)) = ‖shiftedSignLp hΦ - partLp s‖ ^ 2 := by
    have hm := integral_map (μ := multiStreamBivarGaussian mAux τ σ)
      (measurable_multiStreamRightProj mAux).aemeasurable
      (f := fun wx => (shiftedSign Φ wx - partFn s wx) ^ 2)
      (((measurable_shiftedSign hΦ).sub (hpartFn_meas s)).pow_const 2).aestronglyMeasurable
    rw [map_rightProj_multiStreamBivarGaussian mAux hτ hσ, hdiff_sq s] at hm
    exact hm.symm
  rw [hi1, hi2, Real.sqrt_one, Real.sqrt_sq (norm_nonneg _)] at hcs1
  rw [hi3, hi4, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hcs2
  linarith

/-! ## Preprocessed Scalar Power-Series Transfer and Odd-Degree Parity -/

/-- Exact scalar power-series coefficient of
`t ↦ (π / 2) * multiGaussianSignKernel Φ (P.eval t) (-t)`. -/
def multiGaussianPolyCoeff {mAux : ℕ} (Φ : (Fin mAux → ℝ) → ℝ)
    (P : Polynomial ℝ) (n : ℕ) : ℝ :=
  (π / 2) * ∑' jb : ℕ × (Fin mAux → ℕ),
    (hermiteSignCoeff Φ jb) ^ 2 *
      (P ^ jb.1 * (-Polynomial.X) ^ (∑ r : Fin mAux, jb.2 r)).coeff n

private lemma polyL1Norm_neg_X : polyL1Norm (-Polynomial.X : Polynomial ℝ) ≤ 1 := by
  have h : (-Polynomial.X : Polynomial ℝ) = Polynomial.monomial 1 (-1 : ℝ) := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp
  rw [h]
  simpa using polyL1Norm_monomial 1 (-1 : ℝ)

private lemma polyL1Norm_mehlerTerm_le {P : Polynomial ℝ} (hP : polyL1Norm P ≤ 1)
    (j s : ℕ) :
    polyL1Norm (P ^ j * (-Polynomial.X) ^ s) ≤ 1 := by
  calc
    polyL1Norm (P ^ j * (-Polynomial.X) ^ s)
        ≤ polyL1Norm (P ^ j) * polyL1Norm ((-Polynomial.X : Polynomial ℝ) ^ s) :=
          polyL1Norm_mul_le _ _
    _ ≤ (polyL1Norm P) ^ j * (polyL1Norm (-Polynomial.X : Polynomial ℝ)) ^ s :=
          mul_le_mul (polyL1Norm_pow_le P j) (polyL1Norm_pow_le _ s)
            (polyL1Norm_nonneg _) (pow_nonneg (polyL1Norm_nonneg P) j)
    _ ≤ 1 ^ j * 1 ^ s :=
          mul_le_mul (pow_le_pow_left₀ (polyL1Norm_nonneg P) hP j)
            (pow_le_pow_left₀ (polyL1Norm_nonneg _) polyL1Norm_neg_X s)
            (pow_nonneg (polyL1Norm_nonneg _) s) (by positivity)
    _ = 1 := by simp

private lemma coeff_parity_pow_mul {P : Polynomial ℝ}
    (hoddP : ∀ m, Even m → P.coeff m = 0) :
    ∀ (j s m : ℕ), (Even (j + s) ↔ Odd m) →
      (P ^ j * (-Polynomial.X) ^ s).coeff m = 0 := by
  have hpowP : ∀ (j m : ℕ), (Even j ↔ Odd m) → (P ^ j).coeff m = 0 := by
    intro j
    induction j with
    | zero =>
        intro m hm
        have hodd_m : Odd m := hm.mp Even.zero
        have hm_ne : m ≠ 0 := by rintro rfl; exact Nat.not_even_iff_odd.mpr hodd_m Even.zero
        simp [Polynomial.coeff_one, hm_ne]
    | succ j ih =>
        intro m hm
        rw [pow_succ, Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ab hab => ?_
        have hsum : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
        by_cases hb : Even ab.2
        · rw [hoddP ab.2 hb, mul_zero]
        · have hoddb : Odd ab.2 := Nat.not_even_iff_odd.mp hb
          have hgoal : Even j ↔ Odd ab.1 := by
            rcases hb2 : Nat.even_or_odd j with hej | hoj
            · have he_m : Even m := by
                have hnot_even : ¬Even (j + 1) := Nat.not_even_iff_odd.mpr (hej.add_one)
                by_contra hnot_em
                exact hnot_even (hm.mpr (Nat.not_even_iff_odd.mp hnot_em))
              have hoa : Odd ab.1 := by
                rcases he_m with ⟨k1, hk1⟩
                rcases hoddb with ⟨k2, hk2⟩
                refine ⟨k1 - k2 - 1, ?_⟩
                omega
              exact ⟨fun _ => hoa, fun _ => hej⟩
            · have ho_m : Odd m := hm.mp (hoj.add_one)
              have hea : ¬Odd ab.1 := by
                rw [← Nat.not_even_iff_odd, not_not]
                rcases ho_m with ⟨k1, hk1⟩
                rcases hoddb with ⟨k2, hk2⟩
                refine ⟨k1 - k2, ?_⟩
                omega
              exact ⟨fun he => False.elim ((Nat.not_even_iff_odd.mpr hoj) he),
                fun hoa => False.elim (hea hoa)⟩
          rw [ih ab.1 hgoal, zero_mul]
  intro j s m hpar
  have hnegX : (-Polynomial.X : Polynomial ℝ) ^ s =
      Polynomial.C ((-1 : ℝ) ^ s) * Polynomial.X ^ s := by
    have h1 : (-Polynomial.X : Polynomial ℝ) = Polynomial.C (-1 : ℝ) * Polynomial.X := by simp
    rw [h1, mul_pow, ← Polynomial.C_pow]
  rw [hnegX, ← mul_assoc, mul_comm (P ^ j), mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_mul_X_pow']
  split_ifs with hsm
  · convert mul_zero ((-1 : ℝ) ^ s)
    refine hpowP j (m - s) ?_
    constructor
    · intro hej
      rcases Nat.even_or_odd s with hes | hos
      · have hom : Odd m := hpar.mp (hej.add hes)
        rcases hom with ⟨k1, hk1⟩
        rcases hes with ⟨k2, hk2⟩
        exact ⟨k1 - k2, by omega⟩
      · have hem : ¬Odd m := fun hom =>
          (Nat.not_even_iff_odd.mpr (hej.add_odd hos)) (hpar.mpr hom)
        rw [← Nat.not_even_iff_odd] at hem
        push Not at hem
        rcases hem with ⟨k1, hk1⟩
        rcases hos with ⟨k2, hk2⟩
        exact ⟨k1 - k2 - 1, by omega⟩
    · intro homs
      rcases Nat.even_or_odd s with hes | hos
      · have hom : Odd m := by
          rcases homs with ⟨k1, hk1⟩
          rcases hes with ⟨k2, hk2⟩
          exact ⟨k1 + k2, by omega⟩
        have hejs : Even (j + s) := hpar.mpr hom
        rcases hejs with ⟨k1, hk1⟩
        rcases hes with ⟨k2, hk2⟩
        exact ⟨k1 - k2, by omega⟩
      · have hem : Even m := by
          rcases homs with ⟨k1, hk1⟩
          rcases hos with ⟨k2, hk2⟩
          exact ⟨k1 + k2 + 1, by omega⟩
        have hojs : Odd (j + s) := by
          rw [← Nat.not_even_iff_odd]
          intro hejs
          exact (Nat.not_even_iff_odd.mpr (hpar.mp hejs)) hem
        rcases hojs with ⟨k1, hk1⟩
        rcases hos with ⟨k2, hk2⟩
        exact ⟨k1 - k2, by omega⟩
  · ring

/-- Every even-degree scalar power-series coefficient vanishes when `Φ` is odd and `P` has only
odd-degree monomials. -/
theorem multiGaussianPolyCoeff_even_eq_zero {mAux : ℕ} {Φ : (Fin mAux → ℝ) → ℝ}
    (hΦ : Measurable Φ) (hoddΦ : ∀ x, Φ (-x) = -Φ x)
    {P : Polynomial ℝ} (hoddP : ∀ m, Even m → P.coeff m = 0)
    {n : ℕ} (hn : Even n) :
    multiGaussianPolyCoeff Φ P n = 0 := by
  unfold multiGaussianPolyCoeff
  have hterm : ∀ jb : ℕ × (Fin mAux → ℕ),
      (hermiteSignCoeff Φ jb) ^ 2 *
        (P ^ jb.1 * (-Polynomial.X) ^ (∑ r : Fin mAux, jb.2 r)).coeff n = 0 := by
    intro jb
    rcases Nat.even_or_odd (jb.1 + ∑ r : Fin mAux, jb.2 r) with he | ho
    · rw [hermiteSignCoeff_eq_zero_of_even hΦ hoddΦ jb he, zero_pow two_ne_zero, zero_mul]
    · have hc : (P ^ jb.1 * (-Polynomial.X) ^ (∑ r : Fin mAux, jb.2 r)).coeff n = 0 := by
        refine coeff_parity_pow_mul hoddP jb.1 (∑ r : Fin mAux, jb.2 r) n ?_
        exact ⟨fun he' => False.elim ((Nat.not_even_iff_odd.mpr ho) he'),
          fun hon => False.elim ((Nat.not_even_iff_odd.mpr hon) hn)⟩
      rw [hc, mul_zero]
  simp_rw [hterm, tsum_zero, mul_zero]

private lemma summable_abs_weightedPolyCoeff {ι : Type*}
    {a : ι → ℝ} {Q : ι → Polynomial ℝ}
    (ha_nn : ∀ i, 0 ≤ a i) (ha_sum : HasSum a 1)
    (hQ : ∀ i, polyL1Norm (Q i) ≤ 1) :
    (∀ n : ℕ, Summable (fun i : ι => a i * (Q i).coeff n)) ∧
    Summable (fun n : ℕ => |(π / 2) * ∑' i : ι, a i * (Q i).coeff n|) ∧
    (∑' n : ℕ, |(π / 2) * ∑' i : ι, a i * (Q i).coeff n|) ≤ π / 2 := by
  let g : ι × ℕ → ℝ := fun p => a p.1 * |(Q p.1).coeff p.2|
  have hg_nn : 0 ≤ g := fun p => mul_nonneg (ha_nn p.1) (abs_nonneg _)
  have hg_row : ∀ i : ι, Summable (fun n : ℕ => g (i, n)) :=
    fun i => (summable_abs_poly_coeff (Q i)).mul_left (a i)
  have hg_row_le : ∀ i : ι, (∑' n : ℕ, g (i, n)) ≤ a i := by
    intro i
    dsimp [g]
    rw [(summable_abs_poly_coeff (Q i)).tsum_mul_left, tsum_abs_poly_coeff_eq_polyL1Norm]
    exact mul_le_of_le_one_right (ha_nn i) (hQ i)
  have hg_tot_sum : Summable (fun i : ι => ∑' n : ℕ, g (i, n)) :=
    Summable.of_nonneg_of_le (fun i => tsum_nonneg fun n => hg_nn (i, n))
      hg_row_le ha_sum.summable
  have hg_prod : Summable g := (summable_prod_of_nonneg hg_nn).mpr ⟨hg_row, hg_tot_sum⟩
  have hg_swap : Summable (fun ni : ℕ × ι => g (ni.2, ni.1)) :=
    (Equiv.prodComm ℕ ι).summable_iff.mpr hg_prod
  have hg_col : ∀ n : ℕ, Summable (fun i : ι => g (i, n)) :=
    fun n => ((summable_prod_of_nonneg fun ni => hg_nn (ni.2, ni.1)).mp hg_swap).1 n
  have hg_col_tot : Summable (fun n : ℕ => ∑' i : ι, g (i, n)) :=
    ((summable_prod_of_nonneg fun ni => hg_nn (ni.2, ni.1)).mp hg_swap).2
  have hcol_signed : ∀ n : ℕ, Summable (fun i : ι => a i * (Q i).coeff n) := by
    intro n
    refine Summable.of_norm_bounded (g := fun i => g (i, n)) (hg_col n) fun i => ?_
    dsimp [g]
    rw [abs_mul, abs_of_nonneg (ha_nn i)]
  have habs_le : ∀ n : ℕ,
      |(π / 2) * ∑' i : ι, a i * (Q i).coeff n| ≤ (π / 2) * ∑' i : ι, g (i, n) := by
    intro n
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ π / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm (hcol_signed n).norm).trans (le_of_eq ?_)
    refine tsum_congr fun i => ?_
    dsimp [g]
    rw [abs_mul, abs_of_nonneg (ha_nn i)]
  have hsum_c : Summable (fun n : ℕ => |(π / 2) * ∑' i : ι, a i * (Q i).coeff n|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) habs_le (hg_col_tot.mul_left (π / 2))
  refine ⟨hcol_signed, hsum_c, ?_⟩
  calc
    (∑' n : ℕ, |(π / 2) * ∑' i : ι, a i * (Q i).coeff n|)
        ≤ ∑' n : ℕ, (π / 2) * ∑' i : ι, g (i, n) :=
          hsum_c.tsum_le_tsum habs_le (hg_col_tot.mul_left (π / 2))
    _ = (π / 2) * ∑' n : ℕ, ∑' i : ι, g (i, n) := hg_col_tot.tsum_mul_left (π / 2)
    _ = (π / 2) * ∑' i : ι, ∑' n : ℕ, g (i, n) := by
          congr 1
          exact hg_prod.tsum_comm' hg_row hg_col
    _ ≤ (π / 2) * ∑' i : ι, a i :=
          mul_le_mul_of_nonneg_left
            (hg_tot_sum.tsum_le_tsum hg_row_le ha_sum.summable) (by positivity)
    _ = π / 2 := by rw [ha_sum.tsum_eq, mul_one]

private lemma tsum_weightedPolyCoeff_mul_pow {ι : Type*}
    {a : ι → ℝ} {Q : ι → Polynomial ℝ}
    (ha_nn : ∀ i, 0 ≤ a i) (ha_sum : Summable a)
    (hQ : ∀ i, polyL1Norm (Q i) ≤ 1)
    (hcol_signed : ∀ n : ℕ, Summable (fun i : ι => a i * (Q i).coeff n))
    {t : ℝ} (ht : |t| ≤ 1) :
    (∑' n : ℕ, ((π / 2) * ∑' i : ι, a i * (Q i).coeff n) * t ^ n) =
      (π / 2) * ∑' i : ι, a i * (Q i).eval t := by
  let g : ι × ℕ → ℝ := fun p => a p.1 * |(Q p.1).coeff p.2|
  have hg_nn : 0 ≤ g := fun p => mul_nonneg (ha_nn p.1) (abs_nonneg _)
  have hg_row : ∀ i : ι, Summable (fun n : ℕ => g (i, n)) :=
    fun i => (summable_abs_poly_coeff (Q i)).mul_left (a i)
  have hg_row_le : ∀ i : ι, (∑' n : ℕ, g (i, n)) ≤ a i := by
    intro i
    dsimp [g]
    rw [(summable_abs_poly_coeff (Q i)).tsum_mul_left, tsum_abs_poly_coeff_eq_polyL1Norm]
    exact mul_le_of_le_one_right (ha_nn i) (hQ i)
  have hg_tot_sum : Summable (fun i : ι => ∑' n : ℕ, g (i, n)) :=
    Summable.of_nonneg_of_le (fun i => tsum_nonneg fun n => hg_nn (i, n)) hg_row_le ha_sum
  have hg_prod : Summable g := (summable_prod_of_nonneg hg_nn).mpr ⟨hg_row, hg_tot_sum⟩
  let ft : ι → ℕ → ℝ := fun i n => (a i * (Q i).coeff n) * t ^ n
  have hft_prod : Summable (Function.uncurry ft) := by
    refine Summable.of_norm_bounded (g := g) hg_prod fun p => ?_
    dsimp [Function.uncurry, ft, g]
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (ha_nn p.1)]
    exact mul_le_of_le_one_right (mul_nonneg (ha_nn p.1) (abs_nonneg _))
      (pow_le_one₀ (abs_nonneg t) ht)
  have hft_row : ∀ i : ι, Summable (fun n : ℕ => ft i n) := by
    intro i
    refine Summable.of_norm_bounded (g := fun n => g (i, n)) (hg_row i) fun n => ?_
    dsimp [ft, g]
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (ha_nn i)]
    exact mul_le_of_le_one_right (mul_nonneg (ha_nn i) (abs_nonneg _))
      (pow_le_one₀ (abs_nonneg t) ht)
  have hft_col : ∀ n : ℕ, Summable (fun i : ι => ft i n) :=
    fun n => (hcol_signed n).mul_right (t ^ n)
  have hg_swap : Summable (fun ni : ℕ × ι => g (ni.2, ni.1)) :=
    (Equiv.prodComm ℕ ι).summable_iff.mpr hg_prod
  have hg_col : ∀ n : ℕ, Summable (fun i : ι => g (i, n)) :=
    fun n => ((summable_prod_of_nonneg fun ni => hg_nn (ni.2, ni.1)).mp hg_swap).1 n
  have hg_col_tot : Summable (fun n : ℕ => ∑' i : ι, g (i, n)) :=
    ((summable_prod_of_nonneg fun ni => hg_nn (ni.2, ni.1)).mp hg_swap).2
  have hft_col_tot : Summable (fun n : ℕ => ∑' i : ι, ft i n) := by
    refine Summable.of_norm_bounded (g := fun n => ∑' i : ι, g (i, n)) hg_col_tot fun n => ?_
    refine (norm_tsum_le_tsum_norm (hft_col n).norm).trans ?_
    refine (hft_col n).norm.tsum_le_tsum (fun i => ?_) (hg_col n)
    dsimp [ft, g]
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (ha_nn i)]
    exact mul_le_of_le_one_right (mul_nonneg (ha_nn i) (abs_nonneg _))
      (pow_le_one₀ (abs_nonneg t) ht)
  calc
    (∑' n : ℕ, ((π / 2) * ∑' i : ι, a i * (Q i).coeff n) * t ^ n)
        = ∑' n : ℕ, (π / 2) * ∑' i : ι, ft i n := by
          refine tsum_congr fun n => ?_
          rw [mul_assoc, ← (hcol_signed n).tsum_mul_right (t ^ n)]
    _ = (π / 2) * ∑' n : ℕ, ∑' i : ι, ft i n := hft_col_tot.tsum_mul_left (π / 2)
    _ = (π / 2) * ∑' i : ι, ∑' n : ℕ, ft i n := by
          congr 1
          exact hft_prod.tsum_comm' hft_row hft_col
    _ = (π / 2) * ∑' i : ι, a i * (Q i).eval t := by
          congr 1
          refine tsum_congr fun i => ?_
          have hpoly_i : Summable (fun n : ℕ => (Q i).coeff n * t ^ n) := by
            refine Summable.of_norm_bounded (g := fun n => |(Q i).coeff n|)
              (summable_abs_poly_coeff (Q i)) fun n => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_pow]
            exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg t) ht)
          have hcongr : (fun n : ℕ => ft i n) =
              fun n : ℕ => a i * ((Q i).coeff n * t ^ n) := by
            ext n; dsimp [ft]; ring
          rw [hcongr, hpoly_i.tsum_mul_left, tsum_poly_coeff_mul_pow]

/-- Absolute summability (`≤ π / 2`) and exact power-series evaluation of
`multiGaussianPolyCoeff Φ P` for any `P : Polynomial ℝ` with `polyL1Norm P ≤ 1`. -/
theorem summable_and_tsum_multiGaussianPolyCoeff {mAux : ℕ}
    {Φ : (Fin mAux → ℝ) → ℝ} (hΦ : Measurable Φ)
    {P : Polynomial ℝ} (hP_l1 : polyL1Norm P ≤ 1) :
    Summable (fun n : ℕ => |multiGaussianPolyCoeff Φ P n|) ∧
    (∑' n : ℕ, |multiGaussianPolyCoeff Φ P n|) ≤ π / 2 ∧
    (∀ t : ℝ, |t| ≤ 1 →
      (∑' n : ℕ, multiGaussianPolyCoeff Φ P n * t ^ n) =
        (π / 2) * multiGaussianSignKernel Φ (P.eval t) (-t)) := by
  rcases summable_abs_weightedPolyCoeff
      (a := fun jb : ℕ × (Fin mAux → ℕ) => (hermiteSignCoeff Φ jb) ^ 2)
      (Q := fun jb : ℕ × (Fin mAux → ℕ) => P ^ jb.1 * (-Polynomial.X) ^ (∑ r : Fin mAux, jb.2 r))
      (fun _ => sq_nonneg _)
      (hasSum_hermiteSignCoeff_sq hΦ)
      (fun jb => polyL1Norm_mehlerTerm_le hP_l1 jb.1 (∑ r : Fin mAux, jb.2 r))
    with ⟨hcol_signed, hsum_c, hsum_le⟩
  refine ⟨hsum_c, hsum_le, fun t ht => ?_⟩
  have hPt_abs : |P.eval t| ≤ 1 := by
    rw [← tsum_poly_coeff_mul_pow P t]
    have hsP : Summable (fun k : ℕ => P.coeff k * t ^ k) := by
      refine Summable.of_norm_bounded (g := fun k => |P.coeff k|)
        (summable_abs_poly_coeff P) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg t) ht)
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hsP.norm).trans ?_
    calc
      (∑' k : ℕ, ‖P.coeff k * t ^ k‖)
          ≤ ∑' k : ℕ, |P.coeff k| := by
            refine hsP.norm.tsum_le_tsum (fun k => ?_) (summable_abs_poly_coeff P)
            rw [Real.norm_eq_abs, abs_mul, abs_pow]
            exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg t) ht)
      _ = polyL1Norm P := tsum_abs_poly_coeff_eq_polyL1Norm P
      _ ≤ 1 := hP_l1
  have hts := tsum_weightedPolyCoeff_mul_pow
    (a := fun jb : ℕ × (Fin mAux → ℕ) => (hermiteSignCoeff Φ jb) ^ 2)
    (Q := fun jb : ℕ × (Fin mAux → ℕ) => P ^ jb.1 * (-Polynomial.X) ^ (∑ r : Fin mAux, jb.2 r))
    (fun _ => sq_nonneg _)
    (summable_hermiteSignCoeff_sq hΦ)
    (fun jb => polyL1Norm_mehlerTerm_le hP_l1 jb.1 (∑ r : Fin mAux, jb.2 r))
    hcol_signed ht
  unfold multiGaussianPolyCoeff
  rw [hts]
  congr 1
  have hcongr :
      (∑' jb : ℕ × (Fin mAux → ℕ),
        (hermiteSignCoeff Φ jb) ^ 2 *
          (P ^ jb.1 * (-Polynomial.X) ^ (∑ r : Fin mAux, jb.2 r)).eval t) =
      ∑' jb : ℕ × (Fin mAux → ℕ),
        (hermiteSignCoeff Φ jb) ^ 2 *
          ((P.eval t) ^ jb.1 * (-t) ^ (∑ r : Fin mAux, jb.2 r)) := by
    refine tsum_congr fun jb => ?_
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X]
  rw [hcongr]
  exact (hasSum_multiGaussianSignKernel hΦ hPt_abs (by rwa [abs_neg])).tsum_eq

/-- **Preprocessed Multi-Stream Gaussian Scalar Power-Series Transfer Theorem**:
For any Borel-measurable odd shift `Φ` and any odd-monomial preprocessor
`P(t) = ∑_d p_d t^{deg d}` (`Odd (deg d)`, `∑_d |p_d| ≤ 1`), the scaled kernel
`H(t) = (π / 2) * multiGaussianSignKernel Φ (P.eval t) (-t)` makes `(2 / π) * H(t)`
sign-realizable, and its exact coefficients `c_n = multiGaussianPolyCoeff Φ P n` satisfy
`c_{2k} = 0` (in particular `c_0 = 0`), `∑' n, |c_n| ≤ π / 2`, and
`∑' n, c_n t^n = H(t)` for all `t ∈ [-1, 1]`. -/
theorem multiGaussianPolyChannel_series {mAux : ℕ} (Φ : (Fin mAux → ℝ) → ℝ)
    (hΦ : Measurable Φ) (hoddΦ : ∀ x, Φ (-x) = -Φ x)
    {D : ℕ} (deg : Fin D → ℕ) (p : Fin D → ℝ)
    (hodd_deg : ∀ d, Odd (deg d)) (hp : ∑ d : Fin D, |p d| ≤ 1)
    (P : Polynomial ℝ)
    (hP_def : P = ∑ d : Fin D, Polynomial.monomial (deg d) (p d)) :
    IsSignRealizableKernel
      (fun t => (2 / π) * ((π / 2) * multiGaussianSignKernel Φ (P.eval t) (-t))) ∧
    (∀ n, Even n → multiGaussianPolyCoeff Φ P n = 0) ∧
    multiGaussianPolyCoeff Φ P 0 = 0 ∧
    Summable (fun n : ℕ => |multiGaussianPolyCoeff Φ P n|) ∧
    (∑' n : ℕ, |multiGaussianPolyCoeff Φ P n|) ≤ π / 2 ∧
    (∀ t : ℝ, |t| ≤ 1 →
      (∑' n : ℕ, multiGaussianPolyCoeff Φ P n * t ^ n) =
        (π / 2) * multiGaussianSignKernel Φ (P.eval t) (-t)) := by
  have hP_eval : ∀ t : ℝ, P.eval t = ∑ d : Fin D, p d * t ^ deg d := by
    intro t
    rw [hP_def, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun d _ => Polynomial.eval_monomial
  have hP_l1 : polyL1Norm P ≤ 1 := by
    rw [hP_def]
    exact (polyL1Norm_sum_monomial_le deg p).trans hp
  have hoddP : ∀ m, Even m → P.coeff m = 0 := by
    intro m hm
    rw [hP_def, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [Polynomial.coeff_monomial]
    have hne : deg d ≠ m := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr (hodd_deg d)) hm
    rw [ite_eq_right hne]
  have hreal : IsSignRealizableKernel
      (fun t => (2 / π) * ((π / 2) * multiGaussianSignKernel Φ (P.eval t) (-t))) := by
    have hbase := isSignRealizableKernel_preprocessedMultiGaussianSign Φ hΦ deg p hp
    convert hbase using 1
    ext t
    rw [hP_eval t]
    have hpi : (π : ℝ) ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi]
  have heven : ∀ n, Even n → multiGaussianPolyCoeff Φ P n = 0 :=
    fun n hn => multiGaussianPolyCoeff_even_eq_zero hΦ hoddΦ hoddP hn
  rcases summable_and_tsum_multiGaussianPolyCoeff hΦ hP_l1 with ⟨hsum_c, hsum_le, hseries⟩
  exact ⟨hreal, heven, heven 0 Even.zero, hsum_c, hsum_le, hseries⟩

end

end TruthMines.RealGrothendieckConstant
