/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The weighted Schur test for integral operators

A genuine Bochner integral operator between two `L²` spaces is bounded by the
geometric mean of uniform weighted row and column integral bounds. The
scalar result is Schur's test; the proof applies without change to strongly
measurable kernels with values in bounded linear maps between normed spaces
with complete codomain, so the Bochner integral is genuine.
See Halmos--Sunder, *Bounded Integral Operators on L² Spaces* (1978), §5,
Theorem 5.2 (Schur test). See the directly accessible scalar weighted form in
K. Merz, *Über die Grundzustandsdichte relativistischer Coulomb-Systeme*,
Lemma 7.3.2 (take its exponent to be 2 and weight to be (q/p)²).
Toland--Williams, J. Funct. Anal. 160 (1998), 543--560,
doi:10.1006/jfan.1998.3319, discusses general Schur sufficiency and converses
for positive kernels; only sufficiency is proved here.

For operator-valued kernels, the hypothesis is strong measurability in the
operator norm, rather than merely measurability of each evaluation.
S-finite measures include Lebesgue measure and counting measure on countable
spaces. The exceptional set for the integral formula may depend on the input.
-/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace TruthMines.Core.OperatorTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
  {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [SMulCommClass ℝ 𝕜 F]

private theorem root_sq (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = a := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

private theorem lpNorm_two {Z H : Type*} [MeasurableSpace Z] {mZ : Measure Z}
    [NormedAddCommGroup H] {f : Z → H} (hf : AEStronglyMeasurable f mZ) :
    eLpNorm f 2 mZ = (∫⁻ z, ‖f z‖ₑ ^ (2 : ℕ) ∂mZ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]

omit [NormedSpace ℝ F] [SMulCommClass ℝ 𝕜 F] in
private theorem kernel_apply_stronglyMeasurable {K : X × Y → E →L[𝕜] F}
    (hK : StronglyMeasurable K) {f : Y → E} (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun z : X × Y => K z (f z.2)) := by
  exact (isBoundedBilinearMap_apply (𝕜 := 𝕜) (E := E) (F := F)).continuous.comp_stronglyMeasurable
    (hK.prodMk (hf.comp_measurable measurable_snd))

/-- The scalar integral of the squared second factor times the input squared
norm has the required global bound by Tonelli's theorem. -/
private theorem energy_bound {b : X × Y → ℝ≥0∞} (hb : Measurable b)
    {B : ℝ≥0} (hcol : ∀ᵐ y ∂ν, (∫⁻ x, b (x, y) ∂μ) ≤ (B : ℝ≥0∞))
    {f : Y → E} (hf : StronglyMeasurable f) :
    (∫⁻ x, ∫⁻ y, b (x, y) * ‖f y‖ₑ ^ (2 : ℕ) ∂ν ∂μ) ≤
      (B : ℝ≥0∞) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℕ) ∂ν := by
  have hm : Measurable (fun z : X × Y => b z * ‖f z.2‖ₑ ^ (2 : ℕ)) :=
    hb.mul ((hf.enorm.comp measurable_snd).pow_const 2)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc
    _ = ∫⁻ y, (∫⁻ x, b (x, y) ∂μ) * ‖f y‖ₑ ^ (2 : ℕ) ∂ν := by
      congr 1
      funext y
      exact lintegral_mul_const _ (show Measurable (fun x => b (x, y)) from hb.comp measurable_prodMk_right)
    _ ≤ ∫⁻ y, (B : ℝ≥0∞) * ‖f y‖ₑ ^ (2 : ℕ) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hcol] with y hy
      exact mul_le_mul_left hy _
    _ = _ := lintegral_const_mul _ (hf.enorm.pow_const 2)

omit [SFinite ν] [NormedSpace ℝ F] [SMulCommClass ℝ 𝕜 F] in
/-- The row estimate is Cauchy--Schwarz on the two nonnegative factors. -/
private theorem row_bound {K : X × Y → E →L[𝕜] F}
    {a b : X × Y → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b)
    {A : ℝ≥0} {f : Y → E} (hf : StronglyMeasurable f) {x : X}
    (hrow : (∫⁻ y, a (x, y) ∂ν) ≤ (A : ℝ≥0∞))
    (hdom : ∀ᵐ y ∂ν, ‖K (x, y)‖ₑ ≤
      a (x, y) ^ (1 / 2 : ℝ) * b (x, y) ^ (1 / 2 : ℝ)) :
    (∫⁻ y, ‖K (x, y) (f y)‖ₑ ∂ν) ≤ (A : ℝ≥0∞) ^ (1 / 2 : ℝ) *
      (∫⁻ y, b (x, y) * ‖f y‖ₑ ^ (2 : ℕ) ∂ν) ^ (1 / 2 : ℝ) := by
  let u : Y → ℝ≥0∞ := fun y => a (x, y) ^ (1 / 2 : ℝ)
  let v : Y → ℝ≥0∞ := fun y => b (x, y) ^ (1 / 2 : ℝ) * ‖f y‖ₑ
  have hu : Measurable u := (ha.comp measurable_prodMk_left).pow_const _
  have hv : Measurable v := ((hb.comp measurable_prodMk_left).pow_const _).mul hf.enorm
  have hs : ∀ y, (u y) ^ (2 : ℝ) = a (x, y) := by
    intro y
    change (a (x, y) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = _
    rw [ENNReal.rpow_two, root_sq]
  have ht : ∀ y, (v y) ^ (2 : ℝ) = b (x, y) * ‖f y‖ₑ ^ (2 : ℕ) := by
    intro y
    change (b (x, y) ^ (1 / 2 : ℝ) * ‖f y‖ₑ) ^ (2 : ℝ) = _
    rw [ENNReal.rpow_two, mul_pow, root_sq]
  calc
    _ ≤ ∫⁻ y, (u * v) y ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hdom] with y hy
      calc
        ‖K (x, y) (f y)‖ₑ ≤ ‖K (x, y)‖ₑ * ‖f y‖ₑ := (K (x, y)).le_opENorm _
        _ ≤ (u * v) y := by
          change _ ≤ a (x, y) ^ (1 / 2 : ℝ) *
            (b (x, y) ^ (1 / 2 : ℝ) * ‖f y‖ₑ)
          rw [← mul_assoc]
          exact mul_le_mul_left hy _
    _ ≤ (∫⁻ y, (u y) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) *
        (∫⁻ y, (v y) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two
        hu.aemeasurable hv.aemeasurable
    _ ≤ _ := by
      simp_rw [hs, ht]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow hrow (by norm_num)) _

omit [SMulCommClass ℝ 𝕜 F] in
/-- The actual output of the Bochner integral belongs to L², with a bound
derived from factorized row and column weights. All sections are Bochner
integrable almost everywhere. -/
private theorem factorized_memLp {K : X × Y → E →L[𝕜] F} (hK : StronglyMeasurable K)
    {a b : X × Y → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b)
    {A B : ℝ≥0}
    (hrow : ∀ᵐ x ∂μ, (∫⁻ y, a (x, y) ∂ν) ≤ (A : ℝ≥0∞))
    (hcol : ∀ᵐ y ∂ν, (∫⁻ x, b (x, y) ∂μ) ≤ (B : ℝ≥0∞))
    (hdom : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, ‖K (x, y)‖ₑ ≤
      a (x, y) ^ (1 / 2 : ℝ) * b (x, y) ^ (1 / 2 : ℝ))
    {f : Y → E} (hf : StronglyMeasurable f) (hfLp : MemLp f 2 ν) :
    (∀ᵐ x ∂μ, Integrable (fun y => K (x, y) (f y)) ν) ∧
    MemLp (fun x => ∫ y, K (x, y) (f y) ∂ν) 2 μ ∧
    eLpNorm (fun x => ∫ y, K (x, y) (f y) ∂ν) 2 μ ≤
      ((A : ℝ≥0∞) * (B : ℝ≥0∞)) ^ (1 / 2 : ℝ) * eLpNorm f 2 ν := by
  let H : X → ℝ≥0∞ := fun x => ∫⁻ y, b (x, y) * ‖f y‖ₑ ^ (2 : ℕ) ∂ν
  let T : X → F := fun x => ∫ y, K (x, y) (f y) ∂ν
  have hH : Measurable H :=
    (hb.mul ((hf.enorm.comp measurable_snd).pow_const 2)).lintegral_prod_right'
  have hT : StronglyMeasurable T := (kernel_apply_stronglyMeasurable hK hf).integral_prod_right'
  have hHle : (∫⁻ x, H x ∂μ) ≤ (B : ℝ≥0∞) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℕ) ∂ν :=
    energy_bound hb hcol hf
  have hfn : (∫⁻ y, ‖f y‖ₑ ^ (2 : ℕ) ∂ν) < ∞ := by
    have hn := hfLp.eLpNorm_lt_top
    rw [lpNorm_two hf.aestronglyMeasurable] at hn
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : 0 < (1 / 2 : ℝ))).mp hn
  have hHt : (∫⁻ x, H x ∂μ) < ∞ := hHle.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hfn)
  have hfinite : ∀ᵐ x ∂μ, H x < ∞ := ae_lt_top hH hHt.ne
  have hrow' : ∀ᵐ x ∂μ, (∫⁻ y, ‖K (x, y) (f y)‖ₑ ∂ν) ≤
      (A : ℝ≥0∞) ^ (1 / 2 : ℝ) * (H x) ^ (1 / 2 : ℝ) := by
    filter_upwards [hrow, hdom] with x hx hd
    exact row_bound ha hb hf hx hd
  have hi : ∀ᵐ x ∂μ, Integrable (fun y => K (x, y) (f y)) ν := by
    filter_upwards [hrow', hfinite] with x hx hxf
    refine ⟨((kernel_apply_stronglyMeasurable hK hf).comp_measurable (show Measurable (fun y : Y => (x, y)) from measurable_prodMk_left)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    exact hx.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.coe_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hxf.ne))
  have hsq : ∀ᵐ x ∂μ, ‖T x‖ₑ ^ (2 : ℕ) ≤ (A : ℝ≥0∞) * H x := by
    filter_upwards [hrow'] with x hx
    have h := (enorm_integral_le_lintegral_enorm (μ := ν) (fun y => K (x, y) (f y))).trans hx
    calc
      _ ≤ ((A : ℝ≥0∞) ^ (1 / 2 : ℝ) * (H x) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) :=
        pow_le_pow_left' h _
      _ = _ := by rw [mul_pow, root_sq, root_sq]
  have hsqall : (∫⁻ x, ‖T x‖ₑ ^ (2 : ℕ) ∂μ) ≤
      ((A : ℝ≥0∞) * (B : ℝ≥0∞)) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℕ) ∂ν := by
    calc
      _ ≤ ∫⁻ x, (A : ℝ≥0∞) * H x ∂μ := lintegral_mono_ae hsq
      _ = (A : ℝ≥0∞) * ∫⁻ x, H x ∂μ := lintegral_const_mul _ hH
      _ ≤ (A : ℝ≥0∞) * ((B : ℝ≥0∞) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℕ) ∂ν) :=
        mul_le_mul_right hHle _
      _ = _ := (mul_assoc _ _ _).symm
  have hnorm : eLpNorm T 2 μ ≤
      ((A : ℝ≥0∞) * (B : ℝ≥0∞)) ^ (1 / 2 : ℝ) * eLpNorm f 2 ν := by
    rw [lpNorm_two hT.aestronglyMeasurable, lpNorm_two hf.aestronglyMeasurable,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    exact ENNReal.rpow_le_rpow hsqall (by norm_num)
  refine ⟨hi, hnorm.trans_lt ?_, hnorm⟩
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)) hfLp.eLpNorm_lt_top

omit [SMulCommClass ℝ 𝕜 F] in
/-- Weighted row and column tests reduce to the factorized form. The weights
are positive and finite almost everywhere, not necessarily integrable. -/
private theorem weighted_memLp {K : X × Y → E →L[𝕜] F} (hK : StronglyMeasurable K)
    {p : X → ℝ≥0∞} {q : Y → ℝ≥0∞} (hp : Measurable p) (hq : Measurable q)
    (hp' : ∀ᵐ x ∂μ, 0 < p x ∧ p x < ∞) (hq' : ∀ᵐ y ∂ν, 0 < q y ∧ q y < ∞)
    {A B : ℝ≥0}
    (hrow : ∀ᵐ x ∂μ, (∫⁻ y, ‖K (x, y)‖ₑ * q y ∂ν) ≤ (A : ℝ≥0∞) * p x)
    (hcol : ∀ᵐ y ∂ν, (∫⁻ x, ‖K (x, y)‖ₑ * p x ∂μ) ≤ (B : ℝ≥0∞) * q y)
    {f : Y → E} (hf : StronglyMeasurable f) (hfLp : MemLp f 2 ν) :
    (∀ᵐ x ∂μ, Integrable (fun y => K (x, y) (f y)) ν) ∧
    MemLp (fun x => ∫ y, K (x, y) (f y) ∂ν) 2 μ ∧
    eLpNorm (fun x => ∫ y, K (x, y) (f y) ∂ν) 2 μ ≤
      ((A : ℝ≥0∞) * (B : ℝ≥0∞)) ^ (1 / 2 : ℝ) * eLpNorm f 2 ν := by
  let a : X × Y → ℝ≥0∞ := fun z => ‖K z‖ₑ * q z.2 / p z.1
  let b : X × Y → ℝ≥0∞ := fun z => ‖K z‖ₑ * p z.1 / q z.2
  have ha : Measurable a := (hK.enorm.mul (hq.comp measurable_snd)).div (hp.comp measurable_fst)
  have hb : Measurable b := (hK.enorm.mul (hp.comp measurable_fst)).div (hq.comp measurable_snd)
  apply factorized_memLp hK ha hb (A := A) (B := B) _ _ _ hf hfLp
  · filter_upwards [hrow, hp'] with x hx hpx
    change (∫⁻ y, ‖K (x, y)‖ₑ * q y / p x ∂ν) ≤ _
    simp_rw [div_eq_mul_inv]
    have hm : Measurable (fun y => ‖K (x, y)‖ₑ * q y) :=
      (hK.enorm.comp measurable_prodMk_left).mul hq
    rw [lintegral_mul_const _ hm]
    apply (ENNReal.mul_inv_le_iff hpx.1.ne' hpx.2.ne).mpr
    exact hx
  · filter_upwards [hcol, hq'] with y hy hqy
    change (∫⁻ x, ‖K (x, y)‖ₑ * p x / q y ∂μ) ≤ _
    simp_rw [div_eq_mul_inv]
    have hm : Measurable (fun x => ‖K (x, y)‖ₑ * p x) :=
      (hK.enorm.comp measurable_prodMk_right).mul hp
    rw [lintegral_mul_const _ hm]
    apply (ENNReal.mul_inv_le_iff hqy.1.ne' hqy.2.ne).mpr
    exact hy
  · filter_upwards [hp'] with x hx
    filter_upwards [hq'] with y hy
    change ‖K (x, y)‖ₑ ≤
      (‖K (x, y)‖ₑ * q y / p x) ^ (1 / 2 : ℝ) *
      (‖K (x, y)‖ₑ * p x / q y) ^ (1 / 2 : ℝ)
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    have hc : (‖K (x, y)‖ₑ * q y / p x) * (‖K (x, y)‖ₑ * p x / q y) =
        ‖K (x, y)‖ₑ ^ (2 : ℕ) := by
      simp only [div_eq_mul_inv, pow_two]
      calc
        _ = (‖K (x, y)‖ₑ * ‖K (x, y)‖ₑ) * (p x * (p x)⁻¹) * (q y * (q y)⁻¹) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel hx.1.ne' hx.2.ne,
          ENNReal.mul_inv_cancel hy.1.ne' hy.2.ne, mul_one, mul_one]
    rw [hc, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num

/-- **Schur's test (weighted, Bochner integral form).** Under the usual
weighted row and column bounds, the actual kernel determines a bounded
linear map on the Mathlib L² spaces, with norm at most `√(A B)`.
The representation holds for every `MemLp` representative, and in particular
the integrals asserted by the formula exist almost everywhere. This allows
distinct measure spaces, including continuous measures and countable counting measures, and
kernels valued in bounded linear maps. -/
private theorem schur_test_strong [CompleteSpace F] (K : X × Y → E →L[𝕜] F) (hK : StronglyMeasurable K)
    (p : X → ℝ≥0∞) (q : Y → ℝ≥0∞) (hp : Measurable p) (hq : Measurable q)
    (hp' : ∀ᵐ x ∂μ, 0 < p x ∧ p x < ∞) (hq' : ∀ᵐ y ∂ν, 0 < q y ∧ q y < ∞)
    (A B : ℝ≥0)
    (hrow : ∀ᵐ x ∂μ, (∫⁻ y, ‖K (x, y)‖ₑ * q y ∂ν) ≤ (A : ℝ≥0∞) * p x)
    (hcol : ∀ᵐ y ∂ν, (∫⁻ x, ‖K (x, y)‖ₑ * p x ∂μ) ≤ (B : ℝ≥0∞) * q y) :
    ∃ T : Lp E 2 ν →L[𝕜] Lp F 2 μ, ‖T‖ ≤ Real.sqrt ((A : ℝ) * (B : ℝ)) ∧
      ∀ (f : Y → E) (hf : MemLp f 2 ν),
        (∀ᵐ x ∂μ, Integrable (fun y => K (x, y) (f y)) ν) ∧
        (fun x => T (hf.toLp f) x) =ᵐ[μ] fun x => ∫ y, K (x, y) (f y) ∂ν := by
  let out (f : Lp E 2 ν) : X → F := fun x => ∫ y, K (x, y) (f y) ∂ν
  have hs (f : Lp E 2 ν) :=
    weighted_memLp hK hp hq hp' hq' hrow hcol (Lp.stronglyMeasurable f) (Lp.memLp f)
  let toLpOutput (f : Lp E 2 ν) : Lp F 2 μ := (hs f).2.1.toLp (out f)
  have hto (f : Lp E 2 ν) : (fun x => toLpOutput f x) =ᵐ[μ] out f := (hs f).2.1.coeFn_toLp
  let L : Lp E 2 ν →ₗ[𝕜] Lp F 2 μ :=
    { toFun := toLpOutput
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hto (f + g), hto f, hto g, Lp.coeFn_add (toLpOutput f) (toLpOutput g),
          (hs f).1, (hs g).1] with x hfg hf hg hadd hi hj
        change toLpOutput (f + g) x = (toLpOutput f + toLpOutput g) x
        rw [hfg, hadd]
        change (∫ y, K (x, y) ((f + g) y) ∂ν) = toLpOutput f x + toLpOutput g x
        rw [hf, hg]
        calc
          _ = ∫ y, K (x, y) (f y) + K (x, y) (g y) ∂ν := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_add f g] with y hy
            rw [hy]
            exact (K (x, y)).map_add _ _
          _ = _ := integral_add hi hj
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hto (c • f), hto f, Lp.coeFn_smul c (toLpOutput f)] with x hcf hf hsc
        change toLpOutput (c • f) x = (c • toLpOutput f) x
        rw [hcf, hsc]
        change (∫ y, K (x, y) ((c • f) y) ∂ν) = c • toLpOutput f x
        rw [hf]
        calc
          _ = ∫ y, c • K (x, y) (f y) ∂ν := by
            apply integral_congr_ae
            filter_upwards [Lp.coeFn_smul c f] with y hy
            rw [hy]
            exact (K (x, y)).map_smul _ _
          _ = _ := integral_smul c _ }
  let C := Real.sqrt ((A : ℝ) * (B : ℝ))
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hL (f : Lp E 2 ν) : ‖L f‖ ≤ C * ‖f‖ := by
    have hn := (hs f).2.2
    change ‖toLpOutput f‖ ≤ C * ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    have hfin : ((A : ℝ≥0∞) * (B : ℝ≥0∞)) ^ (1 / 2 : ℝ) * eLpNorm f 2 ν ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)).ne (Lp.eLpNorm_ne_top f)
    refine (ENNReal.toReal_mono hfin hn).trans_eq ?_
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_mul]
    simp [C, Real.sqrt_eq_rpow]
  let T := L.mkContinuous C hL
  refine ⟨T, L.mkContinuous_norm_le hC hL, ?_⟩
  intro f hf
  have hrep := hf.coeFn_toLp
  have hcongr (x : X) : (fun y => K (x, y) ((hf.toLp f) y)) =ᵐ[ν] fun y => K (x, y) (f y) := by
    filter_upwards [hrep] with y hy
    rw [hy]
  constructor
  · filter_upwards [(hs (hf.toLp f)).1] with x hx
    exact hx.congr (hcongr x)
  · filter_upwards [hto (hf.toLp f)] with x hx
    change toLpOutput (hf.toLp f) x = _
    exact hx.trans (integral_congr_ae (hcongr x))


omit [SFinite μ] [SFinite ν] [SMulCommClass ℝ 𝕜 F] in
/-- A continuous linear map has the actual kernel representation if every
L² representative has integrable kernel sections almost everywhere and
the map is represented by those Bochner integrals. -/
def IsIntegralOperator [CompleteSpace F] (K : X × Y → E →L[𝕜] F)
    (T : Lp E 2 ν →L[𝕜] Lp F 2 μ) : Prop :=
  ∀ (f : Y → E) (hf : MemLp f 2 ν),
    (∀ᵐ x ∂μ, Integrable (fun y => K (x, y) (f y)) ν) ∧
    (fun x => T (hf.toLp f) x) =ᵐ[μ] fun x => ∫ y, K (x, y) (f y) ∂ν

omit [SFinite μ] [SFinite ν] [SMulCommClass ℝ 𝕜 F] in
theorem IsIntegralOperator.integrable_ae [CompleteSpace F] {K : X × Y → E →L[𝕜] F}
    {T : Lp E 2 ν →L[𝕜] Lp F 2 μ} (h : IsIntegralOperator K T) (f : Lp E 2 ν) :
    ∀ᵐ x ∂μ, Integrable (fun y => K (x, y) (f y)) ν :=
  (h f (Lp.memLp f)).1

omit [SFinite μ] [SFinite ν] [SMulCommClass ℝ 𝕜 F] in
theorem IsIntegralOperator.apply_ae [CompleteSpace F] {K : X × Y → E →L[𝕜] F}
    {T : Lp E 2 ν →L[𝕜] Lp F 2 μ} (h : IsIntegralOperator K T) (f : Lp E 2 ν) :
    (fun x => T f x) =ᵐ[μ] fun x => ∫ y, K (x, y) (f y) ∂ν := by
  simpa only [Lp.toLp_coeFn] using (h f (Lp.memLp f)).2

omit [SFinite μ] [SFinite ν] [SMulCommClass ℝ 𝕜 F] in
/-- The kernel representation fixes the operator independently of the
numerical constants and the choice of Schur weights. -/
theorem IsIntegralOperator.unique [CompleteSpace F] {K : X × Y → E →L[𝕜] F}
    {S T : Lp E 2 ν →L[𝕜] Lp F 2 μ}
    (hS : IsIntegralOperator K S) (hT : IsIntegralOperator K T) : S = T := by
  apply ContinuousLinearMap.ext
  intro f
  exact Lp.ext ((hS.apply_ae f).trans (hT.apply_ae f).symm)

/-- The weighted Schur test with kernel and weights specified only up to
almost everywhere equality. The bound and representation hold for the given kernel and weights;
measurable representatives are used only in the proof. The resulting
bounded operator is unique. -/
theorem schur_test_ae [CompleteSpace F] (K : X × Y → E →L[𝕜] F)
    (hK : AEStronglyMeasurable K (μ.prod ν))
    (p : X → ℝ≥0∞) (q : Y → ℝ≥0∞) (hp : AEMeasurable p μ) (hq : AEMeasurable q ν)
    (hp' : ∀ᵐ x ∂μ, 0 < p x ∧ p x < ∞) (hq' : ∀ᵐ y ∂ν, 0 < q y ∧ q y < ∞)
    (A B : ℝ≥0)
    (hrow : ∀ᵐ x ∂μ, (∫⁻ y, ‖K (x, y)‖ₑ * q y ∂ν) ≤ (A : ℝ≥0∞) * p x)
    (hcol : ∀ᵐ y ∂ν, (∫⁻ x, ‖K (x, y)‖ₑ * p x ∂μ) ≤ (B : ℝ≥0∞) * q y) :
    ∃! T : Lp E 2 ν →L[𝕜] Lp F 2 μ,
      ‖T‖ ≤ Real.sqrt ((A : ℝ) * (B : ℝ)) ∧ IsIntegralOperator K T := by
  let K' := hK.mk K
  let p0 := hp.mk p
  let q0 := hq.mk q
  have hpe : p =ᵐ[μ] p0 := hp.ae_eq_mk
  have hqe : q =ᵐ[ν] q0 := hq.ae_eq_mk
  have hp0 : ∀ᵐ x ∂μ, 0 < p0 x ∧ p0 x < ∞ := by
    filter_upwards [hp', hpe] with x hx he
    rwa [← he]
  have hq0 : ∀ᵐ y ∂ν, 0 < q0 y ∧ q0 y < ∞ := by
    filter_upwards [hq', hqe] with y hy he
    rwa [← he]
  have hsame : K =ᵐ[μ.prod ν] K' := hK.ae_eq_mk
  have hx : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, K (x, y) = K' (x, y) :=
    Measure.ae_ae_of_ae_prod hsame
  have hy : ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, K (x, y) = K' (x, y) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae_eq_comp hsame)
  have hrow' : ∀ᵐ x ∂μ, (∫⁻ y, ‖K' (x, y)‖ₑ * q0 y ∂ν) ≤ (A : ℝ≥0∞) * p0 x := by
    filter_upwards [hrow, hx, hpe] with x hr he hpx
    have eq : (∫⁻ y, ‖K' (x, y)‖ₑ * q0 y ∂ν) = ∫⁻ y, ‖K (x, y)‖ₑ * q y ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [he, hqe] with y h hq'
      rw [h, hq']
    rw [eq, ← hpx]
    exact hr
  have hcol' : ∀ᵐ y ∂ν, (∫⁻ x, ‖K' (x, y)‖ₑ * p0 x ∂μ) ≤ (B : ℝ≥0∞) * q0 y := by
    filter_upwards [hcol, hy, hqe] with y hr he hqy
    have eq : (∫⁻ x, ‖K' (x, y)‖ₑ * p0 x ∂μ) = ∫⁻ x, ‖K (x, y)‖ₑ * p x ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [he, hpe] with x h hp'
      rw [h, hp']
    rw [eq, ← hqy]
    exact hr
  obtain ⟨T, hT, hTf⟩ := schur_test_strong K' hK.stronglyMeasurable_mk p0 q0
    hp.measurable_mk hq.measurable_mk hp0 hq0 A B hrow' hcol'
  have hrep : IsIntegralOperator K T := by
    intro f hf
    constructor
    · filter_upwards [(hTf f hf).1, hx] with x hi he
      apply hi.congr
      filter_upwards [he] with y h
      rw [h]
    · filter_upwards [(hTf f hf).2, hx] with x hi he
      refine hi.trans (integral_congr_ae ?_)
      filter_upwards [he] with y h
      rw [h]
  exact ⟨T, ⟨hT, hrep⟩, fun S hS => hS.2.unique hrep⟩

/-- The canonical integral operator given the weighted Schur bounds.
Its integral representation determines it independently of the choices
used in this construction (see `IsIntegralOperator.unique`). -/
def schurOperator [CompleteSpace F] (K : X × Y → E →L[𝕜] F)
    (hK : AEStronglyMeasurable K (μ.prod ν))
    (p : X → ℝ≥0∞) (q : Y → ℝ≥0∞) (hp : AEMeasurable p μ) (hq : AEMeasurable q ν)
    (hp' : ∀ᵐ x ∂μ, 0 < p x ∧ p x < ∞) (hq' : ∀ᵐ y ∂ν, 0 < q y ∧ q y < ∞)
    (A B : ℝ≥0)
    (hrow : ∀ᵐ x ∂μ, (∫⁻ y, ‖K (x, y)‖ₑ * q y ∂ν) ≤ (A : ℝ≥0∞) * p x)
    (hcol : ∀ᵐ y ∂ν, (∫⁻ x, ‖K (x, y)‖ₑ * p x ∂μ) ≤ (B : ℝ≥0∞) * q y) :
    Lp E 2 ν →L[𝕜] Lp F 2 μ :=
  (schur_test_ae K hK p q hp hq hp' hq' A B hrow hcol).exists.choose

theorem schurOperator_spec [CompleteSpace F] (K : X × Y → E →L[𝕜] F)
    (hK : AEStronglyMeasurable K (μ.prod ν))
    (p : X → ℝ≥0∞) (q : Y → ℝ≥0∞) (hp : AEMeasurable p μ) (hq : AEMeasurable q ν)
    (hp' : ∀ᵐ x ∂μ, 0 < p x ∧ p x < ∞) (hq' : ∀ᵐ y ∂ν, 0 < q y ∧ q y < ∞)
    (A B : ℝ≥0)
    (hrow : ∀ᵐ x ∂μ, (∫⁻ y, ‖K (x, y)‖ₑ * q y ∂ν) ≤ (A : ℝ≥0∞) * p x)
    (hcol : ∀ᵐ y ∂ν, (∫⁻ x, ‖K (x, y)‖ₑ * p x ∂μ) ≤ (B : ℝ≥0∞) * q y) :
    ‖schurOperator K hK p q hp hq hp' hq' A B hrow hcol‖ ≤ Real.sqrt ((A : ℝ) * (B : ℝ)) ∧
      IsIntegralOperator K (schurOperator K hK p q hp hq hp' hq' A B hrow hcol) :=
  (schur_test_ae K hK p q hp hq hp' hq' A B hrow hcol).exists.choose_spec

/-- The canonical Schur operator equals every operator with the same actual
kernel representation, in particular one obtained using different Schur
weights or bounds. -/
theorem schurOperator_eq_of_representation [CompleteSpace F] (K : X × Y → E →L[𝕜] F)
    (hK : AEStronglyMeasurable K (μ.prod ν))
    (p : X → ℝ≥0∞) (q : Y → ℝ≥0∞) (hp : AEMeasurable p μ) (hq : AEMeasurable q ν)
    (hp' : ∀ᵐ x ∂μ, 0 < p x ∧ p x < ∞) (hq' : ∀ᵐ y ∂ν, 0 < q y ∧ q y < ∞)
    (A B : ℝ≥0)
    (hrow : ∀ᵐ x ∂μ, (∫⁻ y, ‖K (x, y)‖ₑ * q y ∂ν) ≤ (A : ℝ≥0∞) * p x)
    (hcol : ∀ᵐ y ∂ν, (∫⁻ x, ‖K (x, y)‖ₑ * p x ∂μ) ≤ (B : ℝ≥0∞) * q y)
    {S : Lp E 2 ν →L[𝕜] Lp F 2 μ} (hS : IsIntegralOperator K S) :
    schurOperator K hK p q hp hq hp' hq' A B hrow hcol = S :=
  (schurOperator_spec K hK p q hp hq hp' hq' A B hrow hcol).2.unique hS

/-- Scalar-kernel specialization, also valid for vector-valued input. In
particular, real and complex scalar kernels need no wrapping in operator
spaces by the caller. -/
theorem schur_test_smul [CompleteSpace F] (k : X × Y → 𝕜) (hk : AEStronglyMeasurable k (μ.prod ν))
    (p : X → ℝ≥0∞) (q : Y → ℝ≥0∞) (hp : AEMeasurable p μ) (hq : AEMeasurable q ν)
    (hp' : ∀ᵐ x ∂μ, 0 < p x ∧ p x < ∞) (hq' : ∀ᵐ y ∂ν, 0 < q y ∧ q y < ∞)
    (A B : ℝ≥0)
    (hrow : ∀ᵐ x ∂μ, (∫⁻ y, ‖k (x, y)‖ₑ * q y ∂ν) ≤ (A : ℝ≥0∞) * p x)
    (hcol : ∀ᵐ y ∂ν, (∫⁻ x, ‖k (x, y)‖ₑ * p x ∂μ) ≤ (B : ℝ≥0∞) * q y) :
    ∃! T : Lp F 2 ν →L[𝕜] Lp F 2 μ, ‖T‖ ≤ Real.sqrt ((A : ℝ) * (B : ℝ)) ∧
      IsIntegralOperator (fun z => k z • ContinuousLinearMap.id 𝕜 F) T := by
  let K : X × Y → F →L[𝕜] F := fun z => k z • ContinuousLinearMap.id 𝕜 F
  have hK : AEStronglyMeasurable K (μ.prod ν) := hk.smul_const _
  have hnorm (z : X × Y) : ‖K z‖ₑ ≤ ‖k z‖ₑ := by
    rw [enorm_le_iff_norm_le]
    change ‖k z • ContinuousLinearMap.id 𝕜 F‖ ≤ _
    rw [norm_smul]
    calc
      _ ≤ ‖k z‖ * 1 := by
        gcongr
        exact ContinuousLinearMap.norm_id_le
      _ = _ := mul_one _
  have hr : ∀ᵐ x ∂μ, (∫⁻ y, ‖K (x, y)‖ₑ * q y ∂ν) ≤ (A : ℝ≥0∞) * p x := by
    filter_upwards [hrow] with x hx
    refine le_trans (lintegral_mono (fun y => mul_le_mul_left (hnorm (x, y)) _)) hx
  have hc : ∀ᵐ y ∂ν, (∫⁻ x, ‖K (x, y)‖ₑ * p x ∂μ) ≤ (B : ℝ≥0∞) * q y := by
    filter_upwards [hcol] with y hy
    refine le_trans (lintegral_mono (fun x => mul_le_mul_left (hnorm (x, y)) _)) hy
  exact schur_test_ae K hK p q hp hq hp' hq' A B hr hc

/-- Unweighted scalar-kernel specialization. -/
theorem schur_test_smul_unweighted [CompleteSpace F] (k : X × Y → 𝕜)
    (hk : AEStronglyMeasurable k (μ.prod ν)) (A B : ℝ≥0)
    (hrow : ∀ᵐ x ∂μ, (∫⁻ y, ‖k (x, y)‖ₑ ∂ν) ≤ (A : ℝ≥0∞))
    (hcol : ∀ᵐ y ∂ν, (∫⁻ x, ‖k (x, y)‖ₑ ∂μ) ≤ (B : ℝ≥0∞)) :
    ∃! T : Lp F 2 ν →L[𝕜] Lp F 2 μ, ‖T‖ ≤ Real.sqrt ((A : ℝ) * (B : ℝ)) ∧
      IsIntegralOperator (fun z => k z • ContinuousLinearMap.id 𝕜 F) T := by
  exact schur_test_smul k hk (fun _ => 1) (fun _ => 1) aemeasurable_const aemeasurable_const
    (by simp) (by simp) A B (by simpa using hrow) (by simpa using hcol)

/-- The unweighted test is obtained by taking both Schur weights to be one. -/
theorem schur_test_unweighted [CompleteSpace F] (K : X × Y → E →L[𝕜] F)
    (hK : AEStronglyMeasurable K (μ.prod ν))
    (A B : ℝ≥0)
    (hrow : ∀ᵐ x ∂μ, (∫⁻ y, ‖K (x, y)‖ₑ ∂ν) ≤ (A : ℝ≥0∞))
    (hcol : ∀ᵐ y ∂ν, (∫⁻ x, ‖K (x, y)‖ₑ ∂μ) ≤ (B : ℝ≥0∞)) :
    ∃! T : Lp E 2 ν →L[𝕜] Lp F 2 μ,
      ‖T‖ ≤ Real.sqrt ((A : ℝ) * (B : ℝ)) ∧ IsIntegralOperator K T := by
  exact schur_test_ae K hK (fun _ => 1) (fun _ => 1) aemeasurable_const aemeasurable_const
    (by simp) (by simp) A B (by simpa using hrow) (by simpa using hcol)

end TruthMines.Core.OperatorTheory
end
