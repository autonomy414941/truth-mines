module

public import TruthMines.Results.ZetaMultiplicity.ZeroCounts
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import TruthMines.Core.NumberTheory.Arith.Thesis.Continuation
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.Field
import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticDedekind
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory

/-!
# Completed Dedekind Zeta Function

Functional-equation dual, archimedean Gamma factors, Dirichlet series, strip growth, pole factor, counting integral, and reflection.
-/

@[expose] public noncomputable section
/-!
## Reflection of the absolute value of the completed zeta function

At a complex place the Gaussian with parameter `2π` is self-dual
for the trace pairing with the self-dual measure. At a finite place
one gets a dilation and a nonzero constant. Thus a change to the dual
test multiplies the absolute value by the exponential of a real affine
function of the real part.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT Thesis Place Infinity NumberField
open Filter Set
open scoped FourierTransform ComplexConjugate Topology Classical

namespace TruthMines.ZetaMultiplicity

private lemma gaussian (x : ℂ) :
    2 * 𝓕 (fun z : ℂ => (Real.exp (-(2 * Real.pi) * ‖z‖ ^ 2) : ℂ)) (conj (2 * x)) =
      (Real.exp (-(2 * Real.pi) * ‖x‖ ^ 2) : ℂ) := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hb : 0 < (2 * (Real.pi : ℂ)).re := by simp; positivity
  simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
    Complex.ofReal_pow]
  rw [fourier_gaussian_innerProductSpace hb, Complex.finrank_real_complex, Nat.cast_ofNat,
    div_self (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one, Complex.norm_conj,
    norm_mul, Complex.norm_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc,
    show (2 : ℂ) * (Real.pi / (2 * (Real.pi : ℂ))) = 1 by field_simp, one_mul]
  congr 1
  field_simp

variable {K : Type*} [Field K] [NumberField K]

private lemma self_dual (w : InfinitePlace K) :
    (inf w).fourier ((1 : Hecke K).standard (inf w)) = (1 : Hecke K).standard (inf w) := by
  rcases w.isReal_or_isComplex with hw | hw
  · rw [Hecke.standard_real _ hw, Hecke.parityBit_one,
      fourier_wave_small hw (.inl rfl)]
    simp
  · rw [Hecke.standard_complex _ hw, fourier_complex hw
      (fun z => (Real.exp (-(2 * Real.pi) * ‖z‖ ^ 2) : ℂ))]
    funext x
    rw [map_mul, map_ofNat]
    exact gaussian _

private lemma basic_nonzero (w : FinPlace K) :
    (fin w).fourier (fin w).basic ≠ 0 := by
  intro he
  have hi := fourier_fourier_basic_fin w
  rw [he, Place.fourier_zero] at hi
  have h := congrFun hi (0 : (fin w).Completion)
  simp [basic, indicator] at h

private theorem local_scale (v : Place K) :
    ∃ a b : ℝ, ∀ s : ℂ,
      ‖(1 : Hecke K).localZeta v (hat (1 : Hecke K).standard v) s‖ =
        Real.exp (a * s.re + b) * ‖(1 : Hecke K).localZeta v ((1 : Hecke K).standard v) s‖ := by
  cases v with
  | inf w =>
    refine ⟨0, 0, fun s => ?_⟩
    rw [hat, self_dual]
    simp
  | fin w =>
    obtain ⟨u, c, hc⟩ := exists_fourier_basic_scaled w
    have hc' : c ≠ 0 := by
      intro h
      apply basic_nonzero w
      rw [hc, h]
      ext
      simp
    have hp := (fin w).moduleCharacter_pos (u⁻¹)
    refine ⟨Real.log ((fin w).moduleCharacter ↑(u⁻¹)), Real.log ‖c‖, fun s => ?_⟩
    rw [hat, Hecke.standard, ite_eq_left Hecke.unramified_one, hc,
      Hecke.localZeta_mul, Hecke.localZeta_dilate, norm_mul, norm_mul, Hecke.norm_localTwist,
      Real.rpow_def_of_pos hp, Real.exp_add, Real.exp_log (norm_pos_iff.mpr hc')]
    ring

/-- The completed Dedekind zeta function in Tate's integral normalization. -/
def completedZeta (K : Type*) [Field K] [NumberField K] : ℂ → ℂ :=
  Z (1 : Hecke K).standard 1

/-- Reflection in the left half-plane. The precise real constants
will not be needed. -/
theorem reflection (K : Type*) [Field K] [NumberField K] :
    ∃ a b : ℝ, ∀ s : ℂ, s.re < 0 →
      ‖completedZeta K s‖ = Real.exp (a * (1 - s).re + b) * ‖completedZeta K (1 - s)‖ := by
  let ψ : Hecke K := 1
  choose a b h using (local_scale (K := K))
  have he : ∀ᶠ v in cofinite, hat ψ.standard v = ψ.standard v := by
    filter_upwards [ψ.test_standard.hat.basic, ψ.test_standard.basic] with v hd ho
    exact hd.trans ho.symm
  obtain ⟨S, hS⟩ := outside_finset he
  refine ⟨∑ v ∈ S, a v, ∑ v ∈ S, b v, fun s hs => ?_⟩
  let t := 1 - s
  have ht : 1 < t.re := by simp [t]; linarith
  have hfac : HasProd (fun v => if v ∈ S then Real.exp (a v * t.re + b v) else 1)
      (Real.exp ((∑ v ∈ S, a v) * t.re + ∑ v ∈ S, b v)) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, Real.exp_sum]
    convert! hasProd_prod_of_ne_finset_one
      (s := S) (f := fun v => if v ∈ S then Real.exp (a v * t.re + b v) else 1)
      (fun _ hv => ite_eq_right hv) using 1
    · exact Finset.prod_congr rfl fun v hv => (ite_eq_left hv).symm
    · infer_instance
  rw [completedZeta, (1 : Hecke K).test_standard.Z_fe 1, inv_one]
  refine (HasProd.norm (ψ.test_standard.hat.Z_hasProd ψ ht)).unique ?_
  refine (hfac.mul (HasProd.norm (ψ.test_standard.Z_hasProd ψ ht))).congr_fun ?_
  intro v
  by_cases hv : v ∈ S
  · rw [ite_eq_left hv]
    exact h v t
  · rw [ite_eq_right hv, one_mul, hS v hv]

end TruthMines.ZetaMultiplicity

end

/-!
## Gamma factors at large real part

The leading coefficient of `log Γ(x)` follows from convexity for the
upper bound and integration over a single unit interval for the lower
bound. The same integral controls the modulus in a half-plane.
-/

section

open Filter MeasureTheory Real Set Topology

namespace TruthMines.ZetaMultiplicity

theorem gamma_majorant {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Gamma_eq_integral hs]
  apply (norm_integral_le_integral_norm _).trans_eq
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem log_gamma_upper {x : ℝ} (hx : 1 < x) : log (Gamma x) ≤ scale x := by
  have hp := zero_lt_one.trans hx
  have h := (convexOn_iff_slope_mono_adjacent.mp convexOn_log_Gamma).2
    zero_lt_one (show 0 < x + 1 by linarith) hx (by linarith)
  simp only [Function.comp_apply, Gamma_one, log_one, sub_zero, Gamma_add_one hp.ne',
    log_mul hp.ne' (Gamma_pos_of_pos hp).ne', add_sub_cancel_left, add_sub_cancel_right,
    div_one] at h
  rw [div_le_iff₀ (sub_pos.mpr hx)] at h
  unfold scale
  linarith [log_pos hx]

private lemma gamma_lower {x : ℝ} (hx : 1 < x) :
    exp (-(x + 1)) * x ^ (x - 1) ≤ Gamma x := by
  have hp := zero_lt_one.trans hx
  have sub : Ioc x (x + 1) ⊆ Ioi 0 := fun _ h => hp.trans h.1
  have hi := GammaIntegral_convergent hp
  rw [Gamma_eq_integral hp]
  calc
    _ = ∫ _ in Ioc x (x + 1), exp (-(x + 1)) * x ^ (x - 1) := by
      rw [setIntegral_const, volume_real_Ioc_of_le (by linarith), add_sub_cancel_left, one_smul]
    _ ≤ ∫ t in Ioc x (x + 1), exp (-t) * t ^ (x - 1) := by
      apply setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioc]
                                                        exact ENNReal.ofReal_ne_top))
        (hi.mono_set sub) measurableSet_Ioc
      intro t ht
      exact mul_le_mul (exp_le_exp.mpr (neg_le_neg ht.2))
        (rpow_le_rpow hp.le ht.1.le (sub_nonneg.mpr hx.le)) (by positivity) (exp_pos _).le
    _ ≤ _ := by
      apply setIntegral_mono_set hi _ (Eventually.of_forall sub)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (exp_pos _).le (rpow_nonneg (le_of_lt ht) _)

theorem log_gamma_lower {x : ℝ} (hx : 1 < x) : scale x - x * 3 ≤ log (Gamma x) := by
  have hp := zero_lt_one.trans hx
  have h := Real.log_le_log (by positivity) (gamma_lower hx)
  rw [log_mul (exp_pos _).ne' (rpow_pos_of_pos hp _).ne', log_exp, log_rpow hp] at h
  unfold scale
  linarith [log_le_sub_one_of_pos hp]

theorem gamma_limit : Tendsto (fun x => log (Gamma x) / scale x) atTop (𝓝 1) := by
  have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub (linear_small 3)
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 1] with x hx
    have h := div_le_div_of_nonneg_right (log_gamma_lower hx) (scale_pos hx).le
    rwa [sub_div, div_self (scale_pos hx).ne'] at h
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact (div_le_one (scale_pos hx)).mpr (log_gamma_upper hx)

end TruthMines.ZetaMultiplicity

end

/-!
## Archimedean
-/

section

/-! # Leading coefficient of the archimedean factor -/


open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT NumberField
open Filter Real Topology

namespace TruthMines.ZetaMultiplicity

variable {K : Type*} [Field K] [NumberField K]

private lemma factor (w : InfinitePlace K) :
    ∃ c a : ℝ, ∀ s : ℂ, ‖(1 : Hecke K).gammaFactor w s‖ =
      exp (c + s.re * a) * ‖Complex.Gamma (((w.mult : ℝ) / 2 : ℝ) * s)‖ := by
  rcases w.isReal_or_isComplex with hw | hw
  · refine ⟨0, -log π / 2, fun s => ?_⟩
    rw [Hecke.gammaFactor, ite_eq_left hw, Hecke.parityBit_one, Nat.cast_zero, add_zero,
      Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos pi_pos,
      Complex.div_ofNat_re, Complex.neg_re, Real.rpow_def_of_pos pi_pos,
      show w.mult = 1 from InfinitePlace.mult_isReal ⟨w, hw⟩]
    push_cast
    rw [show log π * (-s.re / 2) = s.re * (-log π / 2) by ring,
      show (1 : ℂ) / 2 * s = s / 2 by ring, zero_add]
  · have hn := InfinitePlace.not_isReal_iff_isComplex.mpr hw
    refine ⟨log (2 * π), -log (2 * π), fun s => ?_⟩
    rw [Hecke.gammaFactor, ite_eq_right hn, Complex.Gammaℂ_def,
      show w.mult = 2 from InfinitePlace.mult_isComplex ⟨w, hw⟩,
      norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg pi_pos.le,
      Complex.norm_ofNat, show (2 : ℂ) * π = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re,
      Real.rpow_def_of_pos (by positivity), Real.exp_add, Real.exp_log (by positivity)]
    norm_num
    rw [mul_comm (log (2 * π)) s.re]
    ring

private lemma factor_majorant (w : InfinitePlace K) {s : ℂ} (hs : 0 < s.re) :
    ‖(1 : Hecke K).gammaFactor w s‖ ≤ ‖(1 : Hecke K).gammaFactor w s.re‖ := by
  obtain ⟨c, a, h⟩ := factor w
  rw [h, h, Complex.ofReal_re, ← Complex.ofReal_mul, Complex.Gamma_ofReal, Complex.norm_real]
  have hw : 0 < (w.mult : ℝ) / 2 := by have := w.mult_pos; positivity
  rw [Real.norm_of_nonneg (Gamma_pos_of_pos (mul_pos hw hs)).le]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  simpa only [Complex.re_ofReal_mul] using
    gamma_majorant (s := (((w.mult : ℝ) / 2 : ℝ) : ℂ) * s)
      (by rw [Complex.re_ofReal_mul]; exact mul_pos hw hs)

private lemma factor_limit (w : InfinitePlace K) :
    Tendsto (fun x : ℝ => log ‖(1 : Hecke K).gammaFactor w x‖ / scale x)
      atTop (𝓝 ((w.mult : ℝ) / 2)) := by
  obtain ⟨c, a, h⟩ := factor w
  have hw : 0 < (w.mult : ℝ) / 2 := by have := w.mult_pos; positivity
  have hl := affine_limit (f := fun x => log (Gamma x)) gamma_limit hw 0
  simp only [one_mul, add_zero] at hl
  have hc := (tendsto_const_nhds (x := c)).div_atTop scale_top
  have ht := (hc.add (linear_small a)).add hl
  rw [add_zero, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hg := Gamma_pos_of_pos (mul_pos hw hx)
  rw [h, Complex.ofReal_re, ← Complex.ofReal_mul, Complex.Gamma_ofReal,
    Complex.norm_real, Real.norm_of_nonneg hg.le, log_mul (exp_pos _).ne' hg.ne',
    log_exp, add_div, add_div]

/-- Product over all infinite places in the normalization of Tate's integral. -/
def arch (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ∏ w, (1 : Hecke K).gammaFactor w s

theorem arch_ne (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 0 < s.re) :
    arch K s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun w _ => Hecke.gammaFactor_ne _ w hs

theorem arch_majorant (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 0 < s.re) :
    ‖arch K s‖ ≤ ‖arch K s.re‖ := by
  rw [arch, arch, norm_prod, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => factor_majorant w hs

theorem arch_limit (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun x : ℝ => log ‖arch K x‖ / scale x)
      atTop (𝓝 ((Module.finrank ℚ K : ℝ) / 2)) := by
  have hl := tendsto_finsetSum Finset.univ fun w _ => factor_limit (K := K) w
  rw [← Finset.sum_div, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [arch, norm_prod, log_prod (fun w _ => norm_ne_zero_iff.mpr
    (Hecke.gammaFactor_ne _ w (by simpa using hx))), Finset.sum_div]

theorem completed_eq (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 0 < s.re) :
    completedZeta K s = arch K s * (1 : Hecke K).L ∅ s := by
  rw [Hecke.L_eq_arch_mul_Z (1 : Hecke K) (Hecke.invArch_ne _ hs), Hecke.invArch, Finset.prod_inv_distrib]
  exact (mul_inv_cancel_left₀ (arch_ne K hs) _).symm

end TruthMines.ZetaMultiplicity

end

/-!
## Series
-/

section

/-! # The completed zeta function to the right of the pole -/


open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT Artin NumberField
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open Filter Real Topology

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K]

private lemma weight_real {x : ℝ} (I : Ideal (𝓞 K)) :
    (Dedekind.weight K x I).re = (I.absNorm : ℝ) ^ (-x) := by
  rw [Dedekind.weight, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
    ← Complex.ofReal_cpow (by positivity), Complex.ofReal_re]

private theorem majorize {s : ℂ} {x : ℝ} (hx : 1 < x) (hs : x ≤ s.re) :
    ‖dedekindZeta K s‖ ≤ ‖dedekindZeta K x‖ := by
  have ht := hx.trans_le hs
  have he := Dedekind.weight_sum K (s := x) (by simpa using hx)
  apply le_trans _ (Complex.re_le_norm _)
  apply (Dedekind.weight_sum K ht).norm_le_of_bounded (Complex.hasSum_re he)
  intro I
  rw [weight_real K, Dedekind.weight, Complex.norm_natCast_cpow_of_re_ne_zero _
    (by rw [Complex.neg_re]; linarith), Complex.neg_re]
  by_cases hn : I.absNorm = 0
  · rw [hn, Nat.cast_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
    (neg_le_neg hs)

private theorem lower {x : ℝ} (hx : 1 < x) : 1 ≤ ‖dedekindZeta K x‖ := by
  have he := Complex.hasSum_re (Dedekind.weight_sum K (s := x) (by simpa using hx))
  apply le_trans _ (Complex.re_le_norm _)
  rw [← he.tsum_eq]
  refine le_trans (b := (Dedekind.weight K x ⊤).re) ?_
    (he.summable.le_tsum ⊤ (fun I _ => ?_))
  · simp [Dedekind.weight]
  · rw [weight_real K]
    positivity

private theorem series_limit : Tendsto (fun x : ℝ => log ‖dedekindZeta K x‖ / scale x)
    atTop (𝓝 0) := by
  have hu := (tendsto_const_nhds (x := log ‖dedekindZeta K (2 : ℝ)‖)).div_atTop scale_top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_nonneg (Real.log_nonneg (lower K hx)) (scale_pos hx).le
  · filter_upwards [eventually_gt_atTop 2] with x hx
    have hg : 1 < x := by linarith
    exact div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans_le (lower K hg))
      (majorize K (by norm_num) (by simpa using hx.le))) (scale_pos hg).le

theorem completed_majorant {s : ℂ} (hs : 1 < s.re) :
    ‖completedZeta K s‖ ≤ ‖completedZeta K s.re‖ := by
  let := Thesis.assemblyStepLTheory.{0}
  have ht := zero_lt_one.trans hs
  rw [completed_eq K ht, completed_eq K (s := s.re) (by simpa),
    trivialL_eq_dedekindZeta K hs, trivialL_eq_dedekindZeta K (s := s.re) (by simpa),
    norm_mul, norm_mul]
  exact mul_le_mul (arch_majorant K ht) (majorize K hs le_rfl) (norm_nonneg _) (norm_nonneg _)

theorem completed_limit :
    Tendsto (fun x : ℝ => log ‖completedZeta K x‖ / scale x) atTop
      (𝓝 ((Module.finrank ℚ K : ℝ) / 2)) := by
  let := Thesis.assemblyStepLTheory.{0}
  have ht := (arch_limit K).add (series_limit K)
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hp : 0 < (x : ℂ).re := zero_lt_one.trans hx
  rw [completed_eq K hp, trivialL_eq_dedekindZeta K (s := x) (by simpa),
    norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (arch_ne K hp))
      (zero_lt_one.trans_le (lower K hx)).ne', add_div]

end TruthMines.ZetaMultiplicity

end

/-!
## Growth
-/

section

/-! # Growth outside a fixed vertical strip -/


open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT Thesis NumberField
open Filter Set Metric Real Topology

namespace TruthMines.ZetaMultiplicity

theorem scale_ge {R : ℝ} (hR : 1 ≤ R) : 6 * R ≤ scale (6 * R) := by
  apply le_mul_of_one_le_right (by linarith)
  rw [le_log_iff_exp_le (by linarith)]
  linarith [exp_one_lt_three]

theorem real_bound {R : ℝ} (hR : 1 ≤ R) {s : ℂ} (hs : s ∈ sphere (-1 : ℂ) (4 * R)) :
    |s.re| ≤ 5 * R := by
  refine (Complex.abs_re_le_norm s).trans ?_
  have h := dist_triangle s (-1) 0
  rw [mem_sphere.mp hs, dist_zero_right, dist_zero_right, norm_neg, norm_one] at h
  linarith

theorem growth_of_bound {f : ℂ → ℂ} (hf : f (-1) ≠ 0) (c : ℝ)
    (h : ∀ R : ℝ, 1 ≤ R → ∀ z ∈ sphere (-1 : ℂ) (4 * R), ‖f z‖ ≤ exp (c * scale (6 * R))) :
    SmallGrowth f := by
  intro ε hε
  have ht := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_id.const_mul_atTop (show (0 : ℝ) < 6 by norm_num))
  have hl : Tendsto (fun R : ℝ => (c * scale (6 * R) - log ‖f (-1)‖) / R ^ 2)
      atTop (𝓝 0) := by
    have hc := (tendsto_const_nhds (x := log ‖f (-1)‖)).div_atTop
      (tendsto_pow_atTop (n := 2) (by decide))
    have hm := (ht.const_mul (36 * c)).sub hc
    rw [mul_zero, sub_zero] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    simp only [Function.comp_apply, id_eq, scale]
    field_simp
    ring
  filter_upwards [eventually_ge_atTop 1, hl.eventually (gt_mem_nhds hε)] with R hR hlim z hz
  have hR' : 0 < R := by linarith
  apply (h R hR z hz).trans
  rw [← Real.exp_log (norm_pos_iff.mpr hf), ← Real.exp_add, Real.exp_le_exp]
  exact sub_le_iff_le_add.mp ((div_lt_iff₀ (by positivity : 0 < R ^ 2)).mp hlim).le

variable (K : Type) [Field K] [NumberField K]

private lemma compact_bound (t : ℝ) : ∃ c : ℝ, ∀ x ∈ Icc 2 t, ‖completedZeta K x‖ ≤ c := by
  have hc : ContinuousOn (fun x : ℝ => ‖completedZeta K x‖) (Icc 2 t) := by
    intro x hx
    have hs : (x : ℂ) ≠ 0 ∧ (x : ℂ) ≠ 1 := by
      have := hx.1
      norm_cast
      constructor <;> linarith
    have h := (1 : Hecke K).test_standard.Z_analytic 1 x (fun _ => hs)
    exact (h.continuousAt.comp Complex.continuous_ofReal.continuousAt).norm.continuousWithinAt
  obtain ⟨c, hc⟩ := isCompact_Icc.bddAbove_image hc
  exact ⟨c, fun x hx => hc ⟨x, hx, rfl⟩⟩

private lemma right_bound :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ R : ℝ, 1 ≤ R → ∀ s : ℂ, 2 ≤ s.re → s.re ≤ 6 * R →
      ‖completedZeta K s‖ ≤ exp (c * scale (6 * R)) := by
  let d : ℝ := (Module.finrank ℚ K : ℝ) / 2 + 1
  obtain ⟨t, ht⟩ := eventually_atTop.1
    ((completed_limit K).eventually (gt_mem_nhds (show (Module.finrank ℚ K : ℝ) / 2 < d by
      dsimp [d]; linarith)))
  obtain ⟨c, hc⟩ := compact_bound K t
  have hd : 0 < d := by unfold d; positivity
  refine ⟨max d c, hd.le.trans (le_max_left ..), fun R hR s hs h₁ => ?_⟩
  apply (completed_majorant K (by linarith : 1 < s.re)).trans
  rcases le_total t s.re with hx | hx
  · have hm := (div_lt_iff₀ (scale_pos (by linarith : 1 < s.re))).mp (ht _ hx)
    apply Real.le_exp_of_log_le
    refine hm.le.trans (mul_le_mul (le_max_left ..) ?_ (scale_pos (by linarith)).le
      (hd.le.trans (le_max_left ..)))
    have hp : 0 < s.re := by linarith
    exact mul_le_mul h₁ (log_le_log hp h₁) (log_nonneg (by linarith)) (by linarith)
  · apply (hc _ ⟨hs, hx⟩).trans
    have hl := scale_ge hR
    have hp : 0 ≤ max d c := hd.le.trans (le_max_left ..)
    exact (le_max_right d c).trans ((le_mul_of_one_le_right hp (by linarith : 1 ≤ scale (6 * R))).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))

theorem outer_bound :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ R : ℝ, 1 ≤ R → ∀ s : ℂ, |s.re| ≤ 5 * R →
      (s.re ≤ -1 ∨ 2 ≤ s.re) → ‖completedZeta K s‖ ≤ exp (c * scale (6 * R)) := by
  obtain ⟨c, hc, h⟩ := right_bound K
  obtain ⟨a, b, hr⟩ := reflection K
  refine ⟨|a| + |b| + c, by positivity, fun R hR s hs h₀ => ?_⟩
  obtain ⟨hl, hu⟩ := abs_le.mp hs
  have hg := scale_ge hR
  have hn : 0 ≤ scale (6 * R) := by linarith
  rcases h₀ with hx | hx
  · have ht : 2 ≤ (1 - s).re := by simp; linarith
    have ht' : (1 - s).re ≤ 6 * R := by simp; linarith
    rw [hr s (by linarith), add_mul, exp_add ((|a| + |b|) * scale (6 * R))]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (h R hR (1 - s) ht ht') (norm_nonneg _) (exp_pos _).le
    rw [add_mul]
    exact add_le_add (mul_le_mul (le_abs_self a) (ht'.trans hg) (by linarith) (abs_nonneg _))
      ((le_abs_self b).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith)))
  · apply (h R hR s hx (by linarith)).trans
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) hn)

end TruthMines.ZetaMultiplicity

end

/-!
## An auxiliary factor for the poles at zero and one

Using an idele of module `exp 1` makes this factor independent of the
number field. Its zeros lie on the two edges of the strip. Applying the
same counting theorem with degree zero makes their total negligible.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT Thesis Idele NumberField
open Filter Real Topology

namespace TruthMines.ZetaMultiplicity

/-- The factor arising from two differences in the Tate integral. -/
def poleFactor (s : ℂ) : ℂ := (1 - Complex.exp (-s)) * (1 - Complex.exp (-(s - 1)))

variable {K : Type*} [Field K] [NumberField K]

theorem denom_eq {a : Idele K} (ha : moduleCharacter a = Real.exp 1) :
    Tate.denom (1 : Hecke K) a = poleFactor := by
  have he (s : ℂ) : Tate.delta (1 : Hecke K) a s = 1 - Complex.exp (-s) := by
    simp only [Tate.delta, Hecke.zetaTwist_apply, Hecke.one_apply,
      Complex.cpow_def_of_ne_zero (show (moduleCharacter a⁻¹ : ℂ) ≠ 0 by
        exact_mod_cast (moduleCharacter_pos _).ne'),
      ← Complex.ofReal_log (moduleCharacter_pos _).le]
    change 1 - (1 : ℂ) * _ = _
    rw [one_mul, map_inv, ha, Real.log_inv, Real.log_exp]
    simp
  funext s
  rw [Tate.denom, poleFactor, he, he]

theorem poleFactor_analytic (s : ℂ) : AnalyticAt ℂ poleFactor s := by
  unfold poleFactor
  fun_prop

private lemma exp_ne {z : ℂ} (hz : z.re ≠ 0) : 1 - Complex.exp (-z) ≠ 0 := by
  intro he
  have hn := congrArg (fun w : ℂ => ‖w‖) (sub_eq_zero.mp he)
  simp [Complex.norm_exp] at hn
  rw [← Real.exp_zero, Real.exp_injective.eq_iff] at hn
  exact hz (neg_eq_zero.mp hn.symm)

theorem poleFactor_ne {s : ℂ} (h₀ : s.re ≠ 0) (h₁ : s.re ≠ 1) : poleFactor s ≠ 0 :=
  mul_ne_zero (exp_ne h₀) (exp_ne (by simp [sub_eq_zero, h₁]))

theorem poleFactor_bound {R : ℝ} (hR : 1 ≤ R) {s : ℂ} (hs : |s.re| ≤ 5 * R) :
    ‖poleFactor s‖ ≤ exp (4 * scale (6 * R)) := by
  have hg := scale_ge hR
  have hn : 1 ≤ scale (6 * R) := by linarith
  have h (z : ℂ) (hz : -z.re ≤ 6 * R) :
      ‖1 - Complex.exp (-z)‖ ≤ exp (2 * scale (6 * R)) := by
    apply (norm_sub_le ..).trans
    rw [norm_one, Complex.norm_exp, Complex.neg_re, two_mul, exp_add]
    have he := add_one_le_exp (scale (6 * R))
    have ht := exp_le_exp.mpr (hz.trans hg)
    nlinarith
  have hl := (abs_le.mp hs).1
  rw [poleFactor, norm_mul, show 4 * scale (6 * R) = 2 * scale (6 * R) + 2 * scale (6 * R)
    by ring, exp_add]
  exact mul_le_mul (h s (by linarith)) (h (s - 1) (by simp; linarith)) (norm_nonneg _) (exp_pos _).le

theorem poleFactor_limit :
    Tendsto (fun x : ℝ => log ‖poleFactor x‖ / scale x) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Complex.exp (-(x : ℂ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_zero]
      using (Complex.continuous_ofReal.tendsto 0).comp
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot (G := ℝ)))
  have ht := h.comp (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
  have he : Tendsto (fun x : ℝ => poleFactor x) atTop (𝓝 1) := by
    simpa only [Function.comp_def, id_eq, Complex.ofReal_add, Complex.ofReal_neg,
      Complex.ofReal_one, sub_zero, one_mul, poleFactor, sub_eq_add_neg, neg_zero, add_zero]
      using ((tendsto_const_nhds (x := (1 : ℂ))).sub h).mul
        ((tendsto_const_nhds (x := (1 : ℂ))).sub ht)
  exact (he.norm.log (by simp)).div_atTop scale_top

theorem poleFactor_strip : StripFunction poleFactor 0 where
  analytic := poleFactor_analytic
  base := poleFactor_ne (by simp) (by norm_num)
  growth := growth_of_bound (poleFactor_ne (by simp) (by norm_num)) 4 fun _ hR _ hz =>
    poleFactor_bound hR (real_bound hR hz)
  strip s he := by
    by_contra ht
    exact poleFactor_ne (by intro h; exact ht ⟨h.ge, h.le.trans zero_le_one⟩)
      (by intro h; exact ht ⟨zero_le_one.trans h.ge, h.le⟩) he
  nonneg := le_rfl
  rate := by rw [zero_div]; exact poleFactor_limit

end TruthMines.ZetaMultiplicity

end

/-!
## An entire integral for counting Dedekind zeta zeros

Taking two differences in the Tate integral makes its integrand integrable
on every vertical line. In a bounded range of real parts two fixed
integrable functions suffice to dominate it.
-/

section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT Thesis Idele NumberField
open Filter Set MeasureTheory Topology

namespace TruthMines.ZetaMultiplicity

variable (K : Type*) [Field K] [NumberField K]

def zetaShift : Idele K := (Tate.exists_exp (1 : Hecke K) 1).choose

def centeredTest : Idele K → ℂ :=
  Tate.centered (thetaStar (1 : Hecke K).standard) (zetaShift K)

/-- The entire function given by the centered zeta integral. -/
def centeredZeta : ℂ → ℂ := Tate.zeta (centeredTest K) 1

theorem centered_analytic (s : ℂ) : AnalyticAt ℂ (centeredZeta K) s :=
  (1 : Hecke K).test_standard.zetaPair.center_analytic 1 (zetaShift K) s

theorem centered_eventually (s : ℂ) :
    centeredZeta K =ᶠ[𝓝[≠] s] poleFactor * completedZeta K := by
  refine mero_eq (x := 2) (fun z _ => (centered_analytic K z).meromorphicAt)
    ((show MeromorphicOn poleFactor univ from
      fun z _ => (poleFactor_analytic z).meromorphicAt).mul (Z_nf _ _).meromorphicOn) ?_ s
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Complex.continuous_re.continuousAt.eventually
    (lt_mem_nhds (show 1 < (2 : ℂ).re by norm_num)))] with t ht
  have he : Tate.denom (1 : Hecke K) (zetaShift K) = poleFactor :=
    denom_eq (Tate.exists_exp (1 : Hecke K) 1).choose_spec.1
  let p := (1 : Hecke K).test_standard.zetaPair
  rw [Pi.mul_apply, ← he]
  exact (p.left.zeta_centered 1 (zetaShift K) ht).trans (congrArg (_ * ·) (p.completed_eq 1 ht).symm)

theorem completed_analytic {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    AnalyticAt ℂ (completedZeta K) s :=
  (1 : Hecke K).test_standard.Z_analytic 1 s fun _ => ⟨h₀, h₁⟩

theorem centered_eq {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    centeredZeta K s = poleFactor s * completedZeta K s :=
  mero_eval (centered_analytic K s).meromorphicNFAt
    ((poleFactor_analytic s).mul (completed_analytic K h₀ h₁)).meromorphicNFAt
    (centered_eventually K s)

private lemma twist_integrable (s : ℂ) :
    Integrable (Tate.twist (centeredTest K) 1 s) (classSlice K) := by
  let p := (1 : Hecke K).test_standard.zetaPair
  obtain ⟨_, _, hp⟩ := p.pair
  exact (hp.centered _).center_integrable 1 (p.left.centered _) (p.right.centered _) _

theorem inner_bound :
    ∃ c : ℝ, ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → ‖centeredZeta K s‖ ≤ c := by
  have h := (twist_integrable K 2).norm.add (twist_integrable K (-1)).norm
  refine ⟨_, fun s hl hu => norm_integral_le_of_norm_le h (.of_forall fun t => ?_)⟩
  simp only [Tate.twist, Pi.add_apply, norm_mul, Hecke.norm_zetaTwist, Complex.neg_re,
    Complex.one_re, ← mul_add]
  have ht := moduleCharacter_pos t
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rcases le_total 1 (moduleCharacter t) with h | h
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le h hu) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_ge ht h hl)

end TruthMines.ZetaMultiplicity

end

/-!
## Entire
-/

section

/-! # The entire function attached to a number field -/


open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT Thesis NumberField
open Filter Set Real Topology

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K]

theorem completed_right_ne {s : ℂ} (h : 1 < s.re) : completedZeta K s ≠ 0 := by
  have hp := zero_lt_one.trans h
  rw [completed_eq K hp]
  exact mul_ne_zero (arch_ne K hp) (Hecke.L_ne_proof _ _ _ h)

theorem completed_left_ne {s : ℂ} (h : s.re < 0) : completedZeta K s ≠ 0 := by
  obtain ⟨a, b, hr⟩ := reflection K
  rw [← norm_ne_zero_iff, hr s h]
  exact mul_ne_zero (exp_pos _).ne' (norm_ne_zero_iff.mpr (completed_right_ne K (by simp; linarith)))

theorem centered_ne {s : ℂ} (h : s.re < 0 ∨ 1 < s.re) : centeredZeta K s ≠ 0 := by
  have h₀ : s.re ≠ 0 := by rcases h with h | h <;> linarith
  have h₁ : s.re ≠ 1 := by rcases h with h | h <;> linarith
  rw [centered_eq K (by intro he; simp [he] at h₀) (by intro he; simp [he] at h₁)]
  exact mul_ne_zero (poleFactor_ne h₀ h₁) (h.elim (completed_left_ne K) (completed_right_ne K))

private lemma growth : SmallGrowth (centeredZeta K) := by
  obtain ⟨c, hc, h⟩ := outer_bound K
  obtain ⟨d, hi⟩ := inner_bound K
  apply growth_of_bound (centered_ne K (.inl (by simp))) (|d| + (4 + c))
  intro R hR z hz
  have hn := real_bound hR hz
  have hp : 1 ≤ scale (6 * R) := by linarith [scale_ge hR]
  by_cases ho : z.re ≤ -1 ∨ 2 ≤ z.re
  · have h₀ : z ≠ 0 := by intro he; norm_num [he] at ho
    have h₁ : z ≠ 1 := by intro he; norm_num [he] at ho
    rw [centered_eq K h₀ h₁, norm_mul]
    apply (mul_le_mul (poleFactor_bound hR hn) (h R hR z hn ho) (norm_nonneg _) (exp_pos _).le).trans
    rw [← exp_add, ← add_mul, exp_le_exp]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (by linarith)
  · push Not at ho
    refine (hi z ho.1.le ho.2.le).trans ((le_abs_self d).trans ?_)
    apply (le_mul_of_one_le_right (abs_nonneg d) hp).trans
    apply le_trans _ (add_one_le_exp _)
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by linarith)) zero_le_one

private lemma rate :
    Tendsto (fun x : ℝ => log ‖centeredZeta K x‖ / scale x) atTop
      (𝓝 ((Module.finrank ℚ K : ℝ) / 2)) := by
  have ht := poleFactor_limit.add (completed_limit K)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hs : 1 < (x : ℂ).re := hx
  have hp := zero_lt_one.trans hx
  rw [centered_eq K (by exact_mod_cast hp.ne') (by exact_mod_cast hx.ne'), norm_mul,
    log_mul (norm_ne_zero_iff.mpr (poleFactor_ne hp.ne' hx.ne'))
      (norm_ne_zero_iff.mpr (completed_right_ne K hs)), add_div]

theorem centered_strip : StripFunction (centeredZeta K) (Module.finrank ℚ K : ℝ) where
  analytic := centered_analytic K
  base := centered_ne K (.inl (by simp))
  growth := growth K
  strip _ hz := by
    exact ⟨le_of_not_gt fun h => centered_ne K (.inl h) hz,
      le_of_not_gt fun h => centered_ne K (.inr h) hz⟩
  nonneg := by positivity
  rate := rate K

end TruthMines.ZetaMultiplicity

end

/-!
## Reflection
-/

section

/-! # Extending the reflection formula up to the edge of the strip -/


open Filter Topology

namespace TruthMines.ZetaMultiplicity

theorem reflection_edge (K : Type) [Field K] [NumberField K]
    {s : ℂ} (hs : s.re = 0) (hn : s ≠ 0) (hp : completedZeta K (1 - s) ≠ 0) :
    completedZeta K s ≠ 0 := by
  obtain ⟨a, b, hr⟩ := reflection K
  have ht : Tendsto (fun t : ℝ => s - t) (𝓝[>] 0) (𝓝 s) := by
    simpa using tendsto_const_nhds (x := s) |>.sub
      (Complex.continuous_ofReal.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hu := tendsto_const_nhds (x := (1 : ℂ)) |>.sub ht
  have hl := ((completed_analytic K hn (by intro h; simp [h] at hs)).continuousAt.tendsto.comp ht).norm
  have ht' := (completed_analytic K (s := 1 - s) (by intro h; simp [sub_eq_zero.mp h |>.symm] at hs)
    (by simpa using hn)).continuousAt.tendsto.comp hu
  have hv := ((((Complex.continuous_re.tendsto _).comp hu).const_mul a).add_const b).rexp.mul ht'.norm
  have he : ‖completedZeta K s‖ = Real.exp (a * (1 - s).re + b) * ‖completedZeta K (1 - s)‖ := by
    apply tendsto_nhds_unique hl (hv.congr' _)
    filter_upwards [self_mem_nhdsWithin] with t ht0
    exact (hr _ (by simp [hs, show 0 < t from ht0])).symm
  rw [← norm_ne_zero_iff, he]
  exact mul_ne_zero (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hp)

end TruthMines.ZetaMultiplicity

end
