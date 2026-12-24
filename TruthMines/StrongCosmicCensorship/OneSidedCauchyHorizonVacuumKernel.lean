module

public import TruthMines.StrongCosmicCensorship.PolarizedSzekeresVacuum

/-!
# Analytic Kernel, Pure-Vacuum Verification, Non-Special Holonomy, and `W^{1,1}` Reflection Extension for the Redshift Szekeres Witness

Analytic foundation for `TruthMines.StrongCosmicCensorship.OneSidedCauchyHorizonVacuum`:
1. Regularized `c = t⁶` (`w(c) = c^{-1/6}`) Euler–Poisson–Darboux integral family
   `epdRedshiftInt a b u v = ∫_{t ∈ (0, 1)} 6 t⁴ (3 + u - t⁶)^a (t⁶ - v)^b dt` on
   `epdDomain2 = (-1, +∞)_u × (-3/2, 0)_v`, joint `C^∞` smoothness, exact EPD wave identity for
   area factor `3 + u - v`, and sharp `(-v)^{-2/3}`, `(-v)^{-5/3}`, `(-v)^{-8/3}` horizon rates.
2. Smoothness and exact partials of `etaRedshiftSzek`, exact 4D pure Einstein vacuum
   (`redshiftSzekeresVacuumMetric4_isVacuum`), and non-special Lorentz holonomy at
   `szekeresRefPoint4 = (0, -1/2, 0, 0)` (`redshiftSzekeresVacuum_riemannBivector_ker_trivial`,
   `redshiftSzekeresVacuum_no_curvatureKernel_tangent`).
3. Regular horizon-crossing coordinate `v_optRedshift : [-1, 0] → [-1, 0]`
   (`v_optRedshift'(v) = exp(2 η(0, v)) / V_rawRedshift`), global two-sided Laplace sandwich
   `c_lo * V_raw * (-v_opt v) ≤ (-v)^{4/3} * g0(v) ≤ c_hi * V_raw * (-v_opt v)`, and endpoint
   `s = 1` (`C⁰ ∩ W^{1,1}_{loc}`) even-reflection extension
   (`isFutureC0W1pLocExtendible4_redshiftSzekeresVacuum_one`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.StrongCosmicCensorship

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldCurvature
open TruthMines.BlackHoleUniqueness.ManifoldVacuum

local notation "I₄" => 𝓘(ℝ, Vec4)

/-- Small amplitude `a₀ = 1 / 1000` for the redshift Szekeres pure-vacuum witness. -/
def aRedshiftSzek : ℝ := (1 / 1000 : ℝ)

/-- Polynomial-regularized `c = t⁶` (`w(c) = c^{-1/6}`) Euler–Poisson–Darboux integral
`∫_{t ∈ (0, 1)} 6 t⁴ (3 + u - t⁶)^a (t⁶ - v)^b dt` on `(-1, +∞)_u × (-3/2, 0)_v`. -/
def epdRedshiftInt (a b u v : ℝ) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, 6 * t ^ 4 * (3 + u - t ^ 6) ^ a * (t ^ 6 - v) ^ b

/-- Polarized transverse shear scalar `ψ(u, v)` of the redshift Szekeres pure-vacuum witness. -/
def psiRedshiftSzek (u v : ℝ) : ℝ :=
  aRedshiftSzek * epdRedshiftInt (-1 / 2 : ℝ) (-1 / 2 : ℝ) u v

/-- Exact `u`-derivative `∂_u ψ(u, v) = -(a₀ / 2) epdRedshiftInt (-3/2) (-1/2) u v`. -/
def dpsiRedshiftSzek_u (u v : ℝ) : ℝ :=
  -(aRedshiftSzek / 2) * epdRedshiftInt (-3 / 2 : ℝ) (-1 / 2 : ℝ) u v

/-- Exact `v`-derivative `∂_v ψ(u, v) = (a₀ / 2) epdRedshiftInt (-1/2) (-3/2) u v`. -/
def dpsiRedshiftSzek_v (u v : ℝ) : ℝ :=
  (aRedshiftSzek / 2) * epdRedshiftInt (-1 / 2 : ℝ) (-3 / 2 : ℝ) u v

/-- Second `u`-derivative `∂_u² ψ(u, v)`. -/
def d2psiRedshiftSzek_uu (u v : ℝ) : ℝ :=
  (3 * aRedshiftSzek / 4) * epdRedshiftInt (-5 / 2 : ℝ) (-1 / 2 : ℝ) u v

/-- Mixed `u,v`-derivative `∂_u ∂_v ψ(u, v)`. -/
def d2psiRedshiftSzek_uv (u v : ℝ) : ℝ :=
  -(aRedshiftSzek / 4) * epdRedshiftInt (-3 / 2 : ℝ) (-3 / 2 : ℝ) u v

/-- Second `v`-derivative `∂_v² ψ(u, v)`. -/
def d2psiRedshiftSzek_vv (u v : ℝ) : ℝ :=
  (3 * aRedshiftSzek / 4) * epdRedshiftInt (-1 / 2 : ℝ) (-5 / 2 : ℝ) u v

/-- Third `v`-derivative `∂_v³ ψ(u, v)`. -/
def d3psiRedshiftSzek_vvv (u v : ℝ) : ℝ :=
  (15 * aRedshiftSzek / 8) * epdRedshiftInt (-1 / 2 : ℝ) (-7 / 2 : ℝ) u v

/-- Vacuum lapse exponent `η(u, v)` satisfying
`∂_u η = -1 / (4(3 + u - v)) + (3 + u - v)(∂_u ψ)²` and
`∂_v η = +1 / (4(3 + u - v)) - (3 + u - v)(∂_v ψ)²` on `(-1, +∞)_u × (-1, 0)_v`:
integrated along `(0, -1/2) → (0, v) → (u, v)` so `η` is manifestly `C^∞` on
`(-1, +∞)_u × (-1, 0)_v`. -/
def etaRedshiftSzek (u v : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * Real.log (3 + u - v) +
    (∫ s in (-1 / 2 : ℝ)..v, -((3 - s) * (dpsiRedshiftSzek_v 0 s) ^ 2)) +
    (∫ t in (0 : ℝ)..u, (3 + t - v) * (dpsiRedshiftSzek_u t v) ^ 2)

/-! ## Section 1: Parametric Differentiation, Wave Equation, and Horizon Rates of `epdRedshiftInt` -/

private lemma isFiniteMeasure_Ioo01_red :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  ⟨lt_of_le_of_lt
    ((volume.restrict_apply_univ _).trans_le (measure_mono Set.Ioo_subset_Icc_self))
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).measure_lt_top⟩

private lemma rpow_le_const_on_Icc_red (a : ℝ) {m M x : ℝ} (hm : 0 < m)
    (hx : x ∈ Set.Icc m M) :
    |x ^ a| ≤ max (m ^ a) (M ^ a) := by
  have hx_pos : 0 < x := lt_of_lt_of_le hm hx.1
  rw [abs_of_pos (Real.rpow_pos_of_pos hx_pos a)]
  by_cases ha : 0 ≤ a
  · exact (Real.rpow_le_rpow hx_pos.le hx.2 ha).trans (le_max_right _ _)
  · push Not at ha
    exact (rpow_anti_of_nonpos hm hx.1 ha.le).trans (le_max_left _ _)

private lemma t6_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    t ^ 6 ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨pow_pos ht.1 6, pow_lt_one₀ ht.1.le ht.2 (by decide)⟩

private lemma six_t4_abs_le {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    |6 * t ^ 4| ≤ 6 := by
  have ht_pos : 0 < t := ht.1
  rw [abs_of_pos (by positivity)]
  have h1 : t ^ 4 ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
  linarith

/-- Fréchet differentiability of `epdRedshiftInt a b` on `epdDomain2`. -/
lemma hasFDerivAt_epdRedshiftInt (a b : ℝ) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ epdDomain2) :
    HasFDerivAt (fun p : ℝ × ℝ => epdRedshiftInt a b p.1 p.2)
      ((a * epdRedshiftInt (a - 1) b p₀.1 p₀.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-b * epdRedshiftInt a (b - 1) p₀.1 p₀.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
  let _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01_red
  rcases p₀ with ⟨u₀, v₀⟩
  rcases hp₀ with ⟨hu₀, hv₀⟩
  change -1 < u₀ at hu₀
  change v₀ ∈ Set.Ioo (-3 / 2 : ℝ) 0 at hv₀
  let δ : ℝ := min ((u₀ - (-1)) / 2) (min ((v₀ - (-3 / 2)) / 2) ((-v₀) / 2))
  have hδ_pos : 0 < δ :=
    lt_min (by linarith) (lt_min (by linarith [hv₀.1]) (by linarith [hv₀.2]))
  let S : Set (ℝ × ℝ) := Set.Icc (u₀ - δ) (u₀ + δ) ×ˢ Set.Icc (v₀ - δ) (v₀ + δ)
  have hS_nhds : S ∈ 𝓝 (u₀, v₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Icc_mem_nhds (by linarith) (by linarith))
      (Icc_mem_nhds (by linarith) (by linarith))
  have hU_bds : ∀ p ∈ S, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      3 + p.1 - t ^ 6 ∈ Set.Icc (1 : ℝ) (3 + u₀ + δ) := by
    intro p hp t ht
    have ht6 := t6_mem_Ioo ht
    have h1 : u₀ - (-1) ≥ 2 * δ := by
      have : δ ≤ (u₀ - (-1)) / 2 := min_le_left _ _; linarith
    exact ⟨by linarith [hp.1.1, ht6.2], by linarith [hp.1.2, ht6.1]⟩
  have hV_bds : ∀ p ∈ S, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      t ^ 6 - p.2 ∈ Set.Icc δ (3 + δ) := by
    intro p hp t ht
    have ht6 := t6_mem_Ioo ht
    have h1 : -v₀ ≥ 2 * δ := by
      have : δ ≤ (-v₀) / 2 := (min_le_right _ _).trans (min_le_right _ _); linarith
    have h2 : v₀ - (-3 / 2) ≥ 2 * δ := by
      have : δ ≤ (v₀ - (-3 / 2)) / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith
    exact ⟨by linarith [hp.2.2, ht6.1], by linarith [hp.2.1, ht6.2, hδ_pos]⟩
  let C_U0 : ℝ := max ((1 : ℝ) ^ a) ((3 + u₀ + δ) ^ a)
  let C_U1 : ℝ := max ((1 : ℝ) ^ (a - 1)) ((3 + u₀ + δ) ^ (a - 1))
  let C_V0 : ℝ := max (δ ^ b) ((3 + δ) ^ b)
  let C_V1 : ℝ := max (δ ^ (b - 1)) ((3 + δ) ^ (b - 1))
  have hw_meas : Measurable (fun t : ℝ => 6 * t ^ 4) := measurable_const.mul (measurable_id.pow_const 4)
  have hmeas_ab : ∀ (a' b' : ℝ) (p : ℝ × ℝ),
      Measurable (fun t : ℝ => 6 * t ^ 4 * (3 + p.1 - t ^ 6) ^ a' * (t ^ 6 - p.2) ^ b') :=
    fun a' b' p => (hw_meas.mul ((measurable_const.sub (measurable_id.pow_const 6)).pow_const a')).mul
      (((measurable_id.pow_const 6).sub measurable_const).pow_const b')
  let F : ℝ × ℝ → ℝ → ℝ := fun p t => 6 * t ^ 4 * (3 + p.1 - t ^ 6) ^ a * (t ^ 6 - p.2) ^ b
  let F' : ℝ × ℝ → ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p t =>
    (a * (6 * t ^ 4 * (3 + p.1 - t ^ 6) ^ (a - 1) * (t ^ 6 - p.2) ^ b)) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-b * (6 * t ^ 4 * (3 + p.1 - t ^ 6) ^ a * (t ^ 6 - p.2) ^ (b - 1))) •
        ContinuousLinearMap.snd ℝ ℝ ℝ
  let M_bnd : ℝ := |a| * (6 * C_U1 * C_V0) * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
    |b| * (6 * C_U0 * C_V1) * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
  have hp₀_S : (u₀, v₀) ∈ S := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (F := F) (F' := F') (x₀ := (u₀, v₀)) (s := S) (bound := fun _ => M_bnd)
    hS_nhds
    (Filter.Eventually.of_forall fun p => (hmeas_ab a b p).aestronglyMeasurable)
    ?_ ?_ ?_ (integrable_const M_bnd) ?_
  · have hint1 : IntegrableOn (fun t => 6 * t ^ 4 * (3 + u₀ - t ^ 6) ^ (a - 1) * (t ^ 6 - v₀) ^ b)
        (Set.Ioo 0 1) volume := by
      refine (integrable_const (6 * C_U1 * C_V0)).mono' (hmeas_ab (a - 1) b (u₀, v₀)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 := six_t4_abs_le ht
      have h2 := rpow_le_const_on_Icc_red (a - 1) zero_lt_one (hU_bds (u₀, v₀) hp₀_S t ht)
      have h3 := rpow_le_const_on_Icc_red b hδ_pos (hV_bds (u₀, v₀) hp₀_S t ht)
      exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num))
        h3 (abs_nonneg _) (mul_nonneg (by norm_num) (le_trans (abs_nonneg _) h2))
    have hint2 : IntegrableOn (fun t => 6 * t ^ 4 * (3 + u₀ - t ^ 6) ^ a * (t ^ 6 - v₀) ^ (b - 1))
        (Set.Ioo 0 1) volume := by
      refine (integrable_const (6 * C_U0 * C_V1)).mono' (hmeas_ab a (b - 1) (u₀, v₀)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 := six_t4_abs_le ht
      have h2 := rpow_le_const_on_Icc_red a zero_lt_one (hU_bds (u₀, v₀) hp₀_S t ht)
      have h3 := rpow_le_const_on_Icc_red (b - 1) hδ_pos (hV_bds (u₀, v₀) hp₀_S t ht)
      exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num))
        h3 (abs_nonneg _) (mul_nonneg (by norm_num) (le_trans (abs_nonneg _) h2))
    have heval : (∫ t in Set.Ioo (0 : ℝ) 1, F' (u₀, v₀) t) =
        (a * epdRedshiftInt (a - 1) b u₀ v₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-b * epdRedshiftInt a (b - 1) u₀ v₀) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      dsimp only [F', epdRedshiftInt]
      rw [integral_add ((hint1.const_mul a).smul_const _) ((hint2.const_mul (-b)).smul_const _),
        integral_smul_const, integral_smul_const, integral_const_mul, integral_const_mul]
    rwa [heval] at hmain
  · refine (integrable_const (6 * C_U0 * C_V0)).mono' (hmeas_ab a b (u₀, v₀)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 := six_t4_abs_le ht
    have h2 := rpow_le_const_on_Icc_red a zero_lt_one (hU_bds (u₀, v₀) hp₀_S t ht)
    have h3 := rpow_le_const_on_Icc_red b hδ_pos (hV_bds (u₀, v₀) hp₀_S t ht)
    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num))
      h3 (abs_nonneg _) (mul_nonneg (by norm_num) (le_trans (abs_nonneg _) h2))
  · exact ((((hmeas_ab (a - 1) b (u₀, v₀)).const_mul a).smul_const _).add
      (((hmeas_ab a (b - 1) (u₀, v₀)).const_mul (-b)).smul_const _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht p hp
    dsimp only [F', M_bnd]
    have h1 := six_t4_abs_le ht
    have hU0 := rpow_le_const_on_Icc_red a zero_lt_one (hU_bds p hp t ht)
    have hU1 := rpow_le_const_on_Icc_red (a - 1) zero_lt_one (hU_bds p hp t ht)
    have hV0 := rpow_le_const_on_Icc_red b hδ_pos (hV_bds p hp t ht)
    have hV1 := rpow_le_const_on_Icc_red (b - 1) hδ_pos (hV_bds p hp t ht)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul h1 hU1 (abs_nonneg _) (by norm_num)) hV0 (abs_nonneg _)
            (mul_nonneg (by norm_num) (le_trans (abs_nonneg _) hU1))) (abs_nonneg a))
        (norm_nonneg _)
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul h1 hU0 (abs_nonneg _) (by norm_num)) hV1 (abs_nonneg _)
            (mul_nonneg (by norm_num) (le_trans (abs_nonneg _) hU0))) (abs_nonneg b))
        (norm_nonneg _)
  · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht p hp
    dsimp only [F, F']
    have hU_pos : 0 < 3 + p.1 - t ^ 6 := lt_of_lt_of_le zero_lt_one (hU_bds p hp t ht).1
    have hV_pos : 0 < t ^ 6 - p.2 := lt_of_lt_of_le hδ_pos (hV_bds p hp t ht).1
    have hd_u : HasFDerivAt (fun q : ℝ × ℝ => (3 + q.1 - t ^ 6) ^ a)
        ((a * (3 + p.1 - t ^ 6) ^ (a - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      have hlin0 := (((hasFDerivAt_const (3 : ℝ) p).add
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p))).sub (hasFDerivAt_const (t ^ 6) p))
      change HasFDerivAt (fun q : ℝ × ℝ => 3 + q.1 - t ^ 6) _ p at hlin0
      have hlin : HasFDerivAt (fun q : ℝ × ℝ => 3 + q.1 - t ^ 6)
          (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        hlin0.congr_fderiv (by apply ContinuousLinearMap.ext; rintro ⟨du, dv⟩; simp)
      exact (Real.hasDerivAt_rpow_const (p := a) (Or.inl hU_pos.ne')).comp_hasFDerivAt p hlin
    have hd_v : HasFDerivAt (fun q : ℝ × ℝ => (t ^ 6 - q.2) ^ b)
        ((-b * (t ^ 6 - p.2) ^ (b - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have hlin0 := (hasFDerivAt_const (t ^ 6) p).sub
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p))
      change HasFDerivAt (fun q : ℝ × ℝ => t ^ 6 - q.2) _ p at hlin0
      have hlin : HasFDerivAt (fun q : ℝ × ℝ => t ^ 6 - q.2)
          (-ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        hlin0.congr_fderiv (by apply ContinuousLinearMap.ext; rintro ⟨du, dv⟩; simp)
      have hcomp := (Real.hasDerivAt_rpow_const (p := b) (Or.inl hV_pos.ne')).comp_hasFDerivAt p hlin
      change HasFDerivAt (fun q : ℝ × ℝ => (t ^ 6 - q.2) ^ b) _ p at hcomp
      refine hcomp.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨du, dv⟩; simp
    have hprod := (hd_u.const_mul (6 * t ^ 4)).mul hd_v
    change HasFDerivAt (fun q : ℝ × ℝ => 6 * t ^ 4 * (3 + q.1 - t ^ 6) ^ a * (t ^ 6 - q.2) ^ b)
      _ p at hprod
    refine hprod.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨du, dv⟩; simp; ring

/-- Joint `C^∞` smoothness of `epdRedshiftInt a b` on `epdDomain2` for all `a, b : ℝ`. -/
lemma contDiffOn_epdRedshiftInt (a b : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => epdRedshiftInt a b p.1 p.2) epdDomain2 := by
  have hnat : ∀ (n : ℕ) (a' b' : ℝ),
      ContDiffOn ℝ n (fun p : ℝ × ℝ => epdRedshiftInt a' b' p.1 p.2) epdDomain2 := by
    intro n
    induction n with
    | zero =>
      intro a' b'
      simp only [CharP.cast_eq_zero, contDiffOn_zero]
      exact fun p hp =>
        (hasFDerivAt_epdRedshiftInt a' b' hp).continuousAt.continuousWithinAt
    | succ k ih =>
      intro a' b'
      push_cast
      rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_epdDomain2]
      refine ⟨fun p hp =>
        (hasFDerivAt_epdRedshiftInt a' b' hp).differentiableAt.differentiableWithinAt,
        ⟨fun hω => by simp at hω, ?_⟩⟩
      let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p =>
        (a' * epdRedshiftInt (a' - 1) b' p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (-b' * epdRedshiftInt a' (b' - 1) p.1 p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
      have hL_sm : ContDiffOn ℝ k L epdDomain2 :=
        ((contDiffOn_const.mul (ih (a' - 1) b')).smul contDiffOn_const).add
          ((contDiffOn_const.mul (ih a' (b' - 1))).smul contDiffOn_const)
      exact hL_sm.congr fun p hp => (hasFDerivAt_epdRedshiftInt a' b' hp).fderiv
  exact contDiffOn_infty.mpr fun n => hnat n a b

lemma hasDerivAt_epdRedshiftInt_u (a b : ℝ) {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun t : ℝ => epdRedshiftInt a b t v)
      (a * epdRedshiftInt (a - 1) b u v) u := by
  have hf := hasFDerivAt_epdRedshiftInt a b (p₀ := (u, v)) ⟨hu, hv⟩
  have hcomp := hf.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u v))
  change HasDerivAt (fun t : ℝ => epdRedshiftInt a b t v) _ u at hcomp
  exact hcomp.congr_deriv (by simp)

lemma hasDerivAt_epdRedshiftInt_v (a b : ℝ) {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun s : ℝ => epdRedshiftInt a b u s)
      (-b * epdRedshiftInt a (b - 1) u v) v := by
  have hf := hasFDerivAt_epdRedshiftInt a b (p₀ := (u, v)) ⟨hu, hv⟩
  have hcomp := hf.comp_hasDerivAt v ((hasDerivAt_const v u).prodMk (hasDerivAt_id v))
  change HasDerivAt (fun s : ℝ => epdRedshiftInt a b u s) _ v at hcomp
  exact hcomp.congr_deriv (by simp)

/-- Exact Euler–Poisson–Darboux wave identity for `epdRedshiftInt (-1/2) (-1/2)` with area factor
`3 + u - v` on `epdDomain2`:
`2 (3 + u - v) ∂_u ∂_v J - ∂_u J + ∂_v J = 0`. -/
lemma epdRedshiftInt_wave_eq {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    2 * (3 + u - v) * (-(1 / 4 : ℝ) * epdRedshiftInt (-3 / 2) (-3 / 2) u v) -
      (-(1 / 2 : ℝ) * epdRedshiftInt (-3 / 2) (-1 / 2) u v) +
      ((1 / 2 : ℝ) * epdRedshiftInt (-1 / 2) (-3 / 2) u v) = 0 := by
  let _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01_red
  have hint : ∀ (a' b' : ℝ),
      IntegrableOn (fun t => 6 * t ^ 4 * (3 + u - t ^ 6) ^ a' * (t ^ 6 - v) ^ b')
        (Set.Ioo 0 1) volume := by
    intro a' b'
    let CU := max ((1 : ℝ) ^ a') ((3 + u) ^ a')
    let CV := max ((-v) ^ b') ((3 : ℝ) ^ b')
    refine (integrable_const (6 * CU * CV)).mono'
      ((((measurable_const.mul (measurable_id.pow_const 4)).mul
        ((measurable_const.sub (measurable_id.pow_const 6)).pow_const a')).mul
        (((measurable_id.pow_const 6).sub measurable_const).pow_const b')).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht
    have ht6 := t6_mem_Ioo ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 := six_t4_abs_le ht
    have h2 := rpow_le_const_on_Icc_red a' zero_lt_one
      (show 3 + u - t ^ 6 ∈ Set.Icc (1 : ℝ) (3 + u) from
        ⟨by linarith [hu, ht6.2], by linarith [ht6.1]⟩)
    have h3 := rpow_le_const_on_Icc_red b' (by linarith [hv.2] : 0 < -v)
      (show t ^ 6 - v ∈ Set.Icc (-v) 3 from
        ⟨by linarith [ht6.1], by linarith [ht6.2, hv.1]⟩)
    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num))
      h3 (abs_nonneg _) (mul_nonneg (by norm_num) (le_trans (abs_nonneg _) h2))
  unfold epdRedshiftInt
  have h1 : IntegrableOn
      (fun t => (2 * (3 + u - v) * -(1 / 4 : ℝ)) *
        (6 * t ^ 4 * (3 + u - t ^ 6) ^ (-3 / 2 : ℝ) * (t ^ 6 - v) ^ (-3 / 2 : ℝ)))
      (Set.Ioo 0 1) volume :=
    (hint (-3 / 2) (-3 / 2)).const_mul (2 * (3 + u - v) * -(1 / 4 : ℝ))
  have h2 : IntegrableOn
      (fun t => -(1 / 2 : ℝ) *
        (6 * t ^ 4 * (3 + u - t ^ 6) ^ (-3 / 2 : ℝ) * (t ^ 6 - v) ^ (-1 / 2 : ℝ)))
      (Set.Ioo 0 1) volume :=
    (hint (-3 / 2) (-1 / 2)).const_mul (-(1 / 2 : ℝ))
  have h12 : IntegrableOn
      (fun t => (2 * (3 + u - v) * -(1 / 4 : ℝ)) *
          (6 * t ^ 4 * (3 + u - t ^ 6) ^ (-3 / 2 : ℝ) * (t ^ 6 - v) ^ (-3 / 2 : ℝ)) -
        -(1 / 2 : ℝ) *
          (6 * t ^ 4 * (3 + u - t ^ 6) ^ (-3 / 2 : ℝ) * (t ^ 6 - v) ^ (-1 / 2 : ℝ)))
      (Set.Ioo 0 1) volume := h1.sub h2
  have h3 : IntegrableOn
      (fun t => (1 / 2 : ℝ) *
        (6 * t ^ 4 * (3 + u - t ^ 6) ^ (-1 / 2 : ℝ) * (t ^ 6 - v) ^ (-3 / 2 : ℝ)))
      (Set.Ioo 0 1) volume :=
    (hint (-1 / 2) (-3 / 2)).const_mul (1 / 2 : ℝ)
  rw [← mul_assoc (2 * (3 + u - v)), ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_sub h1 h2, ← integral_add h12 h3]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  have ht6 := t6_mem_Ioo ht
  have hU_pos : 0 < 3 + u - t ^ 6 := by linarith [hu, ht6.2]
  have hV_pos : 0 < t ^ 6 - v := by linarith [ht6.1, hv.2]
  have hU_split : (3 + u - t ^ 6) ^ (-1 / 2 : ℝ) =
      (3 + u - t ^ 6) ^ (-3 / 2 : ℝ) * (3 + u - t ^ 6) := by
    calc (3 + u - t ^ 6) ^ (-1 / 2 : ℝ)
        = (3 + u - t ^ 6) ^ ((-3 / 2 : ℝ) + 1) := by norm_num
      _ = (3 + u - t ^ 6) ^ (-3 / 2 : ℝ) * (3 + u - t ^ 6) := by
          rw [Real.rpow_add hU_pos, Real.rpow_one]
  have hV_split : (t ^ 6 - v) ^ (-1 / 2 : ℝ) =
      (t ^ 6 - v) ^ (-3 / 2 : ℝ) * (t ^ 6 - v) := by
    calc (t ^ 6 - v) ^ (-1 / 2 : ℝ)
        = (t ^ 6 - v) ^ ((-3 / 2 : ℝ) + 1) := by norm_num
      _ = (t ^ 6 - v) ^ (-3 / 2 : ℝ) * (t ^ 6 - v) := by
          rw [Real.rpow_add hV_pos, Real.rpow_one]
  rw [hU_split, hV_split]
  ring

/-- Continuity of `epdRedshiftInt a (-1/2)` up to the horizon `v = 0` on
`(-1, +∞)_u × [-1, 0]_v`. -/
lemma continuousOn_epdRedshiftInt_half (a : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => epdRedshiftInt a (-1 / 2) p.1 p.2)
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0) := by
  let _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01_red
  intro p₀ hp₀
  rcases p₀ with ⟨u₀, v₀⟩
  rcases hp₀ with ⟨hu₀, hv₀⟩
  change -1 < u₀ at hu₀
  change v₀ ∈ Set.Icc (-1 : ℝ) 0 at hv₀
  let u₁ : ℝ := (u₀ + (-1)) / 2
  let u₂ : ℝ := u₀ + 1
  have hu₁ : -1 < u₁ := by dsimp [u₁]; linarith
  have hu₁₀ : u₁ < u₀ := by dsimp [u₁]; linarith
  have hu₀₂ : u₀ < u₂ := by dsimp [u₂]; linarith
  let K : Set (ℝ × ℝ) := Set.Icc u₁ u₂ ×ˢ Set.Icc (-1 : ℝ) 0
  let CU : ℝ := max ((1 : ℝ) ^ a) ((3 + u₂) ^ a)
  have hCU_nn : 0 ≤ CU := le_trans (Real.rpow_nonneg zero_le_one a) (le_max_left _ _)
  have hcont_K : ContinuousOn (fun p : ℝ × ℝ => epdRedshiftInt a (-1 / 2) p.1 p.2) K := by
    refine MeasureTheory.continuousOn_of_dominated
      (F := fun (p : ℝ × ℝ) (t : ℝ) =>
        6 * t ^ 4 * (3 + p.1 - t ^ 6) ^ a * (t ^ 6 - p.2) ^ (-1 / 2 : ℝ))
      (bound := fun _ : ℝ => 6 * CU)
      (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (s := K)
      (fun p _ => ((((measurable_const.mul (measurable_id.pow_const 4)).mul
        ((measurable_const.sub (measurable_id.pow_const 6)).pow_const a)).mul
        (((measurable_id.pow_const 6).sub measurable_const).pow_const (-1 / 2 : ℝ))).aestronglyMeasurable))
      (fun p hp => ?_) (integrable_const (6 * CU)) ?_
    · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht
      have ht6 := t6_mem_Ioo ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h2 := rpow_le_const_on_Icc_red a zero_lt_one
        (show 3 + p.1 - t ^ 6 ∈ Set.Icc (1 : ℝ) (3 + u₂) from
          ⟨by linarith [hp.1.1, hu₁, ht6.2], by linarith [hp.1.2, ht6.1]⟩)
      have htv_pos : 0 < t ^ 6 - p.2 := by linarith [ht6.1, hp.2.2]
      have h13 : |6 * t ^ 4| * |(t ^ 6 - p.2) ^ (-1 / 2 : ℝ)| ≤ 6 := by
        have ht_pos : 0 < t := ht.1
        rw [abs_of_pos (by positivity), abs_of_pos (Real.rpow_pos_of_pos htv_pos _)]
        have hr : (t ^ 6 - p.2) ^ (-1 / 2 : ℝ) ≤ (t ^ 6) ^ (-1 / 2 : ℝ) :=
          rpow_anti_of_nonpos ht6.1 (by linarith [hp.2.2]) (by norm_num)
        have ht3 : (t ^ 6) ^ (-1 / 2 : ℝ) = t ^ (-3 : ℝ) := by
          rw [← Real.rpow_natCast t 6, ← Real.rpow_mul ht.1.le]; norm_num
        have hmul : 6 * t ^ 4 * t ^ (-3 : ℝ) = 6 * t := by
          rw [← Real.rpow_natCast t 4, mul_assoc, ← Real.rpow_add ht.1]
          norm_num
        calc 6 * t ^ 4 * (t ^ 6 - p.2) ^ (-1 / 2 : ℝ)
            ≤ 6 * t ^ 4 * t ^ (-3 : ℝ) :=
              mul_le_mul_of_nonneg_left (hr.trans_eq ht3) (by positivity)
          _ = 6 * t := hmul
          _ ≤ 6 := by linarith [ht.2]
      calc |6 * t ^ 4| * |(3 + p.1 - t ^ 6) ^ a| * |(t ^ 6 - p.2) ^ (-1 / 2 : ℝ)|
          = (|6 * t ^ 4| * |(t ^ 6 - p.2) ^ (-1 / 2 : ℝ)|) * |(3 + p.1 - t ^ 6) ^ a| := by ring
        _ ≤ 6 * CU := mul_le_mul h13 h2 (abs_nonneg _) (by norm_num)
    · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht
      intro p hp
      have ht6 := t6_mem_Ioo ht
      have hU_ne : 3 + p.1 - t ^ 6 ≠ 0 := by linarith [hp.1.1, hu₁, ht6.2]
      have hV_ne : t ^ 6 - p.2 ≠ 0 := by linarith [ht6.1, hp.2.2]
      have hcU : ContinuousAt (fun q : ℝ × ℝ => (3 + q.1 - t ^ 6) ^ a) p :=
        ContinuousAt.comp (g := fun y : ℝ => y ^ a)
          (Real.continuousAt_rpow_const _ a (Or.inl hU_ne))
          (((continuous_const.add continuous_fst).sub continuous_const).continuousAt (x := p))
      have hcV : ContinuousAt (fun q : ℝ × ℝ => (t ^ 6 - q.2) ^ (-1 / 2 : ℝ)) p :=
        ContinuousAt.comp (g := fun y : ℝ => y ^ (-1 / 2 : ℝ))
          (Real.continuousAt_rpow_const _ _ (Or.inl hV_ne))
          ((continuous_const.sub continuous_snd).continuousAt (x := p))
      exact (((continuous_const.continuousAt (x := p)).mul hcU).mul hcV).continuousWithinAt
  have hnhds : K ∈ 𝓝[Set.Ioi (-1) ×ˢ Set.Icc (-1) 0] (u₀, v₀) := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Ioo u₁ u₂ ×ˢ Set.univ, isOpen_Ioo.prod isOpen_univ,
      ⟨⟨hu₁₀, hu₀₂⟩, trivial⟩, ?_⟩
    rintro ⟨u, v⟩ ⟨⟨hu_in, _⟩, ⟨_, hv_in⟩⟩
    exact ⟨⟨hu_in.1.le, hu_in.2.le⟩, hv_in⟩
  exact (hcont_K (u₀, v₀) ⟨⟨hu₁₀.le, hu₀₂.le⟩, hv₀⟩).mono_of_mem_nhdsWithin hnhds


/-! ## Section 2: Horizon Singularity Rates, `etaRedshiftSzek` Smoothness, Pure Vacuum, and Non-Special Holonomy -/

private lemma Ioc_ae_eq_Ioo_red (a b : ℝ) :
    (Set.Ioc a b : Set ℝ) =ᵐ[volume] Set.Ioo a b := by
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · refine measure_mono_null (fun x hx => ?_) (measure_singleton b)
    exact Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 (not_lt.mp fun hlt => hx.2 ⟨hx.1.1, hlt⟩))
  · refine measure_mono_null (fun x hx => ?_) measure_empty
    exact False.elim (hx.2 ⟨hx.1.1, hx.1.2.le⟩)

private lemma intervalIntegral_zero_eq_setIntegral_Ioo01_red (g : ℝ → ℝ) (u : ℝ) :
    (∫ t in (0 : ℝ)..u, g t) = ∫ τ in Set.Ioo (0 : ℝ) 1, u * g (τ * u) := by
  rw [← Measure.restrict_congr_set (Ioc_ae_eq_Ioo_red 0 1),
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul]
  by_cases hu : u = 0
  · simp [hu]
  · rw [intervalIntegral.integral_comp_mul_right (f := g) hu, zero_mul, one_mul,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hu, one_mul]

/-- Positivity of `epdRedshiftInt a b u v` on `epdDomain2`. -/
lemma epdRedshiftInt_pos (a b : ℝ) {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    0 < epdRedshiftInt a b u v := by
  let _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01_red
  let mU := min ((1 : ℝ) ^ a) ((3 + u) ^ a)
  let mV := min ((-v) ^ b) ((3 : ℝ) ^ b)
  have hmU : 0 < mU := lt_min (Real.rpow_pos_of_pos zero_lt_one a)
    (Real.rpow_pos_of_pos (by linarith) a)
  have hmV : 0 < mV := lt_min (Real.rpow_pos_of_pos (by linarith [hv.2]) b)
    (Real.rpow_pos_of_pos (by norm_num) b)
  have hint_full : IntegrableOn
      (fun t => 6 * t ^ 4 * (3 + u - t ^ 6) ^ a * (t ^ 6 - v) ^ b) (Set.Ioo 0 1) volume := by
    let CU := max ((1 : ℝ) ^ a) ((3 + u) ^ a)
    let CV := max ((-v) ^ b) ((3 : ℝ) ^ b)
    refine (integrable_const (6 * CU * CV)).mono'
      ((((measurable_const.mul (measurable_id.pow_const 4)).mul
        ((measurable_const.sub (measurable_id.pow_const 6)).pow_const a)).mul
        (((measurable_id.pow_const 6).sub measurable_const).pow_const b)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht
    have ht6 := t6_mem_Ioo ht
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 := six_t4_abs_le ht
    have h2 := rpow_le_const_on_Icc_red a zero_lt_one
      (show 3 + u - t ^ 6 ∈ Set.Icc (1 : ℝ) (3 + u) from
        ⟨by linarith [hu, ht6.2], by linarith [ht6.1]⟩)
    have h3 := rpow_le_const_on_Icc_red b (by linarith [hv.2] : 0 < -v)
      (show t ^ 6 - v ∈ Set.Icc (-v) 3 from
        ⟨by linarith [ht6.1], by linarith [ht6.2, hv.1]⟩)
    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num))
      h3 (abs_nonneg _) (mul_nonneg (by norm_num) (le_trans (abs_nonneg _) h2))
  have hsub : Set.Ioo (1 / 2 : ℝ) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hnn : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ 6 * t ^ 4 * (3 + u - t ^ 6) ^ a * (t ^ 6 - v) ^ b := by
    intro t ht
    have ht_pos := ht.1
    have ht6 := t6_mem_Ioo ht
    exact mul_nonneg
      (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [hu, ht6.2]) a))
      (Real.rpow_nonneg (by linarith [ht6.1, hv.2]) b)
  have hlow_pt : ∀ t ∈ Set.Ioo (1 / 2 : ℝ) 1,
      (6 * (1 / 2 : ℝ) ^ 4 * mU * mV) ≤
        6 * t ^ 4 * (3 + u - t ^ 6) ^ a * (t ^ 6 - v) ^ b := by
    intro t ht
    have ht01 : t ∈ Set.Ioo (0 : ℝ) 1 := hsub ht
    have ht6 := t6_mem_Ioo ht01
    have h1 : 6 * (1 / 2 : ℝ) ^ 4 ≤ 6 * t ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht.1.le 4) (by norm_num)
    have h2 : mU ≤ (3 + u - t ^ 6) ^ a := by
      by_cases ha : 0 ≤ a
      · exact (min_le_left _ _).trans (Real.rpow_le_rpow zero_le_one (by linarith [hu, ht6.2]) ha)
      · push Not at ha
        exact (min_le_right _ _).trans
          (rpow_anti_of_nonpos (by linarith [hu, ht6.2]) (by linarith [ht6.1]) ha.le)
    have h3 : mV ≤ (t ^ 6 - v) ^ b := by
      by_cases hb : 0 ≤ b
      · exact (min_le_left _ _).trans
          (Real.rpow_le_rpow (by linarith [hv.2]) (by linarith [ht6.1]) hb)
      · push Not at hb
        exact (min_le_right _ _).trans
          (rpow_anti_of_nonpos (by linarith [ht6.1, hv.2]) (by linarith [ht6.2, hv.1]) hb.le)
    exact mul_le_mul (mul_le_mul h1 h2 hmU.le (by positivity [ht.1]))
      h3 hmV.le (mul_nonneg (by positivity [ht.1]) (le_trans hmU.le h2))

  have hge_sub' :
      (∫ t in Set.Ioo (1 / 2 : ℝ) 1, (6 * (1 / 2 : ℝ) ^ 4 * mU * mV)) ≤
      epdRedshiftInt a b u v := by
    calc (∫ t in Set.Ioo (1 / 2 : ℝ) 1, (6 * (1 / 2 : ℝ) ^ 4 * mU * mV))
        ≤ ∫ t in Set.Ioo (1 / 2 : ℝ) 1, 6 * t ^ 4 * (3 + u - t ^ 6) ^ a * (t ^ 6 - v) ^ b :=
          setIntegral_mono_on (integrable_const _) (hint_full.mono_set hsub)
            isOpen_Ioo.measurableSet hlow_pt
      _ ≤ epdRedshiftInt a b u v := by
          refine setIntegral_mono_set hint_full ?_ hsub.eventuallyLE
          filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht
          exact hnn t ht
  have hconst_pos : 0 < ∫ _t in Set.Ioo (1 / 2 : ℝ) 1, (6 * (1 / 2 : ℝ) ^ 4 * mU * mV) := by
    simp only [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2), smul_eq_mul]
    positivity
  exact lt_of_lt_of_le hconst_pos hge_sub'

/-- Uniform bound `0 ≤ epdRedshiftInt a (-1/2) u v ≤ 6 * (2 + u)^a` for `a ≤ 0`, `u > -1`,
`v ∈ [-1, 0]`. -/
lemma epdRedshiftInt_half_bounds {a u v : ℝ} (ha : a ≤ 0)
    (hu : -1 < u) (hv : v ∈ Set.Icc (-1 : ℝ) 0) :
    0 ≤ epdRedshiftInt a (-1 / 2) u v ∧
      epdRedshiftInt a (-1 / 2) u v ≤ 6 * (2 + u) ^ a := by
  let _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01_red
  have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ 6 * t ^ 4 * (3 + u - t ^ 6) ^ a * (t ^ 6 - v) ^ (-1 / 2 : ℝ) ∧
        6 * t ^ 4 * (3 + u - t ^ 6) ^ a * (t ^ 6 - v) ^ (-1 / 2 : ℝ) ≤ 6 * (2 + u) ^ a := by
    intro t ht
    have ht_pos := ht.1
    have ht6 := t6_mem_Ioo ht
    have hU_gt : 2 + u < 3 + u - t ^ 6 := by linarith [ht6.2]
    have htv_pos : 0 < t ^ 6 - v := by linarith [ht6.1, hv.2]
    have hnn : 0 ≤ 6 * t ^ 4 * (3 + u - t ^ 6) ^ a * (t ^ 6 - v) ^ (-1 / 2 : ℝ) :=
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) a))
        (Real.rpow_nonneg htv_pos.le _)
    have hUa : (3 + u - t ^ 6) ^ a ≤ (2 + u) ^ a :=
      rpow_anti_of_nonpos (by linarith) hU_gt.le ha
    have h13 : 6 * t ^ 4 * (t ^ 6 - v) ^ (-1 / 2 : ℝ) ≤ 6 := by
      have hr : (t ^ 6 - v) ^ (-1 / 2 : ℝ) ≤ (t ^ 6) ^ (-1 / 2 : ℝ) :=
        rpow_anti_of_nonpos ht6.1 (by linarith [hv.2]) (by norm_num)
      have ht3 : (t ^ 6) ^ (-1 / 2 : ℝ) = t ^ (-3 : ℝ) := by
        rw [← Real.rpow_natCast t 6, ← Real.rpow_mul ht.1.le]; norm_num
      have hmul : 6 * t ^ 4 * t ^ (-3 : ℝ) = 6 * t := by
        rw [← Real.rpow_natCast t 4, mul_assoc, ← Real.rpow_add ht.1]; norm_num
      calc 6 * t ^ 4 * (t ^ 6 - v) ^ (-1 / 2 : ℝ)
          ≤ 6 * t ^ 4 * t ^ (-3 : ℝ) :=
            mul_le_mul_of_nonneg_left (hr.trans_eq ht3) (by positivity)
        _ = 6 * t := hmul
        _ ≤ 6 := by linarith [ht.2]
    refine ⟨hnn, ?_⟩
    calc 6 * t ^ 4 * (3 + u - t ^ 6) ^ a * (t ^ 6 - v) ^ (-1 / 2 : ℝ)
        = (6 * t ^ 4 * (t ^ 6 - v) ^ (-1 / 2 : ℝ)) * (3 + u - t ^ 6) ^ a := by ring
      _ ≤ 6 * (2 + u) ^ a :=
          mul_le_mul h13 hUa (Real.rpow_nonneg (by linarith) a) (by norm_num)
  have hint : IntegrableOn
      (fun t => 6 * t ^ 4 * (3 + u - t ^ 6) ^ a * (t ^ 6 - v) ^ (-1 / 2 : ℝ))
      (Set.Ioo 0 1) volume := by
    refine (integrable_const (6 * (2 + u) ^ a)).mono'
      ((((measurable_const.mul (measurable_id.pow_const 4)).mul
        ((measurable_const.sub (measurable_id.pow_const 6)).pow_const a)).mul
        (((measurable_id.pow_const 6).sub measurable_const).pow_const (-1 / 2 : ℝ))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hpt t ht).1]
    exact (hpt t ht).2
  refine ⟨setIntegral_nonneg isOpen_Ioo.measurableSet fun t ht => (hpt t ht).1, ?_⟩
  calc epdRedshiftInt a (-1 / 2) u v
      ≤ ∫ _t in Set.Ioo (0 : ℝ) 1, (6 * (2 + u) ^ a) :=
        setIntegral_mono_on hint (integrable_const _) isOpen_Ioo.measurableSet
          fun t ht => (hpt t ht).2
    _ = 6 * (2 + u) ^ a := by simp [Measure.real, Real.volume_Ioo]

/-- Unified singular horizon upper bound
`epdRedshiftInt a b u v ≤ (2 + u)^a * (6 / 5 + 1 / (-b - 5 / 6)) * (-v)^(b + 5 / 6)`
for `a ≤ 0`, `b < -5 / 6`, `u > -1`, `v ∈ (-1, 0)`. -/
lemma epdRedshiftInt_singular_le {a b u v : ℝ}
    (ha : a ≤ 0) (hb : b < -5 / 6)
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    epdRedshiftInt a b u v ≤
      (2 + u) ^ a * (6 / 5 + 1 / (-b - 5 / 6)) * (-v) ^ (b + 5 / 6) := by
  let r : ℝ := -v
  have hr : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [r]; linarith [hv.2], by dsimp [r]; linarith [hv.1]⟩
  have hb_neg : b < 0 := by linarith
  let t₀ : ℝ := r ^ (1 / 6 : ℝ)
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hr.1 _
  have ht₀_lt1 : t₀ < 1 := Real.rpow_lt_one hr.1.le hr.2 (by norm_num)
  have ht₀_pow6 : t₀ ^ 6 = r := by
    dsimp [t₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr.1.le]; norm_num
  let g : ℝ → ℝ := fun t => 6 * t ^ 4 * (3 + u - t ^ 6) ^ a * (t ^ 6 - v) ^ b
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    intro t ht
    have ht6_le1 : t ^ 6 ≤ 1 := pow_le_one₀ ht.1 ht.2
    have ht6_nn : 0 ≤ t ^ 6 := pow_nonneg ht.1 6
    have hU_ne : 3 + u - t ^ 6 ≠ 0 := by linarith
    have hV_ne : t ^ 6 - v ≠ 0 := by linarith [hv.2]
    have hc1 : ContinuousAt (fun s : ℝ => 6 * s ^ 4) t :=
      (continuous_const.mul (continuous_pow 4 : Continuous fun s : ℝ => s ^ 4)).continuousAt
    have hc2 : ContinuousAt (fun s : ℝ => (3 + u - s ^ 6) ^ a) t :=
      ContinuousAt.comp (g := fun y : ℝ => y ^ a) (f := fun s : ℝ => 3 + u - s ^ 6)
        (Real.continuousAt_rpow_const _ a (Or.inl hU_ne))
        (continuousAt_const.sub ((continuous_pow 6 : Continuous fun s : ℝ => s ^ 6).continuousAt))
    have hc3 : ContinuousAt (fun s : ℝ => (s ^ 6 - v) ^ b) t :=
      ContinuousAt.comp (g := fun y : ℝ => y ^ b) (f := fun s : ℝ => s ^ 6 - v)
        (Real.continuousAt_rpow_const _ b (Or.inl hV_ne))
        (((continuous_pow 6 : Continuous fun s : ℝ => s ^ 6).continuousAt).sub continuousAt_const)
    exact ((hc1.mul hc2).mul hc3).continuousWithinAt
  have hsplit : epdRedshiftInt a b u v = (∫ t in (0 : ℝ)..t₀, g t) + (∫ t in t₀..1, g t) := by
    unfold epdRedshiftInt
    change (∫ t in Set.Ioo (0 : ℝ) 1, g t) = _
    rw [← Measure.restrict_congr_set (Ioc_ae_eq_Ioo_red 0 1),
      ← intervalIntegral.integral_of_le zero_le_one]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hg_cont.mono (Set.Icc_subset_Icc_right ht₀_lt1.le)).intervalIntegrable_of_Icc ht₀_pos.le)
      ((hg_cont.mono (Set.Icc_subset_Icc_left ht₀_pos.le)).intervalIntegrable_of_Icc ht₀_lt1.le)).symm
  -- First piece: [0, t₀]
  have hpart1 : (∫ t in (0 : ℝ)..t₀, g t) ≤ (2 + u) ^ a * (6 / 5 : ℝ) * r ^ (b + 5 / 6) := by
    let g₁ : ℝ → ℝ := fun t => ((2 + u) ^ a * r ^ b) * (6 * t ^ 4)
    have hpt1 : ∀ t ∈ Set.Icc (0 : ℝ) t₀, g t ≤ g₁ t := by
      intro t ht
      have ht6_le1 : t ^ 6 ≤ 1 := pow_le_one₀ ht.1 (ht.2.trans ht₀_lt1.le)
      have ht6_nn : 0 ≤ t ^ 6 := pow_nonneg ht.1 6
      have hUa : (3 + u - t ^ 6) ^ a ≤ (2 + u) ^ a :=
        rpow_anti_of_nonpos (by linarith) (by linarith) ha
      have hVb : (t ^ 6 - v) ^ b ≤ r ^ b :=
        rpow_anti_of_nonpos hr.1 (by dsimp [r]; linarith) hb_neg.le
      dsimp only [g, g₁]
      calc 6 * t ^ 4 * (3 + u - t ^ 6) ^ a * (t ^ 6 - v) ^ b
          = (6 * t ^ 4) * ((3 + u - t ^ 6) ^ a * (t ^ 6 - v) ^ b) := by ring
        _ ≤ (6 * t ^ 4) * ((2 + u) ^ a * r ^ b) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hUa hVb (Real.rpow_nonneg (by linarith [hv.2]) b)
                (Real.rpow_nonneg (by linarith) a))
              (mul_nonneg (by norm_num) (pow_nonneg ht.1 4))
        _ = ((2 + u) ^ a * r ^ b) * (6 * t ^ 4) := by ring
    have hle1 : (∫ t in (0 : ℝ)..t₀, g t) ≤
        ∫ t in (0 : ℝ)..t₀, ((2 + u) ^ a * r ^ b) * (6 * t ^ 4) :=
      intervalIntegral.integral_mono_on ht₀_pos.le
        ((hg_cont.mono (Set.Icc_subset_Icc_right ht₀_lt1.le)).intervalIntegrable_of_Icc ht₀_pos.le)
        ((continuous_const.mul (continuous_const.mul (continuous_pow 4 : Continuous fun s : ℝ => s ^ 4))).intervalIntegrable (μ := volume) _ _)
        hpt1
    have hftc1 : (∫ t in (0 : ℝ)..t₀, 6 * t ^ 4) = (6 / 5 : ℝ) * t₀ ^ 5 := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) t₀,
          HasDerivAt (fun s : ℝ => (6 / 5 : ℝ) * s ^ 5) (6 * t ^ 4) t := by
        intro t _
        have h1 := ((hasDerivAt_pow 5 t).const_mul (6 / 5 : ℝ))
        exact h1.congr_deriv (by push_cast; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul (continuous_pow 4 : Continuous fun s : ℝ => s ^ 4)).intervalIntegrable (μ := volume) _ _)]
      ring
    rw [intervalIntegral.integral_const_mul, hftc1] at hle1
    have hrpow1 : t₀ ^ 5 * r ^ b = r ^ (b + 5 / 6) := by
      dsimp [t₀]
      rw [← Real.rpow_natCast (r ^ (1 / 6 : ℝ)) 5, ← Real.rpow_mul hr.1.le,
        ← Real.rpow_add hr.1]
      congr 1; push_cast; ring
    calc (∫ t in (0 : ℝ)..t₀, g t)
        ≤ ((2 + u) ^ a * r ^ b) * ((6 / 5 : ℝ) * t₀ ^ 5) := hle1
      _ = (2 + u) ^ a * (6 / 5 : ℝ) * (t₀ ^ 5 * r ^ b) := by ring
      _ = (2 + u) ^ a * (6 / 5 : ℝ) * r ^ (b + 5 / 6) := by rw [hrpow1]
  -- Second piece: [t₀, 1]
  have hpart2 : (∫ t in t₀..1, g t) ≤
      (2 + u) ^ a * (1 / (-b - 5 / 6)) * r ^ (b + 5 / 6) := by
    let g₂ : ℝ → ℝ := fun t => (2 + u) ^ a * (6 * t ^ (6 * b + 4))
    have hg₂_cont : ContinuousOn g₂ (Set.Icc t₀ 1) := by
      intro t ht
      have ht_ne : t ≠ 0 := (lt_of_lt_of_le ht₀_pos ht.1).ne'
      exact (continuousAt_const.mul (continuousAt_const.mul
        (Real.continuousAt_rpow_const t (6 * b + 4) (Or.inl ht_ne)))).continuousWithinAt
    have hpt2 : ∀ t ∈ Set.Icc t₀ 1, g t ≤ g₂ t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht.1
      have ht6_pos : 0 < t ^ 6 := pow_pos ht_pos 6
      have ht6_le1 : t ^ 6 ≤ 1 := pow_le_one₀ ht_pos.le ht.2
      have hUa : (3 + u - t ^ 6) ^ a ≤ (2 + u) ^ a :=
        rpow_anti_of_nonpos (by linarith) (by linarith) ha
      have hVb : (t ^ 6 - v) ^ b ≤ (t ^ 6) ^ b :=
        rpow_anti_of_nonpos ht6_pos (by linarith [hv.2]) hb_neg.le
      have ht_exp : 6 * t ^ 4 * (t ^ 6) ^ b = 6 * t ^ (6 * b + 4) := by
        rw [← Real.rpow_natCast t 6, ← Real.rpow_mul ht_pos.le, ← Real.rpow_natCast t 4,
          mul_assoc, ← Real.rpow_add ht_pos]
        congr 2; push_cast; ring
      dsimp only [g, g₂]
      calc 6 * t ^ 4 * (3 + u - t ^ 6) ^ a * (t ^ 6 - v) ^ b
          = (3 + u - t ^ 6) ^ a * (6 * t ^ 4 * (t ^ 6 - v) ^ b) := by ring
        _ ≤ (2 + u) ^ a * (6 * t ^ 4 * (t ^ 6) ^ b) :=
            mul_le_mul hUa (mul_le_mul_of_nonneg_left hVb (by positivity))
              (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [hv.2]) b))
              (Real.rpow_nonneg (by linarith) a)
        _ = (2 + u) ^ a * (6 * t ^ (6 * b + 4)) := by rw [ht_exp]
    have hle2 : (∫ t in t₀..1, g t) ≤ ∫ t in t₀..1, g₂ t :=
      intervalIntegral.integral_mono_on ht₀_lt1.le
        ((hg_cont.mono (Set.Icc_subset_Icc_left ht₀_pos.le)).intervalIntegrable_of_Icc (μ := volume) ht₀_lt1.le)
        (hg₂_cont.intervalIntegrable_of_Icc (μ := volume) ht₀_lt1.le)
        hpt2
    have hden_pos : 0 < -b - 5 / 6 := by linarith
    have h6b5_ne : 6 * b + 5 ≠ 0 := by linarith
    have hftc2 : (∫ t in t₀..1, 6 * t ^ (6 * b + 4)) ≤
        (1 / (-b - 5 / 6)) * r ^ (b + 5 / 6) := by
      let G₂ : ℝ → ℝ := fun s => (6 / (6 * b + 5)) * s ^ (6 * b + 5)
      have hd : ∀ t ∈ Set.uIcc t₀ 1, HasDerivAt G₂ (6 * t ^ (6 * b + 4)) t := by
        rw [Set.uIcc_of_le ht₀_lt1.le]
        intro t ht
        have ht_ne : t ≠ 0 := (lt_of_lt_of_le ht₀_pos ht.1).ne'
        have h1 := (Real.hasDerivAt_rpow_const (x := t) (p := 6 * b + 5)
          (Or.inl ht_ne)).const_mul (6 / (6 * b + 5))
        refine h1.congr_deriv ?_
        have hsub : 6 * b + 5 - 1 = 6 * b + 4 := by ring
        rw [hsub]; field_simp [h6b5_ne]
      have hg2_inner_c : ContinuousOn (fun t : ℝ => 6 * t ^ (6 * b + 4)) (Set.Icc t₀ 1) := by
        intro t ht
        have ht_ne : t ≠ 0 := (lt_of_lt_of_le ht₀_pos ht.1).ne'
        exact (continuousAt_const.mul
          (Real.continuousAt_rpow_const t (6 * b + 4) (Or.inl ht_ne))).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hg2_inner_c.intervalIntegrable_of_Icc (μ := volume) ht₀_lt1.le)]
      dsimp [G₂]
      rw [Real.one_rpow]
      have ht₀_exp : t₀ ^ (6 * b + 5) = r ^ (b + 5 / 6) := by
        dsimp [t₀]; rw [← Real.rpow_mul hr.1.le]; congr 1; ring
      rw [ht₀_exp]
      have hcoeff : 6 / (6 * b + 5) = -(1 / (-b - 5 / 6)) := by
        have hden_ne : -b - 5 / 6 ≠ 0 := hden_pos.ne'
        have h6b5_eq : 6 * b + 5 = -6 * (-b - 5 / 6) := by ring
        rw [h6b5_eq]
        field_simp [hden_ne]
      rw [hcoeff]
      have hpos_inv : 0 ≤ 1 / (-b - 5 / 6) := by positivity
      linarith
    dsimp only [g₂] at hle2
    rw [intervalIntegral.integral_const_mul] at hle2
    exact hle2.trans (by
      calc (2 + u) ^ a * ∫ t in t₀..1, 6 * t ^ (6 * b + 4)
          ≤ (2 + u) ^ a * ((1 / (-b - 5 / 6)) * r ^ (b + 5 / 6)) :=
            mul_le_mul_of_nonneg_left hftc2 (Real.rpow_nonneg (by linarith) a)
        _ = (2 + u) ^ a * (1 / (-b - 5 / 6)) * r ^ (b + 5 / 6) := by ring)
  rw [hsplit]
  dsimp only [r] at hpart1 hpart2
  linarith only [hpart1, hpart2,
    show (2 + u) ^ a * (6 / 5 : ℝ) * (-v) ^ (b + 5 / 6) +
        (2 + u) ^ a * (1 / (-b - 5 / 6)) * (-v) ^ (b + 5 / 6) =
      (2 + u) ^ a * (6 / 5 + 1 / (-b - 5 / 6)) * (-v) ^ (b + 5 / 6) by ring]

/-- Sharp horizon lower bound
`epdRedshiftInt (-1/2) (-3/2) u v ≥ (1 / 6) * (2 + u)^(-1/2) * (-v)^(-2/3)`
for all `u > -1` and `v ∈ (-1, 0)`. -/
lemma epdRedshiftInt_v1_ge {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    (1 / 6 : ℝ) * (2 + u) ^ (-1 / 2 : ℝ) * (-v) ^ (-2 / 3 : ℝ) ≤
      epdRedshiftInt (-1 / 2) (-3 / 2) u v := by
  let r : ℝ := -v
  have hr : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [r]; linarith [hv.2], by dsimp [r]; linarith [hv.1]⟩
  let t₀ : ℝ := r ^ (1 / 6 : ℝ)
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos hr.1 _
  have ht₀_lt1 : t₀ < 1 := Real.rpow_lt_one hr.1.le hr.2 (by norm_num)
  have ht₀_pow6 : t₀ ^ 6 = r := by
    dsimp [t₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr.1.le]; norm_num
  let g : ℝ → ℝ := fun t => 6 * t ^ 4 * (3 + u - t ^ 6) ^ (-1 / 2 : ℝ) * (t ^ 6 - v) ^ (-3 / 2 : ℝ)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    intro t ht
    have ht6_le1 : t ^ 6 ≤ 1 := pow_le_one₀ ht.1 ht.2
    have ht6_nn : 0 ≤ t ^ 6 := pow_nonneg ht.1 6
    have hU_ne : 3 + u - t ^ 6 ≠ 0 := by linarith
    have hV_ne : t ^ 6 - v ≠ 0 := by linarith [hv.2]
    have hc1 : ContinuousAt (fun s : ℝ => 6 * s ^ 4) t :=
      (continuous_const.mul (continuous_pow 4 : Continuous fun s : ℝ => s ^ 4)).continuousAt
    have hc2 : ContinuousAt (fun s : ℝ => (3 + u - s ^ 6) ^ (-1 / 2 : ℝ)) t :=
      ContinuousAt.comp (g := fun y : ℝ => y ^ (-1 / 2 : ℝ)) (f := fun s : ℝ => 3 + u - s ^ 6)
        (Real.continuousAt_rpow_const _ _ (Or.inl hU_ne))
        (continuousAt_const.sub ((continuous_pow 6 : Continuous fun s : ℝ => s ^ 6).continuousAt))
    have hc3 : ContinuousAt (fun s : ℝ => (s ^ 6 - v) ^ (-3 / 2 : ℝ)) t :=
      ContinuousAt.comp (g := fun y : ℝ => y ^ (-3 / 2 : ℝ)) (f := fun s : ℝ => s ^ 6 - v)
        (Real.continuousAt_rpow_const _ _ (Or.inl hV_ne))
        (((continuous_pow 6 : Continuous fun s : ℝ => s ^ 6).continuousAt).sub continuousAt_const)
    exact ((hc1.mul hc2).mul hc3).continuousWithinAt
  have hge_sub : (∫ t in (0 : ℝ)..t₀, g t) ≤ epdRedshiftInt (-1 / 2) (-3 / 2) u v := by
    unfold epdRedshiftInt
    change _ ≤ ∫ t in Set.Ioo (0 : ℝ) 1, g t
    rw [← Measure.restrict_congr_set (Ioc_ae_eq_Ioo_red 0 1),
      ← intervalIntegral.integral_of_le zero_le_one,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((hg_cont.mono (Set.Icc_subset_Icc_right ht₀_lt1.le)).intervalIntegrable_of_Icc ht₀_pos.le)
        ((hg_cont.mono (Set.Icc_subset_Icc_left ht₀_pos.le)).intervalIntegrable_of_Icc ht₀_lt1.le)]
    have hnn2 : 0 ≤ ∫ t in t₀..1, g t := by
      refine intervalIntegral.integral_nonneg ht₀_lt1.le fun t ht => ?_
      have ht_pos : 0 < t := lt_of_lt_of_le ht₀_pos ht.1
      have ht6_le1 : t ^ 6 ≤ 1 := pow_le_one₀ ht_pos.le ht.2
      have ht6_nn : 0 ≤ t ^ 6 := pow_nonneg ht_pos.le 6
      exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _))
        (Real.rpow_nonneg (by linarith [hv.2]) _)
    linarith
  -- Lower bound on [0, t₀]
  have h2_inv : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-1 / 2 : ℝ) := by
    have hsq : ((1 / 2 : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-1 / 2 : ℝ)) 2, ← Real.rpow_mul zero_le_two]
      norm_num
    have habs := abs_le_of_sq_le4 (Real.rpow_nonneg zero_le_two _) hsq
    rwa [abs_of_pos (by norm_num)] at habs
  have h2_32 : (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (-3 / 2 : ℝ) := by
    have hsq : ((1 / 3 : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (-3 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-3 / 2 : ℝ)) 2, ← Real.rpow_mul zero_le_two]
      norm_num
    have habs := abs_le_of_sq_le4 (Real.rpow_nonneg zero_le_two _) hsq
    rwa [abs_of_pos (by norm_num)] at habs
  let c_low : ℝ := (1 / 6 : ℝ) * (2 + u) ^ (-1 / 2 : ℝ) * r ^ (-3 / 2 : ℝ)
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) t₀, c_low * (6 * t ^ 4) ≤ g t := by
    intro t ht
    have ht6_le_r : t ^ 6 ≤ r := by
      calc t ^ 6 ≤ t₀ ^ 6 := pow_le_pow_left₀ ht.1 ht.2 6
        _ = r := ht₀_pow6
    have ht6_nn : 0 ≤ t ^ 6 := pow_nonneg ht.1 6
    have hUa : (1 / 2 : ℝ) * (2 + u) ^ (-1 / 2 : ℝ) ≤ (3 + u - t ^ 6) ^ (-1 / 2 : ℝ) := by
      have hle : 3 + u - t ^ 6 ≤ 2 * (2 + u) := by linarith
      calc (1 / 2 : ℝ) * (2 + u) ^ (-1 / 2 : ℝ)
          ≤ (2 : ℝ) ^ (-1 / 2 : ℝ) * (2 + u) ^ (-1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h2_inv (Real.rpow_nonneg (by linarith) _)
        _ = (2 * (2 + u)) ^ (-1 / 2 : ℝ) :=
            (Real.mul_rpow zero_le_two (by linarith)).symm
        _ ≤ (3 + u - t ^ 6) ^ (-1 / 2 : ℝ) :=
            rpow_anti_of_nonpos (by linarith [ht6_le_r, hr.2]) hle (by norm_num)
    have hVb : (1 / 3 : ℝ) * r ^ (-3 / 2 : ℝ) ≤ (t ^ 6 - v) ^ (-3 / 2 : ℝ) := by
      have hle : t ^ 6 - v ≤ 2 * r := by dsimp [r]; linarith
      calc (1 / 3 : ℝ) * r ^ (-3 / 2 : ℝ)
          ≤ (2 : ℝ) ^ (-3 / 2 : ℝ) * r ^ (-3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h2_32 (Real.rpow_nonneg hr.1.le _)
        _ = (2 * r) ^ (-3 / 2 : ℝ) :=
            (Real.mul_rpow zero_le_two hr.1.le).symm
        _ ≤ (t ^ 6 - v) ^ (-3 / 2 : ℝ) :=
            rpow_anti_of_nonpos (by dsimp [r] at hr; linarith [hr.1]) hle (by norm_num)
    dsimp only [g, c_low]
    calc ((1 / 6 : ℝ) * (2 + u) ^ (-1 / 2 : ℝ) * r ^ (-3 / 2 : ℝ)) * (6 * t ^ 4)
        = (6 * t ^ 4) * (((1 / 2 : ℝ) * (2 + u) ^ (-1 / 2 : ℝ)) *
            ((1 / 3 : ℝ) * r ^ (-3 / 2 : ℝ))) := by ring
      _ ≤ (6 * t ^ 4) * ((3 + u - t ^ 6) ^ (-1 / 2 : ℝ) * (t ^ 6 - v) ^ (-3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hUa hVb (by positivity [hr.1])
              (Real.rpow_nonneg (by linarith [ht6_le_r, hr.2]) _))
            (mul_nonneg (by norm_num) (pow_nonneg ht.1 4))
      _ = 6 * t ^ 4 * (3 + u - t ^ 6) ^ (-1 / 2 : ℝ) * (t ^ 6 - v) ^ (-3 / 2 : ℝ) := by ring
  have hle_int : (∫ t in (0 : ℝ)..t₀, c_low * (6 * t ^ 4)) ≤ ∫ t in (0 : ℝ)..t₀, g t :=
    intervalIntegral.integral_mono_on ht₀_pos.le
      ((continuous_const.mul (continuous_const.mul (continuous_pow 4 : Continuous fun s : ℝ => s ^ 4))).intervalIntegrable (μ := volume) _ _)
      ((hg_cont.mono (Set.Icc_subset_Icc_right ht₀_lt1.le)).intervalIntegrable_of_Icc ht₀_pos.le)
      hpt
  have hftc1 : (∫ t in (0 : ℝ)..t₀, 6 * t ^ 4) = (6 / 5 : ℝ) * t₀ ^ 5 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) t₀,
        HasDerivAt (fun s : ℝ => (6 / 5 : ℝ) * s ^ 5) (6 * t ^ 4) t := by
      intro t _
      exact ((hasDerivAt_pow 5 t).const_mul (6 / 5 : ℝ)).congr_deriv (by push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul (continuous_pow 4 : Continuous fun s : ℝ => s ^ 4)).intervalIntegrable (μ := volume) _ _)]
    ring
  rw [intervalIntegral.integral_const_mul, hftc1] at hle_int
  have hrpow1 : r ^ (-3 / 2 : ℝ) * t₀ ^ 5 = r ^ (-2 / 3 : ℝ) := by
    dsimp [t₀]
    rw [← Real.rpow_natCast (r ^ (1 / 6 : ℝ)) 5, ← Real.rpow_mul hr.1.le,
      ← Real.rpow_add hr.1]
    congr 1; push_cast; ring
  have h1_65 : (1 : ℝ) ≤ 6 / 5 := by norm_num
  have hc_pos : 0 ≤ (1 / 6 : ℝ) * (2 + u) ^ (-1 / 2 : ℝ) * r ^ (-2 / 3 : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_nonneg hr.1.le _)
  calc (1 / 6 : ℝ) * (2 + u) ^ (-1 / 2 : ℝ) * (-v) ^ (-2 / 3 : ℝ)
      ≤ ((1 / 6 : ℝ) * (2 + u) ^ (-1 / 2 : ℝ) * r ^ (-2 / 3 : ℝ)) * (6 / 5 : ℝ) :=
        le_mul_of_one_le_right hc_pos h1_65
    _ = c_low * ((6 / 5 : ℝ) * t₀ ^ 5) := by
        dsimp [c_low]; rw [← hrpow1]; ring
    _ ≤ ∫ t in (0 : ℝ)..t₀, g t := hle_int
    _ ≤ epdRedshiftInt (-1 / 2) (-3 / 2) u v := hge_sub

-- Smoothness and exact derivatives of psiRedshiftSzek and etaRedshiftSzek
lemma contDiffOn_psiRedshiftSzek :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => psiRedshiftSzek p.1 p.2) epdDomain2 :=
  contDiffOn_const.mul (contDiffOn_epdRedshiftInt (-1 / 2) (-1 / 2))

lemma contDiffOn_dpsiRedshiftSzek_u :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => dpsiRedshiftSzek_u p.1 p.2) epdDomain2 :=
  contDiffOn_const.mul (contDiffOn_epdRedshiftInt (-3 / 2) (-1 / 2))

lemma contDiffOn_dpsiRedshiftSzek_v :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => dpsiRedshiftSzek_v p.1 p.2) epdDomain2 :=
  contDiffOn_const.mul (contDiffOn_epdRedshiftInt (-1 / 2) (-3 / 2))

lemma continuousOn_psiRedshiftSzek :
    ContinuousOn (fun p : ℝ × ℝ => psiRedshiftSzek p.1 p.2)
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0) :=
  continuousOn_const.mul (continuousOn_epdRedshiftInt_half (-1 / 2))

lemma continuousOn_dpsiRedshiftSzek_u :
    ContinuousOn (fun p : ℝ × ℝ => dpsiRedshiftSzek_u p.1 p.2)
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0) :=
  continuousOn_const.mul (continuousOn_epdRedshiftInt_half (-3 / 2))

lemma hasDerivAt_psiRedshiftSzek_u {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun t => psiRedshiftSzek t v) (dpsiRedshiftSzek_u u v) u := by
  unfold psiRedshiftSzek dpsiRedshiftSzek_u
  have h1 := (hasDerivAt_epdRedshiftInt_u (-1 / 2) (-1 / 2) hu hv).const_mul aRedshiftSzek
  exact h1.congr_deriv (by norm_num; ring)

lemma hasDerivAt_psiRedshiftSzek_v {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (psiRedshiftSzek u) (dpsiRedshiftSzek_v u v) v := by
  unfold psiRedshiftSzek dpsiRedshiftSzek_v
  have h1 := (hasDerivAt_epdRedshiftInt_v (-1 / 2) (-1 / 2) hu hv).const_mul aRedshiftSzek
  exact h1.congr_deriv (by norm_num; ring)

lemma hasDerivAt_dpsiRedshiftSzek_uu {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun t => dpsiRedshiftSzek_u t v) (d2psiRedshiftSzek_uu u v) u := by
  unfold dpsiRedshiftSzek_u d2psiRedshiftSzek_uu
  have h1 := (hasDerivAt_epdRedshiftInt_u (-3 / 2) (-1 / 2) hu hv).const_mul (-(aRedshiftSzek / 2))
  exact h1.congr_deriv (by norm_num; ring)

lemma hasDerivAt_dpsiRedshiftSzek_uv {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (dpsiRedshiftSzek_u u) (d2psiRedshiftSzek_uv u v) v := by
  unfold dpsiRedshiftSzek_u d2psiRedshiftSzek_uv
  have h1 := (hasDerivAt_epdRedshiftInt_v (-3 / 2) (-1 / 2) hu hv).const_mul (-(aRedshiftSzek / 2))
  exact h1.congr_deriv (by norm_num; ring)

lemma hasDerivAt_dpsiRedshiftSzek_vu {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun t => dpsiRedshiftSzek_v t v) (d2psiRedshiftSzek_uv u v) u := by
  unfold dpsiRedshiftSzek_v d2psiRedshiftSzek_uv
  have h1 := (hasDerivAt_epdRedshiftInt_u (-1 / 2) (-3 / 2) hu hv).const_mul (aRedshiftSzek / 2)
  exact h1.congr_deriv (by norm_num; ring)

lemma hasDerivAt_dpsiRedshiftSzek_vv {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (dpsiRedshiftSzek_v u) (d2psiRedshiftSzek_vv u v) v := by
  unfold dpsiRedshiftSzek_v d2psiRedshiftSzek_vv
  have h1 := (hasDerivAt_epdRedshiftInt_v (-1 / 2) (-3 / 2) hu hv).const_mul (aRedshiftSzek / 2)
  exact h1.congr_deriv (by norm_num; ring)

lemma hasDerivAt_d2psiRedshiftSzek_vvv {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (d2psiRedshiftSzek_vv u) (d3psiRedshiftSzek_vvv u v) v := by
  unfold d2psiRedshiftSzek_vv d3psiRedshiftSzek_vvv
  have h1 := (hasDerivAt_epdRedshiftInt_v (-1 / 2) (-5 / 2) hu hv).const_mul (3 * aRedshiftSzek / 4)
  exact h1.congr_deriv (by norm_num; ring)

lemma psiRedshiftSzek_wave_eq {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    2 * (3 + u - v) * d2psiRedshiftSzek_uv u v -
      dpsiRedshiftSzek_u u v + dpsiRedshiftSzek_v u v = 0 := by
  have hw := congrArg (fun x => aRedshiftSzek * x) (epdRedshiftInt_wave_eq hu hv)
  rw [mul_zero] at hw
  unfold d2psiRedshiftSzek_uv dpsiRedshiftSzek_u dpsiRedshiftSzek_v
  linarith only [hw]

def P_redshift (u v : ℝ) : ℝ := (3 + u - v) * (dpsiRedshiftSzek_u u v) ^ 2
def Q_redshift (u v : ℝ) : ℝ := -(3 + u - v) * (dpsiRedshiftSzek_v u v) ^ 2

lemma contDiffOn_P_redshift :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => P_redshift p.1 p.2) epdDomain2 :=
  (((contDiffOn_const.add contDiffOn_fst).sub contDiffOn_snd).mul
    (contDiffOn_dpsiRedshiftSzek_u.pow 2))

lemma contDiffOn_Q_redshift :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Q_redshift p.1 p.2) epdDomain2 :=
  ((((contDiffOn_const.add contDiffOn_fst).sub contDiffOn_snd).neg).mul
    (contDiffOn_dpsiRedshiftSzek_v.pow 2))

lemma continuousOn_P_redshift :
    ContinuousOn (fun p : ℝ × ℝ => P_redshift p.1 p.2)
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0) :=
  (((continuousOn_const.add continuousOn_fst).sub continuousOn_snd).mul
    (continuousOn_dpsiRedshiftSzek_u.pow 2))

lemma hasDerivAt_P_redshift_v {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (P_redshift u) (-dpsiRedshiftSzek_u u v * dpsiRedshiftSzek_v u v) v := by
  unfold P_redshift
  have h1 : HasDerivAt (fun s => 3 + u - s) (-1) v :=
    ((hasDerivAt_const v (3 + u)).sub (hasDerivAt_id v)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s => (dpsiRedshiftSzek_u u s) ^ 2)
      (2 * dpsiRedshiftSzek_u u v * d2psiRedshiftSzek_uv u v) v :=
    ((hasDerivAt_dpsiRedshiftSzek_uv hu hv).pow 2).congr_deriv (by push_cast; ring)
  have hm := h1.mul h2
  change HasDerivAt (fun s => (3 + u - s) * (dpsiRedshiftSzek_u u s) ^ 2) _ v at hm
  refine hm.congr_deriv ?_
  have hw := congrArg (fun x => dpsiRedshiftSzek_u u v * x) (psiRedshiftSzek_wave_eq hu hv)
  rw [mul_zero] at hw
  linarith [hw]

lemma hasDerivAt_Q_redshift_u {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun t => Q_redshift t v)
      (-dpsiRedshiftSzek_u u v * dpsiRedshiftSzek_v u v) u := by
  unfold Q_redshift
  have h1 : HasDerivAt (fun t => -(3 + t - v)) (-1) u :=
    ((((hasDerivAt_const u (3 : ℝ)).add (hasDerivAt_id u)).sub
      (hasDerivAt_const u v)).neg).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t => (dpsiRedshiftSzek_v t v) ^ 2)
      (2 * dpsiRedshiftSzek_v u v * d2psiRedshiftSzek_uv u v) u :=
    ((hasDerivAt_dpsiRedshiftSzek_vu hu hv).pow 2).congr_deriv (by push_cast; ring)
  have hm := h1.mul h2
  change HasDerivAt (fun t => -(3 + t - v) * (dpsiRedshiftSzek_v t v) ^ 2) _ u at hm
  refine hm.congr_deriv ?_
  have hw := congrArg (fun x => dpsiRedshiftSzek_v u v * x) (psiRedshiftSzek_wave_eq hu hv)
  rw [mul_zero] at hw
  linarith [hw]

/-- Joint Fréchet derivative of `etaRedshiftSzek` on `epdDomain2`. -/
lemma hasFDerivAt_etaRedshiftSzek {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ epdDomain2) :
    HasFDerivAt (fun p : ℝ × ℝ => etaRedshiftSzek p.1 p.2)
      ((-1 / (4 * (3 + p₀.1 - p₀.2)) + P_redshift p₀.1 p₀.2) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
       (1 / (4 * (3 + p₀.1 - p₀.2)) + Q_redshift p₀.1 p₀.2) •
        ContinuousLinearMap.snd ℝ ℝ ℝ) p₀ := by
  let _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01_red
  rcases p₀ with ⟨u₀, v₀⟩
  rcases hp₀ with ⟨hu₀, hv₀⟩
  change -1 < u₀ at hu₀
  change v₀ ∈ Set.Ioo (-3 / 2 : ℝ) 0 at hv₀
  have hU_pos : 0 < 3 + u₀ - v₀ := by linarith [hu₀, hv₀.2]
  have hd1 : HasFDerivAt (fun p : ℝ × ℝ => -(1 / 4 : ℝ) * Real.log (3 + p.1 - p.2))
      ((-1 / (4 * (3 + u₀ - v₀))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (1 / (4 * (3 + u₀ - v₀))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) := by
    have hlin0 := ((hasFDerivAt_const (3 : ℝ) (u₀, v₀)).add
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (u₀, v₀)))).sub
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (u₀, v₀)))
    change HasFDerivAt (fun p : ℝ × ℝ => 3 + p.1 - p.2) _ (u₀, v₀) at hlin0
    have hlog := ((Real.hasDerivAt_log hU_pos.ne').comp_hasFDerivAt (u₀, v₀) hlin0).const_mul
      (-(1 / 4 : ℝ))
    change HasFDerivAt (fun p : ℝ × ℝ => -(1 / 4 : ℝ) * Real.log (3 + p.1 - p.2)) _ (u₀, v₀)
      at hlog
    refine hlog.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨du, dv⟩; simp [smul_eq_mul]; field_simp [hU_pos.ne']
    ring
  have hQ0_cont : ContinuousOn (Q_redshift 0) (Set.Ioo (-3 / 2) 0) :=
    contDiffOn_Q_redshift.continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun _s hs => ⟨by norm_num, hs⟩)
  have hvIcc_sub : Set.uIcc (-1 / 2 : ℝ) v₀ ⊆ Set.Ioo (-3 / 2) 0 := by
    intro s hs
    rcases le_total (-1 / 2 : ℝ) v₀ with hle | hge
    · rw [Set.uIcc_of_le hle] at hs; exact ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hv₀.2⟩
    · rw [Set.uIcc_of_ge hge] at hs; exact ⟨lt_of_lt_of_le hv₀.1 hs.1, by linarith [hs.2]⟩
  have hd2_1d : HasDerivAt (fun v => ∫ s in (-1 / 2 : ℝ)..v, Q_redshift 0 s)
      (Q_redshift 0 v₀) v₀ :=
    intervalIntegral.integral_hasDerivAt_right
      ((hQ0_cont.mono hvIcc_sub).intervalIntegrable)
      (hQ0_cont.stronglyMeasurableAtFilter isOpen_Ioo _ hv₀)
      (hQ0_cont.continuousAt (isOpen_Ioo.mem_nhds hv₀))
  have hd2 : HasFDerivAt (fun p : ℝ × ℝ => ∫ s in (-1 / 2 : ℝ)..p.2, Q_redshift 0 s)
      ((Q_redshift 0 v₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) := by
    have hcomp := hd2_1d.comp_hasFDerivAt (u₀, v₀)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (u₀, v₀)))
    change HasFDerivAt (fun p : ℝ × ℝ => ∫ s in (-1 / 2 : ℝ)..p.2, Q_redshift 0 s) _ (u₀, v₀) at hcomp
    exact hcomp
  let δ : ℝ := min ((u₀ - (-1)) / 2) (min ((v₀ - (-3 / 2)) / 2) ((-v₀) / 2))
  have hδ_pos : 0 < δ :=
    lt_min (by linarith) (lt_min (by linarith [hv₀.1]) (by linarith [hv₀.2]))
  let S : Set (ℝ × ℝ) := Set.Icc (u₀ - δ) (u₀ + δ) ×ˢ Set.Icc (v₀ - δ) (v₀ + δ)
  have hS_nhds : S ∈ 𝓝 (u₀, v₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Icc_mem_nhds (by linarith) (by linarith))
      (Icc_mem_nhds (by linarith) (by linarith))
  let u₁ : ℝ := min 0 (u₀ - δ)
  let u₂ : ℝ := max 0 (u₀ + δ)
  have hu₁ : -1 < u₁ := by
    have : δ ≤ (u₀ - (-1)) / 2 := min_le_left _ _
    exact lt_min (by norm_num) (by linarith)
  have hv₁ : -3 / 2 < v₀ - δ := by
    have : δ ≤ (v₀ - (-3 / 2)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hv₂ : v₀ + δ < 0 := by
    have : δ ≤ (-v₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let K : Set (ℝ × ℝ) := Set.Icc u₁ u₂ ×ˢ Set.Icc (v₀ - δ) (v₀ + δ)
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_sub : K ⊆ epdDomain2 := fun q hq =>
    ⟨lt_of_lt_of_le hu₁ hq.1.1, lt_of_lt_of_le hv₁ hq.2.1, lt_of_le_of_lt hq.2.2 hv₂⟩
  have htau_K : ∀ p ∈ S, ∀ τ ∈ Set.Icc (0 : ℝ) 1, (τ * p.1, p.2) ∈ K := by
    intro p hp τ hτ
    refine ⟨⟨?_, ?_⟩, hp.2⟩
    · rcases le_total 0 p.1 with hp_nn | hp_np
      · exact le_trans (min_le_left _ _) (mul_nonneg hτ.1 hp_nn)
      · have : u₁ ≤ p.1 := le_trans (min_le_right _ _) hp.1.1
        nlinarith [hτ.1, hτ.2, hp_np]
    · rcases le_total 0 p.1 with hp_nn | hp_np
      · exact (mul_le_of_le_one_left hp_nn hτ.2).trans (le_trans hp.1.2 (le_max_right _ _))
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hτ.1 hp_np) (le_max_left _ _)
  let dP_u : ℝ → ℝ → ℝ := fun u v =>
    (dpsiRedshiftSzek_u u v) ^ 2 +
      2 * (3 + u - v) * dpsiRedshiftSzek_u u v * d2psiRedshiftSzek_uu u v
  let dP_v : ℝ → ℝ → ℝ := fun u v =>
    -dpsiRedshiftSzek_u u v * dpsiRedshiftSzek_v u v
  have hdP_fderiv : ∀ q ∈ epdDomain2,
      HasFDerivAt (fun r : ℝ × ℝ => P_redshift r.1 r.2)
        ((dP_u q.1 q.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (dP_v q.1 q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    intro q hq
    have hP_diff : DifferentiableAt ℝ (fun r : ℝ × ℝ => P_redshift r.1 r.2) q :=
      (contDiffOn_P_redshift.contDiffAt (isOpen_epdDomain2.mem_nhds hq)).differentiableAt (by simp)
    have hdu_q : HasDerivAt (fun t => P_redshift t q.2) (dP_u q.1 q.2) q.1 := by
      unfold P_redshift dP_u
      have h1 : HasDerivAt (fun t => 3 + t - q.2) 1 q.1 :=
        (((hasDerivAt_const q.1 (3 : ℝ)).add (hasDerivAt_id q.1)).sub
          (hasDerivAt_const q.1 q.2)).congr_deriv (by ring)
      have h2 := (hasDerivAt_dpsiRedshiftSzek_uu hq.1 hq.2).pow 2
      have hm := h1.mul h2
      change HasDerivAt (fun t => (3 + t - q.2) * (dpsiRedshiftSzek_u t q.2) ^ 2) _ q.1 at hm
      exact hm.congr_deriv (by dsimp; ring)
    have hdv_q : HasDerivAt (P_redshift q.1) (dP_v q.1 q.2) q.2 :=
      hasDerivAt_P_redshift_v hq.1 hq.2
    let L := fderiv ℝ (fun r : ℝ × ℝ => P_redshift r.1 r.2) q
    have hL10 : L (1, 0) = dP_u q.1 q.2 := by
      have hc := hP_diff.hasFDerivAt.comp_hasDerivAt q.1
        ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
      change HasDerivAt (fun t => P_redshift t q.2) (L (1, 0)) q.1 at hc
      exact hc.unique hdu_q
    have hL01 : L (0, 1) = dP_v q.1 q.2 := by
      have hc := hP_diff.hasFDerivAt.comp_hasDerivAt q.2
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
      change HasDerivAt (P_redshift q.1) (L (0, 1)) q.2 at hc
      exact hc.unique hdv_q
    refine hP_diff.hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨du, dv⟩
    have hd : ((du, dv) : ℝ × ℝ) = du • ((1 : ℝ), (0 : ℝ)) + dv • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hd]
    rw [map_add, map_smul, map_smul, hL10, hL01]
    simp [smul_eq_mul]; ring
  have hP_cont_K : ContinuousOn (fun q : ℝ × ℝ => P_redshift q.1 q.2) K :=
    contDiffOn_P_redshift.continuousOn.mono hK_sub
  have hdPu_cont_K : ContinuousOn (fun q : ℝ × ℝ => dP_u q.1 q.2) K := by
    have hsm : ContinuousOn (fun q : ℝ × ℝ => dP_u q.1 q.2) epdDomain2 :=
      (contDiffOn_dpsiRedshiftSzek_u.continuousOn.pow 2).add
        ((((continuousOn_const.mul ((continuousOn_const.add continuousOn_fst).sub continuousOn_snd)).mul
          contDiffOn_dpsiRedshiftSzek_u.continuousOn)).mul
          ((contDiffOn_const.mul (contDiffOn_epdRedshiftInt (-5 / 2) (-1 / 2))).continuousOn))
    exact hsm.mono hK_sub
  have hdPv_cont_K : ContinuousOn (fun q : ℝ × ℝ => dP_v q.1 q.2) K := by
    have hsm : ContinuousOn (fun q : ℝ × ℝ => dP_v q.1 q.2) epdDomain2 :=
      (contDiffOn_dpsiRedshiftSzek_u.continuousOn.neg).mul
        contDiffOn_dpsiRedshiftSzek_v.continuousOn
    exact hsm.mono hK_sub
  obtain ⟨M0, hM0⟩ := hK_comp.exists_bound_of_continuousOn hP_cont_K
  obtain ⟨M1, hM1⟩ := hK_comp.exists_bound_of_continuousOn hdPu_cont_K
  obtain ⟨M2, hM2⟩ := hK_comp.exists_bound_of_continuousOn hdPv_cont_K
  let U_abs : ℝ := max |u₁| |u₂|
  let F : ℝ × ℝ → ℝ → ℝ := fun p τ => p.1 * P_redshift (τ * p.1) p.2
  let F' : ℝ × ℝ → ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p τ =>
    (P_redshift (τ * p.1) p.2 + p.1 * τ * dP_u (τ * p.1) p.2) •
      ContinuousLinearMap.fst ℝ ℝ ℝ +
    (p.1 * dP_v (τ * p.1) p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let M_F' : ℝ := (|M0| + U_abs * |M1|) * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
    (U_abs * |M2|) * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖
  have hp₀_S : (u₀, v₀) ∈ S := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hu_abs_S : ∀ p ∈ S, |p.1| ≤ U_abs := by
    intro p hp; rw [abs_le]
    have h1 : u₁ ≤ p.1 := le_trans (min_le_right _ _) hp.1.1
    have h2 : p.1 ≤ u₂ := le_trans hp.1.2 (le_max_right _ _)
    exact ⟨by linarith [neg_abs_le u₁, le_max_left |u₁| |u₂|],
      by linarith [le_abs_self u₂, le_max_right |u₁| |u₂|]⟩
  have hd3_int := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (F := F) (F' := F') (x₀ := (u₀, v₀)) (s := S) (bound := fun _ => M_F')
    hS_nhds
    (Filter.eventually_of_mem hS_nhds fun p hp => by
      have hc : ContinuousOn (F p) (Set.Ioo 0 1) :=
        continuousOn_const.mul (ContinuousOn.comp (f := fun τ : ℝ => (τ * p.1, p.2)) hP_cont_K
          ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
          (fun τ hτ => htau_K p hp τ ⟨hτ.1.le, hτ.2.le⟩))
      exact hc.aestronglyMeasurable isOpen_Ioo.measurableSet)
    ?_ ?_ ?_ (integrable_const M_F') ?_
  · have hg_u_cont : ContinuousOn
        (fun τ : ℝ => P_redshift (τ * u₀) v₀ + u₀ * τ * dP_u (τ * u₀) v₀) (Set.Icc 0 1) :=
      (ContinuousOn.comp (f := fun τ : ℝ => (τ * u₀, v₀)) hP_cont_K
        ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
        (fun τ hτ => htau_K (u₀, v₀) hp₀_S τ hτ)).add
        ((continuousOn_const.mul continuousOn_id).mul
          (ContinuousOn.comp (f := fun τ : ℝ => (τ * u₀, v₀)) hdPu_cont_K
            ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
            (fun τ hτ => htau_K (u₀, v₀) hp₀_S τ hτ)))
    have hg_v_cont : ContinuousOn (fun τ : ℝ => u₀ * dP_v (τ * u₀) v₀) (Set.Icc 0 1) :=
      continuousOn_const.mul
        (ContinuousOn.comp (f := fun τ : ℝ => (τ * u₀, v₀)) hdPv_cont_K
          ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
          (fun τ hτ => htau_K (u₀, v₀) hp₀_S τ hτ))
    have hint_u : IntegrableOn
        (fun τ : ℝ => P_redshift (τ * u₀) v₀ + u₀ * τ * dP_u (τ * u₀) v₀) (Set.Ioo 0 1) volume :=
      hg_u_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hint_v : IntegrableOn (fun τ : ℝ => u₀ * dP_v (τ * u₀) v₀) (Set.Ioo 0 1) volume :=
      hg_v_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have heval_u : (∫ τ in Set.Ioo (0 : ℝ) 1,
        (P_redshift (τ * u₀) v₀ + u₀ * τ * dP_u (τ * u₀) v₀)) = P_redshift u₀ v₀ := by
      rw [← Measure.restrict_congr_set (Ioc_ae_eq_Ioo_red 0 1),
        ← intervalIntegral.integral_of_le zero_le_one]
      let H_u : ℝ → ℝ := fun τ => τ * P_redshift (τ * u₀) v₀
      have hftc : (∫ τ in (0 : ℝ)..1,
          (P_redshift (τ * u₀) v₀ + u₀ * τ * dP_u (τ * u₀) v₀)) = H_u 1 - H_u 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H_u)
          (f' := fun τ => P_redshift (τ * u₀) v₀ + u₀ * τ * dP_u (τ * u₀) v₀)
          (fun τ hτ => ?_) (hg_u_cont.intervalIntegrable_of_Icc zero_le_one)
        rw [Set.uIcc_of_le zero_le_one] at hτ
        have hq_in : (τ * u₀, v₀) ∈ epdDomain2 := hK_sub (htau_K (u₀, v₀) hp₀_S τ hτ)
        have hd_comp := (hdP_fderiv (τ * u₀, v₀) hq_in).comp_hasDerivAt τ
          (((hasDerivAt_id τ).mul_const u₀).prodMk (hasDerivAt_const τ v₀))
        change HasDerivAt (fun s => P_redshift (s * u₀) v₀) _ τ at hd_comp
        have hm := (hasDerivAt_id τ).mul hd_comp
        change HasDerivAt H_u _ τ at hm
        exact hm.congr_deriv (by simp [smul_eq_mul]; ring)
      rw [hftc]; dsimp [H_u]; rw [one_mul, one_mul, zero_mul, sub_zero]
    have heval_v : (∫ τ in Set.Ioo (0 : ℝ) 1, u₀ * dP_v (τ * u₀) v₀) =
        Q_redshift u₀ v₀ - Q_redshift 0 v₀ := by
      rw [← Measure.restrict_congr_set (Ioc_ae_eq_Ioo_red 0 1),
        ← intervalIntegral.integral_of_le zero_le_one]
      let H_v : ℝ → ℝ := fun τ => Q_redshift (τ * u₀) v₀
      have hftc : (∫ τ in (0 : ℝ)..1, u₀ * dP_v (τ * u₀) v₀) = H_v 1 - H_v 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H_v)
          (f' := fun τ => u₀ * dP_v (τ * u₀) v₀)
          (fun τ hτ => ?_) (hg_v_cont.intervalIntegrable_of_Icc zero_le_one)
        rw [Set.uIcc_of_le zero_le_one] at hτ
        have hq_in : (τ * u₀, v₀) ∈ epdDomain2 := hK_sub (htau_K (u₀, v₀) hp₀_S τ hτ)
        have hdQ := (hasDerivAt_Q_redshift_u hq_in.1 hq_in.2).comp τ
          ((hasDerivAt_id τ).mul_const u₀)
        change HasDerivAt H_v _ τ at hdQ
        exact hdQ.congr_deriv (by dsimp [dP_v]; ring)
      rw [hftc]; dsimp [H_v]; rw [one_mul, zero_mul]
    have heval_F' : (∫ τ in Set.Ioo (0 : ℝ) 1, F' (u₀, v₀) τ) =
        (P_redshift u₀ v₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (Q_redshift u₀ v₀ - Q_redshift 0 v₀) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      dsimp only [F']
      rw [integral_add (hint_u.smul_const _) (hint_v.smul_const _),
        integral_smul_const, integral_smul_const, heval_u, heval_v]
    rw [heval_F'] at hd3_int
    have hd3 : HasFDerivAt (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..p.1, P_redshift t p.2)
        ((P_redshift u₀ v₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
         (Q_redshift u₀ v₀ - Q_redshift 0 v₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u₀, v₀) := by
      have heq : (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..p.1, P_redshift t p.2) =
          (fun p : ℝ × ℝ => ∫ τ in Set.Ioo (0 : ℝ) 1, F p τ) := by
        ext p; exact intervalIntegral_zero_eq_setIntegral_Ioo01_red _ p.1
      rwa [heq]
    have htot0 := (hd1.add hd2).add hd3
    refine (htot0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)).congr_fderiv ?_
    · dsimp
      have hQ0_eq : (∫ s in (-1 / 2 : ℝ)..p.2, -((3 - s) * (dpsiRedshiftSzek_v 0 s) ^ 2)) =
          ∫ s in (-1 / 2 : ℝ)..p.2, Q_redshift 0 s := by
        congr 1; ext s; unfold Q_redshift; ring
      unfold etaRedshiftSzek P_redshift
      rw [hQ0_eq]
    · apply ContinuousLinearMap.ext; rintro ⟨du, dv⟩; simp [smul_eq_mul]; ring
  · have hc : ContinuousOn (F (u₀, v₀)) (Set.Icc 0 1) :=
      continuousOn_const.mul (hP_cont_K.comp
        ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
        (fun τ hτ => htau_K (u₀, v₀) hp₀_S τ hτ))
    exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  · have hc : ContinuousOn (F' (u₀, v₀)) (Set.Icc 0 1) :=
      (((ContinuousOn.comp (f := fun τ : ℝ => (τ * u₀, v₀)) hP_cont_K
          ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
          (fun τ hτ => htau_K (u₀, v₀) hp₀_S τ hτ)).add
        ((continuousOn_const.mul continuousOn_id).mul
          (ContinuousOn.comp (f := fun τ : ℝ => (τ * u₀, v₀)) hdPu_cont_K
            ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
            (fun τ hτ => htau_K (u₀, v₀) hp₀_S τ hτ)))).smul continuousOn_const).add
      ((continuousOn_const.mul
        (ContinuousOn.comp (f := fun τ : ℝ => (τ * u₀, v₀)) hdPv_cont_K
          ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
          (fun τ hτ => htau_K (u₀, v₀) hp₀_S τ hτ))).smul continuousOn_const)
    exact (hc.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable isOpen_Ioo.measurableSet
  · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with τ hτ p hp
    dsimp only [F', M_F']
    have hqK := htau_K p hp τ ⟨hτ.1.le, hτ.2.le⟩
    have h0_le : |P_redshift (τ * p.1) p.2| ≤ |M0| :=
      (Real.norm_eq_abs _ ▸ hM0 _ hqK).trans (le_abs_self _)
    have h1_le : |dP_u (τ * p.1) p.2| ≤ |M1| :=
      (Real.norm_eq_abs _ ▸ hM1 _ hqK).trans (le_abs_self _)
    have h2_le : |dP_v (τ * p.1) p.2| ≤ |M2| :=
      (Real.norm_eq_abs _ ▸ hM2 _ hqK).trans (le_abs_self _)
    have hu_le := hu_abs_S p hp
    have hτ1 : |τ| ≤ 1 := by rw [abs_of_pos hτ.1]; exact hτ.2.le
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (abs_add_le _ _).trans (add_le_add h0_le ?_)
      rw [abs_mul, abs_mul]
      have hpτ : |p.1| * |τ| ≤ U_abs := by
        calc |p.1| * |τ| ≤ U_abs * 1 :=
              mul_le_mul hu_le hτ1 (abs_nonneg _) (le_max_of_le_left (abs_nonneg _))
          _ = U_abs := mul_one _
      exact mul_le_mul hpτ h1_le (abs_nonneg _) (le_max_of_le_left (abs_nonneg _))
    · rw [norm_smul, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_mul hu_le h2_le (abs_nonneg _) (le_max_of_le_left (abs_nonneg _))
  · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with τ hτ p hp
    dsimp only [F, F']
    have hq_in : (τ * p.1, p.2) ∈ epdDomain2 := hK_sub (htau_K p hp τ ⟨hτ.1.le, hτ.2.le⟩)
    have hmap : HasFDerivAt (fun q : ℝ × ℝ => (τ * q.1, q.2))
        ((τ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).const_mul τ).prodMk
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p))
    have hcomp := (hdP_fderiv (τ * p.1, p.2) hq_in).comp p hmap
    change HasFDerivAt (fun q : ℝ × ℝ => P_redshift (τ * q.1) q.2) _ p at hcomp
    have hm := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := p)).mul hcomp
    change HasFDerivAt (fun q : ℝ × ℝ => q.1 * P_redshift (τ * q.1) q.2) _ p at hm
    refine hm.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨du, dv⟩; simp [smul_eq_mul]; ring

/-- Joint `C^∞` smoothness of `etaRedshiftSzek` on `epdDomain2`. -/
lemma contDiffOn_etaRedshiftSzek :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => etaRedshiftSzek p.1 p.2) epdDomain2 := by
  rw [contDiffOn_infty_iff_fderiv_of_isOpen isOpen_epdDomain2]
  refine ⟨fun p hp => (hasFDerivAt_etaRedshiftSzek hp).differentiableAt.differentiableWithinAt, ?_⟩
  have hinv_u : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => -1 / (4 * (3 + p.1 - p.2))) epdDomain2 :=
    contDiffOn_const.div
      (contDiffOn_const.mul ((contDiffOn_const.add contDiffOn_fst).sub contDiffOn_snd))
      (fun p hp => by have h1 : -1 < p.1 := hp.1; have h2 : p.2 < 0 := hp.2.2; linarith)
  have hinv_v : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => 1 / (4 * (3 + p.1 - p.2))) epdDomain2 :=
    contDiffOn_const.div
      (contDiffOn_const.mul ((contDiffOn_const.add contDiffOn_fst).sub contDiffOn_snd))
      (fun p hp => by have h1 : -1 < p.1 := hp.1; have h2 : p.2 < 0 := hp.2.2; linarith)
  let L : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p =>
    ((-1 / (4 * (3 + p.1 - p.2)) + P_redshift p.1 p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
    ((1 / (4 * (3 + p.1 - p.2)) + Q_redshift p.1 p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL_sm : ContDiffOn ℝ (⊤ : ℕ∞) L epdDomain2 :=
    ((hinv_u.add contDiffOn_P_redshift).smul contDiffOn_const).add
      ((hinv_v.add contDiffOn_Q_redshift).smul contDiffOn_const)
  exact hL_sm.congr fun p hp => (hasFDerivAt_etaRedshiftSzek hp).fderiv

lemma hasDerivAt_etaRedshiftSzek_u {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun t => etaRedshiftSzek t v)
      (-1 / (4 * (3 + u - v)) + P_redshift u v) u := by
  have hf := hasFDerivAt_etaRedshiftSzek (p₀ := (u, v)) ⟨hu, hv⟩
  have hcomp := hf.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u v))
  change HasDerivAt (fun t => etaRedshiftSzek t v) _ u at hcomp
  exact hcomp.congr_deriv (by simp)

lemma hasDerivAt_etaRedshiftSzek_v {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (etaRedshiftSzek u)
      (1 / (4 * (3 + u - v)) + Q_redshift u v) v := by
  have hf := hasFDerivAt_etaRedshiftSzek (p₀ := (u, v)) ⟨hu, hv⟩
  have hcomp := hf.comp_hasDerivAt v ((hasDerivAt_const v u).prodMk (hasDerivAt_id v))
  change HasDerivAt (etaRedshiftSzek u) _ v at hcomp
  exact hcomp.congr_deriv (by simp)

lemma hasDerivAt_detaRedshiftSzek_vu {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun t => deriv (etaRedshiftSzek t) v)
      (-1 / (4 * (3 + u - v) ^ 2) - dpsiRedshiftSzek_u u v * dpsiRedshiftSzek_v u v) u := by
  have hU_pos : 0 < 3 + u - v := by linarith [hu, hv.2]
  have hev : (fun t => deriv (etaRedshiftSzek t) v) =ᶠ[𝓝 u]
      fun t => 1 / (4 * (3 + t - v)) + Q_redshift t v := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with t ht
    exact (hasDerivAt_etaRedshiftSzek_v ht hv).deriv
  have h1 : HasDerivAt (fun t => 1 / (4 * (3 + t - v))) (-1 / (4 * (3 + u - v) ^ 2)) u := by
    have hlin : HasDerivAt (fun t => 4 * (3 + t - v)) 4 u :=
      ((((hasDerivAt_const u (3 : ℝ)).add (hasDerivAt_id u)).sub
        (hasDerivAt_const u v)).const_mul 4).congr_deriv (by ring)
    have hinv := hlin.inv (by positivity)
    change HasDerivAt (fun t => (4 * (3 + t - v))⁻¹) _ u at hinv
    simpa only [one_div] using hinv.congr_deriv (by field_simp [hU_pos.ne'])
  exact ((h1.add (hasDerivAt_Q_redshift_u hu hv)).congr_deriv (by ring)).congr_of_eventuallyEq hev

def sigmaRedshiftSzek (u v : ℝ) : ℝ := (1 / 2 : ℝ) * Real.log (3 + u - v)

lemma contDiffOn_sigmaRedshiftSzek :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => sigmaRedshiftSzek p.1 p.2) epdDomain2 :=
  contDiffOn_const.mul
    (((contDiffOn_const.add contDiffOn_fst).sub contDiffOn_snd).log
      fun p hp => by dsimp at *; have h1 : -1 < p.1 := hp.1; have h2 : p.2 < 0 := hp.2.2; linarith)

lemma continuousOn_sigmaRedshiftSzek :
    ContinuousOn (fun p : ℝ × ℝ => sigmaRedshiftSzek p.1 p.2)
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0) :=
  continuousOn_const.mul
    (((continuousOn_const.add continuousOn_fst).sub continuousOn_snd).log
      fun p hp => by dsimp at *; have h1 : -1 < p.1 := hp.1; have h2 : p.2 ≤ 0 := hp.2.2; linarith)

lemma hasDerivAt_sigmaRedshiftSzek_u {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun t => sigmaRedshiftSzek t v) (1 / (2 * (3 + u - v))) u := by
  have hU_pos : 0 < 3 + u - v := by linarith [hu, hv.2]
  have hlin : HasDerivAt (fun t => 3 + t - v) 1 u :=
    (((hasDerivAt_const u (3 : ℝ)).add (hasDerivAt_id u)).sub
      (hasDerivAt_const u v)).congr_deriv (by ring)
  exact ((hlin.log hU_pos.ne').const_mul (1 / 2 : ℝ)).congr_deriv (by field_simp [hU_pos.ne'])

lemma hasDerivAt_sigmaRedshiftSzek_v {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (sigmaRedshiftSzek u) (-1 / (2 * (3 + u - v))) v := by
  have hU_pos : 0 < 3 + u - v := by linarith [hu, hv.2]
  have hlin : HasDerivAt (fun s => 3 + u - s) (-1) v :=
    ((hasDerivAt_const v (3 + u)).sub (hasDerivAt_id v)).congr_deriv (by ring)
  exact ((hlin.log hU_pos.ne').const_mul (1 / 2 : ℝ)).congr_deriv
    (by field_simp [hU_pos.ne'])

/-- Exponential diagonal double-null metric data on `futureHorizonDomain4 = (-1, +∞)_u × (-1, 0)_v × ℝ²`
for the redshift Szekeres 4D pure-vacuum witness. -/
def redshiftSzekeresVacuumExpData4 : ExpDiagDoubleNullData4 where
  η := etaRedshiftSzek
  f₁ u v := (1 / 2 : ℝ) * Real.log (3 + u - v) - psiRedshiftSzek u v
  f₂ u v := (1 / 2 : ℝ) * Real.log (3 + u - v) + psiRedshiftSzek u v
  hη_smooth := contDiffOn_etaRedshiftSzek.mono horizonProd_subset_epdDomain2
  hf₁_smooth := (contDiffOn_sigmaRedshiftSzek.sub contDiffOn_psiRedshiftSzek).mono
    horizonProd_subset_epdDomain2
  hf₂_smooth := (contDiffOn_sigmaRedshiftSzek.add contDiffOn_psiRedshiftSzek).mono
    horizonProd_subset_epdDomain2

/-- Intrinsic 4D Lorentzian metric on `futureHorizonDomain4` of the redshift Szekeres pure-vacuum
witness (`g = -4 e^{2η} du dv + (3 + u - v)(e^{-2ψ} dx² + e^{2ψ} dy²)` up to factor `2`). -/
def redshiftSzekeresVacuumMetric4 : LorentzianMetric I₄ futureHorizonDomain4 :=
  redshiftSzekeresVacuumExpData4.toDiag.metric

/-- Canonical future time-orientation `∂_u + ∂_v` on `(futureHorizonDomain4, redshiftSzekeresVacuumMetric4)`. -/
def redshiftSzekeresVacuumTimeOrient4 : TimeOrientation4 redshiftSzekeresVacuumMetric4 :=
  redshiftSzekeresVacuumExpData4.toDiag.timeOrient

/-! ## Section 3: Pure Einstein Vacuum, Full Rank-6 Riemann Bivector Operator, and Non-Special Holonomy -/

private lemma vec4_at_0_red {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 0 = a := rfl
private lemma vec4_at_1_red {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 1 = b := rfl
private lemma vec4_at_2_red {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 2 = c := rfl
private lemma vec4_at_3_red {α : Type*} (a b c d : α) : (![a, b, c, d] : Fin 4 → α) 3 = d := rfl

lemma hasDerivAt_dsigmaRedshiftSzek_uu {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun t => 1 / (2 * (3 + t - v))) (-1 / (2 * (3 + u - v) ^ 2)) u := by
  have hU_pos : 0 < 3 + u - v := by linarith [hu, hv.2]
  have hlin : HasDerivAt (fun t => 2 * (3 + t - v)) 2 u :=
    ((((hasDerivAt_const u (3 : ℝ)).add (hasDerivAt_id u)).sub
      (hasDerivAt_const u v)).const_mul 2).congr_deriv (by ring)
  have hinv := hlin.inv (by positivity)
  have heq : (fun t => 1 / (2 * (3 + t - v))) = fun t => (2 * (3 + t - v))⁻¹ := by
    ext t; ring
  rw [heq]
  exact hinv.congr_deriv (by field_simp [hU_pos.ne'])

lemma hasDerivAt_dsigmaRedshiftSzek_vu {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun t => -1 / (2 * (3 + t - v))) (1 / (2 * (3 + u - v) ^ 2)) u := by
  have heq : (fun t => -1 / (2 * (3 + t - v))) = fun t => -(1 / (2 * (3 + t - v))) := by
    ext t; ring
  rw [heq]
  exact ((hasDerivAt_dsigmaRedshiftSzek_uu hu hv).neg).congr_deriv (by ring)

lemma hasDerivAt_dsigmaRedshiftSzek_vv {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-3 / 2 : ℝ) 0) :
    HasDerivAt (fun s => -1 / (2 * (3 + u - s))) (-1 / (2 * (3 + u - v) ^ 2)) v := by
  have hU_pos : 0 < 3 + u - v := by linarith [hu, hv.2]
  have hlin : HasDerivAt (fun s => 2 * (3 + u - s)) (-2) v :=
    (((hasDerivAt_const v (3 + u)).sub (hasDerivAt_id v)).const_mul 2).congr_deriv (by ring)
  have hinv := (hlin.inv (by positivity)).neg
  have heq : (fun s => -1 / (2 * (3 + u - s))) = fun s => -((2 * (3 + u - s))⁻¹) := by
    ext s; ring
  rw [heq]
  exact hinv.congr_deriv (by field_simp [hU_pos.ne'])

private lemma pderiv4_comp_coords01_red (ϕ : ℝ → ℝ → ℝ) (z : Vec4)
    (hϕ : DifferentiableAt ℝ (fun p : ℝ × ℝ => ϕ p.1 p.2) (z 0, z 1)) :
    pderiv4 0 (fun w : Vec4 => ϕ (w 0) (w 1)) z = deriv (fun t => ϕ t (z 1)) (z 0) ∧
    pderiv4 1 (fun w : Vec4 => ϕ (w 0) (w 1)) z = deriv (ϕ (z 0)) (z 1) := by
  let proj01 : Vec4 →L[ℝ] ℝ × ℝ := (coordCLM4 0).prod (coordCLM4 1)
  have hp_eq : proj01 z = (z 0, z 1) := by ext <;> simp [proj01, coordCLM4_apply]
  have hϕ' : HasFDerivAt (fun p : ℝ × ℝ => ϕ p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => ϕ p.1 p.2) (z 0, z 1)) (proj01 z) := by
    rw [hp_eq]; exact hϕ.hasFDerivAt
  have hcomp0 := hϕ'.comp z proj01.hasFDerivAt
  have hfeq : ((fun p : ℝ × ℝ => ϕ p.1 p.2) ∘ proj01) = (fun w : Vec4 => ϕ (w 0) (w 1)) := by
    ext w; simp [proj01, coordCLM4_apply]
  rw [hfeq] at hcomp0
  have hcomp := hcomp0
  have hdu := (hϕ.hasFDerivAt).comp_hasDerivAt (z 0)
    ((hasDerivAt_id (z 0)).prodMk (hasDerivAt_const (z 0) (z 1)))
  have hdu_eq : ((fun p : ℝ × ℝ => ϕ p.1 p.2) ∘ fun t : ℝ => (id t, z 1)) =
      (fun t : ℝ => ϕ t (z 1)) := rfl
  rw [hdu_eq] at hdu
  have hdv := (hϕ.hasFDerivAt).comp_hasDerivAt (z 1)
    ((hasDerivAt_const (z 1) (z 0)).prodMk (hasDerivAt_id (z 1)))
  have hdv_eq : ((fun p : ℝ × ℝ => ϕ p.1 p.2) ∘ Prod.mk (z 0)) = ϕ (z 0) := rfl
  rw [hdv_eq] at hdv
  refine ⟨?_, ?_⟩
  · unfold pderiv4
    have hπ0 : proj01 (basisVec4 0) = (1, 0) := by
      ext <;> simp [proj01, coordCLM4_apply, basisVec4_apply]
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hπ0, ← hdu.deriv]
  · unfold pderiv4
    have hπ1 : proj01 (basisVec4 1) = (0, 1) := by
      ext <;> simp [proj01, coordCLM4_apply, basisVec4_apply]
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hπ1, ← hdv.deriv]

lemma redshiftSzekeresVacuumExpData4_partials
    {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4)) :
    let E := redshiftSzekeresVacuumExpData4
    let u := z 0
    let v := z 1
    let U := 3 + u - v
    pderiv4 0 E.η4 z = -1 / (4 * U) + U * (dpsiRedshiftSzek_u u v) ^ 2 ∧
    pderiv4 1 E.η4 z = 1 / (4 * U) - U * (dpsiRedshiftSzek_v u v) ^ 2 ∧
    pderiv4 0 (pderiv4 1 E.η4) z =
      -1 / (4 * U ^ 2) - dpsiRedshiftSzek_u u v * dpsiRedshiftSzek_v u v ∧
    pderiv4 0 E.f₁4 z = 1 / (2 * U) - dpsiRedshiftSzek_u u v ∧
    pderiv4 0 E.f₂4 z = 1 / (2 * U) + dpsiRedshiftSzek_u u v ∧
    pderiv4 1 E.f₁4 z = -1 / (2 * U) - dpsiRedshiftSzek_v u v ∧
    pderiv4 1 E.f₂4 z = -1 / (2 * U) + dpsiRedshiftSzek_v u v ∧
    pderiv4 0 (pderiv4 0 E.f₁4) z = -1 / (2 * U ^ 2) - d2psiRedshiftSzek_uu u v ∧
    pderiv4 0 (pderiv4 0 E.f₂4) z = -1 / (2 * U ^ 2) + d2psiRedshiftSzek_uu u v ∧
    pderiv4 0 (pderiv4 1 E.f₁4) z = 1 / (2 * U ^ 2) - d2psiRedshiftSzek_uv u v ∧
    pderiv4 0 (pderiv4 1 E.f₂4) z = 1 / (2 * U ^ 2) + d2psiRedshiftSzek_uv u v ∧
    pderiv4 1 (pderiv4 1 E.f₁4) z = -1 / (2 * U ^ 2) - d2psiRedshiftSzek_vv u v ∧
    pderiv4 1 (pderiv4 1 E.f₂4) z = -1 / (2 * U ^ 2) + d2psiRedshiftSzek_vv u v := by
  intro E u v U
  have hmem_epd : ∀ w ∈ (futureHorizonDomain4 : Set Vec4), (w 0, w 1) ∈ epdDomain2 :=
    fun w hw => ⟨hw.1, by linarith [hw.2.1], hw.2.2⟩
  have hz_epd := hmem_epd z hz
  have hη_p : ∀ w ∈ (futureHorizonDomain4 : Set Vec4),
      pderiv4 0 E.η4 w = -1 / (4 * (3 + w 0 - w 1)) + P_redshift (w 0) (w 1) ∧
      pderiv4 1 E.η4 w = 1 / (4 * (3 + w 0 - w 1)) + Q_redshift (w 0) (w 1) := by
    intro w hw
    have hw_epd := hmem_epd w hw
    have hdiff := (contDiffOn_etaRedshiftSzek.contDiffAt
      (isOpen_epdDomain2.mem_nhds hw_epd)).differentiableAt (by simp)
    obtain ⟨hp0, hp1⟩ := pderiv4_comp_coords01_red etaRedshiftSzek w hdiff
    exact ⟨hp0.trans (hasDerivAt_etaRedshiftSzek_u hw_epd.1 hw_epd.2).deriv,
      hp1.trans (hasDerivAt_etaRedshiftSzek_v hw_epd.1 hw_epd.2).deriv⟩
  have hf₁_p : ∀ w ∈ (futureHorizonDomain4 : Set Vec4),
      pderiv4 0 E.f₁4 w = 1 / (2 * (3 + w 0 - w 1)) - dpsiRedshiftSzek_u (w 0) (w 1) ∧
      pderiv4 1 E.f₁4 w = -1 / (2 * (3 + w 0 - w 1)) - dpsiRedshiftSzek_v (w 0) (w 1) := by
    intro w hw
    have hw_epd := hmem_epd w hw
    have hdiff := ((contDiffOn_sigmaRedshiftSzek.sub contDiffOn_psiRedshiftSzek).contDiffAt
      (isOpen_epdDomain2.mem_nhds hw_epd)).differentiableAt (by simp)
    obtain ⟨hp0, hp1⟩ := pderiv4_comp_coords01_red
      (fun u v => sigmaRedshiftSzek u v - psiRedshiftSzek u v) w hdiff
    have hd0 := (hasDerivAt_sigmaRedshiftSzek_u hw_epd.1 hw_epd.2).sub
      (hasDerivAt_psiRedshiftSzek_u hw_epd.1 hw_epd.2)
    have hd1 := (hasDerivAt_sigmaRedshiftSzek_v hw_epd.1 hw_epd.2).sub
      (hasDerivAt_psiRedshiftSzek_v hw_epd.1 hw_epd.2)
    exact ⟨hp0.trans hd0.deriv, hp1.trans hd1.deriv⟩
  have hf₂_p : ∀ w ∈ (futureHorizonDomain4 : Set Vec4),
      pderiv4 0 E.f₂4 w = 1 / (2 * (3 + w 0 - w 1)) + dpsiRedshiftSzek_u (w 0) (w 1) ∧
      pderiv4 1 E.f₂4 w = -1 / (2 * (3 + w 0 - w 1)) + dpsiRedshiftSzek_v (w 0) (w 1) := by
    intro w hw
    have hw_epd := hmem_epd w hw
    have hdiff := ((contDiffOn_sigmaRedshiftSzek.add contDiffOn_psiRedshiftSzek).contDiffAt
      (isOpen_epdDomain2.mem_nhds hw_epd)).differentiableAt (by simp)
    obtain ⟨hp0, hp1⟩ := pderiv4_comp_coords01_red
      (fun u v => sigmaRedshiftSzek u v + psiRedshiftSzek u v) w hdiff
    have hd0 := (hasDerivAt_sigmaRedshiftSzek_u hw_epd.1 hw_epd.2).add
      (hasDerivAt_psiRedshiftSzek_u hw_epd.1 hw_epd.2)
    have hd1 := (hasDerivAt_sigmaRedshiftSzek_v hw_epd.1 hw_epd.2).add
      (hasDerivAt_psiRedshiftSzek_v hw_epd.1 hw_epd.2)
    exact ⟨hp0.trans hd0.deriv, hp1.trans hd1.deriv⟩
  have hinv2_u_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => 1 / (2 * (3 + p.1 - p.2))) epdDomain2 :=
    contDiffOn_const.div
      (contDiffOn_const.mul ((contDiffOn_const.add contDiffOn_fst).sub contDiffOn_snd))
      (fun p hp => by dsimp at *; have h1 : -1 < p.1 := hp.1; have h2 : p.2 < 0 := hp.2.2; linarith)
  have hinv2_v_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => -1 / (2 * (3 + p.1 - p.2))) epdDomain2 :=
    contDiffOn_const.div
      (contDiffOn_const.mul ((contDiffOn_const.add contDiffOn_fst).sub contDiffOn_snd))
      (fun p hp => by dsimp at *; have h1 : -1 < p.1 := hp.1; have h2 : p.2 < 0 := hp.2.2; linarith)
  have hinv4_v_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => 1 / (4 * (3 + p.1 - p.2))) epdDomain2 :=
    contDiffOn_const.div
      (contDiffOn_const.mul ((contDiffOn_const.add contDiffOn_fst).sub contDiffOn_snd))
      (fun p hp => by dsimp at *; have h1 : -1 < p.1 := hp.1; have h2 : p.2 < 0 := hp.2.2; linarith)
  have hη01 : pderiv4 0 (pderiv4 1 E.η4) z =
      -1 / (4 * U ^ 2) - dpsiRedshiftSzek_u u v * dpsiRedshiftSzek_v u v := by
    have hev : pderiv4 1 E.η4 =ᶠ[𝓝 z]
        fun w : Vec4 => 1 / (4 * (3 + w 0 - w 1)) + Q_redshift (w 0) (w 1) := by
      filter_upwards [futureHorizonDomain4.isOpen.mem_nhds hz] with w hw
      exact (hη_p w hw).2
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    have hdiff := (((hinv4_v_sm.add contDiffOn_Q_redshift).contDiffAt
      (isOpen_epdDomain2.mem_nhds hz_epd)).differentiableAt (by simp))
    rw [(pderiv4_comp_coords01_red (fun u v => 1 / (4 * (3 + u - v)) + Q_redshift u v) z hdiff).1]
    have hev_u : (fun t => 1 / (4 * (3 + t - v)) + Q_redshift t v) =ᶠ[𝓝 u]
        fun t => deriv (etaRedshiftSzek t) v := by
      filter_upwards [isOpen_Ioi.mem_nhds hz_epd.1] with t ht
      exact (hasDerivAt_etaRedshiftSzek_v ht hz_epd.2).deriv.symm
    rw [hev_u.deriv_eq]
    exact (hasDerivAt_detaRedshiftSzek_vu hz_epd.1 hz_epd.2).deriv
  have hf₁00 : pderiv4 0 (pderiv4 0 E.f₁4) z =
      -1 / (2 * U ^ 2) - d2psiRedshiftSzek_uu u v := by
    have hev : pderiv4 0 E.f₁4 =ᶠ[𝓝 z]
        fun w : Vec4 => 1 / (2 * (3 + w 0 - w 1)) - dpsiRedshiftSzek_u (w 0) (w 1) := by
      filter_upwards [futureHorizonDomain4.isOpen.mem_nhds hz] with w hw
      exact (hf₁_p w hw).1
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    have hdiff := (((hinv2_u_sm.sub contDiffOn_dpsiRedshiftSzek_u).contDiffAt
      (isOpen_epdDomain2.mem_nhds hz_epd)).differentiableAt (by simp))
    rw [(pderiv4_comp_coords01_red
      (fun u v => 1 / (2 * (3 + u - v)) - dpsiRedshiftSzek_u u v) z hdiff).1]
    exact ((hasDerivAt_dsigmaRedshiftSzek_uu hz_epd.1 hz_epd.2).sub
      (hasDerivAt_dpsiRedshiftSzek_uu hz_epd.1 hz_epd.2)).deriv
  have hf₂00 : pderiv4 0 (pderiv4 0 E.f₂4) z =
      -1 / (2 * U ^ 2) + d2psiRedshiftSzek_uu u v := by
    have hev : pderiv4 0 E.f₂4 =ᶠ[𝓝 z]
        fun w : Vec4 => 1 / (2 * (3 + w 0 - w 1)) + dpsiRedshiftSzek_u (w 0) (w 1) := by
      filter_upwards [futureHorizonDomain4.isOpen.mem_nhds hz] with w hw
      exact (hf₂_p w hw).1
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    have hdiff := (((hinv2_u_sm.add contDiffOn_dpsiRedshiftSzek_u).contDiffAt
      (isOpen_epdDomain2.mem_nhds hz_epd)).differentiableAt (by simp))
    rw [(pderiv4_comp_coords01_red
      (fun u v => 1 / (2 * (3 + u - v)) + dpsiRedshiftSzek_u u v) z hdiff).1]
    exact ((hasDerivAt_dsigmaRedshiftSzek_uu hz_epd.1 hz_epd.2).add
      (hasDerivAt_dpsiRedshiftSzek_uu hz_epd.1 hz_epd.2)).deriv
  have hf₁01 : pderiv4 0 (pderiv4 1 E.f₁4) z =
      1 / (2 * U ^ 2) - d2psiRedshiftSzek_uv u v := by
    have hev : pderiv4 1 E.f₁4 =ᶠ[𝓝 z]
        fun w : Vec4 => -1 / (2 * (3 + w 0 - w 1)) - dpsiRedshiftSzek_v (w 0) (w 1) := by
      filter_upwards [futureHorizonDomain4.isOpen.mem_nhds hz] with w hw
      exact (hf₁_p w hw).2
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    have hdiff := (((hinv2_v_sm.sub contDiffOn_dpsiRedshiftSzek_v).contDiffAt
      (isOpen_epdDomain2.mem_nhds hz_epd)).differentiableAt (by simp))
    rw [(pderiv4_comp_coords01_red
      (fun u v => -1 / (2 * (3 + u - v)) - dpsiRedshiftSzek_v u v) z hdiff).1]
    exact ((hasDerivAt_dsigmaRedshiftSzek_vu hz_epd.1 hz_epd.2).sub
      (hasDerivAt_dpsiRedshiftSzek_vu hz_epd.1 hz_epd.2)).deriv
  have hf₂01 : pderiv4 0 (pderiv4 1 E.f₂4) z =
      1 / (2 * U ^ 2) + d2psiRedshiftSzek_uv u v := by
    have hev : pderiv4 1 E.f₂4 =ᶠ[𝓝 z]
        fun w : Vec4 => -1 / (2 * (3 + w 0 - w 1)) + dpsiRedshiftSzek_v (w 0) (w 1) := by
      filter_upwards [futureHorizonDomain4.isOpen.mem_nhds hz] with w hw
      exact (hf₂_p w hw).2
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    have hdiff := (((hinv2_v_sm.add contDiffOn_dpsiRedshiftSzek_v).contDiffAt
      (isOpen_epdDomain2.mem_nhds hz_epd)).differentiableAt (by simp))
    rw [(pderiv4_comp_coords01_red
      (fun u v => -1 / (2 * (3 + u - v)) + dpsiRedshiftSzek_v u v) z hdiff).1]
    exact ((hasDerivAt_dsigmaRedshiftSzek_vu hz_epd.1 hz_epd.2).add
      (hasDerivAt_dpsiRedshiftSzek_vu hz_epd.1 hz_epd.2)).deriv
  have hf₁11 : pderiv4 1 (pderiv4 1 E.f₁4) z =
      -1 / (2 * U ^ 2) - d2psiRedshiftSzek_vv u v := by
    have hev : pderiv4 1 E.f₁4 =ᶠ[𝓝 z]
        fun w : Vec4 => -1 / (2 * (3 + w 0 - w 1)) - dpsiRedshiftSzek_v (w 0) (w 1) := by
      filter_upwards [futureHorizonDomain4.isOpen.mem_nhds hz] with w hw
      exact (hf₁_p w hw).2
    rw [pderiv4_eq_of_eventuallyEq hev 1]
    have hdiff := (((hinv2_v_sm.sub contDiffOn_dpsiRedshiftSzek_v).contDiffAt
      (isOpen_epdDomain2.mem_nhds hz_epd)).differentiableAt (by simp))
    rw [(pderiv4_comp_coords01_red
      (fun u v => -1 / (2 * (3 + u - v)) - dpsiRedshiftSzek_v u v) z hdiff).2]
    exact ((hasDerivAt_dsigmaRedshiftSzek_vv hz_epd.1 hz_epd.2).sub
      (hasDerivAt_dpsiRedshiftSzek_vv hz_epd.1 hz_epd.2)).deriv
  have hf₂11 : pderiv4 1 (pderiv4 1 E.f₂4) z =
      -1 / (2 * U ^ 2) + d2psiRedshiftSzek_vv u v := by
    have hev : pderiv4 1 E.f₂4 =ᶠ[𝓝 z]
        fun w : Vec4 => -1 / (2 * (3 + w 0 - w 1)) + dpsiRedshiftSzek_v (w 0) (w 1) := by
      filter_upwards [futureHorizonDomain4.isOpen.mem_nhds hz] with w hw
      exact (hf₂_p w hw).2
    rw [pderiv4_eq_of_eventuallyEq hev 1]
    have hdiff := (((hinv2_v_sm.add contDiffOn_dpsiRedshiftSzek_v).contDiffAt
      (isOpen_epdDomain2.mem_nhds hz_epd)).differentiableAt (by simp))
    rw [(pderiv4_comp_coords01_red
      (fun u v => -1 / (2 * (3 + u - v)) + dpsiRedshiftSzek_v u v) z hdiff).2]
    exact ((hasDerivAt_dsigmaRedshiftSzek_vv hz_epd.1 hz_epd.2).add
      (hasDerivAt_dpsiRedshiftSzek_vv hz_epd.1 hz_epd.2)).deriv
  have hP_eq : P_redshift u v = U * (dpsiRedshiftSzek_u u v) ^ 2 := rfl
  have hQ_eq : Q_redshift u v = -(U * (dpsiRedshiftSzek_v u v) ^ 2) := by
    dsimp [Q_redshift, U, u, v]; ring
  refine ⟨(hη_p z hz).1.trans (by rw [hP_eq]),
    (hη_p z hz).2.trans (by dsimp [U, u, v] at hQ_eq ⊢; linarith [hQ_eq]),
    hη01,
    (hf₁_p z hz).1, (hf₂_p z hz).1, (hf₁_p z hz).2, (hf₂_p z hz).2,
    hf₁00, hf₂00, hf₁01, hf₂01, hf₁11, hf₂11⟩

/-- The redshift Szekeres spacetime `(futureHorizonDomain4, redshiftSzekeresVacuumMetric4)` is an
exact four-dimensional pure Einstein vacuum spacetime (`Ric(g) = 0`). -/
theorem redshiftSzekeresVacuumMetric4_isVacuum :
    redshiftSzekeresVacuumMetric4.IsVacuum := by
  unfold redshiftSzekeresVacuumMetric4
  rw [ExpDiagDoubleNullData4.isVacuum_iff_ricciVal_zero]
  intro z hz
  obtain ⟨hη0, hη1, hη01, hf₁0, hf₂0, hf₁1, hf₂1, hf₁00, hf₂00, hf₁01, hf₂01, hf₁11, hf₂11⟩ :=
    redshiftSzekeresVacuumExpData4_partials hz
  have hU_pos : 0 < 3 + z 0 - z 1 := by linarith [hz.1, hz.2.2]
  have hU_ne : 3 + z 0 - z 1 ≠ 0 := hU_pos.ne'
  have hw := psiRedshiftSzek_wave_eq hz.1 ⟨by linarith [hz.2.1], hz.2.2⟩
  have hd2_uv : d2psiRedshiftSzek_uv (z 0) (z 1) =
      (dpsiRedshiftSzek_u (z 0) (z 1) - dpsiRedshiftSzek_v (z 0) (z 1)) /
        (2 * (3 + z 0 - z 1)) := by
    rw [eq_div_iff (by positivity)]
    linarith [hw]
  unfold ExpDiagDoubleNullData4.ricciVal
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fin.isValue, Matrix.of_apply, vec4_at_0_red, hη0, hf₁0, hf₂0, hf₁00, hf₂00]
    field_simp [hU_ne]; ring
  · simp only [Fin.isValue, Matrix.of_apply, vec4_at_0_red, vec4_at_1_red,
      hη01, hf₁0, hf₂0, hf₁1, hf₂1, hf₁01, hf₂01]
    field_simp [hU_ne]; ring
  · simp only [Fin.isValue, Matrix.of_apply, vec4_at_1_red, hη1, hf₁1, hf₂1, hf₁11, hf₂11]
    field_simp [hU_ne]; ring
  · simp only [Fin.isValue, Matrix.of_apply, vec4_at_2_red, hf₁0, hf₂0, hf₁1, hf₂1, hf₁01, hd2_uv]
    have hexp_ne : Real.exp (2 * redshiftSzekeresVacuumExpData4.η4 z) ≠ 0 :=
      (Real.exp_pos _).ne'
    field_simp [hU_ne, hexp_ne]; ring
  · simp only [Fin.isValue, Matrix.of_apply, vec4_at_3_red, hf₁0, hf₂0, hf₁1, hf₂1, hf₂01, hd2_uv]
    have hexp_ne : Real.exp (2 * redshiftSzekeresVacuumExpData4.η4 z) ≠ 0 :=
      (Real.exp_pos _).ne'
    field_simp [hU_ne, hexp_ne]; ring

/-- Exact semi-orthonormal curvature identities on `futureHorizonDomain4` for
`redshiftSzekeresVacuumExpData4`. -/
lemma redshiftSzekeresVacuum_orthRiemann_identities
    {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4)) (vp : ℝ) (hvp : vp ≠ 0) :
    let E := redshiftSzekeresVacuumExpData4
    let u := z 0
    let v := z 1
    let U := 3 + u - v
    let K_cr := -1 / (4 * U ^ 2) - dpsiRedshiftSzek_u u v * dpsiRedshiftSzek_v u v
    E.orthRiemann0101 z = K_cr / Real.exp (2 * E.η4 z) ∧
    E.orthRiemann2323 z = -K_cr / Real.exp (2 * E.η4 z) ∧
    E.orthRiemann0212 z = K_cr / (2 * Real.exp (2 * E.η4 z)) ∧
    E.orthRiemann0313 z = K_cr / (2 * Real.exp (2 * E.η4 z)) ∧
    E.orthRiemann0303 vp z =
      (vp ^ 2 / (4 * (Real.exp (2 * E.η4 z)) ^ 2)) *
        (d2psiRedshiftSzek_uu u v + (3 / (2 * U)) * dpsiRedshiftSzek_u u v -
          2 * U * (dpsiRedshiftSzek_u u v) ^ 3) ∧
    E.orthRiemann0202 vp z = -E.orthRiemann0303 vp z ∧
    E.orthRiemann1313 vp z =
      (d2psiRedshiftSzek_vv u v - (3 / (2 * U)) * dpsiRedshiftSzek_v u v +
        2 * U * (dpsiRedshiftSzek_v u v) ^ 3) / vp ^ 2 ∧
    E.orthRiemann1212 vp z = -E.orthRiemann1313 vp z := by
  intro E u v U K_cr
  obtain ⟨hη0, hη1, hη01, hf₁0, hf₂0, hf₁1, hf₂1, hf₁00, hf₂00, hf₁01, hf₂01, hf₁11, hf₂11⟩ :=
    redshiftSzekeresVacuumExpData4_partials hz
  have hU_ne : U ≠ 0 := by dsimp [U, u, v]; linarith [hz.1, hz.2.2]
  have heη_ne : Real.exp (2 * E.η4 z) ≠ 0 := (Real.exp_pos _).ne'
  have hw := psiRedshiftSzek_wave_eq hz.1 ⟨by linarith [hz.2.1], hz.2.2⟩
  have hd2_uv : d2psiRedshiftSzek_uv u v =
      (dpsiRedshiftSzek_u u v - dpsiRedshiftSzek_v u v) / (2 * U) := by
    rw [eq_div_iff (by dsimp [U, u, v]; linarith [hz.1, hz.2.2])]
    dsimp [U, u, v]; linarith [hw]
  dsimp only [K_cr, U, u, v] at hU_ne hd2_uv ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ExpDiagDoubleNullData4.orthRiemann0101
    rw [hη01]
  · unfold ExpDiagDoubleNullData4.orthRiemann2323
    rw [hf₁0, hf₂0, hf₁1, hf₂1]
    field_simp [hU_ne, heη_ne]; ring
  · unfold ExpDiagDoubleNullData4.orthRiemann0212
    rw [hf₁01, hf₁0, hf₁1, hd2_uv]
    field_simp [hU_ne, heη_ne]; ring
  · unfold ExpDiagDoubleNullData4.orthRiemann0313
    rw [hf₂01, hf₂0, hf₂1, hd2_uv]
    field_simp [hU_ne, heη_ne]; ring
  · unfold ExpDiagDoubleNullData4.orthRiemann0303
    rw [hf₂00, hf₂0, hη0]
    field_simp [hU_ne, heη_ne]; ring
  · unfold ExpDiagDoubleNullData4.orthRiemann0202 ExpDiagDoubleNullData4.orthRiemann0303
    rw [hf₁00, hf₁0, hf₂00, hf₂0, hη0]
    field_simp [hU_ne, heη_ne]; ring
  · unfold ExpDiagDoubleNullData4.orthRiemann1313
    rw [hf₂11, hf₂1, hη1]
    field_simp [hU_ne, hvp]; ring
  · unfold ExpDiagDoubleNullData4.orthRiemann1212 ExpDiagDoubleNullData4.orthRiemann1313
    rw [hf₁11, hf₁1, hf₂11, hf₂1, hη1]
    field_simp [hU_ne, hvp]; ring

private lemma epdRedshiftInt_refPoint_le_ten {a b : ℝ}
    (ha : a ≤ 0) (hb0 : b ≤ 0) (hb5 : -5 / 2 ≤ b) :
    epdRedshiftInt a b 0 (-1 / 2) ≤ 10 := by
  let _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01_red
  have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      6 * t ^ 4 * (3 + 0 - t ^ 6) ^ a * (t ^ 6 - (-1 / 2 : ℝ)) ^ b ≤ 8 * (6 * t ^ 4) := by
    intro t ht
    have ht_pos := ht.1
    have ht6 := t6_mem_Ioo ht
    have hUa : (3 + (0 : ℝ) - t ^ 6) ^ a ≤ 1 := by
      simpa using rpow_anti_of_nonpos zero_lt_one (by linarith [ht6.2]) ha
    have hVb : (t ^ 6 - (-1 / 2 : ℝ)) ^ b ≤ 8 := by
      have h1 : (t ^ 6 - (-1 / 2 : ℝ)) ^ b ≤ (1 / 2 : ℝ) ^ b :=
        rpow_anti_of_nonpos (by norm_num) (by linarith [ht6.1]) hb0
      have h2 : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ (-5 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hb5
      have h3 : (1 / 2 : ℝ) ^ (-5 / 2 : ℝ) ≤ 8 := by
        calc (1 / 2 : ℝ) ^ (-5 / 2 : ℝ)
            ≤ (1 / 2 : ℝ) ^ (-((3 : ℕ) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by push_cast; norm_num)
          _ = 8 := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
      exact h1.trans (h2.trans h3)
    calc 6 * t ^ 4 * (3 + 0 - t ^ 6) ^ a * (t ^ 6 - (-1 / 2 : ℝ)) ^ b
        = (6 * t ^ 4) * ((3 + 0 - t ^ 6) ^ a * (t ^ 6 - (-1 / 2 : ℝ)) ^ b) := by ring
      _ ≤ (6 * t ^ 4) * (1 * 8) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hUa hVb (Real.rpow_nonneg (by linarith [ht6.1]) _) zero_le_one)
            (by positivity)
      _ = 8 * (6 * t ^ 4) := by ring
  have hf_int : IntegrableOn
      (fun t => 6 * t ^ 4 * (3 + 0 - t ^ 6) ^ a * (t ^ 6 - (-1 / 2 : ℝ)) ^ b)
      (Set.Ioo 0 1) volume := by
    refine (integrable_const (48 : ℝ)).mono'
      ((((measurable_const.mul (measurable_id.pow_const 4)).mul
        ((measurable_const.sub (measurable_id.pow_const 6)).pow_const a)).mul
        (((measurable_id.pow_const 6).sub measurable_const).pow_const b)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht
    have ht_pos := ht.1
    have ht6 := t6_mem_Ioo ht
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg (by linarith [ht6.2]) _))
        (Real.rpow_nonneg (by linarith [ht6.1]) _))]
    have h6 := six_t4_abs_le ht
    rw [abs_of_pos (by positivity)] at h6
    exact (hpt t ht).trans (by linarith)
  have hg_int : IntegrableOn (fun t : ℝ => 8 * (6 * t ^ 4)) (Set.Ioo 0 1) volume :=
    ((continuous_const.mul (continuous_const.mul
      (continuous_pow 4 : Continuous fun s : ℝ => s ^ 4))).continuousOn).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  have hle := setIntegral_mono_on hf_int hg_int isOpen_Ioo.measurableSet hpt
  have heval : (∫ t in Set.Ioo (0 : ℝ) 1, 8 * (6 * t ^ 4)) = 48 / 5 := by
    rw [← Measure.restrict_congr_set (Ioc_ae_eq_Ioo_red 0 1),
      ← intervalIntegral.integral_of_le zero_le_one]
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => (48 / 5 : ℝ) * s ^ 5) (8 * (6 * t ^ 4)) t :=
      fun t _ => ((hasDerivAt_pow 5 t).const_mul (48 / 5 : ℝ)).congr_deriv (by push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul (continuous_const.mul
        (continuous_pow 4 : Continuous fun s : ℝ => s ^ 4))).intervalIntegrable (μ := volume) 0 1)]
    norm_num
  unfold epdRedshiftInt
  exact hle.trans (heval.le.trans (by norm_num))

lemma redshiftSzekeresVacuum_refPoint_blockDets_nonzero :
    let E := redshiftSzekeresVacuumExpData4
    let z₀ := szekeresRefPoint4
    E.orthRiemann0101 z₀ < 0 ∧
    0 < E.orthRiemann2323 z₀ ∧
    E.orthRiemann0202 1 z₀ * E.orthRiemann1212 1 z₀ - (E.orthRiemann0212 z₀) ^ 2 < 0 ∧
    E.orthRiemann0303 1 z₀ * E.orthRiemann1313 1 z₀ - (E.orthRiemann0313 z₀) ^ 2 < 0 := by
  intro E z₀
  obtain ⟨h0101, h2323, h0212, h0313, h0303, h0202, h1313, h1212⟩ :=
    redshiftSzekeresVacuum_orthRiemann_identities szekeresRefPoint4_mem 1 one_ne_zero
  have hu0 : z₀ 0 = 0 := szekeresRefPoint4_0
  have hv0 : z₀ 1 = -1 / 2 := szekeresRefPoint4_1
  have hU_val : 3 + z₀ 0 - z₀ 1 = 7 / 2 := by rw [hu0, hv0]; norm_num
  have hdu_abs : |dpsiRedshiftSzek_u 0 (-1 / 2)| ≤ 5 / 1000 := by
    unfold dpsiRedshiftSzek_u aRedshiftSzek
    have hI_nn := (epdRedshiftInt_pos (-3 / 2) (-1 / 2) (u := 0) (v := -1 / 2) (by norm_num) ⟨by norm_num, by norm_num⟩).le
    have hI_le := epdRedshiftInt_refPoint_le_ten (a := -3 / 2) (b := -1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_of_nonneg hI_nn]
    linarith
  have hdv_abs : |dpsiRedshiftSzek_v 0 (-1 / 2)| ≤ 5 / 1000 := by
    unfold dpsiRedshiftSzek_v aRedshiftSzek
    have hI_nn := (epdRedshiftInt_pos (-1 / 2) (-3 / 2) (u := 0) (v := -1 / 2) (by norm_num) ⟨by norm_num, by norm_num⟩).le
    have hI_le := epdRedshiftInt_refPoint_le_ten (a := -1 / 2) (b := -3 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hI_nn]
    linarith
  have hd2u_abs : |d2psiRedshiftSzek_uu 0 (-1 / 2)| ≤ 8 / 1000 := by
    unfold d2psiRedshiftSzek_uu aRedshiftSzek
    have hI_nn := (epdRedshiftInt_pos (-5 / 2) (-1 / 2) (u := 0) (v := -1 / 2) (by norm_num) ⟨by norm_num, by norm_num⟩).le
    have hI_le := epdRedshiftInt_refPoint_le_ten (a := -5 / 2) (b := -1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hI_nn]
    linarith
  have hd2v_abs : |d2psiRedshiftSzek_vv 0 (-1 / 2)| ≤ 8 / 1000 := by
    unfold d2psiRedshiftSzek_vv aRedshiftSzek
    have hI_nn := (epdRedshiftInt_pos (-1 / 2) (-5 / 2) (u := 0) (v := -1 / 2) (by norm_num) ⟨by norm_num, by norm_num⟩).le
    have hI_le := epdRedshiftInt_refPoint_le_ten (a := -1 / 2) (b := -5 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hI_nn]
    linarith
  have hK_le : -1 / (4 * (3 + z₀ 0 - z₀ 1) ^ 2) -
      dpsiRedshiftSzek_u (z₀ 0) (z₀ 1) * dpsiRedshiftSzek_v (z₀ 0) (z₀ 1) ≤ -1 / 50 := by
    rw [hU_val, hu0, hv0]
    have hprod_abs : |dpsiRedshiftSzek_u 0 (-1 / 2) * dpsiRedshiftSzek_v 0 (-1 / 2)| ≤
        25 / 1000000 := by
      rw [abs_mul]
      calc |dpsiRedshiftSzek_u 0 (-1 / 2)| * |dpsiRedshiftSzek_v 0 (-1 / 2)|
          ≤ (5 / 1000 : ℝ) * (5 / 1000) := mul_le_mul hdu_abs hdv_abs (abs_nonneg _) (by norm_num)
        _ = 25 / 1000000 := by norm_num
    have hneg_ge := neg_abs_le (dpsiRedshiftSzek_u 0 (-1 / 2) * dpsiRedshiftSzek_v 0 (-1 / 2))
    linarith [show (-1 : ℝ) / (4 * (7 / 2) ^ 2) = -1 / 49 by norm_num]
  have heη_pos : 0 < Real.exp (2 * E.η4 z₀) := Real.exp_pos _
  have hR0101_neg : E.orthRiemann0101 z₀ < 0 := by
    rw [h0101]
    exact div_neg_of_neg_of_pos (lt_of_le_of_lt hK_le (by norm_num)) heη_pos
  have hR2323_pos : 0 < E.orthRiemann2323 z₀ := by
    rw [h2323]
    exact div_pos (neg_pos.mpr (lt_of_le_of_lt hK_le (by norm_num))) heη_pos
  have hcomb_u : |d2psiRedshiftSzek_uu (z₀ 0) (z₀ 1) +
      (3 / (2 * (3 + z₀ 0 - z₀ 1))) * dpsiRedshiftSzek_u (z₀ 0) (z₀ 1) -
      2 * (3 + z₀ 0 - z₀ 1) * (dpsiRedshiftSzek_u (z₀ 0) (z₀ 1)) ^ 3| ≤ 15 / 1000 := by
    rw [hU_val, hu0, hv0]
    have htri : ∀ x y w : ℝ, |x + y - w| ≤ |x| + |y| + |w| := fun x y w => by
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add (abs_add_le _ _) (le_refl _))
    refine (htri _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / (2 * (7 / 2))),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 * (7 / 2))]
    have hcub : |dpsiRedshiftSzek_u 0 (-1 / 2)| ^ 3 ≤ (5 / 1000 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hdu_abs 3
    linarith only [hd2u_abs, hdu_abs, hcub]
  have hcomb_v : |d2psiRedshiftSzek_vv (z₀ 0) (z₀ 1) -
      (3 / (2 * (3 + z₀ 0 - z₀ 1))) * dpsiRedshiftSzek_v (z₀ 0) (z₀ 1) +
      2 * (3 + z₀ 0 - z₀ 1) * (dpsiRedshiftSzek_v (z₀ 0) (z₀ 1)) ^ 3| ≤ 15 / 1000 := by
    rw [hU_val, hu0, hv0]
    have htri : ∀ x y w : ℝ, |x - y + w| ≤ |x| + |y| + |w| := fun x y w => by
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans (add_le_add ?_ (le_refl _))
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    refine (htri _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / (2 * (7 / 2))),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 * (7 / 2))]
    have hcub : |dpsiRedshiftSzek_v 0 (-1 / 2)| ^ 3 ≤ (5 / 1000 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hdv_abs 3
    linarith only [hd2v_abs, hdv_abs, hcub]
  have hdet3_neg : E.orthRiemann0303 1 z₀ * E.orthRiemann1313 1 z₀ -
      (E.orthRiemann0313 z₀) ^ 2 < 0 := by
    let S_u := d2psiRedshiftSzek_uu (z₀ 0) (z₀ 1) +
      (3 / (2 * (3 + z₀ 0 - z₀ 1))) * dpsiRedshiftSzek_u (z₀ 0) (z₀ 1) -
      2 * (3 + z₀ 0 - z₀ 1) * (dpsiRedshiftSzek_u (z₀ 0) (z₀ 1)) ^ 3
    let S_v := d2psiRedshiftSzek_vv (z₀ 0) (z₀ 1) -
      (3 / (2 * (3 + z₀ 0 - z₀ 1))) * dpsiRedshiftSzek_v (z₀ 0) (z₀ 1) +
      2 * (3 + z₀ 0 - z₀ 1) * (dpsiRedshiftSzek_v (z₀ 0) (z₀ 1)) ^ 3
    let K_cr := -1 / (4 * (3 + z₀ 0 - z₀ 1) ^ 2) -
      dpsiRedshiftSzek_u (z₀ 0) (z₀ 1) * dpsiRedshiftSzek_v (z₀ 0) (z₀ 1)
    have hprod_le : S_u * S_v ≤ 225 / 1000000 := by
      have h1 : S_u * S_v ≤ |S_u * S_v| := le_abs_self _
      rw [abs_mul] at h1
      calc S_u * S_v ≤ |S_u| * |S_v| := h1
        _ ≤ (15 / 1000 : ℝ) * (15 / 1000) :=
            mul_le_mul hcomb_u hcomb_v (abs_nonneg _) (by norm_num)
        _ = 225 / 1000000 := by norm_num
    have hK_sq : (1 / 2500 : ℝ) ≤ K_cr ^ 2 := by
      have hneg_ge : (1 / 50 : ℝ) ≤ -K_cr := by dsimp [K_cr]; linarith [hK_le]
      calc (1 / 2500 : ℝ) = (1 / 50 : ℝ) ^ 2 := by norm_num
        _ ≤ (-K_cr) ^ 2 := pow_le_pow_left₀ (by norm_num) hneg_ge 2
        _ = K_cr ^ 2 := neg_sq K_cr
    have hdiff_neg : S_u * S_v - K_cr ^ 2 < 0 :=
      lt_of_le_of_lt (sub_le_sub hprod_le hK_sq) (by norm_num)
    rw [h0303, h1313, h0313]
    have halg : (1 ^ 2 / (4 * Real.exp (2 * E.η4 z₀) ^ 2) * S_u) * (S_v / 1 ^ 2) -
        (K_cr / (2 * Real.exp (2 * E.η4 z₀))) ^ 2 =
        (S_u * S_v - K_cr ^ 2) / (4 * Real.exp (2 * E.η4 z₀) ^ 2) := by
      field_simp [heη_pos.ne']; ring
    rw [halg]
    exact div_neg_of_neg_of_pos hdiff_neg (by positivity)
  have hdet2_neg : E.orthRiemann0202 1 z₀ * E.orthRiemann1212 1 z₀ -
      (E.orthRiemann0212 z₀) ^ 2 < 0 := by
    rw [h0202, h1212, neg_mul_neg, h0212, ← h0313]
    exact hdet3_neg
  exact ⟨hR0101_neg, hR2323_pos, hdet2_neg, hdet3_neg⟩

private lemma two_by_two_zero_of_det_ne_zero_red {a b c x y : ℝ}
    (hdet : a * c - b ^ 2 ≠ 0) (h1 : a * x + b * y = 0) (h2 : b * x + c * y = 0) :
    x = 0 ∧ y = 0 := by
  have hx : (a * c - b ^ 2) * x = 0 := by
    calc (a * c - b ^ 2) * x = c * (a * x + b * y) - b * (b * x + c * y) := by ring
      _ = c * 0 - b * 0 := by rw [h1, h2]
      _ = 0 := by ring
  have hy : (a * c - b ^ 2) * y = 0 := by
    calc (a * c - b ^ 2) * y = a * (b * x + c * y) - b * (a * x + b * y) := by ring
      _ = a * 0 - b * 0 := by rw [h1, h2]
      _ = 0 := by ring
  exact ⟨(mul_eq_zero.mp hx).resolve_left hdet, (mul_eq_zero.mp hy).resolve_left hdet⟩

/-- **Full Rank-6 Riemann Bivector Operator (Non-Special Lorentz Holonomy):**
At `szekeresRefPoint4 = (0, -1/2, 0, 0) ∈ futureHorizonDomain4`, the lowered Riemann curvature
bivector operator of `redshiftSzekeresVacuumExpData4` has trivial kernel on skew-symmetric
`4 × 4` bivectors `B`. -/
theorem redshiftSzekeresVacuum_riemannBivector_ker_trivial
    (B : Matrix (Fin 4) (Fin 4) ℝ)
    (hskew : ∀ c d : Fin 4, B d c = -B c d)
    (hker : ∀ a b : Fin 4,
      ∑ c : Fin 4, ∑ d : Fin 4,
        loweredRiemann4 redshiftSzekeresVacuumExpData4.toDiag.field
          szekeresRefPoint4 a b c d * B c d = 0) :
    B = 0 := by
  let E := redshiftSzekeresVacuumExpData4
  let z₀ := szekeresRefPoint4
  obtain ⟨hR0101, hR2323, hdet2, hdet3⟩ := redshiftSzekeresVacuum_refPoint_blockDets_nonzero
  have hdiag : ∀ i : Fin 4, B i i = 0 := fun i => by linarith [hskew i i]
  have hb10 : B 1 0 = -B 0 1 := hskew 0 1
  have hb20 : B 2 0 = -B 0 2 := hskew 0 2
  have hb30 : B 3 0 = -B 0 3 := hskew 0 3
  have hb21 : B 2 1 = -B 1 2 := hskew 1 2
  have hb31 : B 3 1 = -B 1 3 := hskew 1 3
  have hb32 : B 3 2 = -B 2 3 := hskew 2 3
  have hw_eq : ∀ a b : Fin 4,
      ∑ c : Fin 4, ∑ d : Fin 4, E.loweredRiemannWedgeVal 1 z₀ a b c d * B c d = 0 := by
    intro a b
    rw [← hker a b]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [E.loweredRiemann4_eq_wedge szekeresRefPoint4_mem one_ne_zero]
  have heη_ne : Real.exp (2 * E.η4 z₀) ≠ 0 := (Real.exp_pos _).ne'
  have hef₁_ne : Real.exp (E.f₁4 z₀) ≠ 0 := (Real.exp_pos _).ne'
  have hef₂_ne : Real.exp (E.f₂4 z₀) ≠ 0 := (Real.exp_pos _).ne'
  have hB01 : B 0 1 = 0 := by
    have eq01 := hw_eq 0 1
    simp only [Fin.sum_univ_four, ExpDiagDoubleNullData4.loweredRiemannWedgeVal, wedgeBivector4,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, vec4_at_2_red, vec4_at_3_red,
      hdiag 0, hdiag 1, hdiag 2, hdiag 3, hb10, hb20, hb30, hb21, hb31, hb32,
      div_one] at eq01
    have hfac : 8 * (Real.exp (2 * E.η4 z₀)) ^ 2 * E.orthRiemann0101 z₀ * B 0 1 = 0 := by
      linarith [eq01]
    have hcoeff_ne : 8 * (Real.exp (2 * E.η4 z₀)) ^ 2 * E.orthRiemann0101 z₀ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 heη_ne)) hR0101.ne
    exact (mul_eq_zero.mp hfac).resolve_left hcoeff_ne
  have hB23 : B 2 3 = 0 := by
    have eq23 := hw_eq 2 3
    simp only [Fin.sum_univ_four, ExpDiagDoubleNullData4.loweredRiemannWedgeVal, wedgeBivector4,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, vec4_at_2_red, vec4_at_3_red,
      hdiag 0, hdiag 1, hdiag 2, hdiag 3, hb10, hb20, hb30, hb21, hb31, hb32,
      div_one] at eq23
    have hfac : 2 * (Real.exp (E.f₁4 z₀)) ^ 2 * (Real.exp (E.f₂4 z₀)) ^ 2 *
        E.orthRiemann2323 z₀ * B 2 3 = 0 := by
      linarith [eq23]
    have hcoeff_ne : 2 * (Real.exp (E.f₁4 z₀)) ^ 2 * (Real.exp (E.f₂4 z₀)) ^ 2 *
        E.orthRiemann2323 z₀ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hef₁_ne))
        (pow_ne_zero 2 hef₂_ne)) hR2323.ne'
    exact (mul_eq_zero.mp hfac).resolve_left hcoeff_ne
  have hB02_12 : B 0 2 = 0 ∧ B 1 2 = 0 := by
    have eq02 := hw_eq 0 2
    have eq12 := hw_eq 1 2
    simp only [Fin.sum_univ_four, ExpDiagDoubleNullData4.loweredRiemannWedgeVal, wedgeBivector4,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, vec4_at_2_red, vec4_at_3_red,
      hdiag 0, hdiag 1, hdiag 2, hdiag 3, hb10, hb20, hb30, hb21, hb31, hb32,
      div_one] at eq02 eq12
    let x := -2 * Real.exp (2 * E.η4 z₀) * B 0 2
    let y := B 1 2
    have sys1 : (-2 * Real.exp (2 * E.η4 z₀) * (Real.exp (E.f₁4 z₀)) ^ 2) *
        (2 * (E.orthRiemann0202 1 z₀ * x + E.orthRiemann0212 z₀ * y)) = 0 := by
      dsimp only [x, y]; linarith [eq02]
    have sys2 : (Real.exp (E.f₁4 z₀)) ^ 2 *
        (2 * (E.orthRiemann0212 z₀ * x + E.orthRiemann1212 1 z₀ * y)) = 0 := by
      dsimp only [x, y]; linarith [eq12]
    have h1 : E.orthRiemann0202 1 z₀ * x + E.orthRiemann0212 z₀ * y = 0 := by
      have hc : -2 * Real.exp (2 * E.η4 z₀) * (Real.exp (E.f₁4 z₀)) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) heη_ne) (pow_ne_zero 2 hef₁_ne)
      have := (mul_eq_zero.mp sys1).resolve_left hc
      linarith
    have h2 : E.orthRiemann0212 z₀ * x + E.orthRiemann1212 1 z₀ * y = 0 := by
      have hc : (Real.exp (E.f₁4 z₀)) ^ 2 ≠ 0 := pow_ne_zero 2 hef₁_ne
      have := (mul_eq_zero.mp sys2).resolve_left hc
      linarith
    obtain ⟨hx0, hy0⟩ := two_by_two_zero_of_det_ne_zero_red hdet2.ne h1 h2
    have hB02 : B 0 2 = 0 :=
      (mul_eq_zero.mp hx0).resolve_left (mul_ne_zero (by norm_num) heη_ne)
    exact ⟨hB02, hy0⟩
  have hB03_13 : B 0 3 = 0 ∧ B 1 3 = 0 := by
    have eq03 := hw_eq 0 3
    have eq13 := hw_eq 1 3
    simp only [Fin.sum_univ_four, ExpDiagDoubleNullData4.loweredRiemannWedgeVal, wedgeBivector4,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, vec4_at_2_red, vec4_at_3_red,
      hdiag 0, hdiag 1, hdiag 2, hdiag 3, hb10, hb20, hb30, hb21, hb31, hb32,
      div_one] at eq03 eq13
    let x := -2 * Real.exp (2 * E.η4 z₀) * B 0 3
    let y := B 1 3
    have sys1 : (-2 * Real.exp (2 * E.η4 z₀) * (Real.exp (E.f₂4 z₀)) ^ 2) *
        (2 * (E.orthRiemann0303 1 z₀ * x + E.orthRiemann0313 z₀ * y)) = 0 := by
      dsimp only [x, y]; linarith [eq03]
    have sys2 : (Real.exp (E.f₂4 z₀)) ^ 2 *
        (2 * (E.orthRiemann0313 z₀ * x + E.orthRiemann1313 1 z₀ * y)) = 0 := by
      dsimp only [x, y]; linarith [eq13]
    have h1 : E.orthRiemann0303 1 z₀ * x + E.orthRiemann0313 z₀ * y = 0 := by
      have hc : -2 * Real.exp (2 * E.η4 z₀) * (Real.exp (E.f₂4 z₀)) ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) heη_ne) (pow_ne_zero 2 hef₂_ne)
      have := (mul_eq_zero.mp sys1).resolve_left hc
      linarith
    have h2 : E.orthRiemann0313 z₀ * x + E.orthRiemann1313 1 z₀ * y = 0 := by
      have hc : (Real.exp (E.f₂4 z₀)) ^ 2 ≠ 0 := pow_ne_zero 2 hef₂_ne
      have := (mul_eq_zero.mp sys2).resolve_left hc
      linarith
    obtain ⟨hx0, hy0⟩ := two_by_two_zero_of_det_ne_zero_red hdet3.ne h1 h2
    have hB03 : B 0 3 = 0 :=
      (mul_eq_zero.mp hx0).resolve_left (mul_ne_zero (by norm_num) heη_ne)
    exact ⟨hB03, hy0⟩
  ext c d
  fin_cases c <;> fin_cases d <;>
    simp [hdiag 0, hdiag 1, hdiag 2, hdiag 3,
      hb10, hb20, hb30, hb21, hb31, hb32,
      hB01, hB23, hB02_12.1, hB02_12.2, hB03_13.1, hB03_13.2]

private def toTan4_red (q : futureHorizonDomain4) (x : Vec4) : TangentSpace I₄ q := x

/-- Intrinsic tangent curvature-kernel triviality at
`p₀ = ⟨szekeresRefPoint4, szekeresRefPoint4_mem⟩` for `redshiftSzekeresVacuumMetric4`:
no non-zero tangent vector at `p₀` is annihilated by all curvature operators `R(a, b)`,
excluding all pp-wave / Rosen plane-wave parallel-vector models. -/
theorem redshiftSzekeresVacuum_no_curvatureKernel_tangent
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : futureHorizonDomain4 → Type _))
    (hg : redshiftSzekeresVacuumMetric4.toPseudoRiemannianMetric.Compatible D)
    (ht : D.torsion = 0)
    (v : TangentSpace I₄ (⟨szekeresRefPoint4, szekeresRefPoint4_mem⟩ : futureHorizonDomain4))
    (hv_ker : ∀ a b : TangentSpace I₄
      (⟨szekeresRefPoint4, szekeresRefPoint4_mem⟩ : futureHorizonDomain4),
      curvatureTensor D
        (leviCivita_contMDiffOn redshiftSzekeresVacuumMetric4.toPseudoRiemannianMetric D hg ht)
        ht ⟨szekeresRefPoint4, szekeresRefPoint4_mem⟩ a b v = 0) :
    v = 0 := by
  let E := redshiftSzekeresVacuumExpData4
  let p₀ : futureHorizonDomain4 := ⟨szekeresRefPoint4, szekeresRefPoint4_mem⟩
  let hs := leviCivita_contMDiffOn E.toDiag.metric.toPseudoRiemannianMetric D hg ht
  let w₀ : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
    fun q => (-(2 * Real.exp (2 * E.η4 (q : Vec4)) / 1)) • ExpDiagDoubleNullData4.openCoord1Form4 0 q
  let dV : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
    fun q => (1 : ℝ) • ExpDiagDoubleNullData4.openCoord1Form4 1 q
  let e₁ : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
    fun q => Real.exp (E.f₁4 (q : Vec4)) • ExpDiagDoubleNullData4.openCoord1Form4 2 q
  let e₂ : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
    fun q => Real.exp (E.f₂4 (q : Vec4)) • ExpDiagDoubleNullData4.openCoord1Form4 3 q
  have hw₀_ev : ∀ i : Fin 4,
      w₀ p₀ (toTan4_red p₀ (basisVec4 i)) =
        (![-(2 * Real.exp (2 * E.η4 szekeresRefPoint4) / 1), 0, 0, 0] : Fin 4 → ℝ) i := by
    intro i; fin_cases i <;>
      simp [w₀, toTan4_red, ExpDiagDoubleNullData4.openCoord1Form4_apply, basisVec4_apply,
        vec4_at_2_red, vec4_at_3_red, p₀]
  have hdV_ev : ∀ i : Fin 4,
      dV p₀ (toTan4_red p₀ (basisVec4 i)) = (![0, 1, 0, 0] : Fin 4 → ℝ) i := by
    intro i; fin_cases i <;>
      simp [dV, toTan4_red, ExpDiagDoubleNullData4.openCoord1Form4_apply, basisVec4_apply,
        vec4_at_2_red, vec4_at_3_red]
  have he₁_ev : ∀ i : Fin 4,
      e₁ p₀ (toTan4_red p₀ (basisVec4 i)) =
        (![0, 0, Real.exp (E.f₁4 szekeresRefPoint4), 0] : Fin 4 → ℝ) i := by
    intro i; fin_cases i <;>
      simp [e₁, toTan4_red, ExpDiagDoubleNullData4.openCoord1Form4_apply, basisVec4_apply,
        vec4_at_2_red, vec4_at_3_red, p₀]
  have he₂_ev : ∀ i : Fin 4,
      e₂ p₀ (toTan4_red p₀ (basisVec4 i)) =
        (![0, 0, 0, Real.exp (E.f₂4 szekeresRefPoint4)] : Fin 4 → ℝ) i := by
    intro i; fin_cases i <;>
      simp [e₂, toTan4_red, ExpDiagDoubleNullData4.openCoord1Form4_apply, basisVec4_apply,
        vec4_at_2_red, vec4_at_3_red, p₀]
  have hbasis_eq : ∀ a b c d : Fin 4,
      (loweredRiemann E.toDiag.metric.toPseudoRiemannianMetric D hs ht p₀).eval
        (toTan4_red p₀ (basisVec4 a))
        (toTan4_red p₀ (basisVec4 b))
        (toTan4_red p₀ (basisVec4 c))
        (toTan4_red p₀ (basisVec4 d)) =
      loweredRiemann4 E.toDiag.field szekeresRefPoint4 a b c d := by
    intro a b c d
    rw [E.loweredRiemann_open_eq_wedge D hg ht p₀ one_ne_zero
          (w₀ := w₀) (dV := dV) (e₁ := e₁) (e₂ := e₂) rfl rfl rfl rfl,
      E.loweredRiemann4_eq_wedge szekeresRefPoint4_mem one_ne_zero]
    dsimp only [ExpDiagDoubleNullData4.loweredRiemannWedgeVal, intrinsicWedge2Form4,
      wedgeBivector4]
    rw [hw₀_ev a, hw₀_ev b, hw₀_ev c, hw₀_ev d,
      hdV_ev a, hdV_ev b, hdV_ev c, hdV_ev d,
      he₁_ev a, he₁_ev b, he₁_ev c, he₁_ev d,
      he₂_ev a, he₂_ev b, he₂_ev c, he₂_ev d]
    have hp₀_coe : (p₀ : Vec4) = szekeresRefPoint4 := rfl
    rw [hp₀_coe]
    ring
  let v4 : Vec4 := v
  have hB_zero : ∀ w : Vec4,
      Matrix.of (fun c d : Fin 4 => v4 c * w d - w c * v4 d) = 0 := by
    intro w
    apply redshiftSzekeresVacuum_riemannBivector_ker_trivial
    · intro c d; simp [Matrix.of_apply]; ring
    · intro a b
      have hv_exp : v = ∑ c : Fin 4, v4 c • toTan4_red p₀ (basisVec4 c) := by
        apply PiLp.ext; intro i
        change v4 i = (∑ c : Fin 4, v4 c • basisVec4 c) i
        fin_cases i <;> simp [Fin.sum_univ_four, basisVec4_apply]
      let w_tan : TangentSpace I₄ p₀ := w
      have hw_exp : w_tan = ∑ d : Fin 4, w d • toTan4_red p₀ (basisVec4 d) := by
        apply PiLp.ext; intro i
        change w i = (∑ d : Fin 4, w d • basisVec4 d) i
        fin_cases i <;> simp [Fin.sum_univ_four, basisVec4_apply]
      have hvw_zero : (loweredRiemann E.toDiag.metric.toPseudoRiemannianMetric D hs ht p₀).eval
          (toTan4_red p₀ (basisVec4 a)) (toTan4_red p₀ (basisVec4 b)) v w_tan = 0 := by
        rw [loweredRiemann_eval, hv_ker _ _, map_zero, zero_apply]
      have hwv_zero : (loweredRiemann E.toDiag.metric.toPseudoRiemannianMetric D hs ht p₀).eval
          (toTan4_red p₀ (basisVec4 a)) (toTan4_red p₀ (basisVec4 b)) w_tan v = 0 := by
        rw [loweredRiemann_eval,
          curvatureTensor_metric_skew E.toDiag.metric.toPseudoRiemannianMetric D hg hs ht p₀,
          hv_ker _ _, map_zero, zero_apply, neg_zero]
      let R4 := loweredRiemann E.toDiag.metric.toPseudoRiemannianMetric D hs ht p₀
      have hexp1 : R4.eval (toTan4_red p₀ (basisVec4 a)) (toTan4_red p₀ (basisVec4 b)) v w_tan =
          ∑ c : Fin 4, ∑ d : Fin 4,
            v4 c * w d * loweredRiemann4 E.toDiag.field szekeresRefPoint4 a b c d := by
        conv_lhs => rw [hv_exp, hw_exp]
        simp only [R4, loweredRiemann_eval, Fin.sum_univ_four,
          map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        have hb0 := fun c d => hbasis_eq a b c d
        simp only [loweredRiemann_eval] at hb0
        simp only [hb0]
        ring
      have hexp2 : R4.eval (toTan4_red p₀ (basisVec4 a)) (toTan4_red p₀ (basisVec4 b)) w_tan v =
          ∑ c : Fin 4, ∑ d : Fin 4,
            w c * v4 d * loweredRiemann4 E.toDiag.field szekeresRefPoint4 a b c d := by
        conv_lhs => rw [hw_exp, hv_exp]
        simp only [R4, loweredRiemann_eval, Fin.sum_univ_four,
          map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
        have hb0 := fun c d => hbasis_eq a b c d
        simp only [loweredRiemann_eval] at hb0
        simp only [hb0]
        ring
      have hdiff : ∑ c : Fin 4, ∑ d : Fin 4,
          loweredRiemann4 E.toDiag.field szekeresRefPoint4 a b c d *
            (v4 c * w d - w c * v4 d) =
          (∑ c : Fin 4, ∑ d : Fin 4,
            v4 c * w d * loweredRiemann4 E.toDiag.field szekeresRefPoint4 a b c d) -
          (∑ c : Fin 4, ∑ d : Fin 4,
            w c * v4 d * loweredRiemann4 E.toDiag.field szekeresRefPoint4 a b c d) := by
        simp only [Fin.sum_univ_four]; ring
      simp only [Matrix.of_apply]
      rw [hdiff, ← hexp1, ← hexp2, hvw_zero, hwv_zero, sub_zero]
  apply PiLp.ext; intro i
  change v4 i = 0
  fin_cases i
  · have h01 := congrFun (congrFun (hB_zero (basisVec4 1)) 0) 1
    simpa [Matrix.of_apply, basisVec4_apply] using h01
  · have h10 := congrFun (congrFun (hB_zero (basisVec4 0)) 1) 0
    simpa [Matrix.of_apply, basisVec4_apply] using h10
  · have h20 := congrFun (congrFun (hB_zero (basisVec4 0)) 2) 0
    simpa [Matrix.of_apply, basisVec4_apply] using h20
  · have h30 := congrFun (congrFun (hB_zero (basisVec4 0)) 3) 0
    simpa [Matrix.of_apply, basisVec4_apply] using h30

/-! ## Section 4: Global Horizon Rates, Pre-Canceled Lapse Difference `deltaEtaRedshift`, Laplace Sandwich, and `W^{1,1}` Even-Reflection Extension -/

lemma psiRedshiftSzek_bounds {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Icc (-1 : ℝ) 0) :
    0 ≤ psiRedshiftSzek u v ∧
      psiRedshiftSzek u v ≤ (6 / 1000 : ℝ) * (2 + u) ^ (-1 / 2 : ℝ) ∧
      psiRedshiftSzek u v ≤ 1 / 100 := by
  obtain ⟨hnn, hle⟩ := epdRedshiftInt_half_bounds (a := -1 / 2) (by norm_num) hu hv
  have h1 : 0 ≤ psiRedshiftSzek u v := by
    unfold psiRedshiftSzek aRedshiftSzek; positivity
  have h2 : psiRedshiftSzek u v ≤ (6 / 1000 : ℝ) * (2 + u) ^ (-1 / 2 : ℝ) := by
    unfold psiRedshiftSzek aRedshiftSzek; linarith
  have hrp1 : (2 + u) ^ (-1 / 2 : ℝ) ≤ 1 := by
    simpa using rpow_anti_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 2 + u) (by norm_num)
  exact ⟨h1, h2, h2.trans (by linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 + u) (-1 / 2 : ℝ)])⟩

lemma dpsiRedshiftSzek_u_abs_le {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Icc (-1 : ℝ) 0) :
    |dpsiRedshiftSzek_u u v| ≤ (3 / 1000 : ℝ) * (2 + u) ^ (-3 / 2 : ℝ) ∧
      |dpsiRedshiftSzek_u u v| ≤ 1 / 100 := by
  obtain ⟨hnn, hle⟩ := epdRedshiftInt_half_bounds (a := -3 / 2) (by norm_num) hu hv
  have h1 : |dpsiRedshiftSzek_u u v| ≤ (3 / 1000 : ℝ) * (2 + u) ^ (-3 / 2 : ℝ) := by
    unfold dpsiRedshiftSzek_u aRedshiftSzek
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_of_nonneg hnn]
    linarith
  have hrp1 : (2 + u) ^ (-3 / 2 : ℝ) ≤ 1 := by
    simpa using rpow_anti_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 2 + u) (by norm_num)
  exact ⟨h1, h1.trans (by linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 + u) (-3 / 2 : ℝ)])⟩

lemma d2psiRedshiftSzek_uu_abs_le {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Icc (-1 : ℝ) 0) :
    |d2psiRedshiftSzek_uu u v| ≤ (5 / 1000 : ℝ) * (2 + u) ^ (-5 / 2 : ℝ) ∧
      |d2psiRedshiftSzek_uu u v| ≤ 1 / 100 := by
  obtain ⟨hnn, hle⟩ := epdRedshiftInt_half_bounds (a := -5 / 2) (by norm_num) hu hv
  have h1 : |d2psiRedshiftSzek_uu u v| ≤ (5 / 1000 : ℝ) * (2 + u) ^ (-5 / 2 : ℝ) := by
    unfold d2psiRedshiftSzek_uu aRedshiftSzek
    rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hnn]
    have hrp_nn := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 + u) (-5 / 2 : ℝ)
    linarith
  have hrp1 : (2 + u) ^ (-5 / 2 : ℝ) ≤ 1 := by
    simpa using rpow_anti_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 2 + u) (by norm_num)
  exact ⟨h1, h1.trans (by linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 + u) (-5 / 2 : ℝ)])⟩

lemma P_redshift_bounds {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Icc (-1 : ℝ) 0) :
    0 ≤ P_redshift u v ∧ P_redshift u v ≤ (1 / 1000 : ℝ) * (2 + u) ^ (-2 : ℝ) := by
  unfold P_redshift
  have hU_nn : 0 ≤ 3 + u - v := by linarith [hv.2]
  have hU_le : 3 + u - v ≤ 3 * (2 + u) := by linarith [hv.1]
  have hdu := (dpsiRedshiftSzek_u_abs_le hu hv).1
  refine ⟨mul_nonneg hU_nn (sq_nonneg _), ?_⟩
  have hsq : (dpsiRedshiftSzek_u u v) ^ 2 ≤
      ((3 / 1000 : ℝ) * (2 + u) ^ (-3 / 2 : ℝ)) ^ 2 := by
    rw [← sq_abs (dpsiRedshiftSzek_u u v)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdu 2
  have hexp : (2 + u) * ((2 + u) ^ (-3 / 2 : ℝ)) ^ 2 = (2 + u) ^ (-2 : ℝ) := by
    have h2u_pos : 0 < 2 + u := by linarith
    calc (2 + u) * ((2 + u) ^ (-3 / 2 : ℝ)) ^ 2
        = (2 + u) ^ (1 : ℝ) * (2 + u) ^ (-3 : ℝ) := by
          rw [Real.rpow_one, ← Real.rpow_natCast ((2 + u) ^ (-3 / 2 : ℝ)) 2,
            ← Real.rpow_mul h2u_pos.le]
          norm_num
      _ = (2 + u) ^ (-2 : ℝ) := by rw [← Real.rpow_add h2u_pos]; norm_num
  calc (3 + u - v) * (dpsiRedshiftSzek_u u v) ^ 2
      ≤ (3 * (2 + u)) * (((3 / 1000 : ℝ) * (2 + u) ^ (-3 / 2 : ℝ)) ^ 2) :=
        mul_le_mul hU_le hsq (sq_nonneg _) (by linarith)
    _ = (27 / 1000000 : ℝ) * ((2 + u) * ((2 + u) ^ (-3 / 2 : ℝ)) ^ 2) := by ring
    _ = (27 / 1000000 : ℝ) * (2 + u) ^ (-2 : ℝ) := by rw [hexp]
    _ ≤ (1 / 1000 : ℝ) * (2 + u) ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (by linarith) _)

lemma dpsiRedshiftSzek_v_bounds {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    (aRedshiftSzek / 12) * (2 + u) ^ (-1 / 2 : ℝ) * (-v) ^ (-2 / 3 : ℝ) ≤
      dpsiRedshiftSzek_v u v ∧
    dpsiRedshiftSzek_v u v ≤
      2 * aRedshiftSzek * (2 + u) ^ (-1 / 2 : ℝ) * (-v) ^ (-2 / 3 : ℝ) := by
  have hlo := epdRedshiftInt_v1_ge hu hv
  have hhi := epdRedshiftInt_singular_le (a := -1 / 2) (b := -3 / 2)
    (by norm_num) (by norm_num) hu hv
  have hexp : (-3 / 2 : ℝ) + 5 / 6 = -2 / 3 := by norm_num
  rw [hexp] at hhi
  have hc_hi : (6 / 5 : ℝ) + 1 / (-(-3 / 2 : ℝ) - 5 / 6) = 27 / 10 := by norm_num
  rw [hc_hi] at hhi
  have hpos_fac : 0 ≤ (2 + u) ^ (-1 / 2 : ℝ) * (-v) ^ (-2 / 3 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith [hv.2]) _)
  unfold dpsiRedshiftSzek_v
  have ha_pos : 0 < aRedshiftSzek := by unfold aRedshiftSzek; norm_num
  refine ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hlo (show 0 ≤ aRedshiftSzek / 2 by positivity)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hhi (show 0 ≤ aRedshiftSzek / 2 by positivity)
    nlinarith

lemma d2psiRedshiftSzek_vv_bounds {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    0 < d2psiRedshiftSzek_vv u v ∧
    d2psiRedshiftSzek_vv u v ≤
      2 * aRedshiftSzek * (2 + u) ^ (-1 / 2 : ℝ) * (-v) ^ (-5 / 3 : ℝ) := by
  have hpos := epdRedshiftInt_pos (-1 / 2) (-5 / 2) hu ⟨by linarith [hv.1], hv.2⟩
  have hhi := epdRedshiftInt_singular_le (a := -1 / 2) (b := -5 / 2)
    (by norm_num) (by norm_num) hu hv
  have hexp : (-5 / 2 : ℝ) + 5 / 6 = -5 / 3 := by norm_num
  rw [hexp] at hhi
  have hc_hi : (6 / 5 : ℝ) + 1 / (-(-5 / 2 : ℝ) - 5 / 6) = 9 / 5 := by norm_num
  rw [hc_hi] at hhi
  have hpos_fac : 0 ≤ (2 + u) ^ (-1 / 2 : ℝ) * (-v) ^ (-5 / 3 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith [hv.2]) _)
  unfold d2psiRedshiftSzek_vv
  have ha_pos : 0 < aRedshiftSzek := by unfold aRedshiftSzek; norm_num
  refine ⟨by positivity, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hhi (show 0 ≤ 3 * aRedshiftSzek / 4 by positivity)
  nlinarith

lemma d3psiRedshiftSzek_vvv_bounds {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    0 < d3psiRedshiftSzek_vvv u v ∧
    d3psiRedshiftSzek_vvv u v ≤
      3 * aRedshiftSzek * (2 + u) ^ (-1 / 2 : ℝ) * (-v) ^ (-8 / 3 : ℝ) := by
  have hpos := epdRedshiftInt_pos (-1 / 2) (-7 / 2) hu ⟨by linarith [hv.1], hv.2⟩
  have hhi := epdRedshiftInt_singular_le (a := -1 / 2) (b := -7 / 2)
    (by norm_num) (by norm_num) hu hv
  have hexp : (-7 / 2 : ℝ) + 5 / 6 = -8 / 3 := by norm_num
  rw [hexp] at hhi
  have hc_hi : (6 / 5 : ℝ) + 1 / (-(-7 / 2 : ℝ) - 5 / 6) = 63 / 40 := by norm_num
  rw [hc_hi] at hhi
  have hpos_fac : 0 ≤ (2 + u) ^ (-1 / 2 : ℝ) * (-v) ^ (-8 / 3 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith [hv.2]) _)
  unfold d3psiRedshiftSzek_vvv
  have ha_pos : 0 < aRedshiftSzek := by unfold aRedshiftSzek; norm_num
  refine ⟨by positivity, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hhi (show 0 ≤ 15 * aRedshiftSzek / 8 by positivity)
  nlinarith

/-- Pre-canceled lapse difference `η(u, v) - η(0, v)` extending continuously up to the Cauchy
horizon `v = 0` on `(-1, +∞)_u × [-1, 0]_v`. -/
def deltaEtaRedshift (u v : ℝ) : ℝ :=
  -(1 / 4 : ℝ) * (Real.log (3 + u - v) - Real.log (3 - v)) +
    ∫ t in (0 : ℝ)..u, P_redshift t v

lemma etaRedshiftSzek_sub_zero_eq (u v : ℝ) :
    etaRedshiftSzek u v - etaRedshiftSzek 0 v = deltaEtaRedshift u v := by
  unfold etaRedshiftSzek deltaEtaRedshift P_redshift
  simp only [add_zero, intervalIntegral.integral_same]
  ring

lemma contDiffOn_deltaEtaRedshift :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => deltaEtaRedshift p.1 p.2) epdDomain2 := by
  have heq : (fun p : ℝ × ℝ => deltaEtaRedshift p.1 p.2) =
      fun p : ℝ × ℝ => etaRedshiftSzek p.1 p.2 - etaRedshiftSzek 0 p.2 := by
    ext p; exact (etaRedshiftSzek_sub_zero_eq p.1 p.2).symm
  rw [heq]
  exact contDiffOn_etaRedshiftSzek.sub
    (contDiffOn_etaRedshiftSzek.comp (contDiffOn_const.prodMk contDiffOn_snd)
      (fun _p hp => ⟨by norm_num, hp.2⟩))

lemma continuousOn_deltaEtaRedshift :
    ContinuousOn (fun p : ℝ × ℝ => deltaEtaRedshift p.1 p.2)
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0) := by
  let _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01_red
  have hlog_c : ContinuousOn
      (fun p : ℝ × ℝ => -(1 / 4 : ℝ) * (Real.log (3 + p.1 - p.2) - Real.log (3 - p.2)))
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0) :=
    continuousOn_const.mul
      ((((continuousOn_const.add continuousOn_fst).sub continuousOn_snd).log
        fun p hp => by dsimp at *; have h1 : -1 < p.1 := hp.1; have h2 : p.2 ≤ 0 := hp.2.2; linarith).sub
      ((continuousOn_const.sub continuousOn_snd).log
        fun p hp => by dsimp at *; have h2 : p.2 ≤ 0 := hp.2.2; linarith))
  have hint_c : ContinuousOn (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..p.1, P_redshift t p.2)
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0) := by
    have heq : (fun p : ℝ × ℝ => ∫ t in (0 : ℝ)..p.1, P_redshift t p.2) =
        fun p : ℝ × ℝ => ∫ τ in Set.Ioo (0 : ℝ) 1, p.1 * P_redshift (τ * p.1) p.2 := by
      ext p; exact intervalIntegral_zero_eq_setIntegral_Ioo01_red _ p.1
    rw [heq]
    intro p₀ hp₀
    rcases p₀ with ⟨u₀, v₀⟩
    rcases hp₀ with ⟨hu₀, hv₀⟩
    change -1 < u₀ at hu₀
    change v₀ ∈ Set.Icc (-1 : ℝ) 0 at hv₀
    let u₁ : ℝ := min 0 ((u₀ + (-1)) / 2)
    let u₂ : ℝ := max 0 (u₀ + 1)
    have hu₁ : -1 < u₁ := lt_min (by norm_num) (by linarith)
    have hu₁₀ : u₁ < u₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hu₀₂ : u₀ < u₂ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    let K : Set (ℝ × ℝ) := Set.Icc u₁ u₂ ×ˢ Set.Icc (-1 : ℝ) 0
    have hK_sub : K ⊆ Set.Ioi (-1) ×ˢ Set.Icc (-1) 0 :=
      fun q hq => ⟨lt_of_lt_of_le hu₁ hq.1.1, hq.2⟩
    have htau_K : ∀ p ∈ K, ∀ τ ∈ Set.Icc (0 : ℝ) 1, (τ * p.1, p.2) ∈ K := by
      intro p hp τ hτ
      refine ⟨⟨?_, ?_⟩, hp.2⟩
      · by_cases hp1 : 0 ≤ p.1
        · exact le_trans (min_le_left _ _) (mul_nonneg hτ.1 hp1)
        · push Not at hp1
          calc u₁ = 1 * u₁ := (one_mul _).symm
            _ ≤ τ * u₁ := mul_le_mul_of_nonpos_right hτ.2 (le_trans hp.1.1 hp1.le)
            _ ≤ τ * p.1 := mul_le_mul_of_nonneg_left hp.1.1 hτ.1
      · by_cases hp1 : 0 ≤ p.1
        · calc τ * p.1 ≤ 1 * p.1 := mul_le_mul_of_nonneg_right hτ.2 hp1
            _ ≤ u₂ := by rw [one_mul]; exact hp.1.2
        · push Not at hp1
          exact le_trans (mul_nonpos_of_nonneg_of_nonpos hτ.1 hp1.le) (le_max_left _ _)
    let U_abs : ℝ := max |u₁| |u₂|
    have hcont_K : ContinuousOn
        (fun p : ℝ × ℝ => ∫ τ in Set.Ioo (0 : ℝ) 1, p.1 * P_redshift (τ * p.1) p.2) K := by
      refine MeasureTheory.continuousOn_of_dominated
        (F := fun (p : ℝ × ℝ) (τ : ℝ) => p.1 * P_redshift (τ * p.1) p.2)
        (bound := fun _ : ℝ => U_abs * (1 / 1000 : ℝ))
        (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) (s := K)
        (fun p hp => ?_) (fun p hp => ?_) (integrable_const _) ?_
      · have hc : ContinuousOn (fun τ : ℝ => p.1 * P_redshift (τ * p.1) p.2) (Set.Icc 0 1) :=
          continuousOn_const.mul (continuousOn_P_redshift.comp
            (f := fun τ : ℝ => (τ * p.1, p.2))
            ((continuousOn_id.mul continuousOn_const).prodMk continuousOn_const)
            (fun τ hτ => hK_sub (htau_K p hp τ hτ)))
        exact (hc.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable isOpen_Ioo.measurableSet
      · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with τ hτ
        have hq := hK_sub (htau_K p hp τ ⟨hτ.1.le, hτ.2.le⟩)
        have hq1 : -1 < τ * p.1 := hq.1
        obtain ⟨hP_nn, hP_le⟩ := P_redshift_bounds hq1 hq.2
        have hrp1 : (2 + τ * p.1) ^ (-2 : ℝ) ≤ 1 := by
          simpa using rpow_anti_of_nonpos zero_lt_one (by linarith : (1 : ℝ) ≤ 2 + τ * p.1)
            (by norm_num : (-2 : ℝ) ≤ 0)
        have hP1 : P_redshift (τ * p.1) p.2 ≤ 1 / 1000 :=
          hP_le.trans (by linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 + τ * p.1) (-2 : ℝ)])
        have hu_abs : |p.1| ≤ U_abs := by
          rw [abs_le]
          exact ⟨by linarith [hp.1.1, le_abs_self (-u₁), abs_neg u₁, le_max_left |u₁| |u₂|],
            by linarith [hp.1.2, le_abs_self u₂, le_max_right |u₁| |u₂|]⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP_nn]
        exact mul_le_mul hu_abs hP1 hP_nn (le_trans (abs_nonneg _) hu_abs)
      · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with τ hτ p hp
        have hq_in := hK_sub (htau_K p hp τ ⟨hτ.1.le, hτ.2.le⟩)
        exact continuousWithinAt_fst.mul
          ((continuousOn_P_redshift (τ * p.1, p.2) hq_in).comp
            (f := fun q : ℝ × ℝ => (τ * q.1, q.2))
            ((continuousWithinAt_const.mul continuousWithinAt_fst).prodMk continuousWithinAt_snd)
            (fun q hq => hK_sub (htau_K q hq τ ⟨hτ.1.le, hτ.2.le⟩)))
    have hnhds : K ∈ 𝓝[Set.Ioi (-1) ×ˢ Set.Icc (-1) 0] (u₀, v₀) := by
      rw [mem_nhdsWithin]
      refine ⟨Set.Ioo u₁ u₂ ×ˢ Set.univ, isOpen_Ioo.prod isOpen_univ,
        ⟨⟨hu₁₀, hu₀₂⟩, trivial⟩, ?_⟩
      rintro ⟨u, v⟩ ⟨⟨hu_in, _⟩, ⟨_, hv_in⟩⟩
      exact ⟨⟨hu_in.1.le, hu_in.2.le⟩, hv_in⟩
    exact (hcont_K (u₀, v₀) ⟨⟨hu₁₀.le, hu₀₂.le⟩, hv₀⟩).mono_of_mem_nhdsWithin hnhds
  exact hlog_c.add hint_c

/-- Global upper bound `deltaEtaRedshift u v ≤ 2` across all `u > -1` and `v ∈ [-1, 0]`. -/
lemma deltaEtaRedshift_upper {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Icc (-1 : ℝ) 0) :
    deltaEtaRedshift u v ≤ 2 := by
  unfold deltaEtaRedshift
  have hU_pos : 0 < 3 + u - v := by linarith [hv.2]
  have h3v_pos : 0 < 3 - v := by linarith [hv.2]
  have hlog_bd : -(1 / 4 : ℝ) * (Real.log (3 + u - v) - Real.log (3 - v)) ≤ 1 := by
    rw [← Real.log_div hU_pos.ne' h3v_pos.ne']
    have hquot : Real.exp (-4) ≤ (3 + u - v) / (3 - v) := by
      have he4 : Real.exp (-4) ≤ 1 / 2 := by
        rw [Real.exp_neg]
        have h1 : (2 : ℝ) ≤ Real.exp 4 := by
          linarith [Real.add_one_le_exp (4 : ℝ)]
        rw [inv_le_comm₀ (Real.exp_pos 4) (by norm_num)]
        simpa using h1
      have h2 : (1 / 2 : ℝ) ≤ (3 + u - v) / (3 - v) := by
        rw [div_le_div_iff₀ (by norm_num) h3v_pos]
        linarith [hv.1, hv.2]
      exact he4.trans h2
    have hlog_ge : -4 ≤ Real.log ((3 + u - v) / (3 - v)) := by
      have := Real.log_le_log (Real.exp_pos (-4)) hquot
      rwa [Real.log_exp] at this
    linarith
  have hint_bd : ∫ t in (0 : ℝ)..u, P_redshift t v ≤ 1 := by
    by_cases hu0 : 0 ≤ u
    · have hPc : ContinuousOn (fun t : ℝ => P_redshift t v) (Set.Icc 0 u) :=
        continuousOn_P_redshift.comp (f := fun t : ℝ => (t, v))
          (continuousOn_id.prodMk continuousOn_const)
          (fun t ht => ⟨show -1 < t by linarith [ht.1], hv⟩)
      have hdom_c : ContinuousOn (fun t : ℝ => (1 / 1000 : ℝ) * (2 + t) ^ (-2 : ℝ)) (Set.Icc 0 u) := by
        intro t ht
        have ht0 : 0 ≤ t := ht.1
        exact (continuousAt_const.mul
          (ContinuousAt.comp (g := fun y : ℝ => y ^ (-2 : ℝ)) (f := fun s : ℝ => 2 + s)
            (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt (by linarith))))
            (continuousAt_const.add continuousAt_id))).continuousWithinAt
      have hle := intervalIntegral.integral_mono_on hu0
        (hPc.intervalIntegrable_of_Icc (μ := volume) hu0)
        (hdom_c.intervalIntegrable_of_Icc (μ := volume) hu0)
        (fun t ht => (P_redshift_bounds (by linarith [ht.1]) hv).2)
      have hftc : (∫ t in (0 : ℝ)..u, (1 / 1000 : ℝ) * (2 + t) ^ (-2 : ℝ)) =
          (1 / 1000 : ℝ) * (1 / 2 - (2 + u)⁻¹) := by
        let G : ℝ → ℝ := fun s => -(1 / 1000 : ℝ) * (2 + s)⁻¹
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) u,
            HasDerivAt G ((1 / 1000 : ℝ) * (2 + t) ^ (-2 : ℝ)) t := by
          rw [Set.uIcc_of_le hu0]
          intro t ht
          have h2t_pos : 0 < 2 + t := by linarith [ht.1]
          have h1 := (((hasDerivAt_const t (2 : ℝ)).add (hasDerivAt_id t)).inv h2t_pos.ne').const_mul
            (-(1 / 1000 : ℝ))
          change HasDerivAt G _ t at h1
          refine h1.congr_deriv ?_
          have hrp : (2 + t) ^ (-2 : ℝ) = ((2 + t) ^ 2)⁻¹ := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h2t_pos.le,
              Real.rpow_natCast]
          dsimp; rw [hrp]; field_simp [h2t_pos.ne']; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (hdom_c.intervalIntegrable_of_Icc (μ := volume) hu0)]
        dsimp [G]; ring
      rw [hftc] at hle
      have hinv_nn : 0 ≤ (2 + u)⁻¹ := inv_nonneg.mpr (by linarith)
      linarith
    · push Not at hu0
      rw [intervalIntegral.integral_symm]
      have hPc : ContinuousOn (fun t : ℝ => P_redshift t v) (Set.Icc u 0) :=
        continuousOn_P_redshift.comp (continuousOn_id.prodMk continuousOn_const)
          (fun t ht => ⟨lt_of_lt_of_le hu ht.1, hv⟩)
      have hnn : 0 ≤ ∫ t in u..0, P_redshift t v :=
        intervalIntegral.integral_nonneg hu0.le fun t ht =>
          (P_redshift_bounds (lt_of_lt_of_le hu ht.1) hv).1
      linarith
  linarith

lemma hasDerivAt_deltaEtaRedshift_u {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    HasDerivAt (fun t => deltaEtaRedshift t v)
      (-1 / (4 * (3 + u - v)) + P_redshift u v) u := by
  have heq : (fun t => deltaEtaRedshift t v) = fun t => etaRedshiftSzek t v - etaRedshiftSzek 0 v := by
    ext t; exact (etaRedshiftSzek_sub_zero_eq t v).symm
  rw [heq]
  exact (hasDerivAt_etaRedshiftSzek_u hu ⟨by linarith [hv.1], hv.2⟩).sub_const _

lemma hasDerivAt_deltaEtaRedshift_v {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    HasDerivAt (deltaEtaRedshift u)
      ((1 / (4 * (3 + u - v)) - 1 / (4 * (3 - v))) + (Q_redshift u v - Q_redshift 0 v)) v := by
  have heq : deltaEtaRedshift u = fun s => etaRedshiftSzek u s - etaRedshiftSzek 0 s := by
    ext s; exact (etaRedshiftSzek_sub_zero_eq u s).symm
  rw [heq]
  have hv_epd : v ∈ Set.Ioo (-3 / 2 : ℝ) 0 := ⟨by linarith [hv.1], hv.2⟩
  have h1 := hasDerivAt_etaRedshiftSzek_v hu hv_epd
  have h2 := hasDerivAt_etaRedshiftSzek_v (by norm_num : (-1 : ℝ) < 0) hv_epd
  exact (h1.sub h2).congr_deriv (by ring)

/-- Global cancellation bound `|deriv (deltaEtaRedshift u) v| ≤ 2 * (-v)^(-2/3)` across ALL
`u > -1` and `v ∈ (-1, 0)` (with constant independent of `u`, since `(3 + u - v)` cancels
`(3 + u - t⁶)^{-1}` in `Q_redshift u v - Q_redshift 0 v`). -/
lemma abs_deriv_deltaEtaRedshift_v_le {u v : ℝ}
    (hu : -1 < u) (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    |deriv (deltaEtaRedshift u) v| ≤ 2 * (-v) ^ (-2 / 3 : ℝ) := by
  let _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := isFiniteMeasure_Ioo01_red
  rw [(hasDerivAt_deltaEtaRedshift_v hu hv).deriv]
  have hr_pos : 0 < -v := by linarith [hv.2]
  have hr_lt1 : -v < 1 := by linarith [hv.1]
  have hrp_ge1 : 1 ≤ (-v) ^ (-2 / 3 : ℝ) := by
    have h1 := rpow_anti_of_nonpos hr_pos hr_lt1.le (by norm_num : (-2 / 3 : ℝ) ≤ 0)
    rwa [Real.one_rpow] at h1
  -- First difference: |1/(4(3+u-v)) - 1/(4(3-v))| ≤ 1
  have hterm1 : |1 / (4 * (3 + u - v)) - 1 / (4 * (3 - v))| ≤ 1 := by
    have h1 : 0 < 3 + u - v := by linarith
    have h2 : 0 < 3 - v := by linarith
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have hb1 : 1 / (4 * (3 + u - v)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [hv.2]
    have hb2 : 1 / (4 * (3 - v)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [hv.2]
    linarith
  -- Second difference: |Q_redshift u v - Q_redshift 0 v| ≤ (-v)^(-2/3)
  let I_lead : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 6 * t ^ 4 * (t ^ 6 - v) ^ (-3 / 2 : ℝ)
  have hI_lead_int : IntegrableOn
      (fun t : ℝ => 6 * t ^ 4 * (t ^ 6 - v) ^ (-3 / 2 : ℝ)) (Set.Ioo 0 1) volume := by
    let CV := max ((-v) ^ (-3 / 2 : ℝ)) ((3 : ℝ) ^ (-3 / 2 : ℝ))
    refine (integrable_const (6 * CV)).mono'
      (((measurable_const.mul (measurable_id.pow_const 4)).mul
        (((measurable_id.pow_const 6).sub measurable_const).pow_const (-3 / 2 : ℝ))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht
    have ht6 := t6_mem_Ioo ht
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := six_t4_abs_le ht
    have h2 := rpow_le_const_on_Icc_red (-3 / 2 : ℝ) hr_pos
      (show t ^ 6 - v ∈ Set.Icc (-v) 3 from ⟨by linarith [ht6.1], by linarith [ht6.2, hv.1]⟩)
    exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
  have hdiff_I : ∀ w : ℝ, -1 < w →
      0 ≤ Real.sqrt (3 + w - v) * epdRedshiftInt (-1 / 2) (-3 / 2) w v - I_lead ∧
        Real.sqrt (3 + w - v) * epdRedshiftInt (-1 / 2) (-3 / 2) w v - I_lead ≤ 3 := by
    intro w hw
    let A := 3 + w - v
    have hA_gt1 : 1 < A := by dsimp [A]; linarith [hw, hv.2]
    have hIw_int : IntegrableOn
        (fun t : ℝ => Real.sqrt A *
          (6 * t ^ 4 * (3 + w - t ^ 6) ^ (-1 / 2 : ℝ) * (t ^ 6 - v) ^ (-3 / 2 : ℝ)))
        (Set.Ioo 0 1) volume := by
      let CU := max ((1 : ℝ) ^ (-1 / 2 : ℝ)) ((3 + w) ^ (-1 / 2 : ℝ))
      let CV := max ((-v) ^ (-3 / 2 : ℝ)) ((3 : ℝ) ^ (-3 / 2 : ℝ))
      refine (Integrable.mono' (g := fun _ : ℝ => 6 * CU * CV)
        (f := fun t : ℝ => 6 * t ^ 4 * (3 + w - t ^ 6) ^ (-1 / 2 : ℝ) * (t ^ 6 - v) ^ (-3 / 2 : ℝ))
        (integrable_const (6 * CU * CV))
        ((((measurable_const.mul (measurable_id.pow_const 4)).mul
          ((measurable_const.sub (measurable_id.pow_const 6)).pow_const (-1 / 2 : ℝ))).mul
          (((measurable_id.pow_const 6).sub measurable_const).pow_const (-3 / 2 : ℝ))).aestronglyMeasurable) ?_).const_mul (Real.sqrt A)
      filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with t ht
      have ht6 := t6_mem_Ioo ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 := six_t4_abs_le ht
      have h2 := rpow_le_const_on_Icc_red (-1 / 2 : ℝ) zero_lt_one
        (show 3 + w - t ^ 6 ∈ Set.Icc (1 : ℝ) (3 + w) from
          ⟨by linarith [hw, ht6.2], by linarith [ht6.1]⟩)
      have h3 := rpow_le_const_on_Icc_red (-3 / 2 : ℝ) hr_pos
        (show t ^ 6 - v ∈ Set.Icc (-v) 3 from ⟨by linarith [ht6.1], by linarith [ht6.2, hv.1]⟩)
      exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num))
        h3 (abs_nonneg _) (mul_nonneg (by norm_num) (le_trans (abs_nonneg _) h2))
    have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        0 ≤ Real.sqrt A *
              (6 * t ^ 4 * (3 + w - t ^ 6) ^ (-1 / 2 : ℝ) * (t ^ 6 - v) ^ (-3 / 2 : ℝ)) -
            6 * t ^ 4 * (t ^ 6 - v) ^ (-3 / 2 : ℝ) ∧
          Real.sqrt A *
              (6 * t ^ 4 * (3 + w - t ^ 6) ^ (-1 / 2 : ℝ) * (t ^ 6 - v) ^ (-3 / 2 : ℝ)) -
            6 * t ^ 4 * (t ^ 6 - v) ^ (-3 / 2 : ℝ) ≤ 3 := by
      intro t ht
      have ht_pos := ht.1
      have ht6 := t6_mem_Ioo ht
      let B := 3 + w - t ^ 6
      have hB_gt1 : 1 < B := by dsimp [B]; linarith [hw, ht6.2]
      have hAB : B < A := by dsimp [A, B]; linarith [ht6.1, hv.2]
      have hB_rpow : B ^ (-1 / 2 : ℝ) = (Real.sqrt B)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith [hB_gt1])]; norm_num
      have hratio : 0 ≤ Real.sqrt A * B ^ (-1 / 2 : ℝ) - 1 ∧
          Real.sqrt A * B ^ (-1 / 2 : ℝ) - 1 ≤ (t ^ 6 - v) / 2 := by
        rw [hB_rpow]
        have hsB_ge1 : 1 ≤ Real.sqrt B := by simpa using Real.sqrt_le_sqrt hB_gt1.le
        have hsA_ge1 : 1 ≤ Real.sqrt A := by simpa using Real.sqrt_le_sqrt hA_gt1.le
        have hsB_pos : 0 < Real.sqrt B := lt_of_lt_of_le zero_lt_one hsB_ge1
        have hdiff_sq : (Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B) = t ^ 6 - v := by
          have := sq_sub_sq (Real.sqrt A) (Real.sqrt B)
          rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)] at this
          dsimp [A, B] at this
          linarith
        have hrew : Real.sqrt A * (Real.sqrt B)⁻¹ - 1 =
            (t ^ 6 - v) / (Real.sqrt B * (Real.sqrt A + Real.sqrt B)) := by
          have hsum_pos : 0 < Real.sqrt A + Real.sqrt B := by linarith
          rw [eq_div_iff (by positivity)]
          calc (Real.sqrt A * (Real.sqrt B)⁻¹ - 1) * (Real.sqrt B * (Real.sqrt A + Real.sqrt B))
              = (Real.sqrt A * (Real.sqrt B)⁻¹ * Real.sqrt B - Real.sqrt B) *
                  (Real.sqrt A + Real.sqrt B) := by ring
            _ = (Real.sqrt A - Real.sqrt B) * (Real.sqrt A + Real.sqrt B) := by
                  rw [mul_assoc (Real.sqrt A), inv_mul_cancel₀ hsB_pos.ne', mul_one]
            _ = t ^ 6 - v := hdiff_sq
        rw [hrew]
        have hden_ge2 : 2 ≤ Real.sqrt B * (Real.sqrt A + Real.sqrt B) := by
          nlinarith
        refine ⟨div_nonneg (by linarith [ht6.1, hv.2]) (by linarith),
          div_le_div_of_nonneg_left (by linarith [ht6.1, hv.2]) zero_lt_two hden_ge2⟩
      have hfac : Real.sqrt A * (6 * t ^ 4 * B ^ (-1 / 2 : ℝ) * (t ^ 6 - v) ^ (-3 / 2 : ℝ)) -
          6 * t ^ 4 * (t ^ 6 - v) ^ (-3 / 2 : ℝ) =
          (Real.sqrt A * B ^ (-1 / 2 : ℝ) - 1) * (6 * t ^ 4 * (t ^ 6 - v) ^ (-3 / 2 : ℝ)) := by ring
      change 0 ≤ Real.sqrt A * (6 * t ^ 4 * B ^ (-1 / 2 : ℝ) * (t ^ 6 - v) ^ (-3 / 2 : ℝ)) -
          6 * t ^ 4 * (t ^ 6 - v) ^ (-3 / 2 : ℝ) ∧ _
      rw [hfac]
      have htv_pos : 0 < t ^ 6 - v := by linarith [ht6.1, hv.2]
      refine ⟨mul_nonneg hratio.1 (mul_nonneg (by positivity) (Real.rpow_nonneg htv_pos.le _)), ?_⟩
      have hcancel : (t ^ 6 - v) * (t ^ 6 - v) ^ (-3 / 2 : ℝ) = (t ^ 6 - v) ^ (-1 / 2 : ℝ) := by
        calc (t ^ 6 - v) * (t ^ 6 - v) ^ (-3 / 2 : ℝ)
            = (t ^ 6 - v) ^ (1 : ℝ) * (t ^ 6 - v) ^ (-3 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = (t ^ 6 - v) ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add htv_pos]; norm_num
      have h13 : 6 * t ^ 4 * (t ^ 6 - v) ^ (-1 / 2 : ℝ) ≤ 6 := by
        have hr : (t ^ 6 - v) ^ (-1 / 2 : ℝ) ≤ (t ^ 6) ^ (-1 / 2 : ℝ) :=
          rpow_anti_of_nonpos ht6.1 (by linarith [hv.2]) (by norm_num)
        have ht3 : (t ^ 6) ^ (-1 / 2 : ℝ) = t ^ (-3 : ℝ) := by
          rw [← Real.rpow_natCast t 6, ← Real.rpow_mul ht.1.le]; norm_num
        have hmul : 6 * t ^ 4 * t ^ (-3 : ℝ) = 6 * t := by
          rw [← Real.rpow_natCast t 4, mul_assoc, ← Real.rpow_add ht.1]; norm_num
        calc 6 * t ^ 4 * (t ^ 6 - v) ^ (-1 / 2 : ℝ)
            ≤ 6 * t ^ 4 * t ^ (-3 : ℝ) :=
              mul_le_mul_of_nonneg_left (hr.trans_eq ht3) (by positivity)
          _ = 6 * t := hmul
          _ ≤ 6 := by linarith [ht.2]
      calc (Real.sqrt A * B ^ (-1 / 2 : ℝ) - 1) * (6 * t ^ 4 * (t ^ 6 - v) ^ (-3 / 2 : ℝ))
          ≤ ((t ^ 6 - v) / 2) * (6 * t ^ 4 * (t ^ 6 - v) ^ (-3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hratio.2
              (mul_nonneg (by positivity) (Real.rpow_nonneg htv_pos.le _))
        _ = (1 / 2 : ℝ) * (6 * t ^ 4 * ((t ^ 6 - v) * (t ^ 6 - v) ^ (-3 / 2 : ℝ))) := by ring
        _ = (1 / 2 : ℝ) * (6 * t ^ 4 * (t ^ 6 - v) ^ (-1 / 2 : ℝ)) := by rw [hcancel]
        _ ≤ 3 := by linarith
    have heq_sub : Real.sqrt A * epdRedshiftInt (-1 / 2) (-3 / 2) w v - I_lead =
        ∫ t in Set.Ioo (0 : ℝ) 1,
          (Real.sqrt A *
            (6 * t ^ 4 * (3 + w - t ^ 6) ^ (-1 / 2 : ℝ) * (t ^ 6 - v) ^ (-3 / 2 : ℝ)) -
           6 * t ^ 4 * (t ^ 6 - v) ^ (-3 / 2 : ℝ)) := by
      unfold epdRedshiftInt
      rw [← integral_const_mul, ← integral_sub hIw_int hI_lead_int]
    rw [heq_sub]
    refine ⟨setIntegral_nonneg isOpen_Ioo.measurableSet fun t ht => (hpt t ht).1, ?_⟩
    calc (∫ t in Set.Ioo (0 : ℝ) 1, _)
        ≤ ∫ _t in Set.Ioo (0 : ℝ) 1, (3 : ℝ) :=
          setIntegral_mono_on (hIw_int.sub hI_lead_int) (integrable_const 3)
            isOpen_Ioo.measurableSet fun t ht => (hpt t ht).2
      _ = 3 := by simp [Measure.real, Real.volume_Ioo]
  let X : ℝ → ℝ := fun w => Real.sqrt (3 + w - v) * dpsiRedshiftSzek_v w v
  have hX_diff : |X u - X 0| ≤ (3 / 2 : ℝ) * aRedshiftSzek := by
    have hu_bd := hdiff_I u hu
    have h0_bd := hdiff_I 0 (by norm_num)
    have ha_nn : 0 ≤ aRedshiftSzek / 2 := by unfold aRedshiftSzek; norm_num
    have hXu : X u - (aRedshiftSzek / 2) * I_lead =
        (aRedshiftSzek / 2) * (Real.sqrt (3 + u - v) * epdRedshiftInt (-1 / 2) (-3 / 2) u v - I_lead) := by
      dsimp [X]; unfold dpsiRedshiftSzek_v; ring
    have hX0 : X 0 - (aRedshiftSzek / 2) * I_lead =
        (aRedshiftSzek / 2) * (Real.sqrt (3 + 0 - v) * epdRedshiftInt (-1 / 2) (-3 / 2) 0 v - I_lead) := by
      dsimp [X]; unfold dpsiRedshiftSzek_v; ring
    have h1 := mul_nonneg ha_nn hu_bd.1
    have h2 := mul_le_mul_of_nonneg_left hu_bd.2 ha_nn
    have h3 := mul_nonneg ha_nn h0_bd.1
    have h4 := mul_le_mul_of_nonneg_left h0_bd.2 ha_nn
    rw [abs_le]
    constructor <;> linarith
  have hX_up : ∀ w : ℝ, -1 < w → 0 ≤ X w ∧ X w ≤ 4 * aRedshiftSzek * (-v) ^ (-2 / 3 : ℝ) := by
    intro w hw
    have hdv := dpsiRedshiftSzek_v_bounds hw hv
    have hdv_nn : 0 ≤ dpsiRedshiftSzek_v w v :=
      le_trans (mul_nonneg
        (mul_nonneg (by unfold aRedshiftSzek; norm_num) (Real.rpow_nonneg (by linarith) _))
        (Real.rpow_nonneg hr_pos.le _)) hdv.1
    have hU_le : 3 + w - v ≤ 4 * (2 + w) := by linarith [hv.1]
    have hsq_le : Real.sqrt (3 + w - v) ≤ 2 * Real.sqrt (2 + w) := by
      have hs4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      calc Real.sqrt (3 + w - v) ≤ Real.sqrt (4 * (2 + w)) := Real.sqrt_le_sqrt hU_le
        _ = 2 * Real.sqrt (2 + w) := by rw [Real.sqrt_mul (by norm_num), hs4]
    have hcancel_w : Real.sqrt (2 + w) * (2 + w) ^ (-1 / 2 : ℝ) = 1 := by
      have h2w : 0 < 2 + w := by linarith
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add h2w]; norm_num
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) hdv_nn, ?_⟩
    calc X w = Real.sqrt (3 + w - v) * dpsiRedshiftSzek_v w v := rfl
      _ ≤ (2 * Real.sqrt (2 + w)) * (2 * aRedshiftSzek * (2 + w) ^ (-1 / 2 : ℝ) * (-v) ^ (-2 / 3 : ℝ)) :=
          mul_le_mul hsq_le hdv.2 hdv_nn (by positivity)
      _ = 4 * aRedshiftSzek * (Real.sqrt (2 + w) * (2 + w) ^ (-1 / 2 : ℝ)) * (-v) ^ (-2 / 3 : ℝ) := by ring
      _ = 4 * aRedshiftSzek * (-v) ^ (-2 / 3 : ℝ) := by rw [hcancel_w]; ring
  have hterm2 : |Q_redshift u v - Q_redshift 0 v| ≤ (-v) ^ (-2 / 3 : ℝ) := by
    have hQu : Q_redshift u v = -(X u) ^ 2 := by
      dsimp [Q_redshift, X]
      rw [mul_pow, Real.sq_sqrt (by linarith [hu, hv.2])]; ring
    have hQ0 : Q_redshift 0 v = -(X 0) ^ 2 := by
      dsimp [Q_redshift, X]
      rw [mul_pow, Real.sq_sqrt (by linarith [hv.2])]; ring
    rw [hQu, hQ0]
    have hfac : -(X u) ^ 2 - -(X 0) ^ 2 = -(X u - X 0) * (X u + X 0) := by ring
    rw [hfac, abs_mul, abs_neg,
      abs_of_nonneg (add_nonneg (hX_up u hu).1 (hX_up 0 (by norm_num)).1)]
    have hsum_le : X u + X 0 ≤ 8 * aRedshiftSzek * (-v) ^ (-2 / 3 : ℝ) := by
      linarith [(hX_up u hu).2, (hX_up 0 (by norm_num)).2]
    calc |X u - X 0| * (X u + X 0)
        ≤ ((3 / 2 : ℝ) * aRedshiftSzek) * (8 * aRedshiftSzek * (-v) ^ (-2 / 3 : ℝ)) :=
          mul_le_mul hX_diff hsum_le
            (add_nonneg (hX_up u hu).1 (hX_up 0 (by norm_num)).1)
            (by unfold aRedshiftSzek; norm_num)
      _ = (12 * aRedshiftSzek ^ 2) * (-v) ^ (-2 / 3 : ℝ) := by ring
      _ ≤ 1 * (-v) ^ (-2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right (by unfold aRedshiftSzek; norm_num) (by linarith)
      _ = (-v) ^ (-2 / 3 : ℝ) := one_mul _
  refine (abs_add_le _ _).trans ?_
  linarith

/-! ## Section 4B: Regular Horizon Coordinate `v_optRedshift`, Global Laplace Sandwich, and `C⁰ ∩ W^{1,1}_{loc}` Reflection Extension -/

/-- Lower Laplace coefficient `c_lo = 6 (a₀ / 24)² > 0` for `2 (3 - s) (∂_v ψ(0, s))²`. -/
def cLoRedshift : ℝ :=
  6 * (aRedshiftSzek / 24) ^ 2

/-- Upper Laplace coefficient `c_hi = 32 a₀² > 0` for `2 (3 - s) (∂_v ψ(0, s))²`. -/
def cHiRedshift : ℝ :=
  32 * aRedshiftSzek ^ 2

lemma cLoRedshift_pos : 0 < cLoRedshift := by
  unfold cLoRedshift aRedshiftSzek; norm_num

lemma cHiRedshift_pos : 0 < cHiRedshift := by
  unfold cHiRedshift aRedshiftSzek; norm_num

lemma two_mul_three_sub_dpsiRedshiftSzek_v_sq_bounds {s : ℝ}
    (hs : s ∈ Set.Ioo (-1 : ℝ) 0) :
    cLoRedshift * (-s) ^ (-4 / 3 : ℝ) ≤ 2 * (3 - s) * (dpsiRedshiftSzek_v 0 s) ^ 2 ∧
      2 * (3 - s) * (dpsiRedshiftSzek_v 0 s) ^ 2 ≤ cHiRedshift * (-s) ^ (-4 / 3 : ℝ) := by
  have hbd := dpsiRedshiftSzek_v_bounds (by norm_num : (-1 : ℝ) < 0) hs
  have hr_pos : 0 < -s := by linarith [hs.2]
  have hrp_nn : 0 ≤ (-s) ^ (-2 / 3 : ℝ) := Real.rpow_nonneg hr_pos.le _
  have hrp4_nn : 0 ≤ (-s) ^ (-4 / 3 : ℝ) := Real.rpow_nonneg hr_pos.le _
  have ha_pos : 0 < aRedshiftSzek := by unfold aRedshiftSzek; norm_num
  have h2_lo : (1 / 2 : ℝ) ≤ (2 + (0 : ℝ)) ^ (-1 / 2 : ℝ) := by
    rw [add_zero]
    have h1 : (4 : ℝ) ^ (-1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-1 / 2 : ℝ) :=
      rpow_anti_of_nonpos (by norm_num) (by norm_num : (2 : ℝ) ≤ 4) (by norm_num)
    have h4 : (4 : ℝ) ^ (-1 / 2 : ℝ) = 1 / 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast 2 2,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have h2_hi : (2 + (0 : ℝ)) ^ (-1 / 2 : ℝ) ≤ 1 := by
    rw [add_zero]
    simpa using rpow_anti_of_nonpos zero_lt_one (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
  have hdv_lo : (aRedshiftSzek / 24) * (-s) ^ (-2 / 3 : ℝ) ≤ dpsiRedshiftSzek_v 0 s := by
    calc (aRedshiftSzek / 24) * (-s) ^ (-2 / 3 : ℝ)
        = (aRedshiftSzek / 12) * (1 / 2 : ℝ) * (-s) ^ (-2 / 3 : ℝ) := by ring
      _ ≤ (aRedshiftSzek / 12) * (2 + (0 : ℝ)) ^ (-1 / 2 : ℝ) * (-s) ^ (-2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2_lo (by positivity)) hrp_nn
      _ ≤ dpsiRedshiftSzek_v 0 s := hbd.1
  have hdv_hi : dpsiRedshiftSzek_v 0 s ≤ 2 * aRedshiftSzek * (-s) ^ (-2 / 3 : ℝ) := by
    calc dpsiRedshiftSzek_v 0 s
        ≤ 2 * aRedshiftSzek * (2 + (0 : ℝ)) ^ (-1 / 2 : ℝ) * (-s) ^ (-2 / 3 : ℝ) := hbd.2
      _ ≤ 2 * aRedshiftSzek * 1 * (-s) ^ (-2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2_hi (by positivity)) hrp_nn
      _ = 2 * aRedshiftSzek * (-s) ^ (-2 / 3 : ℝ) := by ring
  have hsq_rp : ((-s) ^ (-2 / 3 : ℝ)) ^ 2 = (-s) ^ (-4 / 3 : ℝ) := by
    rw [← Real.rpow_natCast ((-s) ^ (-2 / 3 : ℝ)) 2, ← Real.rpow_mul hr_pos.le]
    norm_num
  have hsq_lo : (aRedshiftSzek / 24) ^ 2 * (-s) ^ (-4 / 3 : ℝ) ≤ (dpsiRedshiftSzek_v 0 s) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hdv_lo 2
    rwa [mul_pow, hsq_rp] at h1
  have hsq_hi : (dpsiRedshiftSzek_v 0 s) ^ 2 ≤ 4 * aRedshiftSzek ^ 2 * (-s) ^ (-4 / 3 : ℝ) := by
    have hdv_nn : 0 ≤ dpsiRedshiftSzek_v 0 s := le_trans (by positivity) hdv_lo
    have h1 := pow_le_pow_left₀ hdv_nn hdv_hi 2
    rw [mul_pow, mul_pow, hsq_rp] at h1
    linarith
  refine ⟨?_, ?_⟩
  · unfold cLoRedshift
    calc 6 * (aRedshiftSzek / 24) ^ 2 * (-s) ^ (-4 / 3 : ℝ)
        = 6 * ((aRedshiftSzek / 24) ^ 2 * (-s) ^ (-4 / 3 : ℝ)) := by ring
      _ ≤ (2 * (3 - s)) * (dpsiRedshiftSzek_v 0 s) ^ 2 :=
          mul_le_mul (by linarith [hs.2]) hsq_lo (by positivity) (by linarith [hs.2])
  · unfold cHiRedshift
    calc (2 * (3 - s)) * (dpsiRedshiftSzek_v 0 s) ^ 2
        ≤ 8 * (4 * aRedshiftSzek ^ 2 * (-s) ^ (-4 / 3 : ℝ)) :=
          mul_le_mul (by linarith [hs.1]) hsq_hi (sq_nonneg _) (by norm_num)
      _ = 32 * aRedshiftSzek ^ 2 * (-s) ^ (-4 / 3 : ℝ) := by ring

lemma two_mul_three_sub_rpow_dpsiRedshiftSzek_v_sq_bounds {s : ℝ}
    (hs : s ∈ Set.Ioo (-1 : ℝ) 0) :
    cLoRedshift ≤ 2 * (3 - s) * (-s) ^ (4 / 3 : ℝ) * (dpsiRedshiftSzek_v 0 s) ^ 2 ∧
      2 * (3 - s) * (-s) ^ (4 / 3 : ℝ) * (dpsiRedshiftSzek_v 0 s) ^ 2 ≤ cHiRedshift := by
  have hbd := two_mul_three_sub_dpsiRedshiftSzek_v_sq_bounds hs
  have hr_pos : 0 < -s := by linarith [hs.2]
  have hrp_pos : 0 < (-s) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hr_pos _
  have hcancel : (-s) ^ (4 / 3 : ℝ) * (-s) ^ (-4 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add hr_pos]; norm_num
  refine ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hbd.1 hrp_pos.le
    calc cLoRedshift = cLoRedshift * ((-s) ^ (4 / 3 : ℝ) * (-s) ^ (-4 / 3 : ℝ)) := by
          rw [hcancel, mul_one]
      _ = (-s) ^ (4 / 3 : ℝ) * (cLoRedshift * (-s) ^ (-4 / 3 : ℝ)) := by ring
      _ ≤ (-s) ^ (4 / 3 : ℝ) * (2 * (3 - s) * (dpsiRedshiftSzek_v 0 s) ^ 2) := h1
      _ = 2 * (3 - s) * (-s) ^ (4 / 3 : ℝ) * (dpsiRedshiftSzek_v 0 s) ^ 2 := by ring
  · have h1 := mul_le_mul_of_nonneg_left hbd.2 hrp_pos.le
    calc 2 * (3 - s) * (-s) ^ (4 / 3 : ℝ) * (dpsiRedshiftSzek_v 0 s) ^ 2
        = (-s) ^ (4 / 3 : ℝ) * (2 * (3 - s) * (dpsiRedshiftSzek_v 0 s) ^ 2) := by ring
      _ ≤ (-s) ^ (4 / 3 : ℝ) * (cHiRedshift * (-s) ^ (-4 / 3 : ℝ)) := h1
      _ = cHiRedshift * ((-s) ^ (4 / 3 : ℝ) * (-s) ^ (-4 / 3 : ℝ)) := by ring
      _ = cHiRedshift := by rw [hcancel, mul_one]

/-- Reference constant `C₀_η` for the upper bound `2 η(0, v) ≤ C₀_η - 3 c_lo (-v)^{-1/3}`. -/
def C0EtaRedshift : ℝ :=
  2 * etaRedshiftSzek 0 (-1) + 3 * cLoRedshift + 1

/-- Reference constant `C₁_η` for the lower bound `C₁_η - 3 c_hi (-v)^{-1/3} ≤ 2 η(0, v)`. -/
def C1EtaRedshift : ℝ :=
  2 * etaRedshiftSzek 0 (-1) + 3 * cHiRedshift

lemma two_etaRedshiftSzek_zero_bounds {v : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    C1EtaRedshift - 3 * cHiRedshift * (-v) ^ (-1 / 3 : ℝ) ≤ 2 * etaRedshiftSzek 0 v ∧
      2 * etaRedshiftSzek 0 v ≤ C0EtaRedshift - 3 * cLoRedshift * (-v) ^ (-1 / 3 : ℝ) := by
  have hd_aux : ∀ (c a : ℝ) {s : ℝ}, s ∈ Set.Ioo (-3 / 2 : ℝ) 0 →
      HasDerivAt (fun x : ℝ => 2 * etaRedshiftSzek 0 x + 3 * c * (-x) ^ (-1 / 3 : ℝ) - a * x)
        (1 / (2 * (3 - s)) - 2 * (3 - s) * (dpsiRedshiftSzek_v 0 s) ^ 2 +
          c * (-s) ^ (-4 / 3 : ℝ) - a) s := by
    intro c a s hs
    have hns_ne : -s ≠ 0 := by linarith [hs.2]
    have hd_eta := (hasDerivAt_etaRedshiftSzek_v (by norm_num : (-1 : ℝ) < 0) hs).const_mul 2
    have hd_rp : HasDerivAt (fun x : ℝ => (-x) ^ (-1 / 3 : ℝ))
        ((-1 / 3 : ℝ) * (-s) ^ ((-1 / 3 : ℝ) - 1) * (-1)) s :=
      (Real.hasDerivAt_rpow_const (p := -1 / 3) (Or.inl hns_ne)).comp s (hasDerivAt_id s).neg
    have hd_term2 := hd_rp.const_mul (3 * c)
    have hd_lin := (hasDerivAt_id s).const_mul a
    have hsum := (hd_eta.add hd_term2).sub hd_lin
    change HasDerivAt
      (fun x : ℝ => 2 * etaRedshiftSzek 0 x + 3 * c * (-x) ^ (-1 / 3 : ℝ) - a * x) _ s at hsum
    refine hsum.congr_deriv ?_
    unfold Q_redshift
    have hexp : (-1 / 3 : ℝ) - 1 = -4 / 3 := by norm_num
    rw [hexp]
    have h3s : (3 + (0 : ℝ) - s) = 3 - s := by ring
    have h3s_ne : (3 - s : ℝ) ≠ 0 := by linarith [hs.2]
    rw [h3s]
    field_simp [h3s_ne]; ring
  refine ⟨?_, ?_⟩
  · -- Lower bound via MonotoneOn on [-1, v] with c = cHiRedshift, a = 0
    let Φ_hi : ℝ → ℝ := fun x => 2 * etaRedshiftSzek 0 x + 3 * cHiRedshift * (-x) ^ (-1 / 3 : ℝ) - 0 * x
    have hmono : MonotoneOn Φ_hi (Set.Icc (-1) v) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (-1) v) ?_ ?_ ?_
      · intro s hs
        exact (hd_aux cHiRedshift 0 ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hv.2⟩).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact (hd_aux cHiRedshift 0 ⟨by linarith [hs.1], lt_trans hs.2 hv.2⟩).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs_oo : s ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hs.1, lt_trans hs.2 hv.2⟩
        rw [(hd_aux cHiRedshift 0 ⟨by linarith [hs.1], hs_oo.2⟩).deriv]
        have hhi := (two_mul_three_sub_dpsiRedshiftSzek_v_sq_bounds hs_oo).2
        have h1 : 0 ≤ 1 / (2 * (3 - s)) := by
          have : 0 < 3 - s := by linarith [hs_oo.2]
          positivity
        linarith
    have hcmp := hmono ⟨le_rfl, hv.1.le⟩ ⟨hv.1.le, le_rfl⟩ hv.1.le
    dsimp [Φ_hi] at hcmp
    rw [show -(-1 : ℝ) = 1 by norm_num, Real.one_rpow] at hcmp
    unfold C1EtaRedshift
    linarith
  · -- Upper bound via AntitoneOn on [-1, v] with c = cLoRedshift, a = 1
    let Φ_lo : ℝ → ℝ := fun x => 2 * etaRedshiftSzek 0 x + 3 * cLoRedshift * (-x) ^ (-1 / 3 : ℝ) - 1 * x
    have hanti : AntitoneOn Φ_lo (Set.Icc (-1) v) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (-1) v) ?_ ?_ ?_
      · intro s hs
        exact (hd_aux cLoRedshift 1 ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hv.2⟩).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        exact (hd_aux cLoRedshift 1 ⟨by linarith [hs.1], lt_trans hs.2 hv.2⟩).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hs_oo : s ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hs.1, lt_trans hs.2 hv.2⟩
        rw [(hd_aux cLoRedshift 1 ⟨by linarith [hs.1], hs_oo.2⟩).deriv]
        have hlo := (two_mul_three_sub_dpsiRedshiftSzek_v_sq_bounds hs_oo).1
        have h1 : 1 / (2 * (3 - s)) ≤ 1 / 6 := by
          rw [div_le_div_iff₀ (by linarith [hs_oo.2]) (by norm_num)]
          linarith [hs_oo.2]
        linarith
    have hcmp := hanti ⟨le_rfl, hv.1.le⟩ ⟨hv.1.le, le_rfl⟩ hv.1.le
    dsimp [Φ_lo] at hcmp
    rw [show -(-1 : ℝ) = 1 by norm_num, Real.one_rpow] at hcmp
    unfold C0EtaRedshift
    linarith [hv.2]

/-- Initial-slice lapse density `g₀(s) = exp(2 η(0, s))` for `s < 0` and `g₀(0) = 0`, extending
continuously to `[-1, 0]` with `g₀(s) = O((-s)^{1/3})` as `s → 0⁻`. -/
def g0Redshift (s : ℝ) : ℝ :=
  if s < 0 then Real.exp (2 * etaRedshiftSzek 0 s) else 0

lemma g0Redshift_nonneg (s : ℝ) : 0 ≤ g0Redshift s := by
  unfold g0Redshift
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

lemma g0Redshift_pos_of_neg {s : ℝ} (hs : s < 0) : 0 < g0Redshift s := by
  unfold g0Redshift
  simp only [hs, ↓reduceIte]
  exact Real.exp_pos _

lemma g0Redshift_zero : g0Redshift 0 = 0 := by
  simp [g0Redshift]

lemma g0Redshift_exp_bounds {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 0) :
    Real.exp C1EtaRedshift * Real.exp (-3 * cHiRedshift * (-s) ^ (-1 / 3 : ℝ)) ≤ g0Redshift s ∧
      g0Redshift s ≤ Real.exp C0EtaRedshift * Real.exp (-3 * cLoRedshift * (-s) ^ (-1 / 3 : ℝ)) := by
  have hbd := two_etaRedshiftSzek_zero_bounds hs
  unfold g0Redshift
  simp only [hs.2, ↓reduceIte, ← Real.exp_add]
  exact ⟨Real.exp_le_exp.mpr (by linarith [hbd.1]), Real.exp_le_exp.mpr (by linarith [hbd.2])⟩

lemma g0Redshift_le_rpow_third {s : ℝ} (hs : s ∈ Set.Ioc (-1 : ℝ) 0) :
    g0Redshift s ≤ (Real.exp C0EtaRedshift / (3 * cLoRedshift)) * (-s) ^ (1 / 3 : ℝ) := by
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
  · simp [g0Redshift]
  · have hs_oo : s ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hs.1, hs_lt⟩
    have hr_pos : 0 < -s := by linarith
    have hc_pos : 0 < 3 * cLoRedshift := by positivity [cLoRedshift_pos]
    let X : ℝ := 3 * cLoRedshift * (-s) ^ (-1 / 3 : ℝ)
    have hX_pos : 0 < X := mul_pos hc_pos (Real.rpow_pos_of_pos hr_pos _)
    have hX_le_exp : X ≤ Real.exp X :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp X)
    have hexp_inv : Real.exp (-X) ≤ 1 / X := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ hX_pos hX_le_exp
    have hinv_eq : 1 / X = (1 / (3 * cLoRedshift)) * (-s) ^ (1 / 3 : ℝ) := by
      dsimp [X]
      have hrp_inv : ((-s) ^ (-1 / 3 : ℝ))⁻¹ = (-s) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_neg hr_pos.le]; norm_num
      rw [one_div, mul_inv, hrp_inv]; ring
    have hup := (g0Redshift_exp_bounds hs_oo).2
    have hnegX : -3 * cLoRedshift * (-s) ^ (-1 / 3 : ℝ) = -X := by dsimp [X]; ring
    rw [hnegX] at hup
    calc g0Redshift s
        ≤ Real.exp C0EtaRedshift * Real.exp (-X) := hup
      _ ≤ Real.exp C0EtaRedshift * ((1 / (3 * cLoRedshift)) * (-s) ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hexp_inv.trans_eq hinv_eq) (Real.exp_pos _).le
      _ = (Real.exp C0EtaRedshift / (3 * cLoRedshift)) * (-s) ^ (1 / 3 : ℝ) := by ring

lemma contDiffOn_g0Redshift :
    ContDiffOn ℝ (⊤ : ℕ∞) g0Redshift (Set.Ioo (-3 / 2) 0) := by
  have hslice : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => ((0 : ℝ), s)) (Set.Ioo (-3 / 2) 0) :=
    contDiffOn_const.prodMk contDiffOn_id
  have hη : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => etaRedshiftSzek 0 s) (Set.Ioo (-3 / 2) 0) :=
    contDiffOn_etaRedshiftSzek.comp hslice (fun _s hs => ⟨by norm_num, hs⟩)
  have hexp : ContDiffOn ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.exp (2 * etaRedshiftSzek 0 s))
      (Set.Ioo (-3 / 2) 0) :=
    ((contDiffOn_const (c := (2 : ℝ))).mul hη).exp
  exact hexp.congr fun s hs => by simp [g0Redshift, hs.2]

lemma continuousOn_g0Redshift :
    ContinuousOn g0Redshift (Set.Icc (-1) 0) := by
  intro s₀ hs₀
  rcases eq_or_lt_of_le hs₀.2 with rfl | hs₀_lt
  · -- At s₀ = 0: squeeze between 0 and (exp C₀ / (3 c_lo)) (-s)^(1/3)
    have h0 : g0Redshift 0 = 0 := g0Redshift_zero
    rw [ContinuousWithinAt, h0]
    let B : ℝ → ℝ := fun s => (Real.exp C0EtaRedshift / (3 * cLoRedshift)) * (-s) ^ (1 / 3 : ℝ)
    have hB_cont : ContinuousAt B 0 :=
      continuousAt_const.mul
        ((Real.continuousAt_rpow_const (-(0 : ℝ)) (1 / 3) (Or.inr (by norm_num))).comp
          continuous_neg.continuousAt)
    have hB0 : B 0 = 0 := by
      dsimp [B]; simp
    have hB_tendsto : Filter.Tendsto B (𝓝[Set.Icc (-1) 0] 0) (𝓝 0) := by
      have hcw : ContinuousWithinAt B (Set.Icc (-1) 0) 0 := hB_cont.continuousWithinAt
      rwa [ContinuousWithinAt, hB0] at hcw
    have hnhds : Set.Ioc (-1 : ℝ) 0 ∈ 𝓝[Set.Icc (-1) 0] (0 : ℝ) := by
      rw [mem_nhdsWithin]
      refine ⟨Set.Ioi (-1), isOpen_Ioi, by norm_num, fun s hs => ⟨hs.1, hs.2.2⟩⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_tendsto
      (Filter.Eventually.of_forall fun s => g0Redshift_nonneg s)
      (Filter.mem_of_superset hnhds fun s hs => g0Redshift_le_rpow_third hs)
  · -- At s₀ ∈ [-1, 0): smooth in open neighborhood (-3/2, 0)
    have hs_mem : s₀ ∈ Set.Ioo (-3 / 2 : ℝ) 0 := ⟨by linarith [hs₀.1], hs₀_lt⟩
    exact (contDiffOn_g0Redshift.continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds hs_mem)).continuousWithinAt

lemma exists_g0Redshift_upper :
    ∃ M_raw : ℝ, 0 < M_raw ∧ ∀ s ∈ Set.Icc (-1 : ℝ) 0, g0Redshift s ≤ M_raw := by
  have hne : (Set.Icc (-1 : ℝ) 0).Nonempty := ⟨0, by norm_num, le_rfl⟩
  obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn hne continuousOn_g0Redshift
  refine ⟨max 1 (g0Redshift s_max), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun s hs => ?_⟩
  exact (hs_max hs).trans (le_max_right _ _)

/-- Normalization constant `V_raw = ∫_{-1}^0 g₀(s) ds > 0`. -/
def V_rawRedshift : ℝ :=
  ∫ s in (-1 : ℝ)..0, g0Redshift s

lemma V_rawRedshift_pos : 0 < V_rawRedshift := by
  have hsub : Set.Icc (-3 / 4 : ℝ) (-1 / 4) ⊆ Set.Icc (-1) 0 :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hne : (Set.Icc (-3 / 4 : ℝ) (-1 / 4)).Nonempty := ⟨-1 / 2, by norm_num, by norm_num⟩
  obtain ⟨s_min, hs_min_mem, hs_min⟩ :=
    isCompact_Icc.exists_isMinOn hne (continuousOn_g0Redshift.mono hsub)
  have hm_pos : 0 < g0Redshift s_min :=
    g0Redshift_pos_of_neg (by linarith [hs_min_mem.2])
  have hint1 : IntervalIntegrable g0Redshift volume (-1) (-3 / 4) :=
    (continuousOn_g0Redshift.mono fun s hs => by
      rw [Set.uIcc_of_le (by norm_num)] at hs
      exact ⟨hs.1, by linarith [hs.2]⟩).intervalIntegrable
  have hint2 : IntervalIntegrable g0Redshift volume (-3 / 4) (-1 / 4) :=
    (continuousOn_g0Redshift.mono fun s hs => by
      rw [Set.uIcc_of_le (by norm_num)] at hs
      exact hsub hs).intervalIntegrable
  have hint3 : IntervalIntegrable g0Redshift volume (-1 / 4) 0 :=
    (continuousOn_g0Redshift.mono fun s hs => by
      rw [Set.uIcc_of_le (by norm_num)] at hs
      exact ⟨by linarith [hs.1], hs.2⟩).intervalIntegrable
  have hsplit : V_rawRedshift =
      (∫ s in (-1 : ℝ)..(-3 / 4), g0Redshift s) +
        (∫ s in (-3 / 4 : ℝ)..(-1 / 4), g0Redshift s) +
        (∫ s in (-1 / 4 : ℝ)..0, g0Redshift s) := by
    unfold V_rawRedshift
    rw [intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3]
  have h1 : 0 ≤ ∫ s in (-1 : ℝ)..(-3 / 4), g0Redshift s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ => g0Redshift_nonneg s
  have h3 : 0 ≤ ∫ s in (-1 / 4 : ℝ)..0, g0Redshift s :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ => g0Redshift_nonneg s
  have h2 : (1 / 2 : ℝ) * g0Redshift s_min ≤ ∫ s in (-3 / 4 : ℝ)..(-1 / 4), g0Redshift s := by
    have hle := intervalIntegral.integral_mono_on (by norm_num : (-3 / 4 : ℝ) ≤ -1 / 4)
      intervalIntegrable_const hint2 (fun s hs => hs_min hs)
    have hconst : (∫ _s in (-3 / 4 : ℝ)..(-1 / 4), g0Redshift s_min) =
        (1 / 2 : ℝ) * g0Redshift s_min := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith
  linarith

/-- Regular horizon-crossing coordinate `v_opt(v) = -(∫_v^0 g₀(s) ds) / V_raw ∈ [-1, 0]`. -/
def v_optRedshift (v : ℝ) : ℝ :=
  -(∫ s in v..0, g0Redshift s) / V_rawRedshift

lemma v_optRedshift_bot : v_optRedshift (-1) = -1 := by
  unfold v_optRedshift V_rawRedshift
  have hpos := V_rawRedshift_pos
  unfold V_rawRedshift at hpos
  field_simp [hpos.ne']

lemma v_optRedshift_top : v_optRedshift 0 = 0 := by
  simp [v_optRedshift]

lemma v_optRedshift_eq_sub_half {v : ℝ} (hv : v ∈ Set.Icc (-1 : ℝ) 0) :
    v_optRedshift v =
      ((∫ s in (-1 / 2 : ℝ)..v, g0Redshift s) -
        (∫ s in (-1 / 2 : ℝ)..0, g0Redshift s)) / V_rawRedshift := by
  have hint1 : IntervalIntegrable g0Redshift volume (-1 / 2) v :=
    continuousOn_g0Redshift.mono (Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hv)
      |>.intervalIntegrable
  have hint2 : IntervalIntegrable g0Redshift volume v 0 :=
    continuousOn_g0Redshift.mono (Set.uIcc_subset_Icc hv ⟨by norm_num, le_rfl⟩)
      |>.intervalIntegrable
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  unfold v_optRedshift
  congr 1
  linarith

lemma continuousOn_v_optRedshift :
    ContinuousOn v_optRedshift (Set.Icc (-1) 0) := by
  obtain ⟨M_raw, hM_pos, hbd⟩ := exists_g0Redshift_upper
  have hprim : ContinuousOn (fun v : ℝ => ∫ s in (-1 / 2 : ℝ)..v, g0Redshift s)
      (Set.Icc (-1) 0) := by
    rw [Metric.continuousOn_iff]
    intro v₀ hv₀ ε hε
    refine ⟨ε / M_raw, div_pos hε hM_pos, fun v hv hdist => ?_⟩
    have hint1 : IntervalIntegrable g0Redshift volume (-1 / 2) v₀ :=
      continuousOn_g0Redshift.mono (Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hv₀)
        |>.intervalIntegrable
    have hint2 : IntervalIntegrable g0Redshift volume v₀ v :=
      continuousOn_g0Redshift.mono (Set.uIcc_subset_Icc hv₀ hv) |>.intervalIntegrable
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hdiff : (∫ s in (-1 / 2 : ℝ)..v, g0Redshift s) -
        (∫ s in (-1 / 2 : ℝ)..v₀, g0Redshift s) =
        ∫ s in v₀..v, g0Redshift s := by linarith
    rw [Real.dist_eq, hdiff]
    have hsub : Set.uIoc v₀ v ⊆ Set.Icc (-1) 0 :=
      Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hv₀ hv)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := M_raw) (f := g0Redshift) (a := v₀) (b := v) fun s hs => by
        rw [Real.norm_eq_abs, abs_of_nonneg (g0Redshift_nonneg s)]
        exact hbd s (hsub hs)
    rw [Real.norm_eq_abs] at hnorm
    rw [Real.dist_eq] at hdist
    calc |∫ s in v₀..v, g0Redshift s|
        ≤ M_raw * |v - v₀| := hnorm
      _ < M_raw * (ε / M_raw) := mul_lt_mul_of_pos_left hdist hM_pos
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  have hfn : ContinuousOn
      (fun v : ℝ => ((∫ s in (-1 / 2 : ℝ)..v, g0Redshift s) -
        (∫ s in (-1 / 2 : ℝ)..0, g0Redshift s)) / V_rawRedshift)
      (Set.Icc (-1) 0) :=
    (hprim.sub continuousOn_const).div_const _
  exact hfn.congr fun v hv => v_optRedshift_eq_sub_half hv

lemma hasDerivAt_v_optRedshift {v : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    HasDerivAt v_optRedshift (g0Redshift v / V_rawRedshift) v := by
  have hcont := continuousOn_g0Redshift
  have hint : IntervalIntegrable g0Redshift volume (-1 / 2) v :=
    hcont.mono (Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ⟨hv.1.le, hv.2.le⟩)
      |>.intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter g0Redshift (𝓝 v) volume :=
    (hcont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo v hv
  have hcontAt : ContinuousAt g0Redshift v :=
    hcont.continuousAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hv) Set.Ioo_subset_Icc_self)
  have hd_int := intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  have hd_sub := (hd_int.sub_const (∫ s in (-1 / 2 : ℝ)..0, g0Redshift s)).div_const
    V_rawRedshift
  refine hd_sub.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hv] with s hs
  exact v_optRedshift_eq_sub_half ⟨hs.1.le, hs.2.le⟩

lemma deriv_v_optRedshift_pos {v : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    0 < deriv v_optRedshift v := by
  rw [(hasDerivAt_v_optRedshift hv).deriv]
  exact div_pos (g0Redshift_pos_of_neg hv.2) V_rawRedshift_pos

lemma strictMonoOn_v_optRedshift :
    StrictMonoOn v_optRedshift (Set.Icc (-1) 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1 : ℝ) 0) continuousOn_v_optRedshift ?_
  intro s hs
  rw [interior_Icc] at hs
  exact deriv_v_optRedshift_pos hs

lemma v_optRedshift_mem_Ioo {v : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    v_optRedshift v ∈ Set.Ioo (-1 : ℝ) 0 := by
  refine ⟨?_, ?_⟩
  · rw [← v_optRedshift_bot]
    exact strictMonoOn_v_optRedshift ⟨le_rfl, by norm_num⟩ ⟨hv.1.le, hv.2.le⟩ hv.1
  · rw [← v_optRedshift_top]
    exact strictMonoOn_v_optRedshift ⟨hv.1.le, hv.2.le⟩ ⟨by norm_num, le_rfl⟩ hv.2

lemma contDiffOn_v_optRedshift :
    ContDiffOn ℝ (⊤ : ℕ∞) v_optRedshift (Set.Ioo (-1) 0) := by
  have hdiffOn : DifferentiableOn ℝ v_optRedshift (Set.Ioo (-1) 0) :=
    fun v hv => (hasDerivAt_v_optRedshift hv).differentiableAt.differentiableWithinAt
  have hderiv_sm : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun v => g0Redshift v / V_rawRedshift) (Set.Ioo (-1) 0) :=
    (contDiffOn_g0Redshift.mono fun _s hs => ⟨by linarith [hs.1], hs.2⟩).div_const _
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    push_cast
    rw [contDiffOn_zero]
    exact continuousOn_v_optRedshift.mono Set.Ioo_subset_Icc_self
  | succ _k _ih =>
    push_cast
    rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨hdiffOn, fun hk => by simp at hk, ?_⟩
    exact (hderiv_sm.of_le (WithTop.coe_le_coe.mpr le_top)).congr
      fun v hv => (hasDerivAt_v_optRedshift hv).deriv

/-- Global two-sided Laplace sandwich on `[-1, 0]`:
`c_lo V_raw (-v_opt v) ≤ (-v)^{4/3} g₀(v) ≤ (c_hi + 2) V_raw (-v_opt v)`. -/
lemma v_optRedshift_laplace_sandwich {v : ℝ} (hv : v ∈ Set.Icc (-1 : ℝ) 0) :
    cLoRedshift * V_rawRedshift * (-v_optRedshift v) ≤ (-v) ^ (4 / 3 : ℝ) * g0Redshift v ∧
      (-v) ^ (4 / 3 : ℝ) * g0Redshift v ≤
        (cHiRedshift + 2) * V_rawRedshift * (-v_optRedshift v) := by
  let K : ℝ → ℝ := fun s => (-s) ^ (4 / 3 : ℝ) * g0Redshift s
  let J : ℝ → ℝ := fun s => V_rawRedshift * (-v_optRedshift s)
  have hrp_cont : Continuous (fun s : ℝ => (-s) ^ (4 / 3 : ℝ)) :=
    continuous_iff_continuousAt.mpr fun s =>
      (Real.continuousAt_rpow_const (-s) (4 / 3) (Or.inr (by norm_num))).comp
        continuous_neg.continuousAt
  have hK_cont : ContinuousOn K (Set.Icc (-1) 0) :=
    hrp_cont.continuousOn.mul continuousOn_g0Redshift
  have hJ_cont : ContinuousOn J (Set.Icc (-1) 0) :=
    continuousOn_const.mul continuousOn_v_optRedshift.neg
  have hK0 : K 0 = 0 := by simp [K, g0Redshift]
  have hJ0 : J 0 = 0 := by simp [J, v_optRedshift_top]
  have hV_ne : V_rawRedshift ≠ 0 := V_rawRedshift_pos.ne'
  have hdJ : ∀ s ∈ Set.Ioo (-1 : ℝ) 0, HasDerivAt J (-g0Redshift s) s := by
    intro s hs
    have h1 := ((hasDerivAt_v_optRedshift hs).neg).const_mul V_rawRedshift
    change HasDerivAt J _ s at h1
    exact h1.congr_deriv (by field_simp [hV_ne])
  have hdK : ∀ s ∈ Set.Ioo (-1 : ℝ) 0,
      HasDerivAt K
        (-g0Redshift s *
          (2 * (3 - s) * (-s) ^ (4 / 3 : ℝ) * (dpsiRedshiftSzek_v 0 s) ^ 2 +
            ((4 / 3 : ℝ) * (-s) ^ (1 / 3 : ℝ) - (-s) ^ (4 / 3 : ℝ) / (2 * (3 - s))))) s := by
    intro s hs
    have hns_ne : -s ≠ 0 := by linarith [hs.2]
    have hd1 : HasDerivAt (fun x : ℝ => (-x) ^ (4 / 3 : ℝ))
        ((4 / 3 : ℝ) * (-s) ^ ((4 / 3 : ℝ) - 1) * (-1)) s :=
      (Real.hasDerivAt_rpow_const (p := 4 / 3) (Or.inl hns_ne)).comp s (hasDerivAt_id s).neg
    have hd_eta := (hasDerivAt_etaRedshiftSzek_v (by norm_num : (-1 : ℝ) < 0)
      ⟨by linarith [hs.1], hs.2⟩).const_mul 2
    have hd_exp := hd_eta.exp
    have hev_g0 : g0Redshift =ᶠ[𝓝 s] fun x => Real.exp (2 * etaRedshiftSzek 0 x) := by
      filter_upwards [isOpen_Iio.mem_nhds hs.2] with x hx
      have hx' : x < 0 := hx
      simp [g0Redshift, hx']
    have hd2 : HasDerivAt g0Redshift
        (g0Redshift s * (2 * (1 / (4 * (3 + 0 - s)) + Q_redshift 0 s))) s := by
      have hg_eq : Real.exp (2 * etaRedshiftSzek 0 s) = g0Redshift s := by
        simp [g0Redshift, hs.2]
      rw [hg_eq] at hd_exp
      exact hd_exp.congr_of_eventuallyEq hev_g0
    have hprod := hd1.mul hd2
    change HasDerivAt K _ s at hprod
    refine hprod.congr_deriv ?_
    unfold Q_redshift
    have hexp : (4 / 3 : ℝ) - 1 = 1 / 3 := by norm_num
    rw [hexp]
    have h3s : (3 + (0 : ℝ) - s) = 3 - s := by ring
    have h3s_ne : (3 - s : ℝ) ≠ 0 := by linarith [hs.2]
    rw [h3s]
    field_simp [h3s_ne]; ring
  have hrem_bd : ∀ s ∈ Set.Ioo (-1 : ℝ) 0,
      0 ≤ (4 / 3 : ℝ) * (-s) ^ (1 / 3 : ℝ) - (-s) ^ (4 / 3 : ℝ) / (2 * (3 - s)) ∧
        (4 / 3 : ℝ) * (-s) ^ (1 / 3 : ℝ) - (-s) ^ (4 / 3 : ℝ) / (2 * (3 - s)) ≤ 2 := by
    intro s hs
    have hr_pos : 0 < -s := by linarith [hs.2]
    have hr_le1 : -s ≤ 1 := by linarith [hs.1]
    have hrp13_nn : 0 ≤ (-s) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hr_pos.le _
    have hrp13_le1 : (-s) ^ (1 / 3 : ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow hr_pos.le hr_le1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hrp43_le : (-s) ^ (4 / 3 : ℝ) ≤ (-s) ^ (1 / 3 : ℝ) := by
      calc (-s) ^ (4 / 3 : ℝ)
          = (-s) ^ (1 : ℝ) * (-s) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_add hr_pos]; norm_num
        _ = (-s) * (-s) ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
        _ ≤ 1 * (-s) ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right hr_le1 hrp13_nn
        _ = (-s) ^ (1 / 3 : ℝ) := one_mul _
    have hdiv_nn : 0 ≤ (-s) ^ (4 / 3 : ℝ) / (2 * (3 - s)) :=
      div_nonneg (Real.rpow_nonneg hr_pos.le _) (by linarith [hs.2])
    have hdiv_le : (-s) ^ (4 / 3 : ℝ) / (2 * (3 - s)) ≤ (-s) ^ (1 / 3 : ℝ) / 6 := by
      calc (-s) ^ (4 / 3 : ℝ) / (2 * (3 - s))
          ≤ (-s) ^ (1 / 3 : ℝ) / (2 * (3 - s)) :=
            div_le_div_of_nonneg_right hrp43_le (by linarith [hs.2])
        _ ≤ (-s) ^ (1 / 3 : ℝ) / 6 :=
            div_le_div_of_nonneg_left hrp13_nn (by norm_num) (by linarith [hs.2])
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · -- Lower Laplace sandwich via AntitoneOn of G_lo(s) = K(s) - cLoRedshift * J(s)
    let G_lo : ℝ → ℝ := fun s => K s - cLoRedshift * J s
    have hanti : AntitoneOn G_lo (Set.Icc (-1) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0)
        (hK_cont.sub (continuousOn_const.mul hJ_cont)) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        exact ((hdK s hs).sub ((hdJ s hs).const_mul cLoRedshift)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hd_sub := (hdK s hs).sub ((hdJ s hs).const_mul cLoRedshift)
        change HasDerivAt G_lo _ s at hd_sub
        rw [hd_sub.deriv]
        have hg_pos : 0 < g0Redshift s := g0Redshift_pos_of_neg hs.2
        have hlo := (two_mul_three_sub_rpow_dpsiRedshiftSzek_v_sq_bounds hs).1
        have hrem := (hrem_bd s hs).1
        nlinarith
    have hcmp := hanti hv ⟨by norm_num, le_rfl⟩ hv.2
    dsimp [G_lo] at hcmp
    rw [hK0, hJ0] at hcmp
    dsimp [K, J] at hcmp
    linarith
  · -- Upper Laplace sandwich via AntitoneOn of G_hi(s) = (cHiRedshift + 2) * J(s) - K(s)
    let G_hi : ℝ → ℝ := fun s => (cHiRedshift + 2) * J s - K s
    have hanti : AntitoneOn G_hi (Set.Icc (-1) 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (-1) 0)
        ((continuousOn_const.mul hJ_cont).sub hK_cont) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        exact (((hdJ s hs).const_mul (cHiRedshift + 2)).sub (hdK s hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hd_sub := ((hdJ s hs).const_mul (cHiRedshift + 2)).sub (hdK s hs)
        change HasDerivAt G_hi _ s at hd_sub
        rw [hd_sub.deriv]
        have hg_pos : 0 < g0Redshift s := g0Redshift_pos_of_neg hs.2
        have hhi := (two_mul_three_sub_rpow_dpsiRedshiftSzek_v_sq_bounds hs).2
        have hrem := (hrem_bd s hs).2
        nlinarith
    have hcmp := hanti hv ⟨by norm_num, le_rfl⟩ hv.2
    dsimp [G_hi] at hcmp
    rw [hK0, hJ0] at hcmp
    dsimp [K, J] at hcmp
    linarith

/-- Auxiliary constant `K₂ ≥ 1` comparing `exp(-4 c_hi (-v)^{-1/3})` against `-v_opt(v)`. -/
def K2Redshift : ℝ :=
  max 1 ((cHiRedshift + 2) * V_rawRedshift / (cHiRedshift ^ 4 * Real.exp C1EtaRedshift / 256))

/-- Constant `C_lap > 0` dominating `(-v)^{-2/3} / g₀(v)` by the `L¹(0, 1)` critical envelope
`epdEnv 1 2 (-v_opt v) = (-v_opt v)^{-1} (4 - log(-v_opt v))^{-2}`. -/
def CLapRedshift : ℝ :=
  max ((2 * Real.log K2Redshift + 8) ^ 2) ((8 * cHiRedshift) ^ 2) /
    (cLoRedshift * V_rawRedshift)

lemma CLapRedshift_pos : 0 < CLapRedshift := by
  unfold CLapRedshift
  have h1 : 0 < (8 * cHiRedshift) ^ 2 := by positivity [cHiRedshift_pos]
  have hmax : 0 < max ((2 * Real.log K2Redshift + 8) ^ 2) ((8 * cHiRedshift) ^ 2) :=
    lt_of_lt_of_le h1 (le_max_right _ _)
  exact div_pos hmax (mul_pos cLoRedshift_pos V_rawRedshift_pos)

/-- Key `L¹(0, 1)` horizon Jacobian domination:
`(-v)^{-2/3} / g₀(v) ≤ C_lap * epdEnv 1 2 (-v_opt v)` across all `v ∈ (-1, 0)`. -/
lemma rpow_neg_two_thirds_div_g0Redshift_le {v : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) 0) :
    (-v) ^ (-2 / 3 : ℝ) / g0Redshift v ≤
      CLapRedshift * epdEnv 1 2 (-v_optRedshift v) := by
  let w : ℝ := v_optRedshift v
  have hw : w ∈ Set.Ioo (-1 : ℝ) 0 := v_optRedshift_mem_Ioo hv
  have hr_pos : 0 < -v := by linarith [hv.2]
  have hr_lt1 : -v < 1 := by linarith [hv.1]
  have hnw_pos : 0 < -w := by linarith [hw.2]
  have hnw_lt1 : -w < 1 := by linarith [hw.1]
  have hsand := v_optRedshift_laplace_sandwich ⟨hv.1.le, hv.2.le⟩
  change cLoRedshift * V_rawRedshift * (-w) ≤ (-v) ^ (4 / 3 : ℝ) * g0Redshift v ∧
    (-v) ^ (4 / 3 : ℝ) * g0Redshift v ≤ (cHiRedshift + 2) * V_rawRedshift * (-w) at hsand
  -- Step 1: Lower bound on (-v)^(4/3) * g0Redshift v in terms of exp(-4 Y)
  let Y : ℝ := cHiRedshift * (-v) ^ (-1 / 3 : ℝ)
  have hY_pos : 0 < Y := mul_pos cHiRedshift_pos (Real.rpow_pos_of_pos hr_pos _)
  have hv43_Y4 : (-v) ^ (4 / 3 : ℝ) * Y ^ 4 = cHiRedshift ^ 4 := by
    dsimp [Y]
    rw [mul_pow, ← mul_assoc, mul_comm ((-v) ^ (4 / 3 : ℝ)) (cHiRedshift ^ 4), mul_assoc,
      ← Real.rpow_natCast ((-v) ^ (-1 / 3 : ℝ)) 4, ← Real.rpow_mul hr_pos.le,
      ← Real.rpow_add hr_pos]
    norm_num
  have hY4_le : Y ^ 4 ≤ 256 * Real.exp Y := by
    have h1 : Y / 4 ≤ Real.exp (Y / 4) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (Y / 4))
    have h2 := pow_le_pow_left₀ (by positivity) h1 4
    have hexp4 : (Real.exp (Y / 4)) ^ 4 = Real.exp Y := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [div_pow, hexp4] at h2
    linarith
  have hv43_ge : (cHiRedshift ^ 4 / 256) * Real.exp (-Y) ≤ (-v) ^ (4 / 3 : ℝ) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos Y)]
    have h1 : (-v) ^ (4 / 3 : ℝ) * (256 * Real.exp Y) ≥ (-v) ^ (4 / 3 : ℝ) * Y ^ 4 :=
      mul_le_mul_of_nonneg_left hY4_le (Real.rpow_nonneg hr_pos.le _)
    rw [hv43_Y4] at h1
    linarith
  have hg0_ge : Real.exp C1EtaRedshift * Real.exp (-3 * Y) ≤ g0Redshift v := by
    have h1 := (g0Redshift_exp_bounds hv).1
    have h3Y : -3 * cHiRedshift * (-v) ^ (-1 / 3 : ℝ) = -3 * Y := by dsimp [Y]; ring
    rwa [h3Y] at h1
  have hexp4Y_le : Real.exp (-4 * Y) ≤ K2Redshift * (-w) := by
    let c₂ : ℝ := cHiRedshift ^ 4 * Real.exp C1EtaRedshift / 256
    have hc₂_pos : 0 < c₂ := by dsimp [c₂]; positivity [cHiRedshift_pos]
    have hprod_ge : c₂ * Real.exp (-4 * Y) ≤ (-v) ^ (4 / 3 : ℝ) * g0Redshift v := by
      have hm := mul_le_mul hv43_ge hg0_ge (by positivity) (Real.rpow_nonneg hr_pos.le _)
      have halg : ((cHiRedshift ^ 4 / 256) * Real.exp (-Y)) *
          (Real.exp C1EtaRedshift * Real.exp (-3 * Y)) = c₂ * Real.exp (-4 * Y) := by
        dsimp [c₂]
        have he : Real.exp (-Y) * Real.exp (-3 * Y) = Real.exp (-4 * Y) := by
          rw [← Real.exp_add]; congr 1; ring
        calc ((cHiRedshift ^ 4 / 256) * Real.exp (-Y)) *
              (Real.exp C1EtaRedshift * Real.exp (-3 * Y))
            = (cHiRedshift ^ 4 * Real.exp C1EtaRedshift / 256) *
                (Real.exp (-Y) * Real.exp (-3 * Y)) := by ring
          _ = (cHiRedshift ^ 4 * Real.exp C1EtaRedshift / 256) * Real.exp (-4 * Y) := by rw [he]
      rwa [halg] at hm
    have hle_w : Real.exp (-4 * Y) ≤
        ((cHiRedshift + 2) * V_rawRedshift / c₂) * (-w) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₂_pos]
      linarith [hsand.2]
    exact hle_w.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) hnw_pos.le)
  -- Step 2: Logarithmic bound 4 * Y ≥ -log(-w) - log K₂ and uniform bound on (-v)^(2/3)
  have hK2_ge1 : 1 ≤ K2Redshift := le_max_left 1 _
  have hK2_pos : 0 < K2Redshift := lt_of_lt_of_le zero_lt_one hK2_ge1
  have hlogK2_nn : 0 ≤ Real.log K2Redshift := Real.log_nonneg hK2_ge1
  have h4Y_ge : -Real.log (-w) - Real.log K2Redshift ≤ 4 * Y := by
    have hlog := Real.log_le_log (Real.exp_pos (-4 * Y)) hexp4Y_le
    rw [Real.log_exp, Real.log_mul hK2_pos.ne' hnw_pos.ne'] at hlog
    linarith
  have h4log_ge4 : 4 ≤ 4 - Real.log (-w) := by
    have := Real.log_nonpos hnw_pos.le hnw_lt1.le; linarith
  have h4log_pos : 0 < 4 - Real.log (-w) := by linarith
  let C_num : ℝ := max ((2 * Real.log K2Redshift + 8) ^ 2) ((8 * cHiRedshift) ^ 2)
  have hv23_le : (-v) ^ (2 / 3 : ℝ) ≤ C_num * (4 - Real.log (-w)) ^ (-2 : ℝ) := by
    have hrp_inv_sq : (4 - Real.log (-w)) ^ (-2 : ℝ) = ((4 - Real.log (-w)) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h4log_pos.le,
        Real.rpow_natCast]
    rw [hrp_inv_sq, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos h4log_pos)]
    by_cases hcase : -Real.log (-w) < 2 * Real.log K2Redshift + 4
    · have hv23_le1 : (-v) ^ (2 / 3 : ℝ) ≤ 1 := by
        simpa using Real.rpow_le_rpow hr_pos.le hr_lt1.le (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have hlog_lt : 4 - Real.log (-w) ≤ 2 * Real.log K2Redshift + 8 := by linarith
      have hsq_le : (4 - Real.log (-w)) ^ 2 ≤ (2 * Real.log K2Redshift + 8) ^ 2 :=
        pow_le_pow_left₀ h4log_pos.le hlog_lt 2
      calc (-v) ^ (2 / 3 : ℝ) * (4 - Real.log (-w)) ^ 2
          ≤ 1 * (2 * Real.log K2Redshift + 8) ^ 2 :=
            mul_le_mul hv23_le1 hsq_le (sq_nonneg _) zero_le_one
        _ = (2 * Real.log K2Redshift + 8) ^ 2 := one_mul _
        _ ≤ C_num := le_max_left _ _
    · push Not at hcase
      have h4Y_ge' : (4 - Real.log (-w)) / 2 ≤ 4 * Y := by linarith
      have hv13_Y : (-v) ^ (1 / 3 : ℝ) * (4 * Y) = 4 * cHiRedshift := by
        dsimp [Y]
        have hcancel : (-v) ^ (1 / 3 : ℝ) * (-v) ^ (-1 / 3 : ℝ) = 1 := by
          rw [← Real.rpow_add hr_pos]; norm_num
        calc (-v) ^ (1 / 3 : ℝ) * (4 * (cHiRedshift * (-v) ^ (-1 / 3 : ℝ)))
            = 4 * cHiRedshift * ((-v) ^ (1 / 3 : ℝ) * (-v) ^ (-1 / 3 : ℝ)) := by ring
          _ = 4 * cHiRedshift := by rw [hcancel, mul_one]
      have hv13_mul : (-v) ^ (1 / 3 : ℝ) * (4 - Real.log (-w)) ≤ 8 * cHiRedshift := by
        have h1 := mul_le_mul_of_nonneg_left h4Y_ge' (Real.rpow_nonneg hr_pos.le (1 / 3 : ℝ))
        rw [hv13_Y] at h1
        linarith
      have hsq := pow_le_pow_left₀
        (mul_nonneg (Real.rpow_nonneg hr_pos.le _) h4log_pos.le) hv13_mul 2
      have hv13_sq : ((-v) ^ (1 / 3 : ℝ)) ^ 2 = (-v) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_natCast ((-v) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hr_pos.le]
        norm_num
      rw [mul_pow, hv13_sq] at hsq
      exact hsq.trans (le_max_right _ _)
  -- Step 3: Divide by (-v)^(4/3) * g0Redshift v ≥ cLoRedshift * V_rawRedshift * (-w)
  have hg_pos : 0 < g0Redshift v := g0Redshift_pos_of_neg hv.2
  have hden_lo_pos : 0 < cLoRedshift * V_rawRedshift * (-w) :=
    mul_pos (mul_pos cLoRedshift_pos V_rawRedshift_pos) hnw_pos
  have hquot_eq : (-v) ^ (-2 / 3 : ℝ) / g0Redshift v =
      (-v) ^ (2 / 3 : ℝ) / ((-v) ^ (4 / 3 : ℝ) * g0Redshift v) := by
    have hrp43_pos : 0 < (-v) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hr_pos _
    have hnum : (-v) ^ (-2 / 3 : ℝ) * (-v) ^ (4 / 3 : ℝ) = (-v) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add hr_pos]; norm_num
    rw [div_eq_div_iff hg_pos.ne' (mul_pos hrp43_pos hg_pos).ne']
    calc (-v) ^ (-2 / 3 : ℝ) * ((-v) ^ (4 / 3 : ℝ) * g0Redshift v)
        = ((-v) ^ (-2 / 3 : ℝ) * (-v) ^ (4 / 3 : ℝ)) * g0Redshift v := by ring
      _ = (-v) ^ (2 / 3 : ℝ) * g0Redshift v := by rw [hnum]
  rw [hquot_eq, epdEnv_of_mem_Ioc 1 2 ⟨hnw_pos, hnw_lt1.le⟩]
  have hnw_rpow : (-w) ^ (-1 / (1 : ℝ)) = (-w)⁻¹ := by
    rw [show (-1 / (1 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  rw [hnw_rpow]
  calc (-v) ^ (2 / 3 : ℝ) / ((-v) ^ (4 / 3 : ℝ) * g0Redshift v)
      ≤ (C_num * (4 - Real.log (-w)) ^ (-2 : ℝ)) / (cLoRedshift * V_rawRedshift * (-w)) :=
        div_le_div₀
          (mul_nonneg (le_trans (sq_nonneg _) (le_max_right _ _))
            (Real.rpow_nonneg h4log_pos.le _))
          hv23_le hden_lo_pos hsand.1
    _ = CLapRedshift * ((-w)⁻¹ * (4 - Real.log (-w)) ^ (-2 : ℝ)) := by
        unfold CLapRedshift
        dsimp [C_num]
        field_simp [cLoRedshift_pos.ne', V_rawRedshift_pos.ne', hnw_pos.ne']

/-- Critical `s = 1` antitonicity of `epdEnv 1 2` on `(0, 1)`. -/
lemma antitoneOn_epdEnv_one_two :
    AntitoneOn (epdEnv 1 2) (Set.Ioo 0 1) := by
  let g : ℝ → ℝ := fun x => -(x ^ (-1 / (1 : ℝ)) * (4 - Real.log x) ^ (-2 : ℝ))
  have hg_mono : MonotoneOn g (Set.Ioo 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_neg_rpow_log (p_star := 1) (α := 2)
        ⟨hx.1, hx.2.le⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hasDerivAt_neg_rpow_log (p_star := 1) (α := 2)
        ⟨hx.1, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hasDerivAt_neg_rpow_log (p_star := 1) (α := 2) ⟨hx.1, hx.2.le⟩).deriv]
      have h4 : 4 ≤ 4 - Real.log x := by
        have := Real.log_nonpos hx.1.le hx.2.le; linarith
      have hdiv : (2 : ℝ) / (4 - Real.log x) ≤ 1 / 2 := by
        calc (2 : ℝ) / (4 - Real.log x) ≤ 2 / 4 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4
          _ = 1 / 2 := by norm_num
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le _)
        (Real.rpow_nonneg (by linarith) _)) (by linarith)
  intro r₁ hr₁ r₂ hr₂ hle
  rw [epdEnv_of_mem_Ioc 1 2 ⟨hr₁.1, hr₁.2.le⟩, epdEnv_of_mem_Ioc 1 2 ⟨hr₂.1, hr₂.2.le⟩]
  have := hg_mono hr₁ hr₂ hle
  dsimp only [g] at this
  linarith

/-- Critical `L¹(0, 1)` membership of `epdEnv 1 2`. -/
lemma memLp_epdEnv_one_two_one :
    MemLp (epdEnv 1 2) (ENNReal.ofReal 1) (volume.restrict (Set.Ioo 0 1)) := by
  rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
  refine integrableOn_inv_log_sq_Ioo.congr_fun (fun r hr => ?_) isOpen_Ioo.measurableSet
  rw [epdEnv_of_mem_Ioc 1 2 ⟨hr.1, hr.2.le⟩,
    show (-1 / (1 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]

/-- Horizon coordinate change `W_emb(u, v) = v_optRedshift v` (`V_max = 1`, independent of `u`). -/
def redshiftHorizonCoordChange4 : HorizonCoordChange4 1 where
  hV_max := zero_lt_one
  W_emb _u v := v_optRedshift v
  hW_cont := continuousOn_v_optRedshift.comp (f := Prod.snd) continuousOn_snd (fun _q hq => hq.2)
  hW_smooth := contDiffOn_v_optRedshift.comp contDiffOn_snd (fun _q hq => hq.2)
  hW_bot _ _ := v_optRedshift_bot
  hW_top _ _ := v_optRedshift_top
  hW_deriv_pos _ _ _v hv := deriv_v_optRedshift_pos hv

/-- Inverse regular horizon coordinate `v_invRedshift : [-1, 0] → [-1, 0]` solving
`v_optRedshift (v_invRedshift w) = w`. -/
def v_invRedshift (w : ℝ) : ℝ :=
  redshiftHorizonCoordChange4.V_inv 0 w

lemma v_invRedshift_mem_Icc {w : ℝ} (hw : w ∈ Set.Icc (-1 : ℝ) 0) :
    v_invRedshift w ∈ Set.Icc (-1 : ℝ) 0 :=
  redshiftHorizonCoordChange4.V_inv_mem_Icc (by norm_num) hw

lemma v_invRedshift_mem_Ioo {w : ℝ} (hw : w ∈ Set.Ioo (-1 : ℝ) 0) :
    v_invRedshift w ∈ Set.Ioo (-1 : ℝ) 0 :=
  redshiftHorizonCoordChange4.V_inv_mem_Ioo (by norm_num) hw

lemma v_optRedshift_v_invRedshift {w : ℝ} (hw : w ∈ Set.Icc (-1 : ℝ) 0) :
    v_optRedshift (v_invRedshift w) = w :=
  redshiftHorizonCoordChange4.W_emb_V_inv (by norm_num) hw

lemma v_invRedshift_v_optRedshift {v : ℝ} (hv : v ∈ Set.Icc (-1 : ℝ) 0) :
    v_invRedshift (v_optRedshift v) = v :=
  redshiftHorizonCoordChange4.V_inv_W_emb (by norm_num) hv

lemma continuousOn_v_invRedshift :
    ContinuousOn v_invRedshift (Set.Icc (-1) 0) :=
  redshiftHorizonCoordChange4.continuousOn_V_inv.comp
    (f := fun w : ℝ => ((0 : ℝ), w))
    (continuousOn_const.prodMk continuousOn_id)
    (fun _w hw => ⟨by norm_num, hw⟩)

lemma contDiffOn_v_invRedshift :
    ContDiffOn ℝ (⊤ : ℕ∞) v_invRedshift (Set.Ioo (-1) 0) :=
  redshiftHorizonCoordChange4.contDiffOn_V_inv.comp
    (contDiffOn_const.prodMk contDiffOn_id)
    (fun _w hw => ⟨by norm_num, hw⟩)

lemma deriv_v_invRedshift {w : ℝ} (hw : w ∈ Set.Ioo (-1 : ℝ) 0) :
    deriv v_invRedshift w = V_rawRedshift / g0Redshift (v_invRedshift w) := by
  have hv : v_invRedshift w ∈ Set.Ioo (-1 : ℝ) 0 := v_invRedshift_mem_Ioo hw
  have h1 : deriv v_invRedshift w = 1 / deriv v_optRedshift (v_invRedshift w) :=
    redshiftHorizonCoordChange4.deriv_V_inv_w (by norm_num) hw
  rw [h1, (hasDerivAt_v_optRedshift hv).deriv]
  field_simp [(g0Redshift_pos_of_neg hv.2).ne', V_rawRedshift_pos.ne']

/-- Unified `ReflectedHalfCoeffSpec4 1 (epdEnv 1 2)` builder for `(u, w) ↦ c₀ * exp(2 * Φ(u, v_inv w))`
when `|∂_u Φ| ≤ C₁` and `|∂_v Φ| ≤ C₁ * (-v)^{-2/3}`. -/
lemma reflectedHalfCoeffSpec4_exp_v_invRedshift
    (c₀ : ℝ) {Φ : ℝ → ℝ → ℝ}
    (hΦ_cont : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2)
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0))
    (hΦ_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => Φ p.1 p.2)
      (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0))
    (hΦ_bd : ∀ u₁ u₂ : ℝ, -1 < u₁ → u₁ ≤ u₂ →
      ∃ C₁ : ℝ, 0 ≤ C₁ ∧
        ∀ u ∈ Set.Icc u₁ u₂, ∀ v ∈ Set.Ioo (-1 : ℝ) 0,
          |deriv (fun t => Φ t v) u| ≤ C₁ ∧
          |deriv (Φ u) v| ≤ C₁ * (-v) ^ (-2 / 3 : ℝ)) :
    ReflectedHalfCoeffSpec4 1 (epdEnv 1 2)
      (fun u w => c₀ * Real.exp (2 * Φ u (v_invRedshift w))) := by
  let H : ℝ → ℝ → ℝ := fun u w => c₀ * Real.exp (2 * Φ u (v_invRedshift w))
  have hmap_cc : ContinuousOn (fun q : ℝ × ℝ => (q.1, v_invRedshift q.2))
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0) :=
    continuousOn_fst.prodMk
      (continuousOn_v_invRedshift.comp (f := Prod.snd) continuousOn_snd (fun _q hq => hq.2))
  have hH_cont_cc : ContinuousOn (fun q : ℝ × ℝ => H q.1 q.2)
      (Set.Ioi (-1) ×ˢ Set.Icc (-1) 0) :=
    continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul
          (hΦ_cont.comp (f := fun q : ℝ × ℝ => (q.1, v_invRedshift q.2)) hmap_cc
            (fun _q hq => ⟨hq.1, v_invRedshift_mem_Icc hq.2⟩))))
  have hmap_oo : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => (q.1, v_invRedshift q.2))
      (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0) :=
    contDiffOn_fst.prodMk
      (contDiffOn_v_invRedshift.comp contDiffOn_snd (fun _q hq => hq.2))
  have hH_sm_oo : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => H q.1 q.2)
      (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0) :=
    contDiffOn_const.mul
      ((contDiffOn_const.mul
        (hΦ_sm.comp hmap_oo (fun _q hq => ⟨hq.1, v_invRedshift_mem_Ioo hq.2⟩))).exp)
  refine
    { h_cont := hH_cont_cc.mono (Set.prod_mono_right Set.Ioc_subset_Icc_self)
      h_c1 := hH_sm_oo.of_le (WithTop.coe_le_coe.mpr (by simp : (1 : ℕ∞) ≤ ⊤))
      h_bound := fun u₁ u₂ w_max hu₁ hu₁₂ _hw₀ hw_lt => ?_ }
  obtain ⟨C₁, hC₁_nn, hC₁_bd⟩ := hΦ_bd u₁ u₂ hu₁ hu₁₂
  let K_box : Set (ℝ × ℝ) := Set.Icc u₁ u₂ ×ˢ Set.Icc (-1 : ℝ) 0
  have hK_comp : IsCompact K_box := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K_box.Nonempty := ⟨(u₁, 0), ⟨le_rfl, hu₁₂⟩, ⟨by norm_num, le_rfl⟩⟩
  have hK_sub : K_box ⊆ Set.Ioi (-1) ×ˢ Set.Icc (-1) 0 :=
    fun q hq => ⟨lt_of_lt_of_le hu₁ hq.1.1, hq.2⟩
  obtain ⟨q_max, _hq_mem, hq_max⟩ :=
    hK_comp.exists_isMaxOn hK_ne ((continuous_abs.comp_continuousOn hH_cont_cc).mono hK_sub)
  let M_H : ℝ := |H q_max.1 q_max.2|
  have hMH_nn : 0 ≤ M_H := abs_nonneg _
  have hV_pos := V_rawRedshift_pos
  have hCL_pos := CLapRedshift_pos
  let C_box : ℝ := 2 * M_H * C₁ * (1 + V_rawRedshift * CLapRedshift)
  refine ⟨C_box, by dsimp [C_box]; positivity, fun u hu w hw => ?_⟩
  have hu_gt : -1 < u := lt_of_lt_of_le hu₁ hu.1
  have hw_oo : w ∈ Set.Ioo (-1 : ℝ) 0 := ⟨lt_trans (neg_lt_neg hw_lt) hw.1, hw.2⟩
  let v := v_invRedshift w
  have hv_oo : v ∈ Set.Ioo (-1 : ℝ) 0 := v_invRedshift_mem_Ioo hw_oo
  have hH_le : |H u w| ≤ M_H :=
    @hq_max (u, w) ⟨hu, ⟨hw_oo.1.le, hw_oo.2.le⟩⟩
  obtain ⟨hdΦ_u, hdΦ_v⟩ := hC₁_bd u hu v hv_oo
  have hΦ_diffAt : DifferentiableAt ℝ (fun p : ℝ × ℝ => Φ p.1 p.2) (u, v) :=
    (hΦ_sm.contDiffAt ((isOpen_Ioi.prod isOpen_Ioo).mem_nhds
      (show (u, v) ∈ _ from ⟨hu_gt, hv_oo⟩))).differentiableAt (by simp)
  have hΦ_u_diff : DifferentiableAt ℝ (fun t : ℝ => Φ t v) u := by
    have hc := hΦ_diffAt.hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u v))
    have heq : ((fun p : ℝ × ℝ => Φ p.1 p.2) ∘ fun t : ℝ => (id t, v)) = (fun t : ℝ => Φ t v) := rfl
    rw [heq] at hc
    exact hc.differentiableAt
  have hΦ_v_diff : DifferentiableAt ℝ (Φ u) v := by
    have hc := hΦ_diffAt.hasFDerivAt.comp_hasDerivAt v
      ((hasDerivAt_const v u).prodMk (hasDerivAt_id v))
    have heq : ((fun p : ℝ × ℝ => Φ p.1 p.2) ∘ Prod.mk u) = Φ u := rfl
    rw [heq] at hc
    exact hc.differentiableAt
  have hvinv_diff : DifferentiableAt ℝ v_invRedshift w :=
    (contDiffOn_v_invRedshift.contDiffAt (isOpen_Ioo.mem_nhds hw_oo)).differentiableAt (by simp)
  have hE_nn : 0 ≤ epdEnv 1 2 (-w) := epdEnv_nonneg 1 2 (-w)
  refine ⟨?_, ?_⟩
  · -- u-derivative
    change |deriv (fun t : ℝ => H t w) u| ≤ _
    have hd_u : HasDerivAt (fun t : ℝ => H t w)
        (H u w * (2 * deriv (fun t => Φ t v) u)) u := by
      dsimp only [H]
      exact (((hΦ_u_diff.hasDerivAt.const_mul 2).exp).const_mul c₀).congr_deriv (by ring)
    rw [hd_u.deriv, abs_mul (H u w), abs_mul 2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |H u w| * (2 * |deriv (fun t => Φ t v) u|) ≤ 2 * M_H * C₁ := by
      calc |H u w| * (2 * |deriv (fun t => Φ t v) u|)
          ≤ M_H * (2 * C₁) :=
            mul_le_mul hH_le (mul_le_mul_of_nonneg_left hdΦ_u (by norm_num))
              (by positivity) hMH_nn
        _ = 2 * M_H * C₁ := by ring
    have h2MC_nn : 0 ≤ 2 * M_H * C₁ := by positivity
    have hVC_nn : 0 ≤ V_rawRedshift * CLapRedshift := mul_nonneg hV_pos.le hCL_pos.le
    have h2 : 2 * M_H * C₁ ≤ C_box * (1 + epdEnv 1 2 (-w)) := by
      dsimp [C_box]
      exact (le_mul_of_one_le_right h2MC_nn (by linarith)).trans
        (le_mul_of_one_le_right (mul_nonneg h2MC_nn (by linarith)) (by linarith))
    exact h1.trans h2
  · -- w-derivative
    change |deriv (H u) w| ≤ _
    have hd_comp : HasDerivAt (fun s : ℝ => Φ u (v_invRedshift s))
        (deriv (Φ u) v * deriv v_invRedshift w) w :=
      hΦ_v_diff.hasDerivAt.comp w hvinv_diff.hasDerivAt
    have hd_w : HasDerivAt (H u)
        (H u w * (2 * (deriv (Φ u) v * deriv v_invRedshift w))) w := by
      dsimp only [H]
      exact (((hd_comp.const_mul 2).exp).const_mul c₀).congr_deriv (by ring)
    rw [hd_w.deriv, abs_mul (H u w), abs_mul 2, abs_mul (deriv (Φ u) v),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hvinv_eq : |deriv v_invRedshift w| = V_rawRedshift / g0Redshift v := by
      rw [deriv_v_invRedshift hw_oo]
      change |V_rawRedshift / g0Redshift v| = _
      exact abs_of_pos (div_pos hV_pos (g0Redshift_pos_of_neg hv_oo.2))
    rw [hvinv_eq]
    have hlap : (-v) ^ (-2 / 3 : ℝ) / g0Redshift v ≤ CLapRedshift * epdEnv 1 2 (-w) := by
      have h1 := rpow_neg_two_thirds_div_g0Redshift_le hv_oo
      rwa [show v_optRedshift v = w from v_optRedshift_v_invRedshift ⟨hw_oo.1.le, hw_oo.2.le⟩] at h1
    have hprod_v : |deriv (Φ u) v| * (V_rawRedshift / g0Redshift v) ≤
        C₁ * V_rawRedshift * CLapRedshift * epdEnv 1 2 (-w) := by
      calc |deriv (Φ u) v| * (V_rawRedshift / g0Redshift v)
          ≤ (C₁ * (-v) ^ (-2 / 3 : ℝ)) * (V_rawRedshift / g0Redshift v) :=
            mul_le_mul_of_nonneg_right hdΦ_v
              (div_nonneg hV_pos.le (g0Redshift_nonneg v))
        _ = C₁ * V_rawRedshift * ((-v) ^ (-2 / 3 : ℝ) / g0Redshift v) := by ring
        _ ≤ C₁ * V_rawRedshift * (CLapRedshift * epdEnv 1 2 (-w)) :=
            mul_le_mul_of_nonneg_left hlap (mul_nonneg hC₁_nn hV_pos.le)
        _ = C₁ * V_rawRedshift * CLapRedshift * epdEnv 1 2 (-w) := by ring
    have h2MC_nn : 0 ≤ 2 * M_H * C₁ := by positivity
    have hVC_nn : 0 ≤ V_rawRedshift * CLapRedshift := mul_nonneg hV_pos.le hCL_pos.le
    calc |H u w| * (2 * (|deriv (Φ u) v| * (V_rawRedshift / g0Redshift v)))
        ≤ M_H * (2 * (C₁ * V_rawRedshift * CLapRedshift * epdEnv 1 2 (-w))) :=
          mul_le_mul hH_le (mul_le_mul_of_nonneg_left hprod_v (by norm_num))
            (mul_nonneg zero_le_two
              (mul_nonneg (abs_nonneg _) (div_nonneg hV_pos.le (g0Redshift_nonneg v))))
            hMH_nn
      _ = (2 * M_H * C₁ * (V_rawRedshift * CLapRedshift)) * epdEnv 1 2 (-w) := by ring
      _ ≤ C_box * (1 + epdEnv 1 2 (-w)) := by
          dsimp [C_box]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (by linarith) h2MC_nn)
            (by linarith) hE_nn (mul_nonneg h2MC_nn (by linarith))

/-- Complete `EvenReflectionExtensionSpec4` at the sharp critical Sobolev endpoint `p = 1`
(`C⁰ ∩ W^{1,1}_{loc}`) for the redshift Szekeres 4D pure-vacuum witness. -/
def redshiftEvenReflectionSpec4 :
    EvenReflectionExtensionSpec4 redshiftSzekeresVacuumExpData4.toDiag 1 := by
  -- 1. ReflectedHalfCoeffSpec4 for A_half(u, w) = V_raw * exp(2 * deltaEtaRedshift(u, v_inv w))
  have hA_spec : ReflectedHalfCoeffSpec4 1 (epdEnv 1 2)
      (fun u w => V_rawRedshift * Real.exp (2 * deltaEtaRedshift u (v_invRedshift w))) := by
    refine reflectedHalfCoeffSpec4_exp_v_invRedshift V_rawRedshift
      (Φ := deltaEtaRedshift) continuousOn_deltaEtaRedshift
      (contDiffOn_deltaEtaRedshift.mono horizonProd_subset_epdDomain2) ?_
    intro u₁ u₂ hu₁ _hu₁₂
    refine ⟨2, by norm_num, fun u hu v hv => ?_⟩
    have hu_gt : -1 < u := lt_of_lt_of_le hu₁ hu.1
    refine ⟨?_, abs_deriv_deltaEtaRedshift_v_le hu_gt hv⟩
    rw [(hasDerivAt_deltaEtaRedshift_u hu_gt hv).deriv]
    have hU_gt2 : 2 < 3 + u - v := by linarith [hu_gt, hv.2]
    have h1 : |-1 / (4 * (3 + u - v))| ≤ 1 := by
      rw [neg_div, abs_neg, abs_of_pos (by positivity)]
      exact div_le_one_of_le₀ (by linarith) (by positivity)
    have hP := P_redshift_bounds hu_gt ⟨hv.1.le, hv.2.le⟩
    -- Wait: (2 + u₁) could be < 1 when -1 < u₁ < -1/2! Check: 0 < 2 + u since u > -1 => 1 < 2 + u!
    have h2u_gt1 : 1 < 2 + u := by linarith [hu_gt]
    have hrp1 : (2 + u) ^ (-2 : ℝ) ≤ 1 := by
      simpa using rpow_anti_of_nonpos zero_lt_one h2u_gt1.le (by norm_num : (-2 : ℝ) ≤ 0)
    have hP_abs : |P_redshift u v| ≤ 1 := by
      rw [abs_of_nonneg hP.1]
      calc P_redshift u v ≤ (1 / 1000 : ℝ) * (2 + u) ^ (-2 : ℝ) := hP.2
        _ ≤ (1 / 1000 : ℝ) * 1 := mul_le_mul_of_nonneg_left hrp1 (by norm_num)
        _ ≤ 1 := by norm_num
    exact (abs_add_le _ _).trans (by linarith)
  -- 2. Unified ReflectedHalfCoeffSpec4 for F₁_half (sgn = -1) and F₂_half (sgn = 1)
  have hF_spec : ∀ sgn : ℝ, |sgn| = 1 →
      ReflectedHalfCoeffSpec4 1 (epdEnv 1 2)
        (fun u w => Real.exp (2 * (sigmaRedshiftSzek u (v_invRedshift w) +
          sgn * psiRedshiftSzek u (v_invRedshift w)))) := by
    intro sgn hsgn
    have hspec1 := reflectedHalfCoeffSpec4_exp_v_invRedshift 1
      (Φ := fun u v => sigmaRedshiftSzek u v + sgn * psiRedshiftSzek u v)
      (continuousOn_sigmaRedshiftSzek.add (continuousOn_const.mul continuousOn_psiRedshiftSzek))
      ((contDiffOn_sigmaRedshiftSzek.add
        (contDiffOn_const.mul contDiffOn_psiRedshiftSzek)).mono horizonProd_subset_epdDomain2) ?_
    · simpa only [one_mul] using hspec1
    · intro u₁ u₂ hu₁ _hu₁₂
      refine ⟨2, by norm_num, fun u hu v hv => ?_⟩
      have hu_gt : -1 < u := lt_of_lt_of_le hu₁ hu.1
      have hv_epd : v ∈ Set.Ioo (-3 / 2 : ℝ) 0 := ⟨by linarith [hv.1], hv.2⟩
      have hU_gt2 : 2 < 3 + u - v := by linarith [hu_gt, hv.2]
      have h2u_gt1 : 1 < 2 + u := by linarith [hu_gt]
      refine ⟨?_, ?_⟩
      · have hd_u : HasDerivAt (fun t => sigmaRedshiftSzek t v + sgn * psiRedshiftSzek t v)
            (1 / (2 * (3 + u - v)) + sgn * dpsiRedshiftSzek_u u v) u :=
          (hasDerivAt_sigmaRedshiftSzek_u hu_gt hv_epd).add
            ((hasDerivAt_psiRedshiftSzek_u hu_gt hv_epd).const_mul sgn)
        rw [hd_u.deriv]
        have h1 : |1 / (2 * (3 + u - v))| ≤ 1 := by
          rw [abs_of_pos (by positivity)]
          exact div_le_one_of_le₀ (by linarith) (by positivity)
        have hdu1 : |dpsiRedshiftSzek_u u v| ≤ 1 :=
          (dpsiRedshiftSzek_u_abs_le hu_gt ⟨hv.1.le, hv.2.le⟩).2.trans (by norm_num)
        calc |1 / (2 * (3 + u - v)) + sgn * dpsiRedshiftSzek_u u v|
            ≤ |1 / (2 * (3 + u - v))| + |sgn * dpsiRedshiftSzek_u u v| := abs_add_le _ _
          _ = |1 / (2 * (3 + u - v))| + |dpsiRedshiftSzek_u u v| := by rw [abs_mul, hsgn, one_mul]
          _ ≤ 1 + 1 := add_le_add h1 hdu1
          _ = 2 := by norm_num
      · have hd_v : HasDerivAt (fun s => sigmaRedshiftSzek u s + sgn * psiRedshiftSzek u s)
            (-1 / (2 * (3 + u - v)) + sgn * dpsiRedshiftSzek_v u v) v :=
          (hasDerivAt_sigmaRedshiftSzek_v hu_gt hv_epd).add
            ((hasDerivAt_psiRedshiftSzek_v hu_gt hv_epd).const_mul sgn)
        rw [hd_v.deriv]
        have hr_pos : 0 < -v := by linarith [hv.2]
        have hr_lt1 : -v < 1 := by linarith [hv.1]
        have hrp_ge1 : 1 ≤ (-v) ^ (-2 / 3 : ℝ) := by
          simpa using rpow_anti_of_nonpos hr_pos hr_lt1.le (by norm_num : (-2 / 3 : ℝ) ≤ 0)
        have h1 : |-1 / (2 * (3 + u - v))| ≤ (-v) ^ (-2 / 3 : ℝ) := by
          rw [neg_div, abs_neg, abs_of_pos (by positivity)]
          exact (div_le_one_of_le₀ (by linarith) (by positivity)).trans hrp_ge1
        have hdv := dpsiRedshiftSzek_v_bounds hu_gt hv
        have hdv_nn : 0 ≤ dpsiRedshiftSzek_v u v :=
          le_trans (mul_nonneg
            (mul_nonneg (by unfold aRedshiftSzek; norm_num) (Real.rpow_nonneg (by linarith) _))
            (Real.rpow_nonneg hr_pos.le _)) hdv.1
        have hrp_u : (2 + u) ^ (-1 / 2 : ℝ) ≤ 1 := by
          simpa using rpow_anti_of_nonpos zero_lt_one h2u_gt1.le (by norm_num : (-1 / 2 : ℝ) ≤ 0)
        have hdv_le : |dpsiRedshiftSzek_v u v| ≤ (-v) ^ (-2 / 3 : ℝ) := by
          rw [abs_of_nonneg hdv_nn]
          calc dpsiRedshiftSzek_v u v
              ≤ 2 * aRedshiftSzek * (2 + u) ^ (-1 / 2 : ℝ) * (-v) ^ (-2 / 3 : ℝ) := hdv.2
            _ ≤ 1 * 1 * (-v) ^ (-2 / 3 : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr_pos.le _)
                exact mul_le_mul (by unfold aRedshiftSzek; norm_num) hrp_u
                  (Real.rpow_nonneg (by linarith) _) zero_le_one
            _ = (-v) ^ (-2 / 3 : ℝ) := by ring
        calc |-1 / (2 * (3 + u - v)) + sgn * dpsiRedshiftSzek_v u v|
            ≤ |-1 / (2 * (3 + u - v))| + |sgn * dpsiRedshiftSzek_v u v| := abs_add_le _ _
          _ = |-1 / (2 * (3 + u - v))| + |dpsiRedshiftSzek_v u v| := by rw [abs_mul, hsgn, one_mul]
          _ ≤ (-v) ^ (-2 / 3 : ℝ) + (-v) ^ (-2 / 3 : ℝ) := add_le_add h1 hdv_le
          _ = 2 * (-v) ^ (-2 / 3 : ℝ) := by ring
  exact
    { hp1 := le_rfl
      V_max := 1
      coord := redshiftHorizonCoordChange4
      s₀_half := fun _ _ => 0
      A_half := fun u w => V_rawRedshift * Real.exp (2 * deltaEtaRedshift u (v_invRedshift w))
      F₁_half := fun u w => Real.exp (2 * (sigmaRedshiftSzek u (v_invRedshift w) -
        psiRedshiftSzek u (v_invRedshift w)))
      F₂_half := fun u w => Real.exp (2 * (sigmaRedshiftSzek u (v_invRedshift w) +
        psiRedshiftSzek u (v_invRedshift w)))
      E_dom := epdEnv 1 2
      hE_meas := measurable_epdEnv 1 2
      hE_nonneg := fun r _hr => epdEnv_nonneg 1 2 r
      hE_anti := antitoneOn_epdEnv_one_two
      hE_Lp := memLp_epdEnv_one_two_one
      hs₀_spec := reflectedHalfCoeffSpec4_zero 1 (epdEnv 1 2)
      hA_spec := hA_spec
      hF₁_spec := by
        convert hF_spec (-1) (by norm_num) using 1
        ext u w; ring_nf
      hF₂_spec := by
        convert hF_spec 1 (by norm_num) using 1
        ext u w; ring_nf
      hA_half_pos := fun _ _ _ _ => mul_pos V_rawRedshift_pos (Real.exp_pos _)
      hF₁_half_pos := fun _ _ _ _ => Real.exp_pos _
      hF₂_half_pos := fun _ _ _ _ => Real.exp_pos _
      hisom_uu := fun u _ v _ => by
        change (0 : ℝ) = _ * deriv (fun _t : ℝ => v_optRedshift v) u
        rw [deriv_const]; ring
      hisom_uv := fun u _ v hv => by
        have hinv : v_invRedshift (v_optRedshift v) = v :=
          v_invRedshift_v_optRedshift ⟨hv.1.le, hv.2.le⟩
        change V_rawRedshift *
            Real.exp (2 * deltaEtaRedshift u (v_invRedshift (v_optRedshift v))) *
            deriv v_optRedshift v =
            Real.exp (2 * etaRedshiftSzek u v)
        rw [hinv, (hasDerivAt_v_optRedshift hv).deriv]
        unfold g0Redshift
        simp only [hv.2, ↓reduceIte]
        have hV_ne := V_rawRedshift_pos.ne'
        field_simp [hV_ne]
        rw [← Real.exp_add, ← etaRedshiftSzek_sub_zero_eq u v]
        congr 1; ring
      hisom_11 := fun u _ v hv => by
        have hinv : v_invRedshift (v_optRedshift v) = v :=
          v_invRedshift_v_optRedshift ⟨hv.1.le, hv.2.le⟩
        change Real.exp (2 * (sigmaRedshiftSzek u (v_invRedshift (v_optRedshift v)) -
            psiRedshiftSzek u (v_invRedshift (v_optRedshift v)))) =
          Real.exp (2 * ((1 / 2 : ℝ) * Real.log (3 + u - v) - psiRedshiftSzek u v))
        rw [hinv]; rfl
      hisom_22 := fun u _ v hv => by
        have hinv : v_invRedshift (v_optRedshift v) = v :=
          v_invRedshift_v_optRedshift ⟨hv.1.le, hv.2.le⟩
        change Real.exp (2 * (sigmaRedshiftSzek u (v_invRedshift (v_optRedshift v)) +
            psiRedshiftSzek u (v_invRedshift (v_optRedshift v)))) =
          Real.exp (2 * ((1 / 2 : ℝ) * Real.log (3 + u - v) + psiRedshiftSzek u v))
        rw [hinv]; rfl }

/-- Endpoint `s = 1` (`C⁰ ∩ W^{1,1}_{loc}`) future extendibility across the Cauchy horizon `V = 0`
for the redshift Szekeres 4D pure-vacuum witness. -/
theorem isFutureC0W1pLocExtendible4_redshiftSzekeresVacuum_one :
    IsFutureC0W1pLocExtendible4
      redshiftSzekeresVacuumMetric4 redshiftSzekeresVacuumTimeOrient4 1 :=
  isFutureC0W1pLocExtendible4_of_evenReflection redshiftEvenReflectionSpec4

end TruthMines.StrongCosmicCensorship
