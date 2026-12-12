import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Archimedean Narasimhan–Simha $L^{2/m}$ Mass on $\mathbb{P}^1(\mathbb{C})$

In `SharpMordellConjecture.lean` (line 426) and `BogomolovMiyaokaYau.lean` (line 162), Alpöge
normalizes global $m$-pluriforms at an archimedean place $\sigma : F \to+* \mathbb{C}$ by their
intrinsic $L^{2/m}$ area integral (`mass σ m s t ≤ 1`). On $\mathbb{P}^1(\mathbb{C})$ with
coordinate $t = z$, this functional is

$$\mathrm{p1Mass}(m, f) = \int_{z : \mathbb{C}}^{-} \|f(z)\|_e^{2/m} \, \mathrm{d}\mathrm{volume}(z).$$

This module proves four unconditional theorems governing `p1Mass`:
1. **Dyadic-annulus divergence engine and vacuity barriers**:
   - Any pole of order $\ge m$ at a finite point $c \in \mathbb{C}$ or decay slower than
     $\|z\|^{-m}$ at $\infty$ forces `p1Mass m f = ⊤`.
   - **Two-point fixed-coordinate vacuity (`p1Mass_laurentMonomial_eq_top`,
     `p1Mass_two_punctures_reduced_eq_top`)**: on $\mathbb{P}^1(\mathbb{C}) \setminus \{0, \infty\}$
     in the fixed affine coordinate $z$, *every* nonzero Laurent monomial $c z^d$ ($d \in \mathbb{Z}$)
     and *every* nonzero reduced Laurent polynomial $P(z) / z^k$ ($P \ne 0$,
     $k = 0 \lor P(0) \ne 0$) has infinite $L^{2/m}$ mass for every $m \ge 1$ (comparison with the
     released arbitrary-parameter `DivisorFormsAt 0 2` is not claimed here).
   - **Three-point pole-order characterization and low-weight vacuity
     (`finite_p1Mass_three_punctures_constraints`, `p1Mass_three_punctures_eq_top_of_m_le_two`)**:
     for a nonzero presentation $P(z) / (z^{k_0}(z - 1)^{k_1})$ on
     $\mathbb{P}^1(\mathbb{C}) \setminus \{0, 1, \infty\}$ in reduced form
     ($P \ne 0$, $k_0 = 0 \lor P(0) \ne 0$, $k_1 = 0 \lor P(1) \ne 0$), finite $L^{2/m}$ mass forces
     $k_0 \le m - 1$, $k_1 \le m - 1$, and $\deg P + m + 1 \le k_0 + k_1$. In particular, no
     nonzero reduced presentation has finite mass for $m \in \{1, 2\}$, and at $m = 3$ every
     nonzero reduced finite-mass presentation has $\deg P = 0$, $k_0 = 2$, and $k_1 = 2$
     ($\mathbb{C} \cdot z^{-2}(z - 1)^{-2}$).
2. **Global-line archimedean cap (`norm_le_of_p1Mass_smul_le_one`)**: scaling a fixed section $f_0$
   with $0 < \mathrm{p1Mass}(m, f_0) < \top$ by $c \in \mathbb{C}$ under `p1Mass ≤ 1` caps
   $\|c\| \le (\mathrm{p1Mass}(m, f_0))^{-m/2}$.
3. **Explicit linear mass upper bound on the integrable triangle $\mathcal{T}_m$ ($m \ge 3$)
   (`p1Mass_monomial_pos_and_le`)**: for $1 \le k_0, k_1 \le m - 1$ with $m + 1 \le k_0 + k_1$,
   $0 < \mathrm{p1Mass}(m, z^{-k_0}(z - 1)^{-k_1}) \le 128 \pi m$.
4. **Mahler-measure annulus upper bound (`norm_eval_poly_le_of_p1Mass_le_one`)**: integrating
   $\|P(r e^{i\theta})\|^{2/m}$ over the regular annulus $2 < \|z\| < 3$ via Jensen's inequality
   and Mignotte's Mahler-measure coefficient bound yields
   $\|P(x)\| \le 32^m \max(1, \|x\|)^m$ whenever `p1Mass m (fun z => P(z) / (z^m (z - 1)^m)) ≤ 1`
   and $\deg P \le m$.
-/

set_option autoImplicit false

namespace TruthMines.LogarithmicPluriformShtukaBarriers

open MeasureTheory Metric Set Real Complex Polynomial BigOperators
open scoped ENNReal Polynomial

/-! ## 1. Definition, homogeneity, and global-line archimedean cap -/

/-- Alpöge's archimedean $L^{2/m}$ Narasimhan–Simha mass on $\mathbb{P}^1(\mathbb{C})$. -/
noncomputable def p1Mass (m : ℕ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ∫⁻ z : ℂ, ‖f z‖ₑ ^ (2 / (m : ℝ))

theorem p1Mass_integrand_eq_ofReal {m : ℕ} (hm : 0 < m) (w : ℂ) :
    ‖w‖ₑ ^ (2 / (m : ℝ)) = ENNReal.ofReal (‖w‖ ^ (2 / (m : ℝ))) := by
  have hexp : 0 ≤ 2 / (m : ℝ) := by positivity
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg w) hexp]

/-- Homogeneity of `p1Mass`: scaling `f` by `c ∈ ℂ` scales `p1Mass m` by `‖c‖ₑ^(2/m)`. -/
theorem p1Mass_smul {m : ℕ} (hm : 0 < m) (c : ℂ) (f : ℂ → ℂ) :
    p1Mass m (fun z => c * f z) = ‖c‖ₑ ^ (2 / (m : ℝ)) * p1Mass m f := by
  unfold p1Mass
  have hexp : 0 ≤ 2 / (m : ℝ) := by positivity
  have hpoint : ∀ z : ℂ,
      ‖c * f z‖ₑ ^ (2 / (m : ℝ)) = ‖c‖ₑ ^ (2 / (m : ℝ)) * ‖f z‖ₑ ^ (2 / (m : ℝ)) := fun z => by
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hexp]
  simp_rw [hpoint]
  exact lintegral_const_mul' (‖c‖ₑ ^ (2 / (m : ℝ))) _ (ENNReal.rpow_ne_top_of_nonneg hexp enorm_ne_top)

/-- **Global-line archimedean cap**: if `0 < p1Mass m f < ⊤` and `p1Mass m (c • f) ≤ 1`, then
`‖c‖ ≤ (p1Mass m f).toReal ^ (-(m : ℝ) / 2)`. -/
theorem norm_le_of_p1Mass_smul_le_one {m : ℕ} (hm : 0 < m) {f : ℂ → ℂ}
    (hpos : 0 < p1Mass m f) (hfin : p1Mass m f ≠ ⊤) {c : ℂ}
    (hle : p1Mass m (fun z => c * f z) ≤ 1) :
    ‖c‖ ≤ ((p1Mass m f).toReal) ^ (-((m : ℝ) / 2)) := by
  rw [p1Mass_smul hm c f, p1Mass_integrand_eq_ofReal hm c] at hle
  have hmass_pos : 0 < (p1Mass m f).toReal := ENNReal.toReal_pos (ne_of_gt hpos) hfin
  have hprod_le : ‖c‖ ^ (2 / (m : ℝ)) * (p1Mass m f).toReal ≤ 1 := by
    have h1 : ENNReal.ofReal (‖c‖ ^ (2 / (m : ℝ)) * (p1Mass m f).toReal) ≤ 1 := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg c) _),
        ENNReal.ofReal_toReal hfin]
      exact hle
    exact ENNReal.ofReal_le_one.mp h1
  have hrpow_le : ‖c‖ ^ (2 / (m : ℝ)) ≤ ((p1Mass m f).toReal)⁻¹ := by
    rw [← one_div, le_div_iff₀ hmass_pos]
    exact hprod_le
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg c) _) hrpow_le
    (by positivity : 0 ≤ (m : ℝ) / 2)
  have hlhs : (‖c‖ ^ (2 / (m : ℝ))) ^ ((m : ℝ) / 2) = ‖c‖ := by
    rw [← Real.rpow_mul (norm_nonneg c)]
    have : 2 / (m : ℝ) * ((m : ℝ) / 2) = 1 := by field_simp [hm_ne]
    rw [this, Real.rpow_one]
  have hrhs : (((p1Mass m f).toReal)⁻¹) ^ ((m : ℝ) / 2) =
      ((p1Mass m f).toReal) ^ (-((m : ℝ) / 2)) := by
    rw [Real.inv_rpow (le_of_lt hmass_pos), ← Real.rpow_neg (le_of_lt hmass_pos)]
  rwa [hlhs, hrhs] at hpow

/-! ## 2. Dyadic-annulus divergence engine and low-weight / two-point vacuity -/

/-- Dyadic complex annulus `ball c (2 * R) \ ball c R`. -/
def dyadicAnnulus (c : ℂ) (R : ℝ) : Set ℂ :=
  Metric.ball c (2 * R) \ Metric.ball c R

theorem measurableSet_dyadicAnnulus (c : ℂ) (R : ℝ) : MeasurableSet (dyadicAnnulus c R) :=
  measurableSet_ball.diff measurableSet_ball

/-- Exact Lebesgue area of `dyadicAnnulus c R` (`R > 0`) in `ℂ`: `3 * π * R^2`. -/
theorem volume_dyadicAnnulus (c : ℂ) {R : ℝ} (hR : 0 < R) :
    volume (dyadicAnnulus c R) = ENNReal.ofReal (3 * Real.pi * R ^ 2) := by
  unfold dyadicAnnulus
  rw [measure_sdiff (Metric.ball_subset_ball (by linarith))
    measurableSet_ball.nullMeasurableSet
    (by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)]
  simp only [Complex.volume_ball]
  have hpi : (↑NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
  rw [hpi, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1
  ring

private theorem lintegral_eq_top_of_disjoint_lower_bound
    (g : ℂ → ℝ≥0∞) (S : ℕ → Set ℂ)
    (hmeas : ∀ k, MeasurableSet (S k))
    (hdisj : Pairwise (Function.onFun Disjoint S))
    {d : ℝ} (hd : 0 < d)
    (hbound : ∀ k, ENNReal.ofReal d ≤ ∫⁻ z in S k, g z) :
    (∫⁻ z, g z) = ⊤ := by
  by_contra hne
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫⁻ z, g z).toReal / d)
  have hfin_le : (N : ℝ≥0∞) * ENNReal.ofReal d ≤ ∫⁻ z, g z := by
    calc
      (N : ℝ≥0∞) * ENNReal.ofReal d
          = ∑ _k ∈ Finset.range N, ENNReal.ofReal d := by
            simp [Finset.sum_const]
      _ ≤ ∑ k ∈ Finset.range N, ∫⁻ z in S k, g z :=
            Finset.sum_le_sum fun k _ => hbound k
      _ = ∫⁻ z in ⋃ k ∈ Finset.range N, S k, g z := by
            symm
            exact lintegral_biUnion_finset
              (fun i _ j _ hij => hdisj hij) (fun k _ => hmeas k) g
      _ ≤ ∫⁻ z, g z := setLIntegral_le_lintegral _ _
  have hfin_real : (N : ℝ) * d ≤ (∫⁻ z, g z).toReal := by
    have h1 : ((N : ℝ≥0∞) * ENNReal.ofReal d).toReal ≤ (∫⁻ z, g z).toReal :=
      ENNReal.toReal_mono hne hfin_le
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hd)] using h1
  have hlt : (∫⁻ z, g z).toReal < (N : ℝ) * d := (div_lt_iff₀ hd).mp hN
  linarith

/-- **Near-pole divergence theorem**: if `C ≤ ‖f z‖ * ‖z - c‖^m` on `0 < ‖z - c‖ < δ`
(`m ≥ 1`, `δ > 0`, `C > 0`), then `p1Mass m f = ⊤`. -/
theorem p1Mass_eq_top_of_near_pole {m : ℕ} (hm : 0 < m) (f : ℂ → ℂ) (c : ℂ)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hpole : ∀ z : ℂ, 0 < ‖z - c‖ → ‖z - c‖ < δ → C ≤ ‖f z‖ * ‖z - c‖ ^ m) :
    p1Mass m f = ⊤ := by
  let S : ℕ → Set ℂ := fun k => dyadicAnnulus c (δ / 2 ^ (k + 1))
  have hmeas : ∀ k, MeasurableSet (S k) := fun k => measurableSet_dyadicAnnulus _ _
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    have hlt_or_gt : i < j ∨ j < i := Nat.lt_or_gt_of_ne hij
    rcases hlt_or_gt with hlt | hgt
    · intro z hzi hzj
      have hsub : 2 * (δ / 2 ^ (j + 1)) ≤ δ / 2 ^ (i + 1) := by
        have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
          pow_le_pow_right₀ (by norm_num) hlt
        calc
          2 * (δ / 2 ^ (j + 1)) = δ / 2 ^ j := by
            rw [pow_succ']; field_simp
          _ ≤ δ / 2 ^ (i + 1) :=
            div_le_div_of_nonneg_left (le_of_lt hδ) (by positivity) hpow
      exact hzi.2 (Metric.ball_subset_ball hsub hzj.1)
    · intro z hzi hzj
      have hsub : 2 * (δ / 2 ^ (i + 1)) ≤ δ / 2 ^ (j + 1) := by
        have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
          pow_le_pow_right₀ (by norm_num) hgt
        calc
          2 * (δ / 2 ^ (i + 1)) = δ / 2 ^ i := by
            rw [pow_succ']; field_simp
          _ ≤ δ / 2 ^ (j + 1) :=
            div_le_div_of_nonneg_left (le_of_lt hδ) (by positivity) hpow
      exact hzj.2 (Metric.ball_subset_ball hsub hzi.1)
  have hd_pos : 0 < 3 * Real.pi / 4 * C ^ (2 / (m : ℝ)) := by
    have := Real.pi_pos
    positivity
  refine lintegral_eq_top_of_disjoint_lower_bound
    (fun z => ‖f z‖ₑ ^ (2 / (m : ℝ))) S hmeas hdisj hd_pos fun k => ?_
  let r : ℝ := δ / 2 ^ (k + 1)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have h2r_le : 2 * r ≤ δ := by
    dsimp [r]
    calc
      2 * (δ / 2 ^ (k + 1)) = δ / 2 ^ k := by rw [pow_succ']; field_simp
      _ ≤ δ / 1 := div_le_div_of_nonneg_left (le_of_lt hδ) zero_lt_one
          (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      _ = δ := div_one δ
  have hpoint : ∀ z ∈ S k,
      ENNReal.ofReal (C ^ (2 / (m : ℝ)) / (4 * r ^ 2)) ≤ ‖f z‖ₑ ^ (2 / (m : ℝ)) := by
    intro z hz
    have hlt2r : ‖z - c‖ < 2 * r := by simpa [Metric.mem_ball, dist_eq_norm] using hz.1
    have hger : r ≤ ‖z - c‖ := by
      have : ¬ ‖z - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz.2
      exact le_of_not_gt this
    have hz_pos : 0 < ‖z - c‖ := lt_of_lt_of_le hr_pos hger
    have hz_lt_δ : ‖z - c‖ < δ := lt_of_lt_of_le hlt2r h2r_le
    have hfz_mul : C ≤ ‖f z‖ * (2 * r) ^ m := by
      calc
        C ≤ ‖f z‖ * ‖z - c‖ ^ m := hpole z hz_pos hz_lt_δ
        _ ≤ ‖f z‖ * (2 * r) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hlt2r) m)
            (norm_nonneg _)
    have hfz_ge : C / (2 * r) ^ m ≤ ‖f z‖ := (div_le_iff₀ (pow_pos (by positivity) m)).mpr hfz_mul
    have hrpow := Real.rpow_le_rpow (by positivity) hfz_ge (by positivity : 0 ≤ 2 / (m : ℝ))
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
    have hlhs : (C / (2 * r) ^ m) ^ (2 / (m : ℝ)) = C ^ (2 / (m : ℝ)) / (4 * r ^ 2) := by
      rw [Real.div_rpow (le_of_lt hC) (by positivity),
        ← Real.rpow_natCast (2 * r), ← Real.rpow_mul (by positivity)]
      have hexp : (m : ℝ) * (2 / (m : ℝ)) = (2 : ℕ) := by field_simp [hm_ne]; norm_cast
      rw [hexp, Real.rpow_natCast]
      ring
    rw [hlhs] at hrpow
    rw [p1Mass_integrand_eq_ofReal hm]
    exact ENNReal.ofReal_le_ofReal hrpow
  calc
    ENNReal.ofReal (3 * Real.pi / 4 * C ^ (2 / (m : ℝ)))
        = ENNReal.ofReal (C ^ (2 / (m : ℝ)) / (4 * r ^ 2)) * volume (S k) := by
          change _ = _ * volume (dyadicAnnulus c r)
          rw [volume_dyadicAnnulus c hr_pos, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp [ne_of_gt hr_pos]
    _ = ∫⁻ _z in S k, ENNReal.ofReal (C ^ (2 / (m : ℝ)) / (4 * r ^ 2)) := by
          rw [setLIntegral_const]
    _ ≤ ∫⁻ z in S k, ‖f z‖ₑ ^ (2 / (m : ℝ)) :=
          setLIntegral_mono' (hmeas k) hpoint

/-- **Slow-decay divergence theorem**: if `C ≤ ‖f z‖ * ‖z‖^m` on `R₀ ≤ ‖z‖`
(`m ≥ 1`, `R₀ > 0`, `C > 0`), then `p1Mass m f = ⊤`. -/
theorem p1Mass_eq_top_of_slow_decay {m : ℕ} (hm : 0 < m) (f : ℂ → ℂ)
    {R₀ C : ℝ} (hR₀ : 0 < R₀) (hC : 0 < C)
    (hdecay : ∀ z : ℂ, R₀ ≤ ‖z‖ → C ≤ ‖f z‖ * ‖z‖ ^ m) :
    p1Mass m f = ⊤ := by
  let S : ℕ → Set ℂ := fun k => dyadicAnnulus 0 (2 ^ k * R₀)
  have hmeas : ∀ k, MeasurableSet (S k) := fun k => measurableSet_dyadicAnnulus _ _
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · intro z hzi hzj
      have hsub : 2 * (2 ^ i * R₀) ≤ 2 ^ j * R₀ := by
        have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
          pow_le_pow_right₀ (by norm_num) hlt
        calc
          2 * (2 ^ i * R₀) = 2 ^ (i + 1) * R₀ := by rw [pow_succ']; ring
          _ ≤ 2 ^ j * R₀ := mul_le_mul_of_nonneg_right hpow (le_of_lt hR₀)
      exact hzj.2 (Metric.ball_subset_ball hsub hzi.1)
    · intro z hzi hzj
      have hsub : 2 * (2 ^ j * R₀) ≤ 2 ^ i * R₀ := by
        have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
          pow_le_pow_right₀ (by norm_num) hgt
        calc
          2 * (2 ^ j * R₀) = 2 ^ (j + 1) * R₀ := by rw [pow_succ']; ring
          _ ≤ 2 ^ i * R₀ := mul_le_mul_of_nonneg_right hpow (le_of_lt hR₀)
      exact hzi.2 (Metric.ball_subset_ball hsub hzj.1)
  have hd_pos : 0 < 3 * Real.pi / 4 * C ^ (2 / (m : ℝ)) := by
    have := Real.pi_pos
    positivity
  refine lintegral_eq_top_of_disjoint_lower_bound
    (fun z => ‖f z‖ₑ ^ (2 / (m : ℝ))) S hmeas hdisj hd_pos fun k => ?_
  let r : ℝ := 2 ^ k * R₀
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hR₀_le : R₀ ≤ r := by
    dsimp [r]
    calc
      R₀ = 1 * R₀ := (one_mul R₀).symm
      _ ≤ 2 ^ k * R₀ :=
        mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (le_of_lt hR₀)
  have hpoint : ∀ z ∈ S k,
      ENNReal.ofReal (C ^ (2 / (m : ℝ)) / (4 * r ^ 2)) ≤ ‖f z‖ₑ ^ (2 / (m : ℝ)) := by
    intro z hz
    have hlt2r : ‖z‖ < 2 * r := by simpa [Metric.mem_ball, dist_zero_right] using hz.1
    have hger : r ≤ ‖z‖ := by
      have : ¬ ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
      exact le_of_not_gt this
    have hfz_mul : C ≤ ‖f z‖ * (2 * r) ^ m := by
      calc
        C ≤ ‖f z‖ * ‖z‖ ^ m := hdecay z (hR₀_le.trans hger)
        _ ≤ ‖f z‖ * (2 * r) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hlt2r) m)
            (norm_nonneg _)
    have hfz_ge : C / (2 * r) ^ m ≤ ‖f z‖ := (div_le_iff₀ (pow_pos (by positivity) m)).mpr hfz_mul
    have hrpow := Real.rpow_le_rpow (by positivity) hfz_ge (by positivity : 0 ≤ 2 / (m : ℝ))
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
    have hlhs : (C / (2 * r) ^ m) ^ (2 / (m : ℝ)) = C ^ (2 / (m : ℝ)) / (4 * r ^ 2) := by
      rw [Real.div_rpow (le_of_lt hC) (by positivity),
        ← Real.rpow_natCast (2 * r), ← Real.rpow_mul (by positivity)]
      have hexp : (m : ℝ) * (2 / (m : ℝ)) = (2 : ℕ) := by field_simp [hm_ne]; norm_cast
      rw [hexp, Real.rpow_natCast]
      ring
    rw [hlhs] at hrpow
    rw [p1Mass_integrand_eq_ofReal hm]
    exact ENNReal.ofReal_le_ofReal hrpow
  calc
    ENNReal.ofReal (3 * Real.pi / 4 * C ^ (2 / (m : ℝ)))
        = ENNReal.ofReal (C ^ (2 / (m : ℝ)) / (4 * r ^ 2)) * volume (S k) := by
          change _ = _ * volume (dyadicAnnulus 0 r)
          rw [volume_dyadicAnnulus 0 hr_pos, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp [ne_of_gt hr_pos]
    _ = ∫⁻ _z in S k, ENNReal.ofReal (C ^ (2 / (m : ℝ)) / (4 * r ^ 2)) := by
          rw [setLIntegral_const]
    _ ≤ ∫⁻ z in S k, ‖f z‖ₑ ^ (2 / (m : ℝ)) :=
          setLIntegral_mono' (hmeas k) hpoint

/-- **Two-point Laurent-monomial vacuity in the fixed coordinate `z`**: on
$\mathbb{P}^1(\mathbb{C}) \setminus \{0, \infty\}$, *every* nonzero Laurent monomial
`z ↦ c * z^d` (`c ≠ 0`, `d ∈ ℤ`) has infinite $L^{2/m}$ mass for every `m ≥ 1`. -/
theorem p1Mass_laurentMonomial_eq_top {m : ℕ} (hm : 0 < m) {c : ℂ} (hc : c ≠ 0) (d : ℤ) :
    p1Mass m (fun z => c * z ^ d) = ⊤ := by
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  by_cases hd : -(m : ℤ) ≤ d
  · refine p1Mass_eq_top_of_slow_decay hm (fun z => c * z ^ d) zero_lt_one hc_pos ?_
    intro z hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz)
    rw [norm_mul, mul_assoc, norm_zpow, ← zpow_natCast ‖z‖ m, ← zpow_add₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one hz))]
    have hnonneg : 0 ≤ d + (m : ℤ) := by omega
    have hge1 : (1 : ℝ) ≤ ‖z‖ ^ (d + (m : ℤ)) := one_le_zpow₀ hz hnonneg
    simpa [ norm_ne_zero_iff.mpr hz_ne ] using mul_le_mul_of_nonneg_left hge1 (le_of_lt hc_pos)
  · have hlt : d + (m : ℤ) ≤ 0 := by omega
    refine p1Mass_eq_top_of_near_pole hm (fun z => c * z ^ d) 0 zero_lt_one hc_pos ?_
    intro z hz_pos hz_lt
    rw [sub_zero] at hz_pos hz_lt ⊢
    rw [norm_mul, mul_assoc, norm_zpow, ← zpow_natCast ‖z‖ m, ← zpow_add₀ (ne_of_gt hz_pos)]
    have hge1 : (1 : ℝ) ≤ ‖z‖ ^ (d + (m : ℤ)) := by
      obtain ⟨n, hn⟩ : ∃ n : ℕ, d + (m : ℤ) = -(n : ℤ) :=
        ⟨(-(d + (m : ℤ))).toNat, by omega⟩
      rw [hn, zpow_neg, zpow_natCast]
      exact (one_le_inv₀ (pow_pos hz_pos n)).mpr
        (pow_le_one₀ (le_of_lt hz_pos) (le_of_lt hz_lt))
    simpa using mul_le_mul_of_nonneg_left hge1 (le_of_lt hc_pos)

private theorem exists_radius_poly_lower_bound {P : ℂ[X]} (hP : P ≠ 0) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ →
      ‖P.leadingCoeff‖ / 2 * ‖z‖ ^ P.natDegree ≤ ‖P.eval z‖ := by
  have hlc_pos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
  by_cases hd : P.natDegree = 0
  · refine ⟨1, le_refl 1, fun z _ => ?_⟩
    rw [hd, pow_zero, mul_one, Polynomial.eq_C_of_natDegree_eq_zero hd]
    simp only [Polynomial.leadingCoeff_C, Polynomial.eval_C]
    have : 0 ≤ ‖P.coeff 0‖ := norm_nonneg _
    linarith
  · have hd_pos : 1 ≤ P.natDegree := Nat.one_le_iff_ne_zero.mpr hd
    let S : ℝ := ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖
    let R₀ : ℝ := max 1 (2 * S / ‖P.leadingCoeff‖ + 1)
    refine ⟨R₀, le_max_left _ _, fun z hz => ?_⟩
    have hz1 : 1 ≤ ‖z‖ := (le_max_left 1 _).trans hz
    have hsplit : P.eval z =
        P.leadingCoeff * z ^ P.natDegree +
          ∑ i ∈ Finset.range P.natDegree, P.coeff i * z ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
      rfl
    have hrem : ‖∑ i ∈ Finset.range P.natDegree, P.coeff i * z ^ i‖ ≤
        S * ‖z‖ ^ (P.natDegree - 1) := by
      calc
        ‖∑ i ∈ Finset.range P.natDegree, P.coeff i * z ^ i‖
            ≤ ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i * z ^ i‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ * ‖z‖ ^ i := by
              refine Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_pow]
        _ ≤ ∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ * ‖z‖ ^ (P.natDegree - 1) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hi_le : i ≤ P.natDegree - 1 := by
                have := Finset.mem_range.mp hi
                omega
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hi_le) (norm_nonneg _)
        _ = S * ‖z‖ ^ (P.natDegree - 1) := by
              dsimp [S]
              rw [Finset.sum_mul]
    have hS_le : S ≤ ‖P.leadingCoeff‖ / 2 * ‖z‖ := by
      have hR : 2 * S / ‖P.leadingCoeff‖ ≤ ‖z‖ := by
        have : 2 * S / ‖P.leadingCoeff‖ + 1 ≤ R₀ := le_max_right _ _
        linarith
      have h2 : 2 * S ≤ ‖z‖ * ‖P.leadingCoeff‖ := (div_le_iff₀ hlc_pos).mp hR
      linarith
    have hrem_le : ‖∑ i ∈ Finset.range P.natDegree, P.coeff i * z ^ i‖ ≤
        ‖P.leadingCoeff‖ / 2 * ‖z‖ ^ P.natDegree := by
      calc
        ‖∑ i ∈ Finset.range P.natDegree, P.coeff i * z ^ i‖
            ≤ S * ‖z‖ ^ (P.natDegree - 1) := hrem
        _ ≤ (‖P.leadingCoeff‖ / 2 * ‖z‖) * ‖z‖ ^ (P.natDegree - 1) :=
              mul_le_mul_of_nonneg_right hS_le (by positivity)
        _ = ‖P.leadingCoeff‖ / 2 * ‖z‖ ^ P.natDegree := by
              rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hd_pos]
    have htri : ‖P.leadingCoeff * z ^ P.natDegree‖ ≤
        ‖P.eval z‖ + ‖∑ i ∈ Finset.range P.natDegree, P.coeff i * z ^ i‖ := by
      calc
        ‖P.leadingCoeff * z ^ P.natDegree‖
            = ‖P.eval z - ∑ i ∈ Finset.range P.natDegree, P.coeff i * z ^ i‖ := by
              congr 1; rw [hsplit]; ring
        _ ≤ ‖P.eval z‖ + ‖∑ i ∈ Finset.range P.natDegree, P.coeff i * z ^ i‖ :=
              norm_sub_le _ _
    rw [norm_mul, norm_pow] at htri
    linarith

/-- **Three-point finite-mass characterization for nonzero reduced presentations on
$\mathbb{P}^1(\mathbb{C}) \setminus \{0, 1, \infty\}$**:
if `P ≠ 0` is in reduced form against `z^k₀` and `(z - 1)^k₁` (`k₀ = 0 ∨ P.eval 0 ≠ 0` and
`k₁ = 0 ∨ P.eval 1 ≠ 0`), and `p1Mass m (fun z => P.eval z / (z^k₀ * (z - 1)^k₁)) < ⊤` (`m ≥ 1`),
then `k₀ ≤ m - 1`, `k₁ ≤ m - 1`, and `P.natDegree + m + 1 ≤ k₀ + k₁`. -/
theorem finite_p1Mass_three_punctures_constraints {m k₀ k₁ : ℕ} (hm : 0 < m)
    {P : ℂ[X]} (hP : P ≠ 0)
    (hP0 : k₀ = 0 ∨ P.eval 0 ≠ 0) (hP1 : k₁ = 0 ∨ P.eval 1 ≠ 0)
    (hfin : p1Mass m (fun z => P.eval z / (z ^ k₀ * (z - 1) ^ k₁)) < ⊤) :
    k₀ ≤ m - 1 ∧ k₁ ≤ m - 1 ∧ P.natDegree + m + 1 ≤ k₀ + k₁ := by
  let f : ℂ → ℂ := fun z => P.eval z / (z ^ k₀ * (z - 1) ^ k₁)
  have hk₀_le : k₀ ≤ m - 1 := by
    by_contra hk₀_gt
    have hmk₀ : m ≤ k₀ := by omega
    have hk₀_ne : k₀ ≠ 0 := by omega
    have h0_ne : P.eval 0 ≠ 0 := hP0.resolve_left hk₀_ne
    have h0_pos : 0 < ‖P.eval 0‖ := norm_pos_iff.mpr h0_ne
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuous_iff.mp P.continuous 0
      (‖P.eval 0‖ / 2) (half_pos h0_pos)
    let δ : ℝ := min δ₀ 1
    have hδ_pos : 0 < δ := lt_min hδ₀_pos zero_lt_one
    have htop : p1Mass m f = ⊤ := by
      refine p1Mass_eq_top_of_near_pole hm f 0 hδ_pos
        (div_pos (half_pos h0_pos) (pow_pos zero_lt_two k₁)) ?_
      intro z hz_pos hz_lt
      rw [sub_zero] at hz_pos hz_lt ⊢
      have hz_lt_δ₀ : dist z 0 < δ₀ := by
        rw [dist_zero_right]
        exact lt_of_lt_of_le hz_lt (min_le_left _ _)
      have hz_le_one : ‖z‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hz_lt (min_le_right _ _))
      have hP_ge : ‖P.eval 0‖ / 2 ≤ ‖P.eval z‖ := by
        have hd : ‖P.eval z - P.eval 0‖ < ‖P.eval 0‖ / 2 := by
          simpa [dist_eq_norm] using hδ₀ z hz_lt_δ₀
        have htri : ‖P.eval 0‖ ≤ ‖P.eval z‖ + ‖P.eval z - P.eval 0‖ := by
          calc
            ‖P.eval 0‖ = ‖P.eval z - (P.eval z - P.eval 0)‖ := by congr 1; ring
            _ ≤ ‖P.eval z‖ + ‖P.eval z - P.eval 0‖ := norm_sub_le _ _
        linarith
      have hz1_le : ‖z - 1‖ ≤ 2 := by
        calc
          ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le z 1
          _ ≤ 1 + 1 := by simp [hz_le_one]
          _ = 2 := by norm_num
      have hpow_le : ‖z‖ ^ k₀ ≤ ‖z‖ ^ m :=
        pow_le_pow_of_le_one (le_of_lt hz_pos) hz_le_one hmk₀
      have hz1_ne : z - 1 ≠ 0 := by
        intro h
        have hz_eq1 : z = 1 := sub_eq_zero.mp h
        have h1lt : (1 : ℝ) < δ := by simpa [hz_eq1] using hz_lt
        have hδle1 : δ ≤ 1 := min_le_right _ _
        linarith
      have hden_pos : 0 < ‖z‖ ^ k₀ * ‖z - 1‖ ^ k₁ :=
        mul_pos (pow_pos hz_pos k₀) (pow_pos (norm_pos_iff.mpr hz1_ne) k₁)
      have hden_le : ‖z‖ ^ k₀ * ‖z - 1‖ ^ k₁ ≤ ‖z‖ ^ m * 2 ^ k₁ :=
        mul_le_mul hpow_le (pow_le_pow_left₀ (norm_nonneg _) hz1_le k₁)
          (by positivity) (by positivity)
      dsimp [f]
      rw [norm_div, norm_mul, norm_pow, norm_pow, div_mul_eq_mul_div,
        le_div_iff₀ hden_pos]
      calc
        ‖P.eval 0‖ / 2 / 2 ^ k₁ * (‖z‖ ^ k₀ * ‖z - 1‖ ^ k₁)
            ≤ ‖P.eval 0‖ / 2 / 2 ^ k₁ * (‖z‖ ^ m * 2 ^ k₁) :=
              mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = ‖P.eval 0‖ / 2 * ‖z‖ ^ m := by
              have h2ne : (2 : ℝ) ^ k₁ ≠ 0 := by positivity
              field_simp [h2ne]
        _ ≤ ‖P.eval z‖ * ‖z‖ ^ m :=
              mul_le_mul_of_nonneg_right hP_ge (by positivity)
    exact ne_of_lt hfin htop
  have hk₁_le : k₁ ≤ m - 1 := by
    by_contra hk₁_gt
    have hmk₁ : m ≤ k₁ := by omega
    have hk₁_ne : k₁ ≠ 0 := by omega
    have h1_ne : P.eval 1 ≠ 0 := hP1.resolve_left hk₁_ne
    have h1_pos : 0 < ‖P.eval 1‖ := norm_pos_iff.mpr h1_ne
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuous_iff.mp P.continuous 1
      (‖P.eval 1‖ / 2) (half_pos h1_pos)
    let δ : ℝ := min δ₀ 1
    have hδ_pos : 0 < δ := lt_min hδ₀_pos zero_lt_one
    have htop : p1Mass m f = ⊤ := by
      refine p1Mass_eq_top_of_near_pole hm f 1 hδ_pos
        (div_pos (half_pos h1_pos) (pow_pos zero_lt_two k₀)) ?_
      intro z hz_pos hz_lt
      have hz_lt_δ₀ : dist z 1 < δ₀ := by
        rw [dist_eq_norm]
        exact lt_of_lt_of_le hz_lt (min_le_left _ _)
      have hz_le_one : ‖z - 1‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hz_lt (min_le_right _ _))
      have hP_ge : ‖P.eval 1‖ / 2 ≤ ‖P.eval z‖ := by
        have hd : ‖P.eval z - P.eval 1‖ < ‖P.eval 1‖ / 2 := by
          simpa [dist_eq_norm] using hδ₀ z hz_lt_δ₀
        have htri : ‖P.eval 1‖ ≤ ‖P.eval z‖ + ‖P.eval z - P.eval 1‖ := by
          calc
            ‖P.eval 1‖ = ‖P.eval z - (P.eval z - P.eval 1)‖ := by congr 1; ring
            _ ≤ ‖P.eval z‖ + ‖P.eval z - P.eval 1‖ := norm_sub_le _ _
        linarith
      have hz0_le : ‖z‖ ≤ 2 := by
        calc
          ‖z‖ = ‖(z - 1) + 1‖ := by ring_nf
          _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ 1 + 1 := by simp [hz_le_one]
          _ = 2 := by norm_num
      have hpow_le : ‖z - 1‖ ^ k₁ ≤ ‖z - 1‖ ^ m :=
        pow_le_pow_of_le_one (le_of_lt hz_pos) hz_le_one hmk₁
      have hz0_ne : z ≠ 0 := by
        intro h
        have h1lt : (1 : ℝ) < δ := by simpa [h] using hz_lt
        have hδle1 : δ ≤ 1 := min_le_right _ _
        linarith
      have hden_pos : 0 < ‖z‖ ^ k₀ * ‖z - 1‖ ^ k₁ :=
        mul_pos (pow_pos (norm_pos_iff.mpr hz0_ne) k₀) (pow_pos hz_pos k₁)
      have hden_le : ‖z‖ ^ k₀ * ‖z - 1‖ ^ k₁ ≤ 2 ^ k₀ * ‖z - 1‖ ^ m :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz0_le k₀) hpow_le
          (by positivity) (by positivity)
      dsimp [f]
      rw [norm_div, norm_mul, norm_pow, norm_pow, div_mul_eq_mul_div,
        le_div_iff₀ hden_pos]
      calc
        ‖P.eval 1‖ / 2 / 2 ^ k₀ * (‖z‖ ^ k₀ * ‖z - 1‖ ^ k₁)
            ≤ ‖P.eval 1‖ / 2 / 2 ^ k₀ * (2 ^ k₀ * ‖z - 1‖ ^ m) :=
              mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = ‖P.eval 1‖ / 2 * ‖z - 1‖ ^ m := by
              have h2ne : (2 : ℝ) ^ k₀ ≠ 0 := by positivity
              field_simp [h2ne]
        _ ≤ ‖P.eval z‖ * ‖z - 1‖ ^ m :=
              mul_le_mul_of_nonneg_right hP_ge (by positivity)
    exact ne_of_lt hfin htop
  have hdeg_le : P.natDegree + m + 1 ≤ k₀ + k₁ := by
    by_contra hdeg_gt
    have hsum_le : k₀ + k₁ ≤ P.natDegree + m := by omega
    obtain ⟨R₁, hR₁_ge, hR₁⟩ := exists_radius_poly_lower_bound hP
    let R₀ : ℝ := max R₁ 2
    have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_two (le_max_right _ _)
    have hlc_pos : 0 < ‖P.leadingCoeff‖ :=
      norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
    have htop : p1Mass m f = ⊤ := by
      refine p1Mass_eq_top_of_slow_decay hm f hR₀_pos
        (div_pos (half_pos hlc_pos) (pow_pos zero_lt_two k₁)) ?_
      intro z hz
      have hz_R₁ : R₁ ≤ ‖z‖ := (le_max_left R₁ 2).trans hz
      have hz_2 : 2 ≤ ‖z‖ := (le_max_right R₁ 2).trans hz
      have hz1_ge : 1 ≤ ‖z‖ := hR₁_ge.trans hz_R₁
      have hz1_le : ‖z - 1‖ ≤ 2 * ‖z‖ := by
        calc
          ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le z 1
          _ = ‖z‖ + 1 := by simp
          _ ≤ 2 * ‖z‖ := by linarith
      have hz1_ne : z - 1 ≠ 0 := by
        intro h
        have : z = 1 := sub_eq_zero.mp h
        subst this
        norm_num at hz_2
      have hden_pos : 0 < ‖z‖ ^ k₀ * ‖z - 1‖ ^ k₁ :=
        mul_pos (pow_pos (lt_of_lt_of_le zero_lt_two hz_2) k₀)
          (pow_pos (norm_pos_iff.mpr hz1_ne) k₁)
      have hden_le : ‖z‖ ^ k₀ * ‖z - 1‖ ^ k₁ ≤ 2 ^ k₁ * ‖z‖ ^ (P.natDegree + m) := by
        calc
          ‖z‖ ^ k₀ * ‖z - 1‖ ^ k₁
              ≤ ‖z‖ ^ k₀ * (2 * ‖z‖) ^ k₁ :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz1_le k₁)
                  (by positivity)
          _ = 2 ^ k₁ * ‖z‖ ^ (k₀ + k₁) := by rw [mul_pow, pow_add]; ring
          _ ≤ 2 ^ k₁ * ‖z‖ ^ (P.natDegree + m) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1_ge hsum_le) (by positivity)
      dsimp [f]
      rw [norm_div, norm_mul, norm_pow, norm_pow, div_mul_eq_mul_div,
        le_div_iff₀ hden_pos]
      calc
        ‖P.leadingCoeff‖ / 2 / 2 ^ k₁ * (‖z‖ ^ k₀ * ‖z - 1‖ ^ k₁)
            ≤ ‖P.leadingCoeff‖ / 2 / 2 ^ k₁ * (2 ^ k₁ * ‖z‖ ^ (P.natDegree + m)) :=
              mul_le_mul_of_nonneg_left hden_le (by positivity)
        _ = (‖P.leadingCoeff‖ / 2 * ‖z‖ ^ P.natDegree) * ‖z‖ ^ m := by
              have h2ne : (2 : ℝ) ^ k₁ ≠ 0 := by positivity
              rw [pow_add]
              field_simp [h2ne]
        _ ≤ ‖P.eval z‖ * ‖z‖ ^ m :=
              mul_le_mul_of_nonneg_right (hR₁ z hz_R₁) (by positivity)
    exact ne_of_lt hfin htop
  exact ⟨hk₀_le, hk₁_le, hdeg_le⟩

/-- **Low-weight vacuity on $\mathbb{P}^1(\mathbb{C}) \setminus \{0, 1, \infty\}$**:
for $m \in \{1, 2\}$, *every* nonzero reduced rational $m$-pluriform regular outside
$\{0, 1, \infty\}$ has infinite $L^{2/m}$ mass (`p1Mass = ⊤`). -/
theorem p1Mass_three_punctures_eq_top_of_m_le_two {m k₀ k₁ : ℕ}
    (hm_pos : 0 < m) (hm_le : m ≤ 2)
    {P : ℂ[X]} (hP : P ≠ 0)
    (hP0 : k₀ = 0 ∨ P.eval 0 ≠ 0) (hP1 : k₁ = 0 ∨ P.eval 1 ≠ 0) :
    p1Mass m (fun z => P.eval z / (z ^ k₀ * (z - 1) ^ k₁)) = ⊤ := by
  by_contra hne
  have hfin : p1Mass m (fun z => P.eval z / (z ^ k₀ * (z - 1) ^ k₁)) < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  obtain ⟨hk₀, hk₁, hdeg⟩ :=
    finite_p1Mass_three_punctures_constraints hm_pos hP hP0 hP1 hfin
  omega

/-- **Two-point vacuity for general nonzero reduced Laurent polynomials in the fixed coordinate `z`**:
on $\mathbb{P}^1(\mathbb{C}) \setminus \{0, \infty\}$, for *every* `m ≥ 1` and *every* nonzero
reduced presentation `P(z) / z^k` (`P ≠ 0`, `k = 0 ∨ P.eval 0 ≠ 0`), `p1Mass m` equals `⊤`
(applying `finite_p1Mass_three_punctures_constraints` with `k₁ = 0` gives the incompatible bounds
`k ≤ m - 1` and `P.natDegree + m + 1 ≤ k`). -/
theorem p1Mass_two_punctures_reduced_eq_top {m k : ℕ} (hm_pos : 0 < m)
    {P : ℂ[X]} (hP : P ≠ 0) (hP0 : k = 0 ∨ P.eval 0 ≠ 0) :
    p1Mass m (fun z => P.eval z / z ^ k) = ⊤ := by
  by_contra hne
  have heq : (fun z : ℂ => P.eval z / z ^ k) =
      (fun z : ℂ => P.eval z / (z ^ k * (z - 1) ^ 0)) := by
    ext z; simp
  rw [heq] at hne
  obtain ⟨hk, _, hdeg⟩ :=
    finite_p1Mass_three_punctures_constraints hm_pos hP hP0 (Or.inl rfl)
      (lt_top_iff_ne_top.mpr hne)
  omega

/-- **Dimension-$1$ collapse at $m = 3$ for nonzero reduced presentations**: if `P ≠ 0` is in
reduced form against `z^k₀` and `(z - 1)^k₁` (`k₀ = 0 ∨ P.eval 0 ≠ 0` and `k₁ = 0 ∨ P.eval 1 ≠ 0`)
and has finite $L^{2/3}$ mass on $\mathbb{P}^1(\mathbb{C}) \setminus \{0, 1, \infty\}$, then
`P.natDegree = 0`, `k₀ = 2`, and `k₁ = 2` (lying on $\mathbb{C} \cdot z^{-2}(z - 1)^{-2}$). -/
theorem finite_p1Mass_m_eq_three_unique_exponents {k₀ k₁ : ℕ}
    {P : ℂ[X]} (hP : P ≠ 0)
    (hP0 : k₀ = 0 ∨ P.eval 0 ≠ 0) (hP1 : k₁ = 0 ∨ P.eval 1 ≠ 0)
    (hfin : p1Mass 3 (fun z => P.eval z / (z ^ k₀ * (z - 1) ^ k₁)) < ⊤) :
    P.natDegree = 0 ∧ k₀ = 2 ∧ k₁ = 2 := by
  obtain ⟨hk₀, hk₁, hdeg⟩ :=
    finite_p1Mass_three_punctures_constraints (by decide : 0 < 3) hP hP0 hP1 hfin
  omega

/-! ## 3. Explicit linear upper bound and positivity on the integrable triangle ($m \ge 3$) -/

private theorem two_rpow_neg_two_div_le {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) ^ (-(2 / (m : ℝ))) ≤ (m : ℝ) / ((m : ℝ) + 1) ∧
      ((1 : ℝ) - (2 : ℝ) ^ (-(2 / (m : ℝ))))⁻¹ ≤ (m : ℝ) + 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hm)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hexp_le : (1 + 1 / (m : ℝ)) ^ m ≤ 4 := by
    calc
      (1 + 1 / (m : ℝ)) ^ m
          ≤ (Real.exp (1 / (m : ℝ))) ^ m :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (m : ℝ))]) m
      _ = Real.exp 1 := by
            rw [← Real.exp_nat_mul]
            congr 1
            field_simp [hm_ne]
      _ ≤ 4 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
  have hrpow_ge : 1 + 1 / (m : ℝ) ≤ (2 : ℝ) ^ (2 / (m : ℝ)) := by
    have h1 : ((1 + 1 / (m : ℝ)) ^ m) ^ (1 / (m : ℝ)) ≤ (4 : ℝ) ^ (1 / (m : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hexp_le (by positivity)
    have hl : ((1 + 1 / (m : ℝ)) ^ m) ^ (1 / (m : ℝ)) = 1 + 1 / (m : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp [hm_ne]
      rw [this, Real.rpow_one]
    have hr : (4 : ℝ) ^ (1 / (m : ℝ)) = (2 : ℝ) ^ (2 / (m : ℝ)) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      ring_nf
    rwa [hl, hr] at h1
  have hq_le : (2 : ℝ) ^ (-(2 / (m : ℝ))) ≤ (m : ℝ) / ((m : ℝ) + 1) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have hsum : 1 + 1 / (m : ℝ) = ((m : ℝ) + 1) / (m : ℝ) := by field_simp [hm_ne]
    rw [hsum] at hrpow_ge
    have hinv := inv_anti₀ (by positivity : 0 < ((m : ℝ) + 1) / (m : ℝ)) hrpow_ge
    rwa [inv_div] at hinv
  refine ⟨hq_le, ?_⟩
  have hsub_ge : ((m : ℝ) + 1)⁻¹ ≤ 1 - (2 : ℝ) ^ (-(2 / (m : ℝ))) := by
    have : 1 - (m : ℝ) / ((m : ℝ) + 1) = ((m : ℝ) + 1)⁻¹ := by
      have hden : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hden]
      ring
    linarith
  have hinv := inv_anti₀ (by positivity : 0 < ((m : ℝ) + 1)⁻¹) hsub_ge
  rwa [inv_inv] at hinv

/-- **Explicit linear archimedean mass bound**: for every $m \ge 3$ and every exponent pair
$(k_0, k_1)$ in the integrable triangle $1 \le k_0 \le m - 1$, $1 \le k_1 \le m - 1$,
$m + 1 \le k_0 + k_1$,
`0 < p1Mass m (fun z => (z^k₀)⁻¹ * ((z - 1)^k₁)⁻¹) ≤ ENNReal.ofReal (128 * π * m)`. -/
theorem p1Mass_monomial_pos_and_le {m k₀ k₁ : ℕ}
    (hm : 3 ≤ m) (hk₀ : k₀ ≤ m - 1) (hk₁ : k₁ ≤ m - 1) (hsum : m + 1 ≤ k₀ + k₁) :
    0 < p1Mass m (fun z => (z ^ k₀)⁻¹ * ((z - 1) ^ k₁)⁻¹) ∧
      p1Mass m (fun z => (z ^ k₀)⁻¹ * ((z - 1) ^ k₁)⁻¹) ≤
        ENNReal.ofReal (128 * Real.pi * (m : ℝ)) := by
  let f : ℂ → ℂ := fun z => (z ^ k₀)⁻¹ * ((z - 1) ^ k₁)⁻¹
  let g : ℂ → ℝ≥0∞ := fun z => ‖f z‖ₑ ^ (2 / (m : ℝ))
  have hm_pos : 0 < m := by omega
  have hm1 : 1 ≤ m := by omega
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hpi_eq : (↑NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
  -- Part 1: Strict positivity on `ball (2 : ℂ) (1 / 2)`
  have hpos : 0 < p1Mass m f := by
    let B : Set ℂ := Metric.ball (2 : ℂ) (1 / 2)
    have hlow : ∀ z ∈ B, ENNReal.ofReal ((6 : ℝ) ^ (-(2 * ((k₀ + k₁ : ℕ) : ℝ) / (m : ℝ)))) ≤ g z := by
      intro z hz
      have hdist : ‖z - 2‖ < 1 / 2 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hz
      have hz_le : ‖z‖ ≤ 3 := by
        have h1 : ‖z‖ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := by
          calc ‖z‖ = ‖(z - 2) + 2‖ := by congr 1; ring
            _ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        linarith
      have hz1_le : ‖z - 1‖ ≤ 2 := by
        have h1 : ‖z - 1‖ ≤ ‖z - 2‖ + ‖(1 : ℂ)‖ := by
          calc ‖z - 1‖ = ‖(z - 2) + 1‖ := by congr 1; ring
            _ ≤ ‖z - 2‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        have h2 : ‖(1 : ℂ)‖ = 1 := by norm_num
        linarith
      have hz_pos : 0 < ‖z‖ := by
        have htri : (2 : ℝ) ≤ ‖z‖ + ‖z - 2‖ := by
          calc (2 : ℝ) = ‖(2 : ℂ)‖ := by norm_num
            _ = ‖z - (z - 2)‖ := by congr 1; ring
            _ ≤ ‖z‖ + ‖z - 2‖ := norm_sub_le _ _
        linarith
      have hz1_pos : 0 < ‖z - 1‖ := by
        have htri : (1 : ℝ) ≤ ‖z - 1‖ + ‖z - 2‖ := by
          calc (1 : ℝ) = ‖(1 : ℂ)‖ := by norm_num
            _ = ‖(z - 1) - (z - 2)‖ := by congr 1; ring
            _ ≤ ‖z - 1‖ + ‖z - 2‖ := norm_sub_le _ _
        linarith
      have hden_le : ‖z‖ ^ k₀ * ‖z - 1‖ ^ k₁ ≤ 6 ^ (k₀ + k₁) := by
        calc
          ‖z‖ ^ k₀ * ‖z - 1‖ ^ k₁
              ≤ 3 ^ k₀ * 2 ^ k₁ :=
                mul_le_mul (pow_le_pow_left₀ (le_of_lt hz_pos) hz_le k₀)
                  (pow_le_pow_left₀ (le_of_lt hz1_pos) hz1_le k₁) (by positivity) (by positivity)
          _ ≤ 6 ^ k₀ * 6 ^ k₁ :=
                mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) k₀)
                  (pow_le_pow_left₀ (by norm_num) (by norm_num) k₁) (by positivity) (by positivity)
          _ = 6 ^ (k₀ + k₁) := (pow_add 6 k₀ k₁).symm
      have hfz_ge : ((6 : ℝ) ^ (k₀ + k₁))⁻¹ ≤ ‖f z‖ := by
        dsimp [f]
        rw [norm_mul, norm_inv, norm_inv, norm_pow, norm_pow, ← mul_inv]
        exact inv_anti₀ (mul_pos (pow_pos hz_pos k₀) (pow_pos hz1_pos k₁)) hden_le
      have hrpow := Real.rpow_le_rpow (by positivity) hfz_ge (by positivity : 0 ≤ 2 / (m : ℝ))
      have hl : (((6 : ℝ) ^ (k₀ + k₁))⁻¹) ^ (2 / (m : ℝ)) =
          (6 : ℝ) ^ (-(2 * ((k₀ + k₁ : ℕ) : ℝ) / (m : ℝ))) := by
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast 6,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 6)]
        ring_nf
      rw [hl] at hrpow
      dsimp [g]
      rw [p1Mass_integrand_eq_ofReal hm_pos]
      exact ENNReal.ofReal_le_ofReal hrpow
    have hB_pos : 0 < ENNReal.ofReal ((6 : ℝ) ^ (-(2 * ((k₀ + k₁ : ℕ) : ℝ) / (m : ℝ)))) * volume B := by
      rw [Complex.volume_ball, hpi_eq]
      refine ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _))) ?_
      exact ne_of_gt (ENNReal.mul_pos
        (pow_ne_zero 2 (ne_of_gt (ENNReal.ofReal_pos.mpr (by norm_num))))
        (ne_of_gt (ENNReal.ofReal_pos.mpr Real.pi_pos)))
    calc
      0 < ENNReal.ofReal ((6 : ℝ) ^ (-(2 * ((k₀ + k₁ : ℕ) : ℝ) / (m : ℝ)))) * volume B := hB_pos
      _ = ∫⁻ _z in B, ENNReal.ofReal ((6 : ℝ) ^ (-(2 * ((k₀ + k₁ : ℕ) : ℝ) / (m : ℝ)))) :=
            (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in B, g z := setLIntegral_mono' measurableSet_ball hlow
      _ ≤ p1Mass m f := setLIntegral_le_lintegral B g
  refine ⟨hpos, ?_⟩
  -- Part 2: 4-region dyadic ball cover upper bound `≤ 128 * π * m`
  let q : ℝ := (2 : ℝ) ^ (-(2 / (m : ℝ)))
  have hq_nonneg : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq_bounds := two_rpow_neg_two_div_le hm1
  have hq_lt_one : q < 1 := by
    calc
      q ≤ (m : ℝ) / ((m : ℝ) + 1) := hq_bounds.1
      _ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have htsum_q : (∑' k : ℕ, ENNReal.ofReal (16 * Real.pi * q ^ k)) ≤
      ENNReal.ofReal (16 * Real.pi * ((m : ℝ) + 1)) := by
    have hfactor : ∀ k : ℕ,
        ENNReal.ofReal (16 * Real.pi * q ^ k) =
          ENNReal.ofReal (16 * Real.pi) * (ENNReal.ofReal q) ^ k := fun k => by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * Real.pi),
        ENNReal.ofReal_pow hq_nonneg]
    simp_rw [hfactor]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hsub : 1 - ENNReal.ofReal q = ENNReal.ofReal (1 - q) := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hq_nonneg]
    rw [hsub, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq_lt_one),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 16 * Real.pi)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hq_bounds.2 (by positivity : 0 ≤ 16 * Real.pi))
  -- Shell family around a pole `c₀ ∈ {0, 1}` of radius `1/2`
  let shell (c₀ : ℂ) (k : ℕ) : Set ℂ :=
    dyadicAnnulus c₀ ((1 / 2 : ℝ) / 2 ^ (k + 1))
  have hshell_bound : ∀ (c₀ : ℂ), (c₀ = 0 ∨ c₀ = 1) →
      ∀ k : ℕ, (∫⁻ z in shell c₀ k, g z) ≤ ENNReal.ofReal (16 * Real.pi * q ^ k) := by
    intro c₀ hc₀ k
    let r : ℝ := (1 / 2 : ℝ) / 2 ^ (k + 1)
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have h2r : 2 * r = (1 / 2 : ℝ) / 2 ^ k := by
      dsimp [r]; rw [pow_succ']; field_simp
    have hpoint : ∀ z ∈ shell c₀ k,
        g z ≤ ENNReal.ofReal (4 * (2 ^ (k + 2) : ℝ) ^ (2 - 2 / (m : ℝ))) := by
      intro z hz
      have hlt2r : ‖z - c₀‖ < 2 * r := by
        have hmem : z ∈ Metric.ball c₀ (2 * r) := hz.1
        rwa [Metric.mem_ball, dist_eq_norm] at hmem
      have hger : r ≤ ‖z - c₀‖ := by
        have hnot : z ∉ Metric.ball c₀ r := hz.2
        rw [Metric.mem_ball, dist_eq_norm] at hnot
        exact le_of_not_gt hnot
      have hlt_half : ‖z - c₀‖ < 1 / 2 := by
        calc
          ‖z - c₀‖ < 2 * r := hlt2r
          _ = (1 / 2 : ℝ) / 2 ^ k := h2r
          _ ≤ (1 / 2 : ℝ) / 1 :=
            div_le_div_of_nonneg_left (by norm_num) zero_lt_one (one_le_pow₀ (by norm_num))
          _ = 1 / 2 := div_one _
      have hr_inv : r⁻¹ = (2 : ℝ) ^ (k + 2) := by
        dsimp [r]
        rw [show (k + 2 : ℕ) = (k + 1) + 1 by omega, pow_succ]
        field_simp
        ring
      have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := one_le_pow₀ (by norm_num)
      have hfz_le : ‖f z‖ ^ (2 / (m : ℝ)) ≤ 4 * ((2 : ℝ) ^ (k + 2)) ^ (2 - 2 / (m : ℝ)) := by
        rcases hc₀ with rfl | rfl
        · rw [sub_zero] at hger hlt_half
          have hz1_ge : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by
            have htri : (1 : ℝ) ≤ ‖z - 1‖ + ‖z‖ := by
              calc (1 : ℝ) = ‖(1 : ℂ)‖ := by norm_num
                _ = ‖(1 - z) + z‖ := by congr 1; ring
                _ ≤ ‖1 - z‖ + ‖z‖ := norm_add_le _ _
                _ = ‖z - 1‖ + ‖z‖ := by rw [norm_sub_rev]
            linarith
          have hfz : ‖f z‖ ≤ ((2 : ℝ) ^ (k + 2)) ^ k₀ * 2 ^ k₁ := by
            dsimp [f]
            rw [norm_mul, norm_inv, norm_inv, norm_pow, norm_pow]
            have h1 : (‖z‖ ^ k₀)⁻¹ ≤ (r⁻¹) ^ k₀ := by
              rw [← inv_pow]
              exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hr_pos hger) k₀
            have h2 : (‖z - 1‖ ^ k₁)⁻¹ ≤ 2 ^ k₁ := by
              rw [← inv_pow]
              have : ‖z - 1‖⁻¹ ≤ 2 := by
                have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hz1_ge
                norm_num at this
                exact this
              exact pow_le_pow_left₀ (by positivity) this k₁
            rw [← hr_inv]
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
          have hrpow := Real.rpow_le_rpow (norm_nonneg _) hfz (by positivity : 0 ≤ 2 / (m : ℝ))
          calc
            ‖f z‖ ^ (2 / (m : ℝ))
                ≤ (((2 : ℝ) ^ (k + 2)) ^ k₀ * 2 ^ k₁) ^ (2 / (m : ℝ)) := hrpow
            _ = ((2 : ℝ) ^ (k + 2)) ^ (2 * (k₀ : ℝ) / (m : ℝ)) * (2 : ℝ) ^ (2 * (k₁ : ℝ) / (m : ℝ)) := by
                  rw [Real.mul_rpow (by positivity) (by positivity),
                    ← Real.rpow_natCast ((2 : ℝ) ^ (k + 2)) k₀, ← Real.rpow_mul (by positivity),
                    ← Real.rpow_natCast 2 k₁, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                  congr 1 <;> (congr 1; ring)
            _ ≤ ((2 : ℝ) ^ (k + 2)) ^ (2 - 2 / (m : ℝ)) * 4 := by
                  have he₀ : 2 * (k₀ : ℝ) / (m : ℝ) ≤ 2 - 2 / (m : ℝ) := by
                    have hk₀' : (k₀ : ℝ) ≤ (m : ℝ) - 1 := by
                      have : (k₀ : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk₀
                      rwa [Nat.cast_sub hm1, Nat.cast_one] at this
                    have : 2 * (k₀ : ℝ) ≤ 2 * ((m : ℝ) - 1) := by linarith
                    calc
                      2 * (k₀ : ℝ) / (m : ℝ) ≤ (2 * (m : ℝ) - 2) / (m : ℝ) :=
                        div_le_div_of_nonneg_right (by linarith) (le_of_lt hm_real_pos)
                      _ = 2 - 2 / (m : ℝ) := by
                        rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hm_real_pos)]
                  have he₁ : 2 * (k₁ : ℝ) / (m : ℝ) ≤ 2 := by
                    have hk₁' : (k₁ : ℝ) ≤ (m : ℝ) := by
                      have : k₁ ≤ m := by omega
                      exact Nat.cast_le.mpr this
                    exact (div_le_iff₀ hm_real_pos).mpr (by linarith)
                  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
                  rw [h4]
                  exact mul_le_mul
                    (Real.rpow_le_rpow_of_exponent_le h2k_ge1 he₀)
                    (Real.rpow_le_rpow_of_exponent_le (by norm_num) he₁)
                    (by positivity) (by positivity)
            _ = 4 * ((2 : ℝ) ^ (k + 2)) ^ (2 - 2 / (m : ℝ)) := mul_comm _ _
        · have hz0_ge : (1 / 2 : ℝ) ≤ ‖z‖ := by
            have htri : (1 : ℝ) ≤ ‖z‖ + ‖z - 1‖ := by
              calc (1 : ℝ) = ‖(1 : ℂ)‖ := by norm_num
                _ = ‖z - (z - 1)‖ := by congr 1; ring
                _ ≤ ‖z‖ + ‖z - 1‖ := norm_sub_le _ _
            linarith
          have hfz : ‖f z‖ ≤ 2 ^ k₀ * ((2 : ℝ) ^ (k + 2)) ^ k₁ := by
            dsimp [f]
            rw [norm_mul, norm_inv, norm_inv, norm_pow, norm_pow]
            have h1 : (‖z‖ ^ k₀)⁻¹ ≤ 2 ^ k₀ := by
              rw [← inv_pow]
              have : ‖z‖⁻¹ ≤ 2 := by
                have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hz0_ge
                norm_num at this
                exact this
              exact pow_le_pow_left₀ (by positivity) this k₀
            have h2 : (‖z - 1‖ ^ k₁)⁻¹ ≤ (r⁻¹) ^ k₁ := by
              rw [← inv_pow]
              exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hr_pos hger) k₁
            rw [← hr_inv]
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
          have hrpow := Real.rpow_le_rpow (norm_nonneg _) hfz (by positivity : 0 ≤ 2 / (m : ℝ))
          calc
            ‖f z‖ ^ (2 / (m : ℝ))
                ≤ (2 ^ k₀ * ((2 : ℝ) ^ (k + 2)) ^ k₁) ^ (2 / (m : ℝ)) := hrpow
            _ = (2 : ℝ) ^ (2 * (k₀ : ℝ) / (m : ℝ)) * ((2 : ℝ) ^ (k + 2)) ^ (2 * (k₁ : ℝ) / (m : ℝ)) := by
                  rw [Real.mul_rpow (by positivity) (by positivity),
                    ← Real.rpow_natCast 2 k₀, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                    ← Real.rpow_natCast ((2 : ℝ) ^ (k + 2)) k₁, ← Real.rpow_mul (by positivity)]
                  congr 1 <;> (congr 1; ring)
            _ ≤ 4 * ((2 : ℝ) ^ (k + 2)) ^ (2 - 2 / (m : ℝ)) := by
                  have he₁ : 2 * (k₁ : ℝ) / (m : ℝ) ≤ 2 - 2 / (m : ℝ) := by
                    have hk₁' : (k₁ : ℝ) ≤ (m : ℝ) - 1 := by
                      have : (k₁ : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hk₁
                      rwa [Nat.cast_sub hm1, Nat.cast_one] at this
                    calc
                      2 * (k₁ : ℝ) / (m : ℝ) ≤ (2 * (m : ℝ) - 2) / (m : ℝ) :=
                        div_le_div_of_nonneg_right (by linarith) (le_of_lt hm_real_pos)
                      _ = 2 - 2 / (m : ℝ) := by
                        rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hm_real_pos)]
                  have he₀ : 2 * (k₀ : ℝ) / (m : ℝ) ≤ 2 := by
                    have hk₀' : (k₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
                    exact (div_le_iff₀ hm_real_pos).mpr (by linarith)
                  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
                  rw [h4]
                  exact mul_le_mul
                    (Real.rpow_le_rpow_of_exponent_le (by norm_num) he₀)
                    (Real.rpow_le_rpow_of_exponent_le h2k_ge1 he₁)
                    (by positivity) (by positivity)
      dsimp [g]
      rw [p1Mass_integrand_eq_ofReal hm_pos]
      exact ENNReal.ofReal_le_ofReal hfz_le
    calc
      (∫⁻ z in shell c₀ k, g z)
          ≤ ∫⁻ _z in shell c₀ k, ENNReal.ofReal (4 * ((2 : ℝ) ^ (k + 2)) ^ (2 - 2 / (m : ℝ))) :=
            setLIntegral_mono' (measurableSet_dyadicAnnulus _ _) hpoint
      _ = ENNReal.ofReal (4 * ((2 : ℝ) ^ (k + 2)) ^ (2 - 2 / (m : ℝ))) * volume (shell c₀ k) := by
            rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal (16 * Real.pi * q ^ k) := by
            change _ * volume (dyadicAnnulus c₀ r) ≤ _
            rw [volume_dyadicAnnulus c₀ hr_pos, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hr2 : r ^ 2 = ((2 : ℝ) ^ (k + 2)) ^ (-(2 : ℝ)) := by
              have hinv : r = ((2 : ℝ) ^ (k + 2))⁻¹ := by
                dsimp [r]
                rw [show (k + 2 : ℕ) = 1 + (k + 1) by omega, pow_add, pow_one]
                field_simp
                ring
              rw [hinv, inv_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_neg (by positivity)]
              norm_cast
            have hprod : ((2 : ℝ) ^ (k + 2)) ^ (2 - 2 / (m : ℝ)) * r ^ 2 =
                ((2 : ℝ) ^ (k + 2)) ^ (-(2 / (m : ℝ))) := by
              rw [hr2, ← Real.rpow_add (by positivity)]
              ring_nf
            have hq_le : ((2 : ℝ) ^ (k + 2)) ^ (-(2 / (m : ℝ))) ≤ q ^ k := by
              have h1 : ((2 : ℝ) ^ (k + 2)) ^ (-(2 / (m : ℝ))) = q ^ (k + 2) := by
                dsimp [q]
                rw [← Real.rpow_natCast 2 (k + 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                  ← Real.rpow_natCast _ (k + 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                ring_nf
              rw [h1, pow_add]
              have hq2_le1 : q ^ 2 ≤ 1 := pow_le_one₀ hq_nonneg (le_of_lt hq_lt_one)
              simpa using mul_le_mul_of_nonneg_left hq2_le1 (pow_nonneg hq_nonneg k)
            calc
              4 * ((2 : ℝ) ^ (k + 2)) ^ (2 - 2 / (m : ℝ)) * (3 * Real.pi * r ^ 2)
                  = 12 * Real.pi * (((2 : ℝ) ^ (k + 2)) ^ (2 - 2 / (m : ℝ)) * r ^ 2) := by ring
              _ = 12 * Real.pi * ((2 : ℝ) ^ (k + 2)) ^ (-(2 / (m : ℝ))) := by rw [hprod]
              _ ≤ 16 * Real.pi * q ^ k := by
                    have := Real.pi_pos
                    have := mul_le_mul_of_nonneg_left hq_le (by positivity : 0 ≤ 12 * Real.pi)
                    have : 0 ≤ q ^ k := pow_nonneg hq_nonneg k
                    nlinarith
  -- Region 3: Bulk `M := ball 0 2 \ (ball 0 (1/2) ∪ ball 1 (1/2))`
  let M : Set ℂ := Metric.ball (0 : ℂ) 2 \ (Metric.ball (0 : ℂ) (1 / 2) ∪ Metric.ball (1 : ℂ) (1 / 2))
  have hM_meas : MeasurableSet M :=
    measurableSet_ball.diff (measurableSet_ball.union measurableSet_ball)
  have hM_bound : (∫⁻ z in M, g z) ≤ ENNReal.ofReal (64 * Real.pi) := by
    have hpoint : ∀ z ∈ M, g z ≤ ENNReal.ofReal 16 := by
      intro z hz
      have hz0 : (1 / 2 : ℝ) ≤ ‖z‖ := by
        have : z ∉ Metric.ball (0 : ℂ) (1 / 2) := fun h => hz.2 (Or.inl h)
        simpa [Metric.mem_ball, dist_zero_right] using this
      have hz1 : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by
        have : z ∉ Metric.ball (1 : ℂ) (1 / 2) := fun h => hz.2 (Or.inr h)
        simpa [Metric.mem_ball, dist_eq_norm] using this
      have hfz : ‖f z‖ ≤ 2 ^ k₀ * 2 ^ k₁ := by
        dsimp [f]
        rw [norm_mul, norm_inv, norm_inv, norm_pow, norm_pow, ← inv_pow, ← inv_pow]
        have h1 : ‖z‖⁻¹ ≤ 2 := by
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hz0
          norm_num at this; exact this
        have h2 : ‖z - 1‖⁻¹ ≤ 2 := by
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hz1
          norm_num at this; exact this
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 k₀)
          (pow_le_pow_left₀ (by positivity) h2 k₁) (by positivity) (by positivity)
      have hrpow := Real.rpow_le_rpow (norm_nonneg _) hfz (by positivity : 0 ≤ 2 / (m : ℝ))
      have hle16 : (2 ^ k₀ * 2 ^ k₁ : ℝ) ^ (2 / (m : ℝ)) ≤ 16 := by
        rw [← pow_add, ← Real.rpow_natCast 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hexp : ((k₀ + k₁ : ℕ) : ℝ) * (2 / (m : ℝ)) ≤ 4 := by
          have hsum_le : k₀ + k₁ ≤ 2 * m := by omega
          have hcast : ((k₀ + k₁ : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hsum_le
          rw [← mul_div_assoc]
          exact (div_le_iff₀ hm_real_pos).mpr (by linarith)
        have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
        rw [h16]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      dsimp [g]
      rw [p1Mass_integrand_eq_ofReal hm_pos]
      exact ENNReal.ofReal_le_ofReal (hrpow.trans hle16)
    calc
      (∫⁻ z in M, g z) ≤ ∫⁻ _z in M, ENNReal.ofReal 16 := setLIntegral_mono' hM_meas hpoint
      _ = ENNReal.ofReal 16 * volume M := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal 16 * volume (Metric.ball (0 : ℂ) 2) :=
            by gcongr; exact Set.sdiff_subset
      _ = ENNReal.ofReal (64 * Real.pi) := by
            rw [Complex.volume_ball, hpi_eq, ← ENNReal.ofReal_pow (by norm_num),
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
            congr 1
            ring
  -- Region 4: Exterior shells `extShell k := dyadicAnnulus 0 (2^(k+1))`
  let extShell (k : ℕ) : Set ℂ := dyadicAnnulus 0 ((2 : ℝ) ^ (k + 1))
  have hext_bound : ∀ k : ℕ,
      (∫⁻ z in extShell k, g z) ≤ ENNReal.ofReal (16 * Real.pi * q ^ k) := by
    intro k
    let r : ℝ := (2 : ℝ) ^ (k + 1)
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hr_ge2 : 2 ≤ r := by
      dsimp [r]
      calc
        (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpoint : ∀ z ∈ extShell k, g z ≤ ENNReal.ofReal (4 * r ^ (-(2 : ℝ)) * q ^ k) := by
      intro z hz
      have hger : r ≤ ‖z‖ := by
        have : ¬ ‖z‖ < r := by simpa [extShell, dyadicAnnulus, Metric.mem_ball, dist_zero_right] using hz.2
        exact le_of_not_gt this
      have hz1_ge : r / 2 ≤ ‖z - 1‖ := by
        have htri : ‖z‖ ≤ ‖z - 1‖ + 1 := by
          calc ‖z‖ = ‖(z - 1) + 1‖ := by congr 1; ring
            _ ≤ ‖z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
            _ = ‖z - 1‖ + 1 := by norm_num
        linarith
      have hfz : ‖f z‖ ≤ 2 ^ k₁ * (r⁻¹) ^ (k₀ + k₁) := by
        dsimp [f]
        rw [norm_mul, norm_inv, norm_inv, norm_pow, norm_pow, ← inv_pow, ← inv_pow]
        have h1 : ‖z‖⁻¹ ≤ r⁻¹ := inv_anti₀ hr_pos hger
        have h2 : ‖z - 1‖⁻¹ ≤ 2 * r⁻¹ := by
          have := inv_anti₀ (half_pos hr_pos) hz1_ge
          rwa [inv_div, div_eq_mul_inv] at this
        calc
          (‖z‖⁻¹) ^ k₀ * (‖z - 1‖⁻¹) ^ k₁
              ≤ (r⁻¹) ^ k₀ * (2 * r⁻¹) ^ k₁ :=
                mul_le_mul (pow_le_pow_left₀ (by positivity) h1 k₀)
                  (pow_le_pow_left₀ (by positivity) h2 k₁) (by positivity) (by positivity)
          _ = 2 ^ k₁ * (r⁻¹) ^ (k₀ + k₁) := by rw [mul_pow, pow_add]; ring
      have hrpow := Real.rpow_le_rpow (norm_nonneg _) hfz (by positivity : 0 ≤ 2 / (m : ℝ))
      have hr_ge1 : 1 ≤ r := by linarith
      have hle_rhs : (2 ^ k₁ * (r⁻¹) ^ (k₀ + k₁) : ℝ) ^ (2 / (m : ℝ)) ≤
          4 * r ^ (-(2 : ℝ)) * q ^ k := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast 2 k₁, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_natCast (r⁻¹) (k₀ + k₁), ← Real.rpow_mul (by positivity : 0 ≤ r⁻¹),
          Real.inv_rpow (le_of_lt hr_pos), ← Real.rpow_neg (le_of_lt hr_pos)]
        have h4 : (2 : ℝ) ^ ((k₁ : ℝ) * (2 / (m : ℝ))) ≤ 4 := by
          have he₁ : (k₁ : ℝ) * (2 / (m : ℝ)) ≤ 2 := by
            have hk₁' : (k₁ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
            rw [← mul_div_assoc]
            exact (div_le_iff₀ hm_real_pos).mpr (by linarith)
          have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
          rw [this]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he₁
        have hr_exp : r ^ (-(((k₀ + k₁ : ℕ) : ℝ) * (2 / (m : ℝ)))) ≤ r ^ (-(2 : ℝ)) * q ^ k := by
          have hexp_le : -(((k₀ + k₁ : ℕ) : ℝ) * (2 / (m : ℝ))) ≤ -2 - 2 / (m : ℝ) := by
            have hsum' : (m : ℝ) + 1 ≤ ((k₀ + k₁ : ℕ) : ℝ) := by exact_mod_cast hsum
            have : 2 + 2 / (m : ℝ) ≤ ((k₀ + k₁ : ℕ) : ℝ) * (2 / (m : ℝ)) := by
              calc
                2 + 2 / (m : ℝ) = ((m : ℝ) + 1) * (2 / (m : ℝ)) := by
                  rw [add_mul, one_mul, mul_div_cancel₀ _ (ne_of_gt hm_real_pos)]
                _ ≤ ((k₀ + k₁ : ℕ) : ℝ) * (2 / (m : ℝ)) :=
                  mul_le_mul_of_nonneg_right hsum' (by positivity)
            linarith
          calc
            r ^ (-(((k₀ + k₁ : ℕ) : ℝ) * (2 / (m : ℝ))))
                ≤ r ^ (-2 - 2 / (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le hr_ge1 hexp_le
            _ = r ^ (-(2 : ℝ)) * r ^ (-(2 / (m : ℝ))) := by
                  rw [sub_eq_add_neg, Real.rpow_add hr_pos]
            _ ≤ r ^ (-(2 : ℝ)) * q ^ k := by
                  have hrq : r ^ (-(2 / (m : ℝ))) = q ^ (k + 1) := by
                    dsimp [r, q]
                    rw [← Real.rpow_natCast 2 (k + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                      ← Real.rpow_natCast _ (k + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                    ring_nf
                  rw [hrq, pow_succ]
                  exact mul_le_mul_of_nonneg_left
                    (by simpa using mul_le_mul_of_nonneg_left (le_of_lt hq_lt_one) (pow_nonneg hq_nonneg k))
                    (by positivity)
        calc
          (2 : ℝ) ^ ((k₁ : ℝ) * (2 / (m : ℝ))) * r ^ (-(((k₀ + k₁ : ℕ) : ℝ) * (2 / (m : ℝ))))
              ≤ 4 * (r ^ (-(2 : ℝ)) * q ^ k) :=
                mul_le_mul h4 hr_exp (by positivity) (by positivity)
          _ = 4 * r ^ (-(2 : ℝ)) * q ^ k := by ring
      dsimp [g]
      rw [p1Mass_integrand_eq_ofReal hm_pos]
      exact ENNReal.ofReal_le_ofReal (hrpow.trans hle_rhs)
    calc
      (∫⁻ z in extShell k, g z)
          ≤ ∫⁻ _z in extShell k, ENNReal.ofReal (4 * r ^ (-(2 : ℝ)) * q ^ k) :=
            setLIntegral_mono' (measurableSet_dyadicAnnulus _ _) hpoint
      _ = ENNReal.ofReal (4 * r ^ (-(2 : ℝ)) * q ^ k) * volume (extShell k) :=
            setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (16 * Real.pi * q ^ k) := by
            change _ * volume (dyadicAnnulus 0 r) ≤ _
            rw [volume_dyadicAnnulus 0 hr_pos, ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hr_cancel : r ^ (-(2 : ℝ)) * r ^ 2 = 1 := by
              rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr_pos]
              norm_num
            have h1 : 4 * r ^ (-(2 : ℝ)) * q ^ k * (3 * Real.pi * r ^ 2) =
                12 * Real.pi * q ^ k * (r ^ (-(2 : ℝ)) * r ^ 2) := by ring
            rw [h1, hr_cancel, mul_one]
            have := Real.pi_pos
            have := pow_nonneg hq_nonneg k
            nlinarith
  -- Assemble the cover of `ℂ \ {0, 1}` (note `{0, 1}` has Lebesgue measure 0)
  let U : Set ℂ :=
    ({(0 : ℂ), (1 : ℂ)} : Set ℂ) ∪ M ∪ (⋃ k : ℕ, shell 0 k) ∪ (⋃ k : ℕ, shell 1 k) ∪
      (⋃ k : ℕ, extShell k)
  have hU_univ : U = Set.univ := by
    ext z
    simp only [Set.mem_univ, iff_true]
    by_cases hz01 : z = 0 ∨ z = 1
    · exact Or.inl (Or.inl (Or.inl (Or.inl (by simpa using hz01))))
    have hz_ne0 : z ≠ 0 := fun h => hz01 (Or.inl h)
    have hz_ne1 : z ≠ 1 := fun h => hz01 (Or.inr h)
    by_cases hball0 : z ∈ Metric.ball (0 : ℂ) (1 / 2)
    · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne0
      have hnorm_lt : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hball0
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hnorm_pos (by norm_num : (1 / 2 : ℝ) < 1)
      have hexists : ∃ k : ℕ, (1 / 2 : ℝ) / 2 ^ (k + 1) ≤ ‖z‖ := by
        refine ⟨N + 1, ?_⟩
        have hpow_eq : (1 / 2 : ℝ) / 2 ^ (N + 1 + 1) ≤ (1 / 2 : ℝ) ^ N := by
          rw [one_div_pow]
          have hle : (2 : ℝ) ^ N ≤ 2 * 2 ^ (N + 1 + 1) := by
            have : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (N + 2) by positivity]
          rw [div_div]
          exact one_div_le_one_div_of_le (by positivity) hle
        exact hpow_eq.trans (le_of_lt hN)
      classical
      let k₀' := Nat.find hexists
      have hk_ge : (1 / 2 : ℝ) / 2 ^ (k₀' + 1) ≤ ‖z‖ := Nat.find_spec hexists
      have hk_lt : ‖z‖ < 2 * ((1 / 2 : ℝ) / 2 ^ (k₀' + 1)) := by
        by_cases hk0 : k₀' = 0
        · rw [hk0]; norm_num; exact hnorm_lt
        · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          have hnot := Nat.find_min hexists (hj ▸ Nat.lt_succ_self j)
          have hlt' : ‖z‖ < (1 / 2 : ℝ) / 2 ^ (j + 1) := lt_of_not_ge hnot
          have heq : 2 * ((1 / 2 : ℝ) / 2 ^ (j + 1 + 1)) = (1 / 2 : ℝ) / 2 ^ (j + 1) := by
            rw [pow_succ']; field_simp
          rw [hj, heq]
          exact hlt'
      have hmem_shell : z ∈ shell 0 k₀' := by
        refine ⟨?_, ?_⟩
        · simpa [Metric.mem_ball, dist_zero_right] using hk_lt
        · simpa [Metric.mem_ball, dist_zero_right] using hk_ge
      exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k₀', hmem_shell⟩)))
    by_cases hball1 : z ∈ Metric.ball (1 : ℂ) (1 / 2)
    · have hnorm_pos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne1)
      have hnorm_lt : ‖z - 1‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hball1
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hnorm_pos (by norm_num : (1 / 2 : ℝ) < 1)
      have hexists : ∃ k : ℕ, (1 / 2 : ℝ) / 2 ^ (k + 1) ≤ ‖z - 1‖ := by
        refine ⟨N + 1, ?_⟩
        have hpow_eq : (1 / 2 : ℝ) / 2 ^ (N + 1 + 1) ≤ (1 / 2 : ℝ) ^ N := by
          rw [one_div_pow]
          have hle : (2 : ℝ) ^ N ≤ 2 * 2 ^ (N + 1 + 1) := by
            have : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (N + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (N + 2) by positivity]
          rw [div_div]
          exact one_div_le_one_div_of_le (by positivity) hle
        exact hpow_eq.trans (le_of_lt hN)
      classical
      let k₁' := Nat.find hexists
      have hk_ge : (1 / 2 : ℝ) / 2 ^ (k₁' + 1) ≤ ‖z - 1‖ := Nat.find_spec hexists
      have hk_lt : ‖z - 1‖ < 2 * ((1 / 2 : ℝ) / 2 ^ (k₁' + 1)) := by
        by_cases hk0 : k₁' = 0
        · rw [hk0]; norm_num; exact hnorm_lt
        · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          have hnot := Nat.find_min hexists (hj ▸ Nat.lt_succ_self j)
          have hlt' : ‖z - 1‖ < (1 / 2 : ℝ) / 2 ^ (j + 1) := lt_of_not_ge hnot
          have heq : 2 * ((1 / 2 : ℝ) / 2 ^ (j + 1 + 1)) = (1 / 2 : ℝ) / 2 ^ (j + 1) := by
            rw [pow_succ']; field_simp
          rw [hj, heq]
          exact hlt'
      have hmem_shell : z ∈ shell 1 k₁' := by
        refine ⟨?_, ?_⟩
        · simpa [Metric.mem_ball, dist_eq_norm] using hk_lt
        · simpa [Metric.mem_ball, dist_eq_norm] using hk_ge
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k₁', hmem_shell⟩))
    by_cases hball2 : z ∈ Metric.ball (0 : ℂ) 2
    · have hmemM : z ∈ M := ⟨hball2, fun h => h.elim hball0 hball1⟩
      exact Or.inl (Or.inl (Or.inl (Or.inr hmemM)))
    · have hge2 : 2 ≤ ‖z‖ := by
        have : ¬ ‖z‖ < 2 := by simpa [Metric.mem_ball, dist_zero_right] using hball2
        exact le_of_not_gt this
      obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖
      have hexists : ∃ k : ℕ, ‖z‖ < 2 * (2 : ℝ) ^ (k + 1) := by
        refine ⟨N, ?_⟩
        have hpow : (N : ℝ) ≤ 2 * (2 : ℝ) ^ (N + 1) := by
          have : N < 2 ^ (N + 1) :=
            lt_trans (Nat.lt_succ_self N) Nat.lt_two_pow_self
          have hcast : (N : ℝ) ≤ ((2 ^ (N + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (le_of_lt this)
          push_cast at hcast
          linarith
        exact lt_of_lt_of_le hN hpow
      classical
      let ke := Nat.find hexists
      have hke_lt : ‖z‖ < 2 * (2 : ℝ) ^ (ke + 1) := Nat.find_spec hexists
      have hke_ge : (2 : ℝ) ^ (ke + 1) ≤ ‖z‖ := by
        by_cases h0 : ke = 0
        · rw [h0]; simpa using hge2
        · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
          have hnot := Nat.find_min hexists (hj ▸ Nat.lt_succ_self j)
          have hle' : 2 * (2 : ℝ) ^ (j + 1) ≤ ‖z‖ := le_of_not_gt hnot
          rw [hj, show j + 1 + 1 = (j + 1) + 1 by rfl, pow_succ']
          exact hle'
      have hmem_ext : z ∈ extShell ke := by
        refine ⟨?_, ?_⟩
        · simpa [Metric.mem_ball, dist_zero_right] using hke_lt
        · simpa [Metric.mem_ball, dist_zero_right] using hke_ge
      exact Or.inr (Set.mem_iUnion.mpr ⟨ke, hmem_ext⟩)
  have hzero_pair : volume ({(0 : ℂ), (1 : ℂ)} : Set ℂ) = 0 :=
    (Set.Finite.insert 0 (Set.finite_singleton (1 : ℂ))).measure_zero volume
  have hpair_int : (∫⁻ z in ({(0 : ℂ), (1 : ℂ)} : Set ℂ), g z) = 0 :=
    setLIntegral_measure_zero _ _ hzero_pair
  calc
    p1Mass m f = ∫⁻ z in Set.univ, g z := (setLIntegral_univ g).symm
    _ = ∫⁻ z in U, g z := by rw [hU_univ]
    _ ≤ (∫⁻ z in ({(0 : ℂ), (1 : ℂ)} : Set ℂ), g z) + (∫⁻ z in M, g z) +
          (∫⁻ z in ⋃ k : ℕ, shell 0 k, g z) + (∫⁻ z in ⋃ k : ℕ, shell 1 k, g z) +
          (∫⁻ z in ⋃ k : ℕ, extShell k, g z) := by
          dsimp [U]
          calc
            (∫⁻ z in ({(0 : ℂ), (1 : ℂ)} : Set ℂ) ∪ M ∪ (⋃ k, shell 0 k) ∪ (⋃ k, shell 1 k) ∪
                (⋃ k, extShell k), g z)
                ≤ (∫⁻ z in ({(0 : ℂ), (1 : ℂ)} : Set ℂ) ∪ M ∪ (⋃ k, shell 0 k) ∪ (⋃ k, shell 1 k), g z) +
                    (∫⁻ z in ⋃ k, extShell k, g z) := lintegral_union_le _ _ _
            _ ≤ (∫⁻ z in ({(0 : ℂ), (1 : ℂ)} : Set ℂ) ∪ M ∪ (⋃ k, shell 0 k), g z) +
                  (∫⁻ z in ⋃ k, shell 1 k, g z) + (∫⁻ z in ⋃ k, extShell k, g z) := by
                  gcongr; exact lintegral_union_le _ _ _
            _ ≤ (∫⁻ z in ({(0 : ℂ), (1 : ℂ)} : Set ℂ) ∪ M, g z) +
                  (∫⁻ z in ⋃ k, shell 0 k, g z) + (∫⁻ z in ⋃ k, shell 1 k, g z) +
                  (∫⁻ z in ⋃ k, extShell k, g z) := by
                  gcongr; exact lintegral_union_le _ _ _
            _ ≤ (∫⁻ z in ({(0 : ℂ), (1 : ℂ)} : Set ℂ), g z) + (∫⁻ z in M, g z) +
                  (∫⁻ z in ⋃ k, shell 0 k, g z) + (∫⁻ z in ⋃ k, shell 1 k, g z) +
                  (∫⁻ z in ⋃ k, extShell k, g z) := by
                  gcongr; exact lintegral_union_le _ _ _
    _ ≤ 0 + ENNReal.ofReal (64 * Real.pi) +
          (∑' k : ℕ, ∫⁻ z in shell 0 k, g z) +
          (∑' k : ℕ, ∫⁻ z in shell 1 k, g z) +
          (∑' k : ℕ, ∫⁻ z in extShell k, g z) := by
          rw [hpair_int]
          gcongr
          · exact lintegral_iUnion_le _ _
          · exact lintegral_iUnion_le _ _
          · exact lintegral_iUnion_le _ _
    _ ≤ ENNReal.ofReal (64 * Real.pi) +
          ENNReal.ofReal (16 * Real.pi * ((m : ℝ) + 1)) +
          ENNReal.ofReal (16 * Real.pi * ((m : ℝ) + 1)) +
          ENNReal.ofReal (16 * Real.pi * ((m : ℝ) + 1)) := by
          rw [zero_add]
          gcongr
          · exact (ENNReal.tsum_le_tsum (hshell_bound 0 (Or.inl rfl))).trans htsum_q
          · exact (ENNReal.tsum_le_tsum (hshell_bound 1 (Or.inr rfl))).trans htsum_q
          · exact (ENNReal.tsum_le_tsum hext_bound).trans htsum_q
    _ ≤ ENNReal.ofReal (128 * Real.pi * (m : ℝ)) := by
          have := Real.pi_pos
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
          nlinarith

/-! ## 4. Mahler-measure annulus bound for unit-mass rational $m$-forms -/

/-- Rescaling $X \mapsto r X$ with $r \ge 1$ never decreases the Mahler measure of a complex
polynomial $P \in \mathbb{C}[X]$. -/
theorem mahlerMeasure_le_comp_scale (P : ℂ[X]) {r : ℝ} (hr : 1 ≤ r) :
    P.mahlerMeasure ≤ (P.comp (Polynomial.C (r : ℂ) * Polynomial.X)).mahlerMeasure := by
  by_cases hP : P = 0
  · subst hP; simp
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
  have hsplit := (IsAlgClosed.splits P).eq_prod_roots
  have hcomp : P.comp (Polynomial.C (r : ℂ) * Polynomial.X) =
      Polynomial.C P.leadingCoeff *
        (P.roots.map (fun a => Polynomial.C (r : ℂ) * Polynomial.X - Polynomial.C a)).prod := by
    conv_lhs => rw [hsplit]
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.multiset_prod_comp]
    congr 2
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun a _ => ?_
    simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  have hlhs : P.mahlerMeasure =
      ‖P.leadingCoeff‖ * (P.roots.map (fun a => max 1 ‖a‖)).prod :=
    P.mahlerMeasure_eq_leadingCoeff_mul_prod_roots
  have hrhs : (P.comp (Polynomial.C (r : ℂ) * Polynomial.X)).mahlerMeasure =
      ‖P.leadingCoeff‖ * (P.roots.map (fun a => max r ‖a‖)).prod := by
    rw [hcomp, Polynomial.mahlerMeasure_mul, Polynomial.mahlerMeasure_const,
      Polynomial.prod_mahlerMeasure_eq_mahlerMeasure_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun a _ => ?_
    dsimp only [Function.comp_apply]
    have h1 : Polynomial.C (r : ℂ) * Polynomial.X - Polynomial.C a =
        Polynomial.C (r : ℂ) * Polynomial.X + Polynomial.C (-a) := by
      rw [sub_eq_add_neg, map_neg]
    rw [h1, Polynomial.mahlerMeasure_C_mul_X_add_C hr_ne (-a), norm_neg,
      Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
  rw [hlhs, hrhs]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hmult : ∀ s : Multiset ℂ,
      (s.map (fun a => max 1 ‖a‖)).prod ≤ (s.map (fun a => max r ‖a‖)).prod := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      have hnonneg : 0 ≤ (t.map (fun x => max 1 ‖x‖)).prod :=
        Multiset.prod_nonneg fun x hx => by
          obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx
          positivity
      exact mul_le_mul (max_le_max_right ‖a‖ hr) ih hnonneg (by positivity)
  exact hmult P.roots

private theorem mahlerMeasure_rpow_le_circle_lintegral {m : ℕ} (hm : 0 < m)
    (P : ℂ[X]) {r : ℝ} (hr : 1 ≤ r) :
    ENNReal.ofReal (2 * Real.pi * P.mahlerMeasure ^ (2 / (m : ℝ))) ≤
      ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (‖P.eval (Complex.polarCoord.symm (r, θ))‖ ^ (2 / (m : ℝ))) := by
  by_cases hP : P = 0
  · subst hP
    have hexp : 2 / (m : ℝ) ≠ 0 := by positivity
    simp [Real.zero_rpow hexp]
  have hM_pos : 0 < P.mahlerMeasure := P.mahlerMeasure_pos_of_ne_zero hP
  let Q : ℂ[X] := P.comp (Polynomial.C (r : ℂ) * Polynomial.X)
  have hM_le_Q : P.mahlerMeasure ≤ Q.mahlerMeasure := mahlerMeasure_le_comp_scale P hr
  have hQM_pos : 0 < Q.mahlerMeasure := lt_of_lt_of_le hM_pos hM_le_Q
  have hQ_ne : Q ≠ 0 := fun h0 => by
    rw [h0, Polynomial.mahlerMeasure_zero] at hQM_pos
    exact lt_irrefl 0 hQM_pos
  have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    rw [Set.uIoc_of_le (by positivity)]; infer_instance
  have : NeZero (volume (Set.uIoc 0 (2 * Real.pi))) := ⟨by simp [Real.pi_pos]⟩
  have hae_pos : ∀ᵐ (θ : ℝ) ∂volume.restrict (Set.uIoc 0 (2 * Real.pi)),
      0 < ‖Q.eval (circleMap 0 1 θ)‖ := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    refine Set.Finite.measure_zero ?_ _
    simp only [norm_pos_iff, ne_eq, compl_ofPred, Classical.not_imp, Decidable.not_not]
    refine Set.Finite.of_finite_image (f := circleMap 0 1) (Q.roots.finite_toSet.subset ?_) ?_
    · rintro z ⟨θ, ⟨_, heval⟩, rfl⟩
      exact (Polynomial.mem_roots hQ_ne).mpr heval
    · refine (injOn_circleMap_of_abs_sub_le one_ne_zero ?_).mono (fun _ hθ => hθ.1)
      rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  have hae_exp : ∀ᵐ (θ : ℝ) ∂volume.restrict (Set.uIoc 0 (2 * Real.pi)),
      Real.exp ((2 / (m : ℝ)) * Real.log ‖Q.eval (circleMap 0 1 θ)‖) =
        ‖Q.eval (circleMap 0 1 θ)‖ ^ (2 / (m : ℝ)) := by
    filter_upwards [hae_pos] with θ hθ
    rw [Real.rpow_def_of_pos hθ, mul_comm]
  have hcont_Q : Continuous (fun θ : ℝ => ‖Q.eval (circleMap 0 1 θ)‖ ^ (2 / (m : ℝ))) := by
    have hc1 : Continuous (fun θ : ℝ => ‖Q.eval (circleMap 0 1 θ)‖) := by fun_prop
    exact hc1.rpow_const (fun _ => Or.inr (by positivity))
  have hjensen :
      Q.mahlerMeasure ^ (2 / (m : ℝ)) ≤
        ⨍ θ in (0 : ℝ)..(2 * Real.pi), ‖Q.eval (circleMap 0 1 θ)‖ ^ (2 / (m : ℝ)) := by
    have hQ_rpow : Q.mahlerMeasure ^ (2 / (m : ℝ)) =
        Real.exp (⨍ θ in (0 : ℝ)..(2 * Real.pi),
          (2 / (m : ℝ)) * Real.log ‖Q.eval (circleMap 0 1 θ)‖) := by
      rw [Q.mahlerMeasure_def_of_ne_zero hQ_ne,
        Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1
      rw [interval_average_eq, smul_eq_mul, sub_zero,
        intervalIntegral.integral_const_mul]
      set I := ∫ x in (0 : ℝ)..(2 * Real.pi), Real.log ‖Q.eval (circleMap 0 1 x)‖
      ring
    rw [hQ_rpow]
    calc
      Real.exp (⨍ θ in (0 : ℝ)..(2 * Real.pi),
          (2 / (m : ℝ)) * Real.log ‖Q.eval (circleMap 0 1 θ)‖)
          ≤ ⨍ θ in (0 : ℝ)..(2 * Real.pi),
              Real.exp ((2 / (m : ℝ)) * Real.log ‖Q.eval (circleMap 0 1 θ)‖) := by
            refine convexOn_exp.map_average_le continuousOn_exp isClosed_univ (by simp) ?_ ?_
            · rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
              exact (Q.intervalIntegrable_mahlerMeasure.const_mul (2 / (m : ℝ))).1
            · exact (integrable_congr hae_exp).mpr hcont_Q.integrableOn_uIoc
      _ = ⨍ θ in (0 : ℝ)..(2 * Real.pi), ‖Q.eval (circleMap 0 1 θ)‖ ^ (2 / (m : ℝ)) :=
            average_congr hae_exp
  have hQ_eval : ∀ θ : ℝ,
      Q.eval (circleMap 0 1 θ) = P.eval (Complex.polarCoord.symm (r, θ)) := fun θ => by
    dsimp [Q]
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    congr 1
    simp [circleMap, Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  have hperiod : Function.Periodic
      (fun θ : ℝ => ‖P.eval (Complex.polarCoord.symm (r, θ))‖ ^ (2 / (m : ℝ))) (2 * Real.pi) := by
    intro θ
    have hp := periodic_circleMap 0 r θ
    have hc : ∀ t : ℝ, circleMap 0 r t = Complex.polarCoord.symm (r, t) := fun t => by
      simp [circleMap, Complex.polarCoord_symm_apply, Complex.exp_mul_I]
    dsimp only
    rw [← hc (θ + 2 * Real.pi), ← hc θ, hp]
  have hint_eq :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Q.eval (circleMap 0 1 θ)‖ ^ (2 / (m : ℝ))) =
        ∫ θ in (-Real.pi)..Real.pi,
          ‖P.eval (Complex.polarCoord.symm (r, θ))‖ ^ (2 / (m : ℝ)) := by
    simp_rw [hQ_eval]
    have hshift := hperiod.intervalIntegral_add_eq (-Real.pi) 0
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hshift.symm
  have hreal_bound :
      2 * Real.pi * P.mahlerMeasure ^ (2 / (m : ℝ)) ≤
        ∫ θ in Set.Ioc (-Real.pi) Real.pi,
          ‖P.eval (Complex.polarCoord.symm (r, θ))‖ ^ (2 / (m : ℝ)) := by
    have hPM_le : P.mahlerMeasure ^ (2 / (m : ℝ)) ≤ Q.mahlerMeasure ^ (2 / (m : ℝ)) :=
      Real.rpow_le_rpow (le_of_lt hM_pos) hM_le_Q (by positivity)
    have havg :
        ⨍ θ in (0 : ℝ)..(2 * Real.pi), ‖Q.eval (circleMap 0 1 θ)‖ ^ (2 / (m : ℝ)) =
          (2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖Q.eval (circleMap 0 1 θ)‖ ^ (2 / (m : ℝ)) := by
      rw [interval_average_eq, sub_zero, smul_eq_mul]
    have h1 := (hPM_le.trans hjensen)
    rw [havg, hint_eq] at h1
    have h2 : 2 * Real.pi * P.mahlerMeasure ^ (2 / (m : ℝ)) ≤
        ∫ θ in (-Real.pi)..Real.pi,
          ‖P.eval (Complex.polarCoord.symm (r, θ))‖ ^ (2 / (m : ℝ)) := by
      have hpos_2pi : 0 < 2 * Real.pi := by positivity
      calc
        2 * Real.pi * P.mahlerMeasure ^ (2 / (m : ℝ))
            ≤ 2 * Real.pi * ((2 * Real.pi)⁻¹ *
                ∫ θ in (-Real.pi)..Real.pi,
                  ‖P.eval (Complex.polarCoord.symm (r, θ))‖ ^ (2 / (m : ℝ))) :=
              mul_le_mul_of_nonneg_left h1 (le_of_lt hpos_2pi)
        _ = ∫ θ in (-Real.pi)..Real.pi,
              ‖P.eval (Complex.polarCoord.symm (r, θ))‖ ^ (2 / (m : ℝ)) := by
              rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hpos_2pi), one_mul]
    rwa [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at h2
  have hcont_polar : Continuous
      (fun θ : ℝ => ‖P.eval (Complex.polarCoord.symm (r, θ))‖ ^ (2 / (m : ℝ))) := by
    have : (fun θ : ℝ => ‖P.eval (Complex.polarCoord.symm (r, θ))‖ ^ (2 / (m : ℝ))) =
        (fun θ : ℝ => ‖Q.eval (circleMap 0 1 θ)‖ ^ (2 / (m : ℝ))) := by
      ext θ; rw [hQ_eval]
    rwa [this]
  have hint_Ioc : IntegrableOn
      (fun θ : ℝ => ‖P.eval (Complex.polarCoord.symm (r, θ))‖ ^ (2 / (m : ℝ)))
      (Set.Ioc (-Real.pi) Real.pi) volume :=
    hcont_polar.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hofReal := ENNReal.ofReal_le_ofReal hreal_bound
  rw [ofReal_integral_eq_lintegral_ofReal hint_Ioc
    (Filter.Eventually.of_forall fun _ => by positivity)] at hofReal
  have hsub_Ioc : Set.Ioc (-Real.pi) Real.pi ⊆ Set.Ioo (-Real.pi) Real.pi ∪ {Real.pi} := by
    intro x hx
    rcases lt_or_eq_of_le hx.2 with hlt | rfl
    · exact Or.inl ⟨hx.1, hlt⟩
    · exact Or.inr rfl
  have hsing : (∫⁻ θ in ({Real.pi} : Set ℝ),
      ENNReal.ofReal (‖P.eval (Complex.polarCoord.symm (r, θ))‖ ^ (2 / (m : ℝ)))) = 0 :=
    setLIntegral_measure_zero _ _ (measure_singleton Real.pi)
  calc
    ENNReal.ofReal (2 * Real.pi * P.mahlerMeasure ^ (2 / (m : ℝ)))
        ≤ ∫⁻ θ in Set.Ioc (-Real.pi) Real.pi,
            ENNReal.ofReal (‖P.eval (Complex.polarCoord.symm (r, θ))‖ ^ (2 / (m : ℝ))) := hofReal
    _ ≤ (∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal (‖P.eval (Complex.polarCoord.symm (r, θ))‖ ^ (2 / (m : ℝ)))) +
          (∫⁻ θ in ({Real.pi} : Set ℝ),
            ENNReal.ofReal (‖P.eval (Complex.polarCoord.symm (r, θ))‖ ^ (2 / (m : ℝ)))) :=
          (lintegral_mono_set hsub_Ioc).trans (lintegral_union_le _ _ _)
    _ = ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (‖P.eval (Complex.polarCoord.symm (r, θ))‖ ^ (2 / (m : ℝ))) := by
          rw [hsing, add_zero]

/-- Integrating over the regular annulus `2 < ‖z‖ < 3` controls `P.mahlerMeasure^(2/m)` in terms
of `p1Mass m (fun z => P.eval z / (z^k₀ * (z - 1)^k₁))` whenever `k₀ ≤ m` and `k₁ ≤ m`. -/
theorem mahlerMeasure_rpow_le_p1Mass {m k₀ k₁ : ℕ} (hm : 0 < m)
    (hk₀ : k₀ ≤ m) (hk₁ : k₁ ≤ m) (P : ℂ[X]) :
    ENNReal.ofReal (4 * Real.pi * P.mahlerMeasure ^ (2 / (m : ℝ))) ≤
      ENNReal.ofReal 144 * p1Mass m (fun z => P.eval z / (z ^ k₀ * (z - 1) ^ k₁)) := by
  let s : ℂ → ℂ := fun z => P.eval z / (z ^ k₀ * (z - 1) ^ k₁)
  let h : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal p.1 *
      ENNReal.ofReal (‖P.eval (Complex.polarCoord.symm p)‖ ^ (2 / (m : ℝ)))
  have hh_meas : Measurable h := by
    refine Measurable.mul (ENNReal.measurable_ofReal.comp measurable_fst) ?_
    have hc : Continuous (fun p : ℝ × ℝ =>
        ‖P.eval (Complex.polarCoord.symm p)‖ ^ (2 / (m : ℝ))) := by
      have hc1 : Continuous (fun p : ℝ × ℝ => ‖P.eval (Complex.polarCoord.symm p)‖) := by
        have hsymm : Continuous Complex.polarCoord.symm := by
          rw [show (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
            fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) by
            ext p; exact Complex.polarCoord_symm_apply p]
          fun_prop
        exact continuous_norm.comp (P.continuous.comp hsymm)
      exact hc1.rpow_const (fun _ => Or.inr (by positivity))
    exact ENNReal.measurable_ofReal.comp hc.measurable
  have hrect_sub : Set.Ioo (2 : ℝ) 3 ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact Set.prod_mono (fun r hr => lt_trans zero_lt_two hr.1) Subset.rfl
  have hstep1 :
      ENNReal.ofReal (4 * Real.pi * P.mahlerMeasure ^ (2 / (m : ℝ))) ≤
        ∫⁻ p in Set.Ioo (2 : ℝ) 3 ×ˢ Set.Ioo (-Real.pi) Real.pi, h p := by
    rw [Measure.volume_eq_prod, setLIntegral_prod h hh_meas.aemeasurable]
    have hinner : ∀ r ∈ Set.Ioo (2 : ℝ) 3,
        ENNReal.ofReal (4 * Real.pi * P.mahlerMeasure ^ (2 / (m : ℝ))) ≤
          ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, h (r, θ) := by
      intro r hr
      dsimp [h]
      rw [lintegral_const_mul' (ENNReal.ofReal r) _ ENNReal.ofReal_ne_top]
      calc
        ENNReal.ofReal (4 * Real.pi * P.mahlerMeasure ^ (2 / (m : ℝ)))
            = ENNReal.ofReal 2 * ENNReal.ofReal (2 * Real.pi * P.mahlerMeasure ^ (2 / (m : ℝ))) := by
              rw [← ENNReal.ofReal_mul (by norm_num)]
              congr 1; ring
        _ ≤ ENNReal.ofReal r *
              ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
                ENNReal.ofReal (‖P.eval (Complex.polarCoord.symm (r, θ))‖ ^ (2 / (m : ℝ))) :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal (le_of_lt hr.1))
                (mahlerMeasure_rpow_le_circle_lintegral hm P (by linarith [hr.1]))
    have hvol : volume (Set.Ioo (2 : ℝ) 3) = 1 := by
      rw [Real.volume_Ioo]
      norm_num
    calc
      ENNReal.ofReal (4 * Real.pi * P.mahlerMeasure ^ (2 / (m : ℝ)))
          = ENNReal.ofReal (4 * Real.pi * P.mahlerMeasure ^ (2 / (m : ℝ))) *
              volume (Set.Ioo (2 : ℝ) 3) := by rw [hvol, mul_one]
      _ = ∫⁻ _r in Set.Ioo (2 : ℝ) 3,
            ENNReal.ofReal (4 * Real.pi * P.mahlerMeasure ^ (2 / (m : ℝ))) :=
            (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ r in Set.Ioo (2 : ℝ) 3, ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, h (r, θ) :=
            setLIntegral_mono' measurableSet_Ioo hinner
  have hpoint_annulus : ∀ p ∈ Set.Ioo (2 : ℝ) 3 ×ˢ Set.Ioo (-Real.pi) Real.pi,
      h p ≤ ENNReal.ofReal p.1 • (ENNReal.ofReal 144 * ‖s (Complex.polarCoord.symm p)‖ₑ ^ (2 / (m : ℝ))) := by
    intro p hp
    let z : ℂ := Complex.polarCoord.symm p
    have hr_gt2 : 2 < p.1 := hp.1.1
    have hr_lt3 : p.1 < 3 := hp.1.2
    have hnorm_z : ‖z‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos (lt_trans zero_lt_two hr_gt2)]
    have hz_le3 : ‖z‖ ≤ 3 := by linarith
    have hz_ge1 : 1 ≤ ‖z‖ := by linarith
    have hz1_le4 : ‖z - 1‖ ≤ 4 := by
      calc
        ‖z - 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_sub_le z 1
        _ ≤ 3 + 1 := by simp [hz_le3]
        _ = 4 := by norm_num
    have hz_ne0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
    have hz1_ne0 : z - 1 ≠ 0 := by
      intro h0
      have : z = 1 := sub_eq_zero.mp h0
      rw [this, norm_one] at hnorm_z
      linarith
    have hP_le : ‖P.eval z‖ ≤ 12 ^ m * ‖s z‖ := by
      have hden_ne : z ^ k₀ * (z - 1) ^ k₁ ≠ 0 :=
        mul_ne_zero (pow_ne_zero k₀ hz_ne0) (pow_ne_zero k₁ hz1_ne0)
      have hPeval : P.eval z = s z * (z ^ k₀ * (z - 1) ^ k₁) := by
        dsimp [s]
        exact (div_mul_cancel₀ _ hden_ne).symm
      have hden_le : ‖z ^ k₀ * (z - 1) ^ k₁‖ ≤ 12 ^ m := by
        rw [norm_mul, norm_pow, norm_pow]
        calc
          ‖z‖ ^ k₀ * ‖z - 1‖ ^ k₁
              ≤ 3 ^ k₀ * 4 ^ k₁ :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz_le3 k₀)
                  (pow_le_pow_left₀ (norm_nonneg _) hz1_le4 k₁) (by positivity) (by positivity)
          _ ≤ 3 ^ m * 4 ^ m :=
                mul_le_mul (pow_le_pow_right₀ (by norm_num) hk₀)
                  (pow_le_pow_right₀ (by norm_num) hk₁) (by positivity) (by positivity)
          _ = 12 ^ m := by rw [← mul_pow]; norm_num
      rw [hPeval, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right hden_le (norm_nonneg _)
    have hrpow := Real.rpow_le_rpow (norm_nonneg _) hP_le (by positivity : 0 ≤ 2 / (m : ℝ))
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
    have h144 : ((12 : ℝ) ^ m * ‖s z‖) ^ (2 / (m : ℝ)) = 144 * ‖s z‖ ^ (2 / (m : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (norm_nonneg _),
        ← Real.rpow_natCast 12, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
      have : (m : ℝ) * (2 / (m : ℝ)) = (2 : ℕ) := by field_simp [hm_ne]; norm_cast
      rw [this, Real.rpow_natCast]
      norm_num
    rw [h144] at hrpow
    dsimp [h]
    rw [p1Mass_integrand_eq_ofReal hm (s z),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 144)]
    gcongr
  calc
    ENNReal.ofReal (4 * Real.pi * P.mahlerMeasure ^ (2 / (m : ℝ)))
        ≤ ∫⁻ p in Set.Ioo (2 : ℝ) 3 ×ˢ Set.Ioo (-Real.pi) Real.pi, h p := hstep1
    _ ≤ ∫⁻ p in Set.Ioo (2 : ℝ) 3 ×ˢ Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal p.1 • (ENNReal.ofReal 144 * ‖s (Complex.polarCoord.symm p)‖ₑ ^ (2 / (m : ℝ))) :=
          setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) hpoint_annulus
    _ ≤ ∫⁻ p in Complex.polarCoord.target,
          ENNReal.ofReal p.1 • (ENNReal.ofReal 144 * ‖s (Complex.polarCoord.symm p)‖ₑ ^ (2 / (m : ℝ))) :=
          lintegral_mono_set hrect_sub
    _ = ∫⁻ z : ℂ, ENNReal.ofReal 144 * ‖s z‖ₑ ^ (2 / (m : ℝ)) :=
          Complex.lintegral_comp_polarCoord_symm
            (fun z => ENNReal.ofReal 144 * ‖s z‖ₑ ^ (2 / (m : ℝ)))
    _ = ENNReal.ofReal 144 * p1Mass m s :=
          lintegral_const_mul' (ENNReal.ofReal 144) _ ENNReal.ofReal_ne_top

/-- **Pointwise upper bound for unit-mass rational $m$-forms**:
if `P.natDegree ≤ m`, `k₀ ≤ m`, `k₁ ≤ m` (`m ≥ 1`), and
`p1Mass m (fun z => P.eval z / (z^k₀ * (z - 1)^k₁)) ≤ 1`, then for every `x ∈ ℂ`,
`‖P.eval x‖ ≤ 32^m * max 1 ‖x‖^m`. -/
theorem norm_eval_poly_le_of_p1Mass_le_one {m k₀ k₁ : ℕ} {P : ℂ[X]} (hm : 0 < m)
    (hdeg : P.natDegree ≤ m) (hk₀ : k₀ ≤ m) (hk₁ : k₁ ≤ m)
    (hmass : p1Mass m (fun z => P.eval z / (z ^ k₀ * (z - 1) ^ k₁)) ≤ 1)
    (x : ℂ) :
    ‖P.eval x‖ ≤ (32 : ℝ) ^ m * (max 1 ‖x‖) ^ m := by
  have h1 : ENNReal.ofReal (4 * Real.pi * P.mahlerMeasure ^ (2 / (m : ℝ))) ≤ ENNReal.ofReal 144 := by
    calc
      ENNReal.ofReal (4 * Real.pi * P.mahlerMeasure ^ (2 / (m : ℝ)))
          ≤ ENNReal.ofReal 144 * p1Mass m (fun z => P.eval z / (z ^ k₀ * (z - 1) ^ k₁)) :=
            mahlerMeasure_rpow_le_p1Mass hm hk₀ hk₁ P
      _ ≤ ENNReal.ofReal 144 * 1 := by gcongr
      _ = ENNReal.ofReal 144 := mul_one _
  have hreal : 4 * Real.pi * P.mahlerMeasure ^ (2 / (m : ℝ)) ≤ 144 :=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h1
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hrpow_le25 : P.mahlerMeasure ^ (2 / (m : ℝ)) ≤ 25 := by
    have hnonneg : 0 ≤ P.mahlerMeasure ^ (2 / (m : ℝ)) :=
      Real.rpow_nonneg P.mahlerMeasure_nonneg _
    nlinarith
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  have hM_le : P.mahlerMeasure ≤ (5 : ℝ) ^ m := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg P.mahlerMeasure_nonneg _) hrpow_le25
      (by positivity : 0 ≤ (m : ℝ) / 2)
    have hl : (P.mahlerMeasure ^ (2 / (m : ℝ))) ^ ((m : ℝ) / 2) = P.mahlerMeasure := by
      rw [← Real.rpow_mul P.mahlerMeasure_nonneg]
      have : 2 / (m : ℝ) * ((m : ℝ) / 2) = 1 := by field_simp [hm_ne]
      rw [this, Real.rpow_one]
    have hr : (25 : ℝ) ^ ((m : ℝ) / 2) = (5 : ℝ) ^ m := by
      have h25 : (25 : ℝ) = (5 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h25, ← Real.rpow_natCast 5 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5),
        ← Real.rpow_natCast 5 m]
      ring_nf
    rwa [hl, hr] at hpow
  have hcoeff : ∀ j : ℕ, ‖P.coeff j‖ ≤ (10 : ℝ) ^ m := fun j => by
    calc
      ‖P.coeff j‖ ≤ (P.natDegree.choose j : ℝ) * P.mahlerMeasure :=
        Polynomial.norm_coeff_le_choose_mul_mahlerMeasure j P
      _ ≤ (2 ^ P.natDegree : ℝ) * (5 : ℝ) ^ m := by
            have hchoose : (P.natDegree.choose j : ℝ) ≤ (2 : ℝ) ^ P.natDegree := by
              exact_mod_cast @Nat.choose_le_two_pow P.natDegree j
            exact mul_le_mul hchoose hM_le P.mahlerMeasure_nonneg (by positivity)
      _ ≤ (2 : ℝ) ^ m * (5 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hdeg) (by positivity)
      _ = (10 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  have heval_sum : P.eval x = ∑ j ∈ Finset.range (m + 1), P.coeff j * x ^ j :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) x
  rw [heval_sum]
  calc
    ‖∑ j ∈ Finset.range (m + 1), P.coeff j * x ^ j‖
        ≤ ∑ j ∈ Finset.range (m + 1), ‖P.coeff j * x ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (m + 1), (10 : ℝ) ^ m * (max 1 ‖x‖) ^ m := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul, norm_pow]
          have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hx_pow : ‖x‖ ^ j ≤ (max 1 ‖x‖) ^ m := by
            calc
              ‖x‖ ^ j ≤ (max 1 ‖x‖) ^ j :=
                pow_le_pow_left₀ (norm_nonneg x) (le_max_right 1 ‖x‖) j
              _ ≤ (max 1 ‖x‖) ^ m :=
                pow_le_pow_right₀ (le_max_left 1 ‖x‖) hj_le
          exact mul_le_mul (hcoeff j) hx_pow (by positivity) (by positivity)
    _ = ((m : ℝ) + 1) * ((10 : ℝ) ^ m * (max 1 ‖x‖) ^ m) := by
          simp [Finset.sum_const]
    _ ≤ (2 : ℝ) ^ m * ((16 : ℝ) ^ m * (max 1 ‖x‖) ^ m) := by
          have hm2 : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
            have hnat : m + 1 ≤ 2 ^ m := Nat.succ_le_of_lt Nat.lt_two_pow_self
            exact_mod_cast hnat
          have h10_16 : (10 : ℝ) ^ m ≤ (16 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
          exact mul_le_mul hm2 (mul_le_mul_of_nonneg_right h10_16 (by positivity))
            (by positivity) (by positivity)
    _ = (32 : ℝ) ^ m * (max 1 ‖x‖) ^ m := by
          rw [← mul_assoc, ← mul_pow]
          norm_num

end TruthMines.LogarithmicPluriformShtukaBarriers

