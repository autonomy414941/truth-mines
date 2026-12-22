module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TruthMines.CohenLenstraImaginaryQuadratic.CubicDavenportReduction
public import TruthMines.CohenLenstraImaginaryQuadratic.UnramifiedExtensions

/-!
# Unconditional Davenport–Heilbronn `C₃`-surjection and homomorphism moments

This module completes the unconditional `H = Multiplicative (ZMod 3)` (`C₃`) case of the
Cohen–Lenstra conjecture for imaginary quadratic class groups:

1. **Real Hessian fundamental domain and exact `π² / 12` volume** (`Section 1`):
   Evaluates the 4D Lebesgue measure of both the open strict core `K_strict` and the non-strict
   domain `K_nonstrict` via 1D affine shears `(r₁, s) ↦ (a, b)`, `q₁ ↦ U`, `b ↦ a u` and Tonelli's
   theorem (`lintegral_lintegral_swap`), obtaining `volume K_strict = volume K_nonstrict =
   ENNReal.ofReal (π ^ 2 / 12)` and deducing `volume (K_open ε) = volume (K_closed ε)` for every
   cusp cutoff `0 < ε ≤ 1`.
2. **4D geometry-of-numbers lattice asymptotic in residue classes** (`Section 2`):
   Combines `Metric.infDist` inner/outer approximations of `K_open ε` and `K_closed ε` with the
   cusp-strip bound `card_posHessianCuspStrip_le` to prove that for every modulus `M ≥ 1` and
   every residue class `t₀ ∈ (ZMod M)⁴`,
   `#(posHessianModFinset M t₀ X) / X → (π ^ 2 / 12) / M ^ 4` as `X → ∞`.
3. **Sieve assembly and `C₃` Cohen–Lenstra moments** (`Section 3`):
   Combines the fixed-modulus asymptotic across `admissibleSieveFinset Z`, the local product limit
   `tendsto_cubicSieveDensity` (`→ 36 / π ^ 4`), and the uniform squareful-discriminant tail bound
   `card_squarefulTailFinset_le` (`CubicDavenportReduction.lean`) to prove:
   - `tendsto_card_posHessianFundFinset_div` (`#(posHessianFundFinset X) / X → 3 / π ^ 2`),
   - `tendsto_imagQuadSurjMoment_zmod_three` (`imagQuadSurjMoment (Multiplicative (ZMod 3)) → 1`),
   - `tendsto_imagQuadHomMoment_zmod_three` (`imagQuadHomMoment (Multiplicative (ZMod 3)) → 2`),
   - `tendsto_imagQuadUnramifiedCubicExt_mean` (`→ 1 / 2`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.CohenLenstraImaginaryQuadratic

open Filter Topology MeasureTheory
open scoped ENNReal

/-! ### Section 1: Real Hessian fundamental domain and exact `π² / 12` 4D volume -/

/-- Real Hessian coefficient `a(x) = q₁² - p r₁` on `ℝ⁴ = ℝ × ℝ × ℝ × ℝ`. -/
def realHessianA (x : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  x.2.1 ^ 2 - x.1 * x.2.2.1

/-- Real Hessian coefficient `b(x) = q₁ r₁ - p s` on `ℝ⁴`. -/
def realHessianB (x : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  x.2.1 * x.2.2.1 - x.1 * x.2.2.2

/-- Real Hessian coefficient `c(x) = r₁² - q₁ s` on `ℝ⁴`. -/
def realHessianC (x : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  x.2.2.1 ^ 2 - x.2.1 * x.2.2.2

/-- Real Hessian absolute discriminant `D(x) = 4 a(x) c(x) - b(x)²` on `ℝ⁴`. -/
def realHessianD (x : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  4 * realHessianA x * realHessianC x - (realHessianB x) ^ 2

@[fun_prop]
private theorem continuous_realHessianA : Continuous realHessianA := by
  unfold realHessianA; fun_prop

@[fun_prop]
private theorem continuous_realHessianB : Continuous realHessianB := by
  unfold realHessianB; fun_prop

@[fun_prop]
private theorem continuous_realHessianC : Continuous realHessianC := by
  unfold realHessianC; fun_prop

@[fun_prop]
private theorem continuous_realHessianD : Continuous realHessianD := by
  unfold realHessianD; fun_prop

private theorem real_hessian_syzygy (x : ℝ × ℝ × ℝ × ℝ) :
    x.1 ^ 2 * realHessianD x + (2 * realHessianA x * x.2.1 - realHessianB x * x.1) ^ 2 =
      4 * (realHessianA x) ^ 3 := by
  rcases x with ⟨p, q₁, r₁, s⟩
  unfold realHessianD realHessianA realHessianB realHessianC
  dsimp only
  ring

/-- Open strict real positive-`p` Hessian-reduced fundamental domain (`0 < D < 1`). -/
def K_strict : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | 0 < x.1 ∧ 0 < realHessianA x ∧ realHessianA x < realHessianC x ∧
       -realHessianA x < realHessianB x ∧ realHessianB x < realHessianA x ∧
       realHessianD x < 1}

/-- Non-strict real positive-`p` Hessian-reduced domain (`D ≤ 1`; `0 < 3 a² ≤ D` is automatic). -/
def K_nonstrict : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | 0 < x.1 ∧ 0 < realHessianA x ∧ realHessianA x ≤ realHessianC x ∧
       -realHessianA x ≤ realHessianB x ∧ realHessianB x ≤ realHessianA x ∧
       realHessianD x ≤ 1}

/-- Open cusp-truncated domain (`ε < p`). -/
def K_open (ε : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | ε < x.1} ∩ K_strict

/-- Exact scaled domain matching `t ∈ posHessianBoxFinset X` with `ε * X^{1/4} ≤ t.1`. -/
def K_exact (ε : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | ε ≤ x.1 ∧ 0 < realHessianA x ∧ realHessianA x ≤ realHessianC x ∧
       -realHessianA x < realHessianB x ∧ realHessianB x ≤ realHessianA x ∧
       (realHessianA x = realHessianC x → 0 ≤ realHessianB x) ∧
       0 < realHessianD x ∧ realHessianD x ≤ 1}

/-- Compact closed hull of `K_exact ε` (`ε ≤ p` and `(3 / 4) ε² ≤ a`). -/
def K_closed (ε : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {x | ε ≤ x.1 ∧ (3 / 4 : ℝ) * ε ^ 2 ≤ realHessianA x ∧ realHessianA x ≤ realHessianC x ∧
       -realHessianA x ≤ realHessianB x ∧ realHessianB x ≤ realHessianA x ∧
       realHessianD x ≤ 1}

private theorem isOpen_K_strict : IsOpen K_strict := by
  have hEq : K_strict =
      {x : ℝ × ℝ × ℝ × ℝ | 0 < x.1} ∩
      ({x | 0 < realHessianA x} ∩
      ({x | realHessianA x < realHessianC x} ∩
      ({x | -realHessianA x < realHessianB x} ∩
      ({x | realHessianB x < realHessianA x} ∩
       {x | realHessianD x < 1})))) := by
    ext x; simp [K_strict]
  rw [hEq]
  refine (isOpen_lt continuous_const continuous_fst).inter ?_
  refine (isOpen_lt continuous_const continuous_realHessianA).inter ?_
  refine (isOpen_lt continuous_realHessianA continuous_realHessianC).inter ?_
  refine (isOpen_lt continuous_realHessianA.neg continuous_realHessianB).inter ?_
  exact (isOpen_lt continuous_realHessianB continuous_realHessianA).inter
    (isOpen_lt continuous_realHessianD continuous_const)

private theorem measurableSet_K_nonstrict : MeasurableSet K_nonstrict := by
  have hEq : K_nonstrict =
      {x : ℝ × ℝ × ℝ × ℝ | 0 < x.1} ∩
      ({x | 0 < realHessianA x} ∩
      ({x | realHessianA x ≤ realHessianC x} ∩
      ({x | -realHessianA x ≤ realHessianB x} ∩
      ({x | realHessianB x ≤ realHessianA x} ∩
       {x | realHessianD x ≤ 1})))) := by
    ext x; simp [K_nonstrict]
  rw [hEq]
  refine (isOpen_lt continuous_const continuous_fst).measurableSet.inter ?_
  refine (isOpen_lt continuous_const continuous_realHessianA).measurableSet.inter ?_
  refine (isClosed_le continuous_realHessianA continuous_realHessianC).measurableSet.inter ?_
  refine (isClosed_le continuous_realHessianA.neg continuous_realHessianB).measurableSet.inter ?_
  exact (isClosed_le continuous_realHessianB continuous_realHessianA).measurableSet.inter
    (isClosed_le continuous_realHessianD continuous_const).measurableSet

private theorem isOpen_K_open (ε : ℝ) : IsOpen (K_open ε) :=
  (isOpen_lt continuous_const continuous_fst).inter isOpen_K_strict

private theorem isClosed_K_closed (ε : ℝ) : IsClosed (K_closed ε) := by
  have hEq : K_closed ε =
      {x : ℝ × ℝ × ℝ × ℝ | ε ≤ x.1} ∩
      ({x | (3 / 4 : ℝ) * ε ^ 2 ≤ realHessianA x} ∩
      ({x | realHessianA x ≤ realHessianC x} ∩
      ({x | -realHessianA x ≤ realHessianB x} ∩
      ({x | realHessianB x ≤ realHessianA x} ∩
       {x | realHessianD x ≤ 1})))) := by
    ext x; simp [K_closed]
  rw [hEq]
  refine (isClosed_le continuous_const continuous_fst).inter ?_
  refine (isClosed_le continuous_const continuous_realHessianA).inter ?_
  refine (isClosed_le continuous_realHessianA continuous_realHessianC).inter ?_
  refine (isClosed_le continuous_realHessianA.neg continuous_realHessianB).inter ?_
  exact (isClosed_le continuous_realHessianB continuous_realHessianA).inter
    (isClosed_le continuous_realHessianD continuous_const)

private theorem K_strict_subset_K_nonstrict : K_strict ⊆ K_nonstrict := by
  rintro x ⟨hp, ha, hac, hba1, hba2, hD⟩
  exact ⟨hp, ha, hac.le, hba1.le, hba2.le, hD.le⟩

private theorem K_open_subset_K_exact (ε : ℝ) : K_open ε ⊆ K_exact ε := by
  rintro x ⟨hp, _, ha, hac, hba1, hba2, hD⟩
  have hb2 : (realHessianB x) ^ 2 ≤ (realHessianA x) ^ 2 := by nlinarith
  have hac2 : (realHessianA x) ^ 2 ≤ realHessianA x * realHessianC x := by nlinarith
  have hD_pos : 0 < realHessianD x := by
    unfold realHessianD; nlinarith
  exact ⟨hp.le, ha, hac.le, hba1, hba2.le, fun heq => absurd heq hac.ne, hD_pos, hD.le⟩

private theorem K_exact_subset_K_closed {ε : ℝ} (hε : 0 < ε) : K_exact ε ⊆ K_closed ε := by
  rintro x ⟨hp, ha, hac, hba1, hba2, _, hD_pos, hD⟩
  have hb2 : (realHessianB x) ^ 2 ≤ (realHessianA x) ^ 2 := by nlinarith
  have hac2 : (realHessianA x) ^ 2 ≤ realHessianA x * realHessianC x := by nlinarith
  have h3a2 : 3 * (realHessianA x) ^ 2 ≤ realHessianD x := by
    unfold realHessianD; linarith
  have hsyz := real_hessian_syzygy x
  have h3p2 : 3 * x.1 ^ 2 ≤ 4 * realHessianA x := by
    have hmul : (3 * x.1 ^ 2) * (realHessianA x) ^ 2 ≤
        (4 * realHessianA x) * (realHessianA x) ^ 2 := by
      have hp2D : x.1 ^ 2 * (3 * (realHessianA x) ^ 2) ≤ x.1 ^ 2 * realHessianD x :=
        mul_le_mul_of_nonneg_left h3a2 (sq_nonneg _)
      nlinarith [sq_nonneg (2 * realHessianA x * x.2.1 - realHessianB x * x.1)]
    exact le_of_mul_le_mul_right hmul (sq_pos_of_pos ha)
  have ha_lo : (3 / 4 : ℝ) * ε ^ 2 ≤ realHessianA x := by
    have hεp : ε ^ 2 ≤ x.1 ^ 2 := pow_le_pow_left₀ hε.le hp 2
    linarith
  exact ⟨hp, ha_lo, hac, hba1.le, hba2, hD⟩

/-- Every point of `K_closed ε` (`0 < ε ≤ 1`) lies in the compact hypercube
`[-32 / ε⁸, 32 / ε⁸]⁴`. -/
private theorem K_closed_coord_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {x : ℝ × ℝ × ℝ × ℝ} (hx : x ∈ K_closed ε) :
    |x.1| ≤ 32 / ε ^ 8 ∧ |x.2.1| ≤ 32 / ε ^ 8 ∧
      |x.2.2.1| ≤ 32 / ε ^ 8 ∧ |x.2.2.2| ≤ 32 / ε ^ 8 := by
  rcases hx with ⟨hp_lo, ha_lo, hac, hba1, hba2, hD_hi⟩
  set p := x.1
  set q₁ := x.2.1
  set r₁ := x.2.2.1
  set s := x.2.2.2
  set a := realHessianA x
  set b := realHessianB x
  set c := realHessianC x
  set D := realHessianD x
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha_lo
  have hp_pos : 0 < p := lt_of_lt_of_le hε0 hp_lo
  have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith
  have hac2 : a ^ 2 ≤ a * c := by nlinarith
  have h3a2 : 3 * a ^ 2 ≤ D := by unfold D realHessianD; linarith
  have ha_le1 : a ≤ 1 := by nlinarith
  have hb_abs : |b| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsyz := real_hessian_syzygy x
  have hD_nn : 0 ≤ D := by nlinarith
  have hp_le2 : p ≤ 2 := by
    have h3p2 : 3 * p ^ 2 ≤ 4 * a := by
      have hmul : (3 * p ^ 2) * a ^ 2 ≤ (4 * a) * a ^ 2 := by
        have hp2D : p ^ 2 * (3 * a ^ 2) ≤ p ^ 2 * D :=
          mul_le_mul_of_nonneg_left h3a2 (sq_nonneg _)
        nlinarith [sq_nonneg (2 * a * q₁ - b * p)]
      exact le_of_mul_le_mul_right hmul (sq_pos_of_pos ha_pos)
    nlinarith
  have hU_abs : |2 * a * q₁ - b * p| ≤ 2 := by
    have hUsq : (2 * a * q₁ - b * p) ^ 2 ≤ 2 ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg p) hD_nn, pow_le_pow_left₀ ha_pos.le ha_le1 3]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hUsq (by norm_num))
  have hq_abs : |q₁| ≤ 3 / ε ^ 2 := by
    have hbp : |b * p| ≤ 2 := by
      rw [abs_mul, abs_of_pos hp_pos]
      nlinarith [abs_nonneg b]
    have h2aq : 2 * a * |q₁| ≤ 4 := by
      have htri : |2 * a * q₁| ≤ |2 * a * q₁ - b * p| + |b * p| := by
        simpa using abs_add_le (2 * a * q₁ - b * p) (b * p)
      rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * a)] at htri
      linarith
    have h32 : (3 / 2 : ℝ) * ε ^ 2 * |q₁| ≤ 2 * a * |q₁| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg q₁)
    rw [le_div_iff₀ (pow_pos hε0 2)]
    linarith
  have hr_abs : |r₁| ≤ 10 / ε ^ 5 := by
    have hpr : p * r₁ = q₁ ^ 2 - a := by unfold a realHessianA; ring
    have hεr : ε * |r₁| ≤ p * |r₁| := mul_le_mul_of_nonneg_right hp_lo (abs_nonneg r₁)
    have hpr_abs : p * |r₁| ≤ q₁ ^ 2 + a := by
      have h1 : |p * r₁| = p * |r₁| := by rw [abs_mul, abs_of_pos hp_pos]
      rw [← h1, hpr]
      calc |q₁ ^ 2 - a| ≤ |q₁ ^ 2| + |a| := abs_sub _ _
        _ = q₁ ^ 2 + a := by rw [abs_of_nonneg (sq_nonneg _), abs_of_pos ha_pos]
    have hq2 : q₁ ^ 2 ≤ 9 / ε ^ 4 := by
      have hsq : |q₁| ^ 2 ≤ (3 / ε ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hq_abs 2
      rw [sq_abs] at hsq
      calc q₁ ^ 2 ≤ (3 / ε ^ 2) ^ 2 := hsq
        _ = 9 / ε ^ 4 := by ring
    have h1_le : (1 : ℝ) ≤ 1 / ε ^ 4 := by
      rw [le_div_iff₀ (pow_pos hε0 4), one_mul]
      exact pow_le_one₀ hε0.le hε1
    have hsum : q₁ ^ 2 + a ≤ 10 / ε ^ 4 := by
      calc q₁ ^ 2 + a ≤ 9 / ε ^ 4 + 1 / ε ^ 4 := add_le_add hq2 (le_trans ha_le1 h1_le)
        _ = 10 / ε ^ 4 := by ring
    rw [le_div_iff₀ (pow_pos hε0 5)]
    have hmul : (ε * |r₁|) * ε ^ 4 ≤ (10 / ε ^ 4) * ε ^ 4 :=
      mul_le_mul_of_nonneg_right (le_trans hεr (le_trans hpr_abs hsum)) (by positivity)
    have hcancel : (10 / ε ^ 4) * ε ^ 4 = 10 := div_mul_cancel₀ 10 (pow_pos hε0 4).ne'
    nlinarith
  have hs_abs : |s| ≤ 31 / ε ^ 8 := by
    have hps : p * s = q₁ * r₁ - b := by unfold b realHessianB; ring
    have hεs : ε * |s| ≤ p * |s| := mul_le_mul_of_nonneg_right hp_lo (abs_nonneg s)
    have hps_abs : p * |s| ≤ |q₁| * |r₁| + |b| := by
      have h1 : |p * s| = p * |s| := by rw [abs_mul, abs_of_pos hp_pos]
      rw [← h1, hps]
      calc |q₁ * r₁ - b| ≤ |q₁ * r₁| + |b| := abs_sub _ _
        _ = |q₁| * |r₁| + |b| := by rw [abs_mul]
    have hqr : |q₁| * |r₁| ≤ 30 / ε ^ 7 := by
      calc |q₁| * |r₁| ≤ (3 / ε ^ 2) * (10 / ε ^ 5) :=
            mul_le_mul hq_abs hr_abs (abs_nonneg _) (by positivity)
        _ = 30 / ε ^ 7 := by ring
    have h1_le : (1 : ℝ) ≤ 1 / ε ^ 7 := by
      rw [le_div_iff₀ (pow_pos hε0 7), one_mul]
      exact pow_le_one₀ hε0.le hε1
    have hsum : |q₁| * |r₁| + |b| ≤ 31 / ε ^ 7 := by
      calc |q₁| * |r₁| + |b| ≤ 30 / ε ^ 7 + 1 / ε ^ 7 :=
            add_le_add hqr (le_trans hb_abs h1_le)
        _ = 31 / ε ^ 7 := by ring
    rw [le_div_iff₀ (pow_pos hε0 8)]
    have hmul : (ε * |s|) * ε ^ 7 ≤ (31 / ε ^ 7) * ε ^ 7 :=
      mul_le_mul_of_nonneg_right (le_trans hεs (le_trans hps_abs hsum)) (by positivity)
    have hcancel : (31 / ε ^ 7) * ε ^ 7 = 31 := div_mul_cancel₀ 31 (pow_pos hε0 7).ne'
    nlinarith
  have hε_pow : ∀ k : ℕ, k ≤ 8 → 1 / ε ^ k ≤ 1 / ε ^ 8 := by
    intro k hk
    refine one_div_le_one_div_of_le (pow_pos hε0 8) ?_
    calc ε ^ 8 = ε ^ k * ε ^ (8 - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
      _ ≤ ε ^ k * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hε0.le hε1) (by positivity)
      _ = ε ^ k := mul_one _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_of_pos hp_pos]
    have h0 := hε_pow 0 (by omega)
    simp only [pow_zero, div_one] at h0
    linarith [show 32 / ε ^ 8 = 32 * (1 / ε ^ 8) by ring]
  · have h2 := hε_pow 2 (by omega)
    linarith [show 3 / ε ^ 2 = 3 * (1 / ε ^ 2) by ring,
      show 32 / ε ^ 8 = 32 * (1 / ε ^ 8) by ring, show (0 : ℝ) < 1 / ε ^ 8 by positivity]
  · have h5 := hε_pow 5 (by omega)
    linarith [show 10 / ε ^ 5 = 10 * (1 / ε ^ 5) by ring,
      show 32 / ε ^ 8 = 32 * (1 / ε ^ 8) by ring, show (0 : ℝ) < 1 / ε ^ 8 by positivity]
  · linarith [show 31 / ε ^ 8 = 31 * (1 / ε ^ 8) by ring,
      show 32 / ε ^ 8 = 32 * (1 / ε ^ 8) by ring, show (0 : ℝ) < 1 / ε ^ 8 by positivity]

/-! ### 1D affine change-of-variables and elementary Lebesgue integrals -/

/-- Forward 1D affine substitution `x = m * y + c` (`m ≠ 0`) for Lebesgue `lintegral` on `ℝ`. -/
private theorem lintegral_subst_affine {m : ℝ} (hm : m ≠ 0) (c : ℝ)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x : ℝ, F x) = ENNReal.ofReal |m| * ∫⁻ y : ℝ, F (m * y + c) := by
  have htrans : (∫⁻ x : ℝ, F x) = ∫⁻ z : ℝ, F (z + c) :=
    (lintegral_add_right_eq_self F c).symm
  let G : ℝ → ℝ≥0∞ := fun z => F (z + c)
  have hG : Measurable G := hF.comp (measurable_add_const c)
  have hlin : (∫⁻ z : ℝ, G z ∂(Measure.map (m * ·) (volume : Measure ℝ))) =
      ∫⁻ y : ℝ, F (m * y + c) := by
    simpa [G] using lintegral_map hG (measurable_const_mul m)
  rw [Real.map_volume_mul_left hm, lintegral_smul_measure, smul_eq_mul] at hlin
  rw [htrans]
  calc (∫⁻ z : ℝ, G z)
      = 1 * ∫⁻ z : ℝ, G z := (one_mul _).symm
    _ = (ENNReal.ofReal |m| * ENNReal.ofReal |m⁻¹|) * ∫⁻ z : ℝ, G z := by
        rw [← ENNReal.ofReal_mul (abs_nonneg m), ← abs_mul, mul_inv_cancel₀ hm,
          abs_one, ENNReal.ofReal_one]
    _ = ENNReal.ofReal |m| * (ENNReal.ofReal |m⁻¹| * ∫⁻ z : ℝ, G z) := mul_assoc _ _ _
    _ = ENNReal.ofReal |m| * ∫⁻ y : ℝ, F (m * y + c) := by rw [hlin]

private theorem volume_quad_eq_iterated_lintegral {S : Set (ℝ × ℝ × ℝ × ℝ)}
    (hS : MeasurableSet S) :
    volume S =
      ∫⁻ p : ℝ, ∫⁻ q₁ : ℝ, ∫⁻ r₁ : ℝ, ∫⁻ s : ℝ,
        S.indicator (fun _ => (1 : ℝ≥0∞)) (p, q₁, r₁, s) := by
  let F : ℝ × ℝ × ℝ × ℝ → ℝ≥0∞ := S.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hS
  rw [← lintegral_indicator_one hS]
  change ∫⁻ x, F x = _
  rw [show (volume : Measure (ℝ × ℝ × ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod _ _,
    lintegral_prod F hF.aemeasurable]
  refine lintegral_congr fun p => ?_
  have hFp : Measurable (fun y : ℝ × ℝ × ℝ => F (p, y)) := by fun_prop
  rw [show (volume : Measure (ℝ × ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod _ _,
    lintegral_prod _ hFp.aemeasurable]
  refine lintegral_congr fun q₁ => ?_
  have hFpq : Measurable (fun z : ℝ × ℝ => F (p, q₁, z)) := by fun_prop
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod _ _,
    lintegral_prod _ hFpq.aemeasurable]

/-- `∫⁻ p in Ioo α β, p⁻² = 1/α - 1/β` for `0 < α ≤ β`. -/
private theorem setLIntegral_inv_sq_Ioo {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    (∫⁻ p in Set.Ioo α β, ENNReal.ofReal (1 / p ^ 2)) =
      ENNReal.ofReal (1 / α - 1 / β) := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc]
  have hcont_f : ContinuousOn (fun p : ℝ => 1 / p ^ 2) (Set.Icc α β) := by
    refine ContinuousOn.div continuousOn_const (continuousOn_pow 2) fun p hp => ?_
    have hp_pos : 0 < p := lt_of_lt_of_le hα hp.1
    exact (sq_pos_of_pos hp_pos).ne'
  have hint_Ioc : IntegrableOn (fun p : ℝ => 1 / p ^ 2) (Set.Ioc α β) volume :=
    hcont_f.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc
    (Filter.Eventually.of_forall fun p => by positivity),
    ← intervalIntegral.integral_of_le hαβ]
  have hF_cont : ContinuousOn (fun p : ℝ => -p⁻¹) (Set.Icc α β) := by
    refine (ContinuousOn.inv₀ continuousOn_id fun p hp => ?_).neg
    exact (lt_of_lt_of_le hα hp.1).ne'
  have hF_deriv : ∀ p ∈ Set.Ioo α β, HasDerivAt (fun x : ℝ => -x⁻¹) (1 / p ^ 2) p := by
    intro p hp
    have hp0 : p ≠ 0 := (lt_trans hα hp.1).ne'
    convert (hasDerivAt_inv hp0).neg using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hαβ hF_cont hF_deriv
    (hcont_f.intervalIntegrable_of_Icc hαβ)]
  congr 1
  ring

private theorem setLIntegral_inv_sq_Icc {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    (∫⁻ p in Set.Icc α β, ENNReal.ofReal (1 / p ^ 2)) =
      ENNReal.ofReal (1 / α - 1 / β) := by
  rw [← setLIntegral_congr Ioo_ae_eq_Icc]
  exact setLIntegral_inv_sq_Ioo hα hαβ

/-- `∫⁻ v in Ioo (-1) 1, 1 / √(1 - v²) = π` via monotone exhaustion by compact subintervals. -/
private theorem setLIntegral_inv_sqrt_unit :
    (∫⁻ v in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (1 / Real.sqrt (1 - v ^ 2))) =
      ENNReal.ofReal Real.pi := by
  let f : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal (1 / Real.sqrt (1 - v ^ 2))
  have hf_meas : Measurable f := by fun_prop
  let δ : ℕ → ℝ := fun n => 1 / ((n + 2 : ℕ) : ℝ)
  let I : ℕ → Set ℝ := fun n => Set.Ioc (-1 + δ n) (1 - δ n)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n => by dsimp [δ]; positivity
  have hδ_half : ∀ n : ℕ, δ n ≤ 1 / 2 := by
    intro n; dsimp [δ]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : (2 : ℕ) ≤ n + 2 := by omega
    exact_mod_cast this
  have hI_mono : Monotone I := by
    intro m n hmn
    have hδ_anti : δ n ≤ δ m := by
      dsimp [δ]
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast Nat.add_le_add_right hmn 2
    exact Set.Ioc_subset_Ioc (by linarith) (by linarith)
  have hI_union : (⋃ n : ℕ, I n) = Set.Ioo (-1 : ℝ) 1 := by
    ext v
    simp only [Set.mem_iUnion, I, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨n, h1, h2⟩
      have := hδ_pos n
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      let εv : ℝ := min ((v + 1) / 2) (1 - v)
      have hεv_pos : 0 < εv := lt_min (by linarith) (by linarith)
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / εv)
      have hδ_lt : δ n < εv := by
        dsimp [δ]
        rw [div_lt_iff₀ (by positivity)]
        have hlt : 1 / εv < ((n + 2 : ℕ) : ℝ) := lt_trans hn (by push_cast; linarith)
        have hmul := (div_lt_iff₀ hεv_pos).mp hlt
        linarith
      have hlt1 : δ n < (v + 1) / 2 := lt_of_lt_of_le hδ_lt (min_le_left _ _)
      have hle2 : δ n ≤ 1 - v := le_of_lt (lt_of_lt_of_le hδ_lt (min_le_right _ _))
      exact ⟨n, by linarith, by linarith⟩
  -- Pointwise supremum of `(I n).indicator f` is `(Ioo (-1) 1).indicator f`
  have hind_eq : (fun v => ⨆ n : ℕ, (I n).indicator f v) = (Set.Ioo (-1 : ℝ) 1).indicator f := by
    ext v
    rw [← hI_union]
    by_cases hv : v ∈ ⋃ n : ℕ, I n
    · rw [Set.indicator_of_mem hv]
      obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hv
      refine le_antisymm (iSup_le fun n => Set.indicator_le_self _ _ v) ?_
      exact le_iSup_of_le n₀ (by rw [Set.indicator_of_mem hn₀])
    · rw [Set.indicator_of_notMem hv]
      simp only [Set.mem_iUnion, not_exists] at hv
      simp [hv]
  -- Evaluate `∫⁻ v in I n, f v = ENNReal.ofReal (arcsin (1 - δ n) - arcsin (-1 + δ n))`
  have hIn_eval : ∀ n : ℕ,
      (∫⁻ v in I n, f v) =
        ENNReal.ofReal (Real.arcsin (1 - δ n) - Real.arcsin (-1 + δ n)) := by
    intro n
    have hle_end : -1 + δ n ≤ 1 - δ n := by linarith [hδ_half n]
    have hcont_g : ContinuousOn (fun v : ℝ => 1 / Real.sqrt (1 - v ^ 2))
        (Set.Icc (-1 + δ n) (1 - δ n)) := by
      refine ContinuousOn.div continuousOn_const
        (Real.continuous_sqrt.comp_continuousOn
          (continuousOn_const.sub (continuousOn_pow 2))) fun v hv => ?_
      have hv_lo := hv.1
      have hv_hi := hv.2
      have hδn := hδ_pos n
      have h1v2 : 0 < 1 - v ^ 2 := by nlinarith
      exact (Real.sqrt_pos.mpr h1v2).ne'
    have hint_Ioc : IntegrableOn (fun v : ℝ => 1 / Real.sqrt (1 - v ^ 2)) (I n) volume :=
      hcont_g.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    dsimp [f]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc
      (Filter.Eventually.of_forall fun v => by positivity),
      ← intervalIntegral.integral_of_le hle_end]
    have hderiv : ∀ v ∈ Set.Ioo (-1 + δ n) (1 - δ n),
        HasDerivAt Real.arcsin (1 / Real.sqrt (1 - v ^ 2)) v := by
      intro v hv
      have hδn := hδ_pos n
      exact Real.hasDerivAt_arcsin (by linarith [hv.1]) (by linarith [hv.2])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle_end
      Real.continuous_arcsin.continuousOn hderiv (hcont_g.intervalIntegrable_of_Icc hle_end)]
  -- Pass to `n → ∞` via `lintegral_iSup` and continuity of `Real.arcsin`
  have hlhs_eq : (∫⁻ v in Set.Ioo (-1 : ℝ) 1, f v) = ⨆ n : ℕ, ∫⁻ v in I n, f v := by
    rw [← lintegral_indicator measurableSet_Ioo, ← hind_eq]
    exact (lintegral_iSup (fun n => hf_meas.indicator measurableSet_Ioc)
      (fun m n hmn v =>
        (Set.indicator_le_indicator_of_subset (hI_mono hmn) (fun _ => zero_le)) v)).trans
      (iSup_congr fun n => lintegral_indicator measurableSet_Ioc _)
  have hlim_lhs : Tendsto (fun n : ℕ => ∫⁻ v in I n, f v) atTop
      (𝓝 (∫⁻ v in Set.Ioo (-1 : ℝ) 1, f v)) := by
    rw [hlhs_eq]
    exact tendsto_atTop_iSup fun m n hmn => lintegral_mono_set (hI_mono hmn)
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
      dsimp [δ]; push_cast; ring
  have hlim_rhs : Tendsto
      (fun n : ℕ => ENNReal.ofReal (Real.arcsin (1 - δ n) - Real.arcsin (-1 + δ n)))
      atTop (𝓝 (ENNReal.ofReal Real.pi)) := by
    have hreal : Tendsto (fun n : ℕ => Real.arcsin (1 - δ n) - Real.arcsin (-1 + δ n))
        atTop (𝓝 (Real.arcsin (1 - 0) - Real.arcsin (-1 + 0))) :=
      ((Real.continuous_arcsin.tendsto _).comp (tendsto_const_nhds.sub hδ_tendsto)).sub
        ((Real.continuous_arcsin.tendsto _).comp (tendsto_const_nhds.add hδ_tendsto))
    have hval : Real.arcsin (1 - 0) - Real.arcsin (-1 + 0) = Real.pi := by
      simp [Real.arcsin_one]
    rw [hval] at hreal
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  have hlim_lhs' : Tendsto
      (fun n : ℕ => ENNReal.ofReal (Real.arcsin (1 - δ n) - Real.arcsin (-1 + δ n)))
      atTop (𝓝 (∫⁻ v in Set.Ioo (-1 : ℝ) 1, f v)) :=
    hlim_lhs.congr hIn_eval
  exact tendsto_nhds_unique hlim_lhs' hlim_rhs

/-- `∫⁻ U in Ioo (-R) R, 1 / √(R² - U²) = π` for every `R > 0`. -/
private theorem setLIntegral_inv_sqrt_Ioo {R : ℝ} (hR : 0 < R) :
    (∫⁻ U in Set.Ioo (-R) R, ENNReal.ofReal (1 / Real.sqrt (R ^ 2 - U ^ 2))) =
      ENNReal.ofReal Real.pi := by
  have hm1 : Measurable ((Set.Ioo (-R) R).indicator
      (fun U : ℝ => ENNReal.ofReal (1 / Real.sqrt (R ^ 2 - U ^ 2)))) :=
    (by fun_prop : Measurable _).indicator measurableSet_Ioo
  have hm2 : Measurable ((Set.Ioo (-1 : ℝ) 1).indicator
      (fun v : ℝ => ENNReal.ofReal (1 / Real.sqrt (1 - v ^ 2)))) :=
    (by fun_prop : Measurable _).indicator measurableSet_Ioo
  rw [← lintegral_indicator measurableSet_Ioo,
    lintegral_subst_affine hR.ne' 0 hm1]
  simp only [add_zero, abs_of_pos hR]
  have hind : (fun v : ℝ =>
      (Set.Ioo (-R) R).indicator
        (fun U => ENNReal.ofReal (1 / Real.sqrt (R ^ 2 - U ^ 2))) (R * v)) =
      fun v : ℝ =>
        ENNReal.ofReal (1 / R) *
          (Set.Ioo (-1 : ℝ) 1).indicator
            (fun v => ENNReal.ofReal (1 / Real.sqrt (1 - v ^ 2))) v := by
    ext v
    have hmem : R * v ∈ Set.Ioo (-R) R ↔ v ∈ Set.Ioo (-1 : ℝ) 1 := by
      simp only [Set.mem_Ioo]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by nlinarith, by nlinarith⟩
    by_cases hv : v ∈ Set.Ioo (-1 : ℝ) 1
    · rw [Set.indicator_of_mem (hmem.mpr hv), Set.indicator_of_mem hv]
      have hsq : Real.sqrt (R ^ 2 - (R * v) ^ 2) = R * Real.sqrt (1 - v ^ 2) := by
        rw [show R ^ 2 - (R * v) ^ 2 = R ^ 2 * (1 - v ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
      rw [hsq, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    · rw [Set.indicator_of_notMem (mt hmem.mp hv), Set.indicator_of_notMem hv, mul_zero]
  rw [lintegral_congr (congr_fun hind), lintegral_const_mul _ hm2,
    lintegral_indicator measurableSet_Ioo, setLIntegral_inv_sqrt_unit,
    ← mul_assoc, ← ENNReal.ofReal_mul hR.le, mul_one_div_cancel hR.ne',
    ENNReal.ofReal_one, one_mul]

/-- `∫⁻ a in Ioo 0 (1 / c), (1 - c * a) = 1 / (2 * c)` for `c > 0`. -/
private theorem setLIntegral_linear_Ioo {c : ℝ} (hc : 0 < c) :
    (∫⁻ a in Set.Ioo 0 (1 / c), ENNReal.ofReal (1 - c * a)) =
      ENNReal.ofReal (1 / (2 * c)) := by
  have hle : (0 : ℝ) ≤ 1 / c := by positivity
  rw [setLIntegral_congr Ioo_ae_eq_Ioc]
  have hcont : ContinuousOn (fun a : ℝ => 1 - c * a) (Set.Icc 0 (1 / c)) := by fun_prop
  have hint : IntegrableOn (fun a : ℝ => 1 - c * a) (Set.Ioc 0 (1 / c)) volume :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn : ∀ᵐ a ∂(volume.restrict (Set.Ioc 0 (1 / c))), 0 ≤ 1 - c * a := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun a ha => ?_
    have : c * a ≤ 1 := by
      have := mul_le_mul_of_nonneg_left ha.2 hc.le
      rwa [mul_one_div_cancel hc.ne'] at this
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← intervalIntegral.integral_of_le hle]
  let F : ℝ → ℝ := fun a => a - (c / 2) * a ^ 2
  have hF_cont : ContinuousOn F (Set.Icc 0 (1 / c)) := by dsimp [F]; fun_prop
  have hF_deriv : ∀ a ∈ Set.Ioo 0 (1 / c), HasDerivAt F (1 - c * a) a := by
    intro a _
    dsimp [F]
    have h1 : HasDerivAt (fun x : ℝ => x) 1 a := hasDerivAt_id a
    have h2 : HasDerivAt (fun x : ℝ => (c / 2) * x ^ 2) (c * a) a := by
      convert (hasDerivAt_pow 2 a).const_mul (c / 2) using 1
      ring
    exact h1.sub h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hF_cont hF_deriv
    (hcont.intervalIntegrable_of_Icc hle)]
  dsimp [F]
  congr 1
  field_simp [hc.ne']
  ring

private theorem setLIntegral_linear_Ioc {c : ℝ} (hc : 0 < c) :
    (∫⁻ a in Set.Ioc 0 (1 / c), ENNReal.ofReal (1 - c * a)) =
      ENNReal.ofReal (1 / (2 * c)) := by
  rw [← setLIntegral_congr Ioo_ae_eq_Ioc]
  exact setLIntegral_linear_Ioo hc

/-- `∫⁻ u in Ioo (-1) 1, 1 / √(4 - u²) = π / 3`. -/
private theorem setLIntegral_inv_sqrt_four_sub_sq_Ioo :
    (∫⁻ u in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (1 / Real.sqrt (4 - u ^ 2))) =
      ENNReal.ofReal (Real.pi / 3) := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  rw [setLIntegral_congr Ioo_ae_eq_Ioc]
  have hcont : ContinuousOn (fun u : ℝ => 1 / Real.sqrt (4 - u ^ 2)) (Set.Icc (-1) 1) := by
    refine ContinuousOn.div continuousOn_const
      (Real.continuous_sqrt.comp_continuousOn
        (continuousOn_const.sub (continuousOn_pow 2))) fun u hu => ?_
    have : 0 < 4 - u ^ 2 := by nlinarith [hu.1, hu.2]
    exact (Real.sqrt_pos.mpr this).ne'
  have hint : IntegrableOn (fun u : ℝ => 1 / Real.sqrt (4 - u ^ 2)) (Set.Ioc (-1) 1) volume :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun u => by positivity),
    ← intervalIntegral.integral_of_le hle]
  let F : ℝ → ℝ := fun u => Real.arcsin (u / 2)
  have hF_cont : ContinuousOn F (Set.Icc (-1) 1) := by dsimp [F]; fun_prop
  have hF_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (1 / Real.sqrt (4 - u ^ 2)) u := by
    intro u hu
    dsimp [F]
    have hd1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) u := (hasDerivAt_id u).div_const 2
    have hd2 : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (u / 2) ^ 2)) (u / 2) :=
      Real.hasDerivAt_arcsin (by linarith [hu.1]) (by linarith [hu.2])
    have hcomp := hd2.comp u hd1
    have hrew : (1 / Real.sqrt (1 - (u / 2) ^ 2)) * (1 / 2) = 1 / Real.sqrt (4 - u ^ 2) := by
      have hsq : Real.sqrt (1 - (u / 2) ^ 2) = Real.sqrt (4 - u ^ 2) / 2 := by
        rw [show 1 - (u / 2) ^ 2 = (4 - u ^ 2) / 4 by ring, Real.sqrt_div (by nlinarith [hu.1, hu.2]),
          show Real.sqrt 4 = (2 : ℝ) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hpos : 0 < Real.sqrt (4 - u ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hu.1, hu.2])
      rw [hsq]
      field_simp [hpos.ne']
    rwa [hrew] at hcomp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hF_cont hF_deriv
    (hcont.intervalIntegrable_of_Icc hle)]
  dsimp [F]
  have harc : Real.arcsin ((1 : ℝ) / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have harc_neg : Real.arcsin ((-1 : ℝ) / 2) = -(Real.pi / 6) := by
    rw [show (-1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.arcsin_neg, harc]
  rw [harc, harc_neg]
  congr 1
  ring

private theorem setLIntegral_inv_sqrt_four_sub_sq_Icc :
    (∫⁻ u in Set.Icc (-1 : ℝ) 1, ENNReal.ofReal (1 / Real.sqrt (4 - u ^ 2))) =
      ENNReal.ofReal (Real.pi / 3) := by
  rw [← setLIntegral_congr Ioo_ae_eq_Icc]
  exact setLIntegral_inv_sqrt_four_sub_sq_Ioo

/-! ### 5-step Tonelli evaluation of `volume K_strict` and `volume K_nonstrict` -/

private noncomputable def invShear (p q₁ a b : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (p, q₁, (q₁ ^ 2 - a) / p, (q₁ * ((q₁ ^ 2 - a) / p) - b) / p)

private theorem invShear_identities {p : ℝ} (hp : 0 < p) (q₁ a b : ℝ) :
    (invShear p q₁ a b).1 = p ∧
      realHessianA (invShear p q₁ a b) = a ∧
      realHessianB (invShear p q₁ a b) = b ∧
      4 * a * (realHessianC (invShear p q₁ a b) - a) =
        realHessianD (invShear p q₁ a b) - (4 * a ^ 2 - b ^ 2) ∧
      realHessianD (invShear p q₁ a b) =
        (4 * a ^ 3 - (2 * a * q₁ - b * p) ^ 2) / p ^ 2 := by
  have hp0 : p ≠ 0 := hp.ne'
  have hA : realHessianA (invShear p q₁ a b) = a := by
    unfold realHessianA invShear; dsimp only; field_simp [hp0]; ring
  have hB : realHessianB (invShear p q₁ a b) = b := by
    unfold realHessianB invShear; dsimp only; field_simp [hp0]; ring
  have hCD : 4 * a * (realHessianC (invShear p q₁ a b) - a) =
      realHessianD (invShear p q₁ a b) - (4 * a ^ 2 - b ^ 2) := by
    unfold realHessianD; rw [hA, hB]; ring
  have hD : realHessianD (invShear p q₁ a b) =
      (4 * a ^ 3 - (2 * a * q₁ - b * p) ^ 2) / p ^ 2 := by
    have hsyz := real_hessian_syzygy (invShear p q₁ a b)
    have h1 : (invShear p q₁ a b).1 = p := rfl
    have h2 : (invShear p q₁ a b).2.1 = q₁ := rfl
    rw [h1, h2, hA, hB] at hsyz
    rw [eq_div_iff (sq_pos_of_pos hp).ne']
    linarith
  exact ⟨rfl, hA, hB, hCD, hD⟩

private def K_mode (strict : Bool) : Set (ℝ × ℝ × ℝ × ℝ) :=
  if strict then K_strict else K_nonstrict

private theorem measurableSet_K_mode (strict : Bool) : MeasurableSet (K_mode strict) := by
  cases strict
  · exact measurableSet_K_nonstrict
  · exact isOpen_K_strict.measurableSet

private def S_pqab (strict : Bool) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  if strict then
    {z | 0 < z.1.1 ∧ 0 < z.2.1 ∧ -z.2.1 < z.2.2 ∧ z.2.2 < z.2.1 ∧
         4 * z.2.1 ^ 2 - z.2.2 ^ 2 <
           (4 * z.2.1 ^ 3 - (2 * z.2.1 * z.1.2 - z.2.2 * z.1.1) ^ 2) / z.1.1 ^ 2 ∧
         (4 * z.2.1 ^ 3 - (2 * z.2.1 * z.1.2 - z.2.2 * z.1.1) ^ 2) / z.1.1 ^ 2 < 1}
  else
    {z | 0 < z.1.1 ∧ 0 < z.2.1 ∧ -z.2.1 ≤ z.2.2 ∧ z.2.2 ≤ z.2.1 ∧
         4 * z.2.1 ^ 2 - z.2.2 ^ 2 ≤
           (4 * z.2.1 ^ 3 - (2 * z.2.1 * z.1.2 - z.2.2 * z.1.1) ^ 2) / z.1.1 ^ 2 ∧
         (4 * z.2.1 ^ 3 - (2 * z.2.1 * z.1.2 - z.2.2 * z.1.1) ^ 2) / z.1.1 ^ 2 ≤ 1}

private theorem measurableSet_S_pqab (strict : Bool) : MeasurableSet (S_pqab strict) := by
  let fD : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z =>
    (4 * z.2.1 ^ 3 - (2 * z.2.1 * z.1.2 - z.2.2 * z.1.1) ^ 2) / z.1.1 ^ 2
  have hfD : Measurable fD := by dsimp [fD]; fun_prop
  cases strict
  · have hEq : S_pqab false =
        {z : (ℝ × ℝ) × (ℝ × ℝ) | 0 < z.1.1} ∩
        ({z | 0 < z.2.1} ∩
        ({z | -z.2.1 ≤ z.2.2} ∩
        ({z | z.2.2 ≤ z.2.1} ∩
        ({z | 4 * z.2.1 ^ 2 - z.2.2 ^ 2 ≤ fD z} ∩
         {z | fD z ≤ 1})))) := by
      ext z; simp [S_pqab, fD]
    rw [hEq]
    refine (isOpen_lt continuous_const (by fun_prop)).measurableSet.inter ?_
    refine (isOpen_lt continuous_const (by fun_prop)).measurableSet.inter ?_
    refine (isClosed_le (by fun_prop) (by fun_prop)).measurableSet.inter ?_
    refine (isClosed_le (by fun_prop) (by fun_prop)).measurableSet.inter ?_
    exact (measurableSet_le (by fun_prop) hfD).inter (measurableSet_le hfD measurable_const)
  · have hEq : S_pqab true =
        {z : (ℝ × ℝ) × (ℝ × ℝ) | 0 < z.1.1} ∩
        ({z | 0 < z.2.1} ∩
        ({z | -z.2.1 < z.2.2} ∩
        ({z | z.2.2 < z.2.1} ∩
        ({z | 4 * z.2.1 ^ 2 - z.2.2 ^ 2 < fD z} ∩
         {z | fD z < 1})))) := by
      ext z; simp [S_pqab, fD]
    rw [hEq]
    refine (isOpen_lt continuous_const (by fun_prop)).measurableSet.inter ?_
    refine (isOpen_lt continuous_const (by fun_prop)).measurableSet.inter ?_
    refine (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet.inter ?_
    refine (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet.inter ?_
    exact (measurableSet_lt (by fun_prop) hfD).inter (measurableSet_lt hfD measurable_const)

private theorem invShear_mem_K_mode_iff (strict : Bool) {p : ℝ} (hp : 0 < p) (q₁ a b : ℝ) :
    invShear p q₁ a b ∈ K_mode strict ↔ ((p, q₁), (a, b)) ∈ S_pqab strict := by
  obtain ⟨h1, hA, hB, hCD, hD⟩ := invShear_identities hp q₁ a b
  cases strict
  · simp only [K_mode, K_nonstrict, S_pqab, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred,
      h1, hA, hB]
    constructor
    · rintro ⟨_, ha, hac, hb1, hb2, hD1⟩
      have hlo : 4 * a ^ 2 - b ^ 2 ≤ realHessianD (invShear p q₁ a b) := by nlinarith
      rw [hD] at hlo hD1
      exact ⟨hp, ha, hb1, hb2, hlo, hD1⟩
    · rintro ⟨_, ha, hb1, hb2, hlo, hD1⟩
      rw [← hD] at hlo hD1
      have hac : a ≤ realHessianC (invShear p q₁ a b) := by
        have : 0 ≤ 4 * a * (realHessianC (invShear p q₁ a b) - a) := by linarith
        have hpos : 0 < 4 * a := by linarith
        nlinarith
      exact ⟨hp, ha, hac, hb1, hb2, hD1⟩
  · simp only [K_mode, K_strict, S_pqab, ↓reduceIte, Set.mem_ofPred, h1, hA, hB]
    constructor
    · rintro ⟨_, ha, hac, hb1, hb2, hD1⟩
      have hlo : 4 * a ^ 2 - b ^ 2 < realHessianD (invShear p q₁ a b) := by nlinarith
      rw [hD] at hlo hD1
      exact ⟨hp, ha, hb1, hb2, hlo, hD1⟩
    · rintro ⟨_, ha, hb1, hb2, hlo, hD1⟩
      rw [← hD] at hlo hD1
      have hac : a < realHessianC (invShear p q₁ a b) := by
        have : 0 < 4 * a * (realHessianC (invShear p q₁ a b) - a) := by linarith
        have hpos : 0 < 4 * a := by linarith
        nlinarith
      exact ⟨hp, ha, hac, hb1, hb2, hD1⟩

private def S_ab (strict : Bool) : Set (ℝ × ℝ) :=
  if strict then
    {ab | 0 < ab.1 ∧ -ab.1 < ab.2 ∧ ab.2 < ab.1 ∧ 4 * ab.1 ^ 2 - ab.2 ^ 2 < 1}
  else
    {ab | 0 < ab.1 ∧ -ab.1 ≤ ab.2 ∧ ab.2 ≤ ab.1 ∧ 4 * ab.1 ^ 2 - ab.2 ^ 2 ≤ 1}

private theorem measurableSet_S_ab (strict : Bool) : MeasurableSet (S_ab strict) := by
  cases strict
  · have hEq : S_ab false =
        {ab : ℝ × ℝ | 0 < ab.1} ∩ ({ab | -ab.1 ≤ ab.2} ∩ ({ab | ab.2 ≤ ab.1} ∩
        {ab | 4 * ab.1 ^ 2 - ab.2 ^ 2 ≤ 1})) := by ext ab; simp [S_ab]
    rw [hEq]
    refine (isOpen_lt continuous_const continuous_fst).measurableSet.inter ?_
    refine (isClosed_le continuous_fst.neg continuous_snd).measurableSet.inter ?_
    exact (isClosed_le continuous_snd continuous_fst).measurableSet.inter
      (isClosed_le (by fun_prop) continuous_const).measurableSet
  · have hEq : S_ab true =
        {ab : ℝ × ℝ | 0 < ab.1} ∩ ({ab | -ab.1 < ab.2} ∩ ({ab | ab.2 < ab.1} ∩
        {ab | 4 * ab.1 ^ 2 - ab.2 ^ 2 < 1})) := by ext ab; simp [S_ab]
    rw [hEq]
    refine (isOpen_lt continuous_const continuous_fst).measurableSet.inter ?_
    refine (isOpen_lt continuous_fst.neg continuous_snd).measurableSet.inter ?_
    exact (isOpen_lt continuous_snd continuous_fst).measurableSet.inter
      (isOpen_lt (by fun_prop) continuous_const).measurableSet

/-- Inner `(p, q₁)` integral for fixed `(a, b)`: evaluates to
`(π / (2 a)) * (1 - √(4 a² - b²))` on `S_ab strict`, and `0` outside `S_ab strict`. -/
private theorem inner_pq_lintegral_eq (strict : Bool) (a b : ℝ) :
    (∫⁻ p : ℝ, ∫⁻ q₁ : ℝ,
      (S_pqab strict).indicator
        (fun z => ENNReal.ofReal (1 / z.1.1 ^ 2)) ((p, q₁), (a, b))) =
      (S_ab strict).indicator
        (fun ab => ENNReal.ofReal
          ((Real.pi / (2 * ab.1)) * (1 - Real.sqrt (4 * ab.1 ^ 2 - ab.2 ^ 2)))) (a, b) := by
  by_cases hab : (a, b) ∈ S_ab strict
  · rw [Set.indicator_of_mem hab]
    have ha_pos : 0 < a := by cases strict <;> exact hab.1
    have hb2_le : b ^ 2 ≤ a ^ 2 := by
      cases strict
      · nlinarith [hab.2.1, hab.2.2.1]
      · nlinarith [hab.2.1, hab.2.2.1]
    set D₀ : ℝ := 4 * a ^ 2 - b ^ 2
    have hD₀_pos : 0 < D₀ := by dsimp [D₀]; nlinarith
    have hD₀_le1 : D₀ ≤ 1 := by
      cases strict
      · exact hab.2.2.2
      · exact hab.2.2.2.le
    set R : ℝ := 2 * a * Real.sqrt a
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have hR_sq : R ^ 2 = 4 * a ^ 3 := by
      dsimp [R]
      calc (2 * a * Real.sqrt a) ^ 2 = 4 * a ^ 2 * (Real.sqrt a) ^ 2 := by ring
        _ = 4 * a ^ 2 * a := by rw [Real.sq_sqrt ha_pos.le]
        _ = 4 * a ^ 3 := by ring
    -- Substitute `q₁ = (1 / (2 * a)) * U + (b * p) / (2 * a)` inside `∫⁻ q₁`
    let SpU : Set (ℝ × ℝ) :=
      if strict then
        {pU | pU.2 ∈ Set.Ioo (-R) R ∧
              pU.1 ∈ Set.Ioo (Real.sqrt (R ^ 2 - pU.2 ^ 2))
                (Real.sqrt (R ^ 2 - pU.2 ^ 2) / Real.sqrt D₀)}
      else
        {pU | pU.2 ∈ Set.Ioo (-R) R ∧
              pU.1 ∈ Set.Icc (Real.sqrt (R ^ 2 - pU.2 ^ 2))
                (Real.sqrt (R ^ 2 - pU.2 ^ 2) / Real.sqrt D₀)}
    let H_pU : ℝ × ℝ → ℝ≥0∞ := SpU.indicator (fun pU => ENNReal.ofReal (1 / pU.1 ^ 2))
    have hH_meas : Measurable H_pU := by
      dsimp [H_pU, SpU]
      refine (by fun_prop : Measurable _).indicator ?_
      cases strict
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hEq : {pU : ℝ × ℝ | pU.2 ∈ Set.Ioo (-R) R ∧
            pU.1 ∈ Set.Icc (Real.sqrt (R ^ 2 - pU.2 ^ 2))
              (Real.sqrt (R ^ 2 - pU.2 ^ 2) / Real.sqrt D₀)} =
            ({pU : ℝ × ℝ | -R < pU.2} ∩ {pU | pU.2 < R}) ∩
            ({pU | Real.sqrt (R ^ 2 - pU.2 ^ 2) ≤ pU.1} ∩
             {pU | pU.1 ≤ Real.sqrt (R ^ 2 - pU.2 ^ 2) / Real.sqrt D₀}) := by
          ext pU; simp [Set.mem_Ioo, Set.mem_Icc, and_assoc]
        rw [hEq]
        refine ((isOpen_lt continuous_const continuous_snd).measurableSet.inter
          (isOpen_lt continuous_snd continuous_const).measurableSet).inter ?_
        exact (isClosed_le (by fun_prop) continuous_fst).measurableSet.inter
          (isClosed_le continuous_fst (by fun_prop)).measurableSet
      · simp only [↓reduceIte]
        have hEq : {pU : ℝ × ℝ | pU.2 ∈ Set.Ioo (-R) R ∧
            pU.1 ∈ Set.Ioo (Real.sqrt (R ^ 2 - pU.2 ^ 2))
              (Real.sqrt (R ^ 2 - pU.2 ^ 2) / Real.sqrt D₀)} =
            ({pU : ℝ × ℝ | -R < pU.2} ∩ {pU | pU.2 < R}) ∩
            ({pU | Real.sqrt (R ^ 2 - pU.2 ^ 2) < pU.1} ∩
             {pU | pU.1 < Real.sqrt (R ^ 2 - pU.2 ^ 2) / Real.sqrt D₀}) := by
          ext pU; simp [Set.mem_Ioo, and_assoc]
        rw [hEq]
        refine ((isOpen_lt continuous_const continuous_snd).measurableSet.inter
          (isOpen_lt continuous_snd continuous_const).measurableSet).inter ?_
        exact (isOpen_lt (by fun_prop) continuous_fst).measurableSet.inter
          (isOpen_lt continuous_fst (by fun_prop)).measurableSet
    have hp_step : ∀ p : ℝ,
        (∫⁻ q₁ : ℝ, (S_pqab strict).indicator
          (fun z => ENNReal.ofReal (1 / z.1.1 ^ 2)) ((p, q₁), (a, b))) =
        ENNReal.ofReal (1 / (2 * a)) * ∫⁻ U : ℝ, H_pU (p, U) := by
      intro p
      have h2a_ne : (1 : ℝ) / (2 * a) ≠ 0 := by positivity
      have hmeas_q : Measurable (fun q₁ : ℝ =>
          (S_pqab strict).indicator
            (fun z => ENNReal.ofReal (1 / z.1.1 ^ 2)) ((p, q₁), (a, b))) :=
        ((by fun_prop : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
          ENNReal.ofReal (1 / z.1.1 ^ 2))).indicator (measurableSet_S_pqab strict)).comp
          (by fun_prop)
      rw [lintegral_subst_affine h2a_ne ((b * p) / (2 * a)) hmeas_q,
        abs_of_pos (by positivity : 0 < (1 : ℝ) / (2 * a))]
      congr 1
      refine lintegral_congr fun U => ?_
      set qU : ℝ := (1 / (2 * a)) * U + (b * p) / (2 * a)
      have h2aq : 2 * a * qU - b * p = U := by
        dsimp [qU]; field_simp [ha_pos.ne']; ring
      -- Check equivalence of membership
      have hiff : ((p, qU), (a, b)) ∈ S_pqab strict ↔ (p, U) ∈ SpU := by
        dsimp [SpU]
        cases strict
        · simp only [S_pqab, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred, h2aq,
            Set.mem_Ioo, Set.mem_Icc]
          rw [← hR_sq]
          constructor
          · rintro ⟨hp, _, _, _, hlo, hhi⟩
            have hW_pos : 0 < R ^ 2 - U ^ 2 := by
              have : 0 < D₀ * p ^ 2 := mul_pos hD₀_pos (sq_pos_of_pos hp)
              have h1 : D₀ * p ^ 2 ≤ R ^ 2 - U ^ 2 := (le_div_iff₀ (sq_pos_of_pos hp)).mp hlo
              linarith
            have hU_abs : -R < U ∧ U < R := by
              have : U ^ 2 < R ^ 2 := by linarith
              exact abs_lt.mp (by
                have h1 : |U| < |R| := sq_lt_sq.mp this
                rwa [abs_of_pos hR_pos] at h1)
            have hp_lo : Real.sqrt (R ^ 2 - U ^ 2) ≤ p := by
              have : R ^ 2 - U ^ 2 ≤ p ^ 2 := (div_le_one (sq_pos_of_pos hp)).mp hhi
              simpa [Real.sqrt_sq hp.le] using Real.sqrt_le_sqrt this
            have hp_hi : p ≤ Real.sqrt (R ^ 2 - U ^ 2) / Real.sqrt D₀ := by
              have : p ^ 2 ≤ (R ^ 2 - U ^ 2) / D₀ := by
                rw [le_div_iff₀ hD₀_pos]
                have h1 := (le_div_iff₀ (sq_pos_of_pos hp)).mp hlo
                linarith
              have hsq := Real.sqrt_le_sqrt this
              rwa [Real.sqrt_sq hp.le, Real.sqrt_div hW_pos.le] at hsq
            exact ⟨hU_abs, hp_lo, hp_hi⟩
          · rintro ⟨⟨hU1, hU2⟩, hp_lo, hp_hi⟩
            have hW_pos : 0 < R ^ 2 - U ^ 2 := by nlinarith
            have hp_pos : 0 < p := lt_of_lt_of_le (Real.sqrt_pos.mpr hW_pos) hp_lo
            have hhi : (R ^ 2 - U ^ 2) / p ^ 2 ≤ 1 := by
              rw [div_le_one (sq_pos_of_pos hp_pos), ← Real.sq_sqrt hW_pos.le]
              exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hp_lo 2
            have hlo : D₀ ≤ (R ^ 2 - U ^ 2) / p ^ 2 := by
              rw [le_div_iff₀ (sq_pos_of_pos hp_pos)]
              rw [← Real.sqrt_div hW_pos.le] at hp_hi
              have hsq := pow_le_pow_left₀ hp_pos.le hp_hi 2
              rw [Real.sq_sqrt (by positivity)] at hsq
              have h1 := (le_div_iff₀ hD₀_pos).mp hsq
              linarith
            exact ⟨hp_pos, ha_pos, hab.2.1, hab.2.2.1, hlo, hhi⟩
        · simp only [S_pqab, ↓reduceIte, Set.mem_ofPred, h2aq, Set.mem_Ioo]
          rw [← hR_sq]
          constructor
          · rintro ⟨hp, _, _, _, hlo, hhi⟩
            have hW_pos : 0 < R ^ 2 - U ^ 2 := by
              have : 0 < D₀ * p ^ 2 := mul_pos hD₀_pos (sq_pos_of_pos hp)
              have h1 : D₀ * p ^ 2 < R ^ 2 - U ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hp)).mp hlo
              linarith
            have hU_abs : -R < U ∧ U < R := by
              have : U ^ 2 < R ^ 2 := by linarith
              exact abs_lt.mp (by
                have h1 : |U| < |R| := sq_lt_sq.mp this
                rwa [abs_of_pos hR_pos] at h1)
            have hp_lo : Real.sqrt (R ^ 2 - U ^ 2) < p := by
              have : R ^ 2 - U ^ 2 < p ^ 2 := (div_lt_one (sq_pos_of_pos hp)).mp hhi
              exact (Real.sqrt_lt' hp).mpr this
            have hp_hi : p < Real.sqrt (R ^ 2 - U ^ 2) / Real.sqrt D₀ := by
              have : p ^ 2 < (R ^ 2 - U ^ 2) / D₀ := by
                rw [lt_div_iff₀ hD₀_pos]
                have h1 := (lt_div_iff₀ (sq_pos_of_pos hp)).mp hlo
                linarith
              rw [← Real.sqrt_div hW_pos.le]
              exact (Real.lt_sqrt hp.le).mpr this
            exact ⟨hU_abs, hp_lo, hp_hi⟩
          · rintro ⟨⟨hU1, hU2⟩, hp_lo, hp_hi⟩
            have hW_pos : 0 < R ^ 2 - U ^ 2 := by nlinarith
            have hp_pos : 0 < p := lt_trans (Real.sqrt_pos.mpr hW_pos) hp_lo
            have hhi : (R ^ 2 - U ^ 2) / p ^ 2 < 1 := by
              rw [div_lt_one (sq_pos_of_pos hp_pos)]
              exact (Real.sqrt_lt' hp_pos).mp hp_lo
            have hlo : D₀ < (R ^ 2 - U ^ 2) / p ^ 2 := by
              rw [lt_div_iff₀ (sq_pos_of_pos hp_pos)]
              rw [← Real.sqrt_div hW_pos.le] at hp_hi
              have hsq : p ^ 2 < (R ^ 2 - U ^ 2) / D₀ := (Real.lt_sqrt hp_pos.le).mp hp_hi
              have h1 := (lt_div_iff₀ hD₀_pos).mp hsq
              linarith
            exact ⟨hp_pos, ha_pos, hab.2.1, hab.2.2.1, hlo, hhi⟩
      dsimp [H_pU]
      by_cases hm : ((p, qU), (a, b)) ∈ S_pqab strict
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hiff.mp hm)]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hiff.mpr hm)]
    have hH_ae : AEMeasurable (Function.uncurry fun p U => H_pU (p, U))
        ((volume : Measure ℝ).prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hH_meas.aemeasurable
    rw [lintegral_congr hp_step, lintegral_const_mul _ hH_meas.lintegral_prod_right',
      lintegral_lintegral_swap hH_ae]
    -- Evaluate inner `∫⁻ p` for each `U`, then `∫⁻ U`
    have hD₀_sqrt_pos : 0 < Real.sqrt D₀ := Real.sqrt_pos.mpr hD₀_pos
    have hD₀_sqrt_le1 : Real.sqrt D₀ ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hD₀_le1
    have hU_step : (fun U : ℝ => ∫⁻ p : ℝ, H_pU (p, U)) =
        (Set.Ioo (-R) R).indicator (fun U =>
          ENNReal.ofReal (1 - Real.sqrt D₀) *
            ENNReal.ofReal (1 / Real.sqrt (R ^ 2 - U ^ 2))) := by
      ext U
      by_cases hU : U ∈ Set.Ioo (-R) R
      · rw [Set.indicator_of_mem hU]
        have hW_pos : 0 < R ^ 2 - U ^ 2 := by nlinarith [hU.1, hU.2]
        have hW_sqrt_pos : 0 < Real.sqrt (R ^ 2 - U ^ 2) := Real.sqrt_pos.mpr hW_pos
        have hαβ : Real.sqrt (R ^ 2 - U ^ 2) ≤ Real.sqrt (R ^ 2 - U ^ 2) / Real.sqrt D₀ := by
          rw [le_div_iff₀ hD₀_sqrt_pos]
          nlinarith
        have hsub_eq : 1 / Real.sqrt (R ^ 2 - U ^ 2) -
            1 / (Real.sqrt (R ^ 2 - U ^ 2) / Real.sqrt D₀) =
            (1 - Real.sqrt D₀) * (1 / Real.sqrt (R ^ 2 - U ^ 2)) := by
          field_simp [hW_sqrt_pos.ne', hD₀_sqrt_pos.ne']
        cases strict
        · have hind_p : (fun p : ℝ => H_pU (p, U)) =
              (Set.Icc (Real.sqrt (R ^ 2 - U ^ 2))
                (Real.sqrt (R ^ 2 - U ^ 2) / Real.sqrt D₀)).indicator
                (fun p => ENNReal.ofReal (1 / p ^ 2)) := by
            ext p; dsimp [H_pU, SpU]
            by_cases hp : p ∈ Set.Icc (Real.sqrt (R ^ 2 - U ^ 2))
                (Real.sqrt (R ^ 2 - U ^ 2) / Real.sqrt D₀)
            · have hpU : (p, U) ∈ {pU : ℝ × ℝ | pU.2 ∈ Set.Ioo (-R) R ∧
                  pU.1 ∈ Set.Icc (Real.sqrt (R ^ 2 - pU.2 ^ 2))
                    (Real.sqrt (R ^ 2 - pU.2 ^ 2) / Real.sqrt D₀)} := ⟨hU, hp⟩
              rw [Set.indicator_of_mem hpU, Set.indicator_of_mem hp]
            · have hpU : (p, U) ∉ {pU : ℝ × ℝ | pU.2 ∈ Set.Ioo (-R) R ∧
                  pU.1 ∈ Set.Icc (Real.sqrt (R ^ 2 - pU.2 ^ 2))
                    (Real.sqrt (R ^ 2 - pU.2 ^ 2) / Real.sqrt D₀)} := fun h => hp h.2
              rw [Set.indicator_of_notMem hpU, Set.indicator_of_notMem hp]
          rw [lintegral_congr (congr_fun hind_p), lintegral_indicator measurableSet_Icc,
            setLIntegral_inv_sq_Icc hW_sqrt_pos hαβ, hsub_eq,
            ENNReal.ofReal_mul (by linarith)]
        · have hind_p : (fun p : ℝ => H_pU (p, U)) =
              (Set.Ioo (Real.sqrt (R ^ 2 - U ^ 2))
                (Real.sqrt (R ^ 2 - U ^ 2) / Real.sqrt D₀)).indicator
                (fun p => ENNReal.ofReal (1 / p ^ 2)) := by
            ext p; dsimp [H_pU, SpU]
            by_cases hp : p ∈ Set.Ioo (Real.sqrt (R ^ 2 - U ^ 2))
                (Real.sqrt (R ^ 2 - U ^ 2) / Real.sqrt D₀)
            · have hpU : (p, U) ∈ {pU : ℝ × ℝ | pU.2 ∈ Set.Ioo (-R) R ∧
                  pU.1 ∈ Set.Ioo (Real.sqrt (R ^ 2 - pU.2 ^ 2))
                    (Real.sqrt (R ^ 2 - pU.2 ^ 2) / Real.sqrt D₀)} := ⟨hU, hp⟩
              rw [Set.indicator_of_mem hpU, Set.indicator_of_mem hp]
            · have hpU : (p, U) ∉ {pU : ℝ × ℝ | pU.2 ∈ Set.Ioo (-R) R ∧
                  pU.1 ∈ Set.Ioo (Real.sqrt (R ^ 2 - pU.2 ^ 2))
                    (Real.sqrt (R ^ 2 - pU.2 ^ 2) / Real.sqrt D₀)} := fun h => hp h.2
              rw [Set.indicator_of_notMem hpU, Set.indicator_of_notMem hp]
          rw [lintegral_congr (congr_fun hind_p), lintegral_indicator measurableSet_Ioo,
            setLIntegral_inv_sq_Ioo hW_sqrt_pos hαβ, hsub_eq,
            ENNReal.ofReal_mul (by linarith)]
      · rw [Set.indicator_of_notMem hU]
        have hzero : (fun p : ℝ => H_pU (p, U)) = fun _ => 0 := by
          ext p; dsimp [H_pU, SpU]
          cases strict
          · have hnot : (p, U) ∉ {pU : ℝ × ℝ | pU.2 ∈ Set.Ioo (-R) R ∧
                pU.1 ∈ Set.Icc (Real.sqrt (R ^ 2 - pU.2 ^ 2))
                  (Real.sqrt (R ^ 2 - pU.2 ^ 2) / Real.sqrt D₀)} := fun h => hU h.1
            exact Set.indicator_of_notMem hnot _
          · have hnot : (p, U) ∉ {pU : ℝ × ℝ | pU.2 ∈ Set.Ioo (-R) R ∧
                pU.1 ∈ Set.Ioo (Real.sqrt (R ^ 2 - pU.2 ^ 2))
                  (Real.sqrt (R ^ 2 - pU.2 ^ 2) / Real.sqrt D₀)} := fun h => hU h.1
            exact Set.indicator_of_notMem hnot _
        rw [lintegral_congr (congr_fun hzero), lintegral_zero]
    rw [lintegral_congr (congr_fun hU_step)]
    have hm_U : Measurable ((Set.Ioo (-R) R).indicator
        (fun U : ℝ => ENNReal.ofReal (1 / Real.sqrt (R ^ 2 - U ^ 2)))) :=
      (by fun_prop : Measurable _).indicator measurableSet_Ioo
    have hpull : (fun U : ℝ =>
        (Set.Ioo (-R) R).indicator (fun U =>
          ENNReal.ofReal (1 - Real.sqrt D₀) *
            ENNReal.ofReal (1 / Real.sqrt (R ^ 2 - U ^ 2))) U) =
        fun U : ℝ =>
          ENNReal.ofReal (1 - Real.sqrt D₀) *
            (Set.Ioo (-R) R).indicator
              (fun U => ENNReal.ofReal (1 / Real.sqrt (R ^ 2 - U ^ 2))) U := by
      ext U
      by_cases hU : U ∈ Set.Ioo (-R) R
      · simp [hU]
      · simp [hU]
    rw [lintegral_congr (congr_fun hpull), lintegral_const_mul _ hm_U,
      lintegral_indicator measurableSet_Ioo, setLIntegral_inv_sqrt_Ioo hR_pos,
      ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [D₀]
    ring
  · rw [Set.indicator_of_notMem hab]
    have hzero : ∀ p q₁ : ℝ, ((p, q₁), (a, b)) ∉ S_pqab strict := by
      intro p q₁ hmem
      apply hab
      cases strict
      · exact ⟨hmem.2.1, hmem.2.2.1, hmem.2.2.2.1, le_trans hmem.2.2.2.2.1 hmem.2.2.2.2.2⟩
      · exact ⟨hmem.2.1, hmem.2.2.1, hmem.2.2.2.1, lt_trans hmem.2.2.2.2.1 hmem.2.2.2.2.2⟩
    simp [Set.indicator_of_notMem (hzero _ _)]

/-- Unified 5-step Tonelli evaluation: `volume (K_mode strict) = ENNReal.ofReal (π² / 12)`. -/
private theorem volume_K_mode_eq (strict : Bool) :
    volume (K_mode strict) = ENNReal.ofReal (Real.pi ^ 2 / 12) := by
  rw [volume_quad_eq_iterated_lintegral (measurableSet_K_mode strict)]
  -- Step 1 & 2: affine shears `s = (-1 / p) * b + q₁ r₁ / p` and `r₁ = (-1 / p) * a + q₁² / p`
  have hp_shear : ∀ p : ℝ,
      (∫⁻ q₁ : ℝ, ∫⁻ r₁ : ℝ, ∫⁻ s : ℝ,
        (K_mode strict).indicator (fun _ => (1 : ℝ≥0∞)) (p, q₁, r₁, s)) =
      ∫⁻ q₁ : ℝ, ∫⁻ a : ℝ, ∫⁻ b : ℝ,
        (S_pqab strict).indicator
          (fun z => ENNReal.ofReal (1 / z.1.1 ^ 2)) ((p, q₁), (a, b)) := by
    intro p
    by_cases hp : 0 < p
    · have hm_p : (-1 : ℝ) / p ≠ 0 := by
        rw [div_ne_zero_iff]; exact ⟨by norm_num, hp.ne'⟩
      have habs_p : |(-1 : ℝ) / p| = 1 / p := by
        rw [abs_div, abs_neg, abs_one, abs_of_pos hp]
      refine lintegral_congr fun q₁ => ?_
      have hmeas_r : Measurable (fun r₁ : ℝ =>
          ∫⁻ s : ℝ, (K_mode strict).indicator (fun _ => (1 : ℝ≥0∞)) (p, q₁, r₁, s)) := by
        have hm4 : Measurable (fun rs : ℝ × ℝ =>
            (K_mode strict).indicator (fun _ => (1 : ℝ≥0∞)) (p, q₁, rs.1, rs.2)) :=
          (measurable_const.indicator (measurableSet_K_mode strict)).comp (by fun_prop)
        exact hm4.lintegral_prod_right'
      have hr_step : ∀ r₁ : ℝ,
          (∫⁻ s : ℝ, (K_mode strict).indicator (fun _ => (1 : ℝ≥0∞)) (p, q₁, r₁, s)) =
          ENNReal.ofReal (1 / p) *
            ∫⁻ b : ℝ, (K_mode strict).indicator (fun _ => (1 : ℝ≥0∞))
              (p, q₁, r₁, (q₁ * r₁ - b) / p) := by
        intro r₁
        have hms : Measurable (fun s : ℝ =>
            (K_mode strict).indicator (fun _ => (1 : ℝ≥0∞)) (p, q₁, r₁, s)) :=
          (measurable_const.indicator (measurableSet_K_mode strict)).comp (by fun_prop)
        rw [lintegral_subst_affine hm_p ((q₁ * r₁) / p) hms, habs_p]
        congr 1
        refine lintegral_congr fun b => ?_
        congr 1
        have : (-1 : ℝ) / p * b + q₁ * r₁ / p = (q₁ * r₁ - b) / p := by ring
        rw [this]
      rw [lintegral_subst_affine hm_p (q₁ ^ 2 / p) hmeas_r, habs_p]
      have ha_step : ∀ a : ℝ,
          (∫⁻ s : ℝ, (K_mode strict).indicator (fun _ => (1 : ℝ≥0∞))
            (p, q₁, (-1 / p) * a + q₁ ^ 2 / p, s)) =
          ENNReal.ofReal (1 / p) *
            ∫⁻ b : ℝ, (S_pqab strict).indicator (fun _ => (1 : ℝ≥0∞)) ((p, q₁), (a, b)) := by
        intro a
        have hra : (-1 : ℝ) / p * a + q₁ ^ 2 / p = (q₁ ^ 2 - a) / p := by ring
        rw [hra, hr_step ((q₁ ^ 2 - a) / p)]
        congr 1
        refine lintegral_congr fun b => ?_
        have hiff := invShear_mem_K_mode_iff strict hp q₁ a b
        change (K_mode strict).indicator (fun _ => (1 : ℝ≥0∞)) (invShear p q₁ a b) = _
        by_cases hm : ((p, q₁), (a, b)) ∈ S_pqab strict
        · rw [Set.indicator_of_mem (hiff.mpr hm), Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem (mt hiff.mp hm), Set.indicator_of_notMem hm]
      rw [lintegral_congr ha_step]
      have hmb : Measurable (fun a : ℝ =>
          ∫⁻ b : ℝ, (S_pqab strict).indicator (fun _ => (1 : ℝ≥0∞)) ((p, q₁), (a, b))) := by
        have hm2 : Measurable (fun ab : ℝ × ℝ =>
            (S_pqab strict).indicator (fun _ => (1 : ℝ≥0∞)) ((p, q₁), ab)) :=
          (measurable_const.indicator (measurableSet_S_pqab strict)).comp (by fun_prop)
        exact hm2.lintegral_prod_right'
      rw [lintegral_const_mul _ hmb, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / p),
        show (1 / p) * (1 / p) = 1 / p ^ 2 by ring]
      have hpull : ENNReal.ofReal (1 / p ^ 2) *
          (∫⁻ a : ℝ, ∫⁻ b : ℝ, (S_pqab strict).indicator (fun _ => (1 : ℝ≥0∞)) ((p, q₁), (a, b))) =
          ∫⁻ a : ℝ, ∫⁻ b : ℝ,
            (S_pqab strict).indicator
              (fun z => ENNReal.ofReal (1 / z.1.1 ^ 2)) ((p, q₁), (a, b)) := by
        rw [← lintegral_const_mul _ hmb]
        refine lintegral_congr fun a => ?_
        have hmb1 : Measurable (fun b : ℝ =>
            (S_pqab strict).indicator (fun _ => (1 : ℝ≥0∞)) ((p, q₁), (a, b))) :=
          (measurable_const.indicator (measurableSet_S_pqab strict)).comp (by fun_prop)
        rw [← lintegral_const_mul _ hmb1]
        refine lintegral_congr fun b => ?_
        by_cases hm : ((p, q₁), (a, b)) ∈ S_pqab strict
        · simp [hm]
        · simp [hm]
      exact hpull
    · -- `p ≤ 0`: both sides vanish identically
      have hno1 : ∀ q₁ r₁ s : ℝ, (p, q₁, r₁, s) ∉ K_mode strict := by
        intro q₁ r₁ s hm
        cases strict <;> exact hp hm.1
      have hno2 : ∀ q₁ a b : ℝ, ((p, q₁), (a, b)) ∉ S_pqab strict := by
        intro q₁ a b hm
        cases strict <;> exact hp hm.1
      simp [Set.indicator_of_notMem (hno1 _ _ _), Set.indicator_of_notMem (hno2 _ _ _)]
  rw [lintegral_congr hp_shear]
  -- Step 3: swap `(p, q₁)` and `(a, b)` via `(ℝ × ℝ) × (ℝ × ℝ)` product Tonelli
  let G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ :=
    (S_pqab strict).indicator (fun z => ENNReal.ofReal (1 / z.1.1 ^ 2))
  have hG_meas : Measurable G :=
    (by fun_prop : Measurable _).indicator (measurableSet_S_pqab strict)
  have hswap_pq_ab :
      (∫⁻ p : ℝ, ∫⁻ q₁ : ℝ, ∫⁻ a : ℝ, ∫⁻ b : ℝ, G ((p, q₁), (a, b))) =
      ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ p : ℝ, ∫⁻ q₁ : ℝ, G ((p, q₁), (a, b)) := by
    have h1 : (∫⁻ pq : ℝ × ℝ, ∫⁻ ab : ℝ × ℝ, G (pq, ab)) =
        ∫⁻ p : ℝ, ∫⁻ q₁ : ℝ, ∫⁻ a : ℝ, ∫⁻ b : ℝ, G ((p, q₁), (a, b)) := by
      have hm_inner : AEMeasurable (fun pq : ℝ × ℝ => ∫⁻ ab : ℝ × ℝ, G (pq, ab))
          ((volume : Measure ℝ).prod volume) := by
        rw [← Measure.volume_eq_prod]; exact hG_meas.lintegral_prod_right'.aemeasurable
      calc (∫⁻ pq : ℝ × ℝ, ∫⁻ ab : ℝ × ℝ, G (pq, ab))
          = ∫⁻ pq : ℝ × ℝ, (∫⁻ ab : ℝ × ℝ, G (pq, ab)) ∂((volume : Measure ℝ).prod volume) := rfl
        _ = ∫⁻ p : ℝ, ∫⁻ q₁ : ℝ, ∫⁻ ab : ℝ × ℝ, G ((p, q₁), ab) := lintegral_prod _ hm_inner
        _ = ∫⁻ p : ℝ, ∫⁻ q₁ : ℝ, ∫⁻ a : ℝ, ∫⁻ b : ℝ, G ((p, q₁), (a, b)) := by
            refine lintegral_congr fun p => lintegral_congr fun q₁ => ?_
            have hm_pq : AEMeasurable (fun ab : ℝ × ℝ => G ((p, q₁), ab))
                ((volume : Measure ℝ).prod volume) := by
              rw [← Measure.volume_eq_prod]; exact (hG_meas.comp (by fun_prop)).aemeasurable
            calc (∫⁻ ab : ℝ × ℝ, G ((p, q₁), ab))
                = ∫⁻ ab : ℝ × ℝ, G ((p, q₁), ab) ∂((volume : Measure ℝ).prod volume) := rfl
              _ = ∫⁻ a : ℝ, ∫⁻ b : ℝ, G ((p, q₁), (a, b)) := lintegral_prod _ hm_pq
    have h2 : (∫⁻ ab : ℝ × ℝ, ∫⁻ pq : ℝ × ℝ, G (pq, ab)) =
        ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ p : ℝ, ∫⁻ q₁ : ℝ, G ((p, q₁), (a, b)) := by
      have hG_sym : Measurable (fun x : (ℝ × ℝ) × (ℝ × ℝ) => G (x.2, x.1)) :=
        hG_meas.comp measurable_swap
      have hm_inner : AEMeasurable (fun ab : ℝ × ℝ => ∫⁻ pq : ℝ × ℝ, G (pq, ab))
          ((volume : Measure ℝ).prod volume) := by
        rw [← Measure.volume_eq_prod]; exact hG_sym.lintegral_prod_right'.aemeasurable
      calc (∫⁻ ab : ℝ × ℝ, ∫⁻ pq : ℝ × ℝ, G (pq, ab))
          = ∫⁻ ab : ℝ × ℝ, (∫⁻ pq : ℝ × ℝ, G (pq, ab)) ∂((volume : Measure ℝ).prod volume) := rfl
        _ = ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ pq : ℝ × ℝ, G (pq, (a, b)) := lintegral_prod _ hm_inner
        _ = ∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ p : ℝ, ∫⁻ q₁ : ℝ, G ((p, q₁), (a, b)) := by
            refine lintegral_congr fun a => lintegral_congr fun b => ?_
            have hm_ab : AEMeasurable (fun pq : ℝ × ℝ => G (pq, (a, b)))
                ((volume : Measure ℝ).prod volume) := by
              rw [← Measure.volume_eq_prod]; exact (hG_meas.comp (by fun_prop)).aemeasurable
            calc (∫⁻ pq : ℝ × ℝ, G (pq, (a, b)))
                = ∫⁻ pq : ℝ × ℝ, G (pq, (a, b)) ∂((volume : Measure ℝ).prod volume) := rfl
              _ = ∫⁻ p : ℝ, ∫⁻ q₁ : ℝ, G ((p, q₁), (a, b)) := lintegral_prod _ hm_ab
    have hG_ae : AEMeasurable (Function.uncurry fun pq ab => G (pq, ab))
        ((volume : Measure (ℝ × ℝ)).prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hG_meas.aemeasurable
    rw [← h1, ← h2, lintegral_lintegral_swap hG_ae]
  change (∫⁻ p : ℝ, ∫⁻ q₁ : ℝ, ∫⁻ a : ℝ, ∫⁻ b : ℝ, G ((p, q₁), (a, b))) = _
  rw [hswap_pq_ab]
  -- Step 4: plug in `inner_pq_lintegral_eq`
  have hab_eval :
      (∫⁻ a : ℝ, ∫⁻ b : ℝ, ∫⁻ p : ℝ, ∫⁻ q₁ : ℝ, G ((p, q₁), (a, b))) =
      ∫⁻ a : ℝ, ∫⁻ b : ℝ,
        (S_ab strict).indicator
          (fun ab => ENNReal.ofReal
            ((Real.pi / (2 * ab.1)) * (1 - Real.sqrt (4 * ab.1 ^ 2 - ab.2 ^ 2)))) (a, b) :=
    lintegral_congr fun a => lintegral_congr fun b => inner_pq_lintegral_eq strict a b
  rw [hab_eval]
  -- Step 5: substitute `b = a * u` for `a > 0`, swap `(a, u)`, and evaluate `∫⁻ a` then `∫⁻ u`
  let Sau : Set (ℝ × ℝ) :=
    if strict then
      {au | au.2 ∈ Set.Ioo (-1 : ℝ) 1 ∧ au.1 ∈ Set.Ioo 0 (1 / Real.sqrt (4 - au.2 ^ 2))}
    else
      {au | au.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ au.1 ∈ Set.Ioc 0 (1 / Real.sqrt (4 - au.2 ^ 2))}
  let J_au : ℝ × ℝ → ℝ≥0∞ :=
    Sau.indicator (fun au =>
      ENNReal.ofReal ((Real.pi / 2) * (1 - Real.sqrt (4 - au.2 ^ 2) * au.1)))
  have hJ_meas : Measurable J_au := by
    dsimp [J_au, Sau]
    refine (by fun_prop : Measurable _).indicator ?_
    cases strict
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hEq : {au : ℝ × ℝ | au.2 ∈ Set.Icc (-1 : ℝ) 1 ∧
          au.1 ∈ Set.Ioc 0 (1 / Real.sqrt (4 - au.2 ^ 2))} =
          ({au : ℝ × ℝ | (-1 : ℝ) ≤ au.2} ∩ {au | au.2 ≤ 1}) ∩
          ({au | 0 < au.1} ∩ {au | au.1 ≤ 1 / Real.sqrt (4 - au.2 ^ 2)}) := by
        ext au; simp [Set.mem_Icc, Set.mem_Ioc, and_assoc]
      rw [hEq]
      refine ((isClosed_le continuous_const continuous_snd).measurableSet.inter
        (isClosed_le continuous_snd continuous_const).measurableSet).inter ?_
      exact (isOpen_lt continuous_const continuous_fst).measurableSet.inter
        (measurableSet_le measurable_fst (by fun_prop))
    · simp only [↓reduceIte]
      have hEq : {au : ℝ × ℝ | au.2 ∈ Set.Ioo (-1 : ℝ) 1 ∧
          au.1 ∈ Set.Ioo 0 (1 / Real.sqrt (4 - au.2 ^ 2))} =
          ({au : ℝ × ℝ | (-1 : ℝ) < au.2} ∩ {au | au.2 < 1}) ∩
          ({au | 0 < au.1} ∩ {au | au.1 < 1 / Real.sqrt (4 - au.2 ^ 2)}) := by
        ext au; simp [Set.mem_Ioo, and_assoc]
      rw [hEq]
      refine ((isOpen_lt continuous_const continuous_snd).measurableSet.inter
        (isOpen_lt continuous_snd continuous_const).measurableSet).inter ?_
      exact (isOpen_lt continuous_const continuous_fst).measurableSet.inter
        (measurableSet_lt measurable_fst (by fun_prop))
  have ha_subst : ∀ a : ℝ,
      (∫⁻ b : ℝ,
        (S_ab strict).indicator
          (fun ab => ENNReal.ofReal
            ((Real.pi / (2 * ab.1)) * (1 - Real.sqrt (4 * ab.1 ^ 2 - ab.2 ^ 2)))) (a, b)) =
      ∫⁻ u : ℝ, J_au (a, u) := by
    intro a
    by_cases ha : 0 < a
    · have hmb : Measurable (fun b : ℝ =>
          (S_ab strict).indicator
            (fun ab => ENNReal.ofReal
              ((Real.pi / (2 * ab.1)) * (1 - Real.sqrt (4 * ab.1 ^ 2 - ab.2 ^ 2)))) (a, b)) :=
        ((by fun_prop : Measurable _).indicator (measurableSet_S_ab strict)).comp (by fun_prop)
      rw [lintegral_subst_affine ha.ne' 0 hmb, abs_of_pos ha]
      -- Push `ENNReal.ofReal a` inside `∫⁻ u`
      have hm_inner : Measurable (fun u : ℝ =>
          (S_ab strict).indicator
            (fun ab => ENNReal.ofReal
              ((Real.pi / (2 * ab.1)) * (1 - Real.sqrt (4 * ab.1 ^ 2 - ab.2 ^ 2))))
            (a, a * u + 0)) := hmb.comp (by fun_prop)
      rw [← lintegral_const_mul _ hm_inner]
      refine lintegral_congr fun u => ?_
      simp only [add_zero]
      have hiff : (a, a * u) ∈ S_ab strict ↔ (a, u) ∈ Sau := by
        have h4 : 4 * a ^ 2 - (a * u) ^ 2 = a ^ 2 * (4 - u ^ 2) := by ring
        dsimp [Sau]
        cases strict
        · simp only [S_ab, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred,
            Set.mem_Icc, Set.mem_Ioc, ha, true_and, h4]
          constructor
          · rintro ⟨hu1, hu2, hle1⟩
            have hu_lo : -1 ≤ u := by nlinarith
            have hu_hi : u ≤ 1 := by nlinarith
            have h4u_pos : 0 < 4 - u ^ 2 := by nlinarith
            have ha_hi : a ≤ 1 / Real.sqrt (4 - u ^ 2) := by
              rw [le_div_iff₀ (Real.sqrt_pos.mpr h4u_pos)]
              have hsq : (a * Real.sqrt (4 - u ^ 2)) ^ 2 ≤ 1 ^ 2 := by
                rw [mul_pow, Real.sq_sqrt h4u_pos.le]; linarith
              exact (abs_le_of_sq_le_sq' hsq zero_le_one).2
            exact ⟨⟨hu_lo, hu_hi⟩, ha_hi⟩
          · rintro ⟨⟨hu_lo, hu_hi⟩, ha_hi⟩
            have h4u_pos : 0 < 4 - u ^ 2 := by nlinarith
            have hmul : a * Real.sqrt (4 - u ^ 2) ≤ 1 :=
              (le_div_iff₀ (Real.sqrt_pos.mpr h4u_pos)).mp ha_hi
            have hsq : a ^ 2 * (4 - u ^ 2) ≤ 1 := by
              have h1 := pow_le_pow_left₀ (by positivity) hmul 2
              rw [mul_pow, Real.sq_sqrt h4u_pos.le] at h1
              linarith
            exact ⟨by nlinarith, by nlinarith, hsq⟩
        · simp only [S_ab, ↓reduceIte, Set.mem_ofPred,
            Set.mem_Ioo, ha, true_and, h4]
          constructor
          · rintro ⟨hu1, hu2, hlt1⟩
            have hu_lo : -1 < u := by nlinarith
            have hu_hi : u < 1 := by nlinarith
            have h4u_pos : 0 < 4 - u ^ 2 := by nlinarith
            have ha_hi : a < 1 / Real.sqrt (4 - u ^ 2) := by
              rw [lt_div_iff₀ (Real.sqrt_pos.mpr h4u_pos)]
              have hsq : (a * Real.sqrt (4 - u ^ 2)) ^ 2 < 1 ^ 2 := by
                rw [mul_pow, Real.sq_sqrt h4u_pos.le]; linarith
              have habs : |a * Real.sqrt (4 - u ^ 2)| < |1| := sq_lt_sq.mp hsq
              rw [abs_of_pos (by positivity), abs_one] at habs
              exact habs
            exact ⟨⟨hu_lo, hu_hi⟩, ha_hi⟩
          · rintro ⟨⟨hu_lo, hu_hi⟩, ha_hi⟩
            have h4u_pos : 0 < 4 - u ^ 2 := by nlinarith
            have hmul : a * Real.sqrt (4 - u ^ 2) < 1 :=
              (lt_div_iff₀ (Real.sqrt_pos.mpr h4u_pos)).mp ha_hi
            have hsq : a ^ 2 * (4 - u ^ 2) < 1 := by
              have h1 : (a * Real.sqrt (4 - u ^ 2)) ^ 2 < 1 ^ 2 :=
                pow_lt_pow_left₀ hmul (by positivity) (by norm_num)
              rw [mul_pow, Real.sq_sqrt h4u_pos.le] at h1
              linarith
            exact ⟨by nlinarith, by nlinarith, hsq⟩
      have hval_eq :
          ENNReal.ofReal a *
            ENNReal.ofReal ((Real.pi / (2 * a)) * (1 - Real.sqrt (4 * a ^ 2 - (a * u) ^ 2))) =
          ENNReal.ofReal ((Real.pi / 2) * (1 - Real.sqrt (4 - u ^ 2) * a)) := by
        rw [← ENNReal.ofReal_mul ha.le,
          show 4 * a ^ 2 - (a * u) ^ 2 = a ^ 2 * (4 - u ^ 2) by ring,
          Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
        congr 1
        field_simp [ha.ne']
      dsimp [J_au]
      by_cases hm : (a, a * u) ∈ S_ab strict
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hiff.mp hm), hval_eq]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hiff.mpr hm), mul_zero]
    · -- `a ≤ 0`: both sides vanish identically
      have hno1 : ∀ b : ℝ, (a, b) ∉ S_ab strict := by
        intro b hm; cases strict <;> exact ha hm.1
      have hno2 : (fun u : ℝ => J_au (a, u)) = fun _ => (0 : ℝ≥0∞) := by
        ext u; dsimp [J_au, Sau]
        cases strict
        · have hnot : (a, u) ∉ {au : ℝ × ℝ | au.2 ∈ Set.Icc (-1 : ℝ) 1 ∧
              au.1 ∈ Set.Ioc 0 (1 / Real.sqrt (4 - au.2 ^ 2))} := fun hm => ha hm.2.1
          exact Set.indicator_of_notMem hnot _
        · have hnot : (a, u) ∉ {au : ℝ × ℝ | au.2 ∈ Set.Ioo (-1 : ℝ) 1 ∧
              au.1 ∈ Set.Ioo 0 (1 / Real.sqrt (4 - au.2 ^ 2))} := fun hm => ha hm.2.1
          exact Set.indicator_of_notMem hnot _
      simp [Set.indicator_of_notMem (hno1 _), congr_fun hno2]
  have hJ_ae : AEMeasurable (Function.uncurry fun a u => J_au (a, u))
      ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hJ_meas.aemeasurable
  rw [lintegral_congr ha_subst, lintegral_lintegral_swap hJ_ae]
  -- Evaluate `∫⁻ a` for each `u`, then `∫⁻ u`
  have hu_step : (fun u : ℝ => ∫⁻ a : ℝ, J_au (a, u)) =
      (if strict then Set.Ioo (-1 : ℝ) 1 else Set.Icc (-1 : ℝ) 1).indicator
        (fun u => ENNReal.ofReal (Real.pi / 4) *
          ENNReal.ofReal (1 / Real.sqrt (4 - u ^ 2))) := by
    ext u
    cases strict
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hu]
        set c : ℝ := Real.sqrt (4 - u ^ 2)
        have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith [hu.1, hu.2])
        have hind_a : (fun a : ℝ => J_au (a, u)) =
            fun a : ℝ =>
              ENNReal.ofReal (Real.pi / 2) *
                (Set.Ioc 0 (1 / c)).indicator (fun a => ENNReal.ofReal (1 - c * a)) a := by
          ext a; dsimp [J_au, Sau, c]
          by_cases ha : a ∈ Set.Ioc 0 (1 / Real.sqrt (4 - u ^ 2))
          · have hau : (a, u) ∈ {au : ℝ × ℝ | au.2 ∈ Set.Icc (-1 : ℝ) 1 ∧
                au.1 ∈ Set.Ioc 0 (1 / Real.sqrt (4 - au.2 ^ 2))} := ⟨hu, ha⟩
            rw [Set.indicator_of_mem hau, Set.indicator_of_mem ha,
              ← ENNReal.ofReal_mul (by positivity)]
          · have hau : (a, u) ∉ {au : ℝ × ℝ | au.2 ∈ Set.Icc (-1 : ℝ) 1 ∧
                au.1 ∈ Set.Ioc 0 (1 / Real.sqrt (4 - au.2 ^ 2))} := fun h => ha h.2
            rw [Set.indicator_of_notMem hau, Set.indicator_of_notMem ha, mul_zero]
        have hm_a : Measurable ((Set.Ioc 0 (1 / c)).indicator
            (fun a : ℝ => ENNReal.ofReal (1 - c * a))) :=
          (by fun_prop : Measurable _).indicator measurableSet_Ioc
        rw [lintegral_congr (congr_fun hind_a), lintegral_const_mul _ hm_a,
          lintegral_indicator measurableSet_Ioc, setLIntegral_linear_Ioc hc_pos,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [c]; ring
      · rw [Set.indicator_of_notMem hu]
        have hzero : (fun a : ℝ => J_au (a, u)) = fun _ => (0 : ℝ≥0∞) := by
          ext a; dsimp [J_au, Sau]
          have hau : (a, u) ∉ {au : ℝ × ℝ | au.2 ∈ Set.Icc (-1 : ℝ) 1 ∧
              au.1 ∈ Set.Ioc 0 (1 / Real.sqrt (4 - au.2 ^ 2))} := fun h => hu h.1
          exact Set.indicator_of_notMem hau _
        rw [lintegral_congr (congr_fun hzero), lintegral_zero]
    · simp only [↓reduceIte]
      by_cases hu : u ∈ Set.Ioo (-1 : ℝ) 1
      · rw [Set.indicator_of_mem hu]
        set c : ℝ := Real.sqrt (4 - u ^ 2)
        have hc_pos : 0 < c := Real.sqrt_pos.mpr (by nlinarith [hu.1, hu.2])
        have hind_a : (fun a : ℝ => J_au (a, u)) =
            fun a : ℝ =>
              ENNReal.ofReal (Real.pi / 2) *
                (Set.Ioo 0 (1 / c)).indicator (fun a => ENNReal.ofReal (1 - c * a)) a := by
          ext a; dsimp [J_au, Sau, c]
          by_cases ha : a ∈ Set.Ioo 0 (1 / Real.sqrt (4 - u ^ 2))
          · have hau : (a, u) ∈ {au : ℝ × ℝ | au.2 ∈ Set.Ioo (-1 : ℝ) 1 ∧
                au.1 ∈ Set.Ioo 0 (1 / Real.sqrt (4 - au.2 ^ 2))} := ⟨hu, ha⟩
            rw [Set.indicator_of_mem hau, Set.indicator_of_mem ha,
              ← ENNReal.ofReal_mul (by positivity)]
          · have hau : (a, u) ∉ {au : ℝ × ℝ | au.2 ∈ Set.Ioo (-1 : ℝ) 1 ∧
                au.1 ∈ Set.Ioo 0 (1 / Real.sqrt (4 - au.2 ^ 2))} := fun h => ha h.2
            rw [Set.indicator_of_notMem hau, Set.indicator_of_notMem ha, mul_zero]
        have hm_a : Measurable ((Set.Ioo 0 (1 / c)).indicator
            (fun a : ℝ => ENNReal.ofReal (1 - c * a))) :=
          (by fun_prop : Measurable _).indicator measurableSet_Ioo
        rw [lintegral_congr (congr_fun hind_a), lintegral_const_mul _ hm_a,
          lintegral_indicator measurableSet_Ioo, setLIntegral_linear_Ioo hc_pos,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp [c]; ring
      · rw [Set.indicator_of_notMem hu]
        have hzero : (fun a : ℝ => J_au (a, u)) = fun _ => (0 : ℝ≥0∞) := by
          ext a; dsimp [J_au, Sau]
          have hau : (a, u) ∉ {au : ℝ × ℝ | au.2 ∈ Set.Ioo (-1 : ℝ) 1 ∧
              au.1 ∈ Set.Ioo 0 (1 / Real.sqrt (4 - au.2 ^ 2))} := fun h => hu h.1
          exact Set.indicator_of_notMem hau _
        rw [lintegral_congr (congr_fun hzero), lintegral_zero]
  rw [lintegral_congr (congr_fun hu_step)]
  cases strict
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hm_u : Measurable ((Set.Icc (-1 : ℝ) 1).indicator
        (fun u : ℝ => ENNReal.ofReal (1 / Real.sqrt (4 - u ^ 2)))) :=
      (by fun_prop : Measurable _).indicator measurableSet_Icc
    have hpull : (fun u : ℝ =>
        (Set.Icc (-1 : ℝ) 1).indicator (fun u =>
          ENNReal.ofReal (Real.pi / 4) *
            ENNReal.ofReal (1 / Real.sqrt (4 - u ^ 2))) u) =
        fun u : ℝ =>
          ENNReal.ofReal (Real.pi / 4) *
            (Set.Icc (-1 : ℝ) 1).indicator
              (fun u => ENNReal.ofReal (1 / Real.sqrt (4 - u ^ 2))) u := by
      ext u; by_cases hu : u ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hu]
    rw [lintegral_congr (congr_fun hpull), lintegral_const_mul _ hm_u,
      lintegral_indicator measurableSet_Icc, setLIntegral_inv_sqrt_four_sub_sq_Icc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  · simp only [↓reduceIte]
    have hm_u : Measurable ((Set.Ioo (-1 : ℝ) 1).indicator
        (fun u : ℝ => ENNReal.ofReal (1 / Real.sqrt (4 - u ^ 2)))) :=
      (by fun_prop : Measurable _).indicator measurableSet_Ioo
    have hpull : (fun u : ℝ =>
        (Set.Ioo (-1 : ℝ) 1).indicator (fun u =>
          ENNReal.ofReal (Real.pi / 4) *
            ENNReal.ofReal (1 / Real.sqrt (4 - u ^ 2))) u) =
        fun u : ℝ =>
          ENNReal.ofReal (Real.pi / 4) *
            (Set.Ioo (-1 : ℝ) 1).indicator
              (fun u => ENNReal.ofReal (1 / Real.sqrt (4 - u ^ 2))) u := by
      ext u; by_cases hu : u ∈ Set.Ioo (-1 : ℝ) 1 <;> simp [hu]
    rw [lintegral_congr (congr_fun hpull), lintegral_const_mul _ hm_u,
      lintegral_indicator measurableSet_Ioo, setLIntegral_inv_sqrt_four_sub_sq_Ioo,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring

theorem volume_K_strict_eq :
    volume K_strict = ENNReal.ofReal (Real.pi ^ 2 / 12) :=
  volume_K_mode_eq true

theorem volume_K_nonstrict_eq :
    volume K_nonstrict = ENNReal.ofReal (Real.pi ^ 2 / 12) :=
  volume_K_mode_eq false

/-- The entire boundary `K_nonstrict \ K_strict` has 4D Lebesgue measure `0`. -/
private theorem volume_K_nonstrict_diff_K_strict_eq_zero :
    volume (K_nonstrict \ K_strict) = 0 := by
  rw [measure_sdiff K_strict_subset_K_nonstrict
    isOpen_K_strict.nullMeasurableSet (by rw [volume_K_strict_eq]; exact ENNReal.ofReal_ne_top),
    volume_K_nonstrict_eq, volume_K_strict_eq, tsub_self]

/-- For every `0 < ε`, `volume (K_open ε) = volume (K_closed ε)` (both have null boundary). -/
private theorem volume_K_open_eq_volume_K_closed {ε : ℝ} (hε : 0 < ε) :
    volume (K_open ε) = volume (K_closed ε) := by
  have hsub : K_open ε ⊆ K_closed ε :=
    Set.Subset.trans (K_open_subset_K_exact ε) (K_exact_subset_K_closed hε)
  have hdiff_sub : K_closed ε \ K_open ε ⊆
      (({ε} : Set ℝ) ×ˢ (Set.univ : Set (ℝ × ℝ × ℝ))) ∪ (K_nonstrict \ K_strict) := by
    rintro x ⟨hxc, hxo⟩
    rcases hxc with ⟨hp_lo, ha_lo, hac, hba1, hba2, hD_hi⟩
    have ha_pos : 0 < realHessianA x := lt_of_lt_of_le (by positivity) ha_lo
    have hp_pos : 0 < x.1 := lt_of_lt_of_le hε hp_lo
    have hx_non : x ∈ K_nonstrict := ⟨hp_pos, ha_pos, hac, hba1, hba2, hD_hi⟩
    by_cases hpeq : x.1 = ε
    · left
      exact ⟨hpeq, trivial⟩
    · right
      have hp_gt : ε < x.1 := lt_of_le_of_ne hp_lo (Ne.symm hpeq)
      exact ⟨hx_non, fun hxs => hxo ⟨hp_gt, hxs⟩⟩
  have hvol_hyp : volume (({ε} : Set ℝ) ×ˢ (Set.univ : Set (ℝ × ℝ × ℝ))) = 0 := by
    rw [show (volume : Measure (ℝ × ℝ × ℝ × ℝ)) = volume.prod volume from
      Measure.volume_eq_prod _ _, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hdiff_zero : volume (K_closed ε \ K_open ε) = 0 := by
    refine le_antisymm ?_ zero_le
    calc volume (K_closed ε \ K_open ε)
        ≤ volume ((({ε} : Set ℝ) ×ˢ (Set.univ : Set (ℝ × ℝ × ℝ))) ∪ (K_nonstrict \ K_strict)) :=
          measure_mono hdiff_sub
      _ ≤ volume (({ε} : Set ℝ) ×ˢ (Set.univ : Set (ℝ × ℝ × ℝ))) +
            volume (K_nonstrict \ K_strict) := measure_union_le _ _
      _ = 0 := by rw [hvol_hyp, volume_K_nonstrict_diff_K_strict_eq_zero, add_zero]
  refine le_antisymm (measure_mono hsub) ?_
  calc volume (K_closed ε)
      ≤ volume (K_open ε ∪ (K_closed ε \ K_open ε)) :=
        measure_mono fun x hx => by
          by_cases h : x ∈ K_open ε
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
    _ ≤ volume (K_open ε) + volume (K_closed ε \ K_open ε) := measure_union_le _ _
    _ = volume (K_open ε) := by rw [hdiff_zero, add_zero]

/-- As `m → ∞`, `volume (K_open (1 / (m + 2))) → ENNReal.ofReal (π² / 12)`. -/
private theorem tendsto_volume_K_open :
    Tendsto (fun m : ℕ => volume (K_open (1 / ((m + 2 : ℕ) : ℝ)))) atTop
      (𝓝 (ENNReal.ofReal (Real.pi ^ 2 / 12))) := by
  let s : ℕ → Set (ℝ × ℝ × ℝ × ℝ) := fun m => K_open (1 / ((m + 2 : ℕ) : ℝ))
  have hmono : Monotone s := by
    intro m n hmn x hx
    have hx1 : 1 / ((m + 2 : ℕ) : ℝ) < x.1 := hx.1
    have hle : 1 / ((n + 2 : ℕ) : ℝ) ≤ 1 / ((m + 2 : ℕ) : ℝ) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast Nat.add_le_add_right hmn 2
    exact ⟨lt_of_le_of_lt hle hx1, hx.2⟩
  have hunion : (⋃ m : ℕ, s m) = K_strict := by
    ext x
    simp only [Set.mem_iUnion, s, K_open, Set.mem_inter_iff, Set.mem_ofPred]
    constructor
    · rintro ⟨_, _, hxs⟩; exact hxs
    · intro hxs
      have hp : 0 < x.1 := hxs.1
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / x.1)
      refine ⟨m, ?_, hxs⟩
      rw [div_lt_iff₀ (by positivity)]
      have hlt : 1 / x.1 < ((m + 2 : ℕ) : ℝ) := lt_trans hm (by push_cast; linarith)
      have hmul := (div_lt_iff₀ hp).mp hlt
      linarith
  rw [← volume_K_strict_eq, ← hunion]
  exact tendsto_measure_iUnion_atTop hmono

/-! ### Section 2: 4D geometry-of-numbers lattice asymptotic in residue classes -/

/-- Positive-`p` Hessian-reduced tuples `t ∈ posHessianBoxFinset X` lying in a prescribed residue
class `t₀ ∈ (ZMod M)⁴`. -/
def posHessianModFinset (M : ℕ) (t₀ : ZMod M × ZMod M × ZMod M × ZMod M) (X : ℕ) :
    Finset (ℤ × ℤ × ℤ × ℤ) :=
  (posHessianBoxFinset X).filter fun t => toZModTuple M t = t₀

/-- Cusp-truncated subset of `posHessianModFinset M t₀ X` (`ε * X^{1/4} ≤ t.1`). -/
noncomputable def posHessianModTruncFinset (M : ℕ)
    (t₀ : ZMod M × ZMod M × ZMod M × ZMod M) (ε : ℝ) (X : ℕ) :
    Finset (ℤ × ℤ × ℤ × ℤ) := by
  classical
  exact (posHessianModFinset M t₀ X).filter fun t => ε * (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (t.1 : ℝ)

private noncomputable def scaleTuple (lam : ℝ) (t : ℤ × ℤ × ℤ × ℤ) : ℝ × ℝ × ℝ × ℝ :=
  ((t.1 : ℝ) / lam, (t.2.1 : ℝ) / lam, (t.2.2.1 : ℝ) / lam, (t.2.2.2 : ℝ) / lam)

private theorem scaleTuple_hessian_eq {lam : ℝ} (hlam : 0 < lam) (t : ℤ × ℤ × ℤ × ℤ) :
    realHessianA (scaleTuple lam t) = ((hessianForm t).1 : ℝ) / lam ^ 2 ∧
      realHessianB (scaleTuple lam t) = ((hessianForm t).2.1 : ℝ) / lam ^ 2 ∧
      realHessianC (scaleTuple lam t) = ((hessianForm t).2.2 : ℝ) / lam ^ 2 ∧
      realHessianD (scaleTuple lam t) = (hessianAbsDiscr t : ℝ) / lam ^ 4 := by
  rcases t with ⟨p, q₁, r₁, s⟩
  have hl0 : lam ≠ 0 := hlam.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold realHessianA scaleTuple hessianForm; dsimp only; push_cast; field_simp [hl0]
  · unfold realHessianB scaleTuple hessianForm; dsimp only; push_cast; field_simp [hl0]
  · unfold realHessianC scaleTuple hessianForm; dsimp only; push_cast; field_simp [hl0]
  · unfold realHessianD realHessianA realHessianB realHessianC scaleTuple
      hessianAbsDiscr hessianForm
    dsimp only; push_cast; field_simp [hl0]

private theorem mem_posHessianModTruncFinset_iff_K_exact {M X : ℕ} {ε : ℝ}
    (hX : 1 ≤ X) (hε : 0 < ε) (t₀ : ZMod M × ZMod M × ZMod M × ZMod M)
    (t : ℤ × ℤ × ℤ × ℤ) :
    t ∈ posHessianModTruncFinset M t₀ ε X ↔
      toZModTuple M t = t₀ ∧ scaleTuple ((X : ℝ) ^ ((1 : ℝ) / 4)) t ∈ K_exact ε := by
  classical
  set lam : ℝ := (X : ℝ) ^ ((1 : ℝ) / 4)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam_pos
  have hlam4 : lam ^ (4 : ℕ) = (X : ℝ) := by
    dsimp [lam]; rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
  obtain ⟨hA, hB, hC, hD⟩ := scaleTuple_hessian_eq hlam_pos t
  rw [hlam4] at hD
  unfold posHessianModTruncFinset posHessianModFinset K_exact
  simp only [Finset.mem_filter, mem_posHessianBoxFinset_iff, IsPosHessianReduced,
    Set.mem_ofPred, hA, hB, hC, hD]
  have hp_scale : (scaleTuple lam t).1 = (t.1 : ℝ) / lam := rfl
  rw [hp_scale]
  constructor
  · rintro ⟨⟨⟨⟨_, ha, hac, hba1, hba2, heq, hD0⟩, hDX⟩, hmod⟩, hεp⟩
    refine ⟨hmod, (le_div_iff₀ hlam_pos).mpr hεp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact div_pos (by exact_mod_cast ha) hlam2_pos
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hac) hlam2_pos.le
    · rw [← neg_div]; exact div_lt_div_of_pos_right (by exact_mod_cast hba1) hlam2_pos
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hba2) hlam2_pos.le
    · intro hEq_div
      have hEq_R : ((hessianForm t).1 : ℝ) = ((hessianForm t).2.2 : ℝ) :=
        (div_left_inj' hlam2_pos.ne').mp hEq_div
      have hEq_Z : (hessianForm t).1 = (hessianForm t).2.2 := by exact_mod_cast hEq_R
      exact div_nonneg (by exact_mod_cast heq hEq_Z) hlam2_pos.le
    · exact div_pos (by exact_mod_cast hD0) hX_pos
    · exact (div_le_one hX_pos).mpr (by exact_mod_cast hDX)
  · rintro ⟨hmod, hεp, ha, hac, hba1, hba2, heq, hD0, hDX⟩
    have hεp' : ε * lam ≤ (t.1 : ℝ) := (le_div_iff₀ hlam_pos).mp hεp
    have hp_pos_R : (0 : ℝ) < (t.1 : ℝ) := lt_of_lt_of_le (mul_pos hε hlam_pos) hεp'
    have ha_R : (0 : ℝ) < ((hessianForm t).1 : ℝ) := by
      have := mul_pos ha hlam2_pos
      rwa [div_mul_cancel₀ _ hlam2_pos.ne'] at this
    have hac_R : ((hessianForm t).1 : ℝ) ≤ ((hessianForm t).2.2 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hac hlam2_pos.le
      rwa [div_mul_cancel₀ _ hlam2_pos.ne', div_mul_cancel₀ _ hlam2_pos.ne'] at this
    have hba1_R : -((hessianForm t).1 : ℝ) < ((hessianForm t).2.1 : ℝ) := by
      rw [← neg_div] at hba1
      have := mul_lt_mul_of_pos_right hba1 hlam2_pos
      rwa [div_mul_cancel₀ _ hlam2_pos.ne', div_mul_cancel₀ _ hlam2_pos.ne'] at this
    have hba2_R : ((hessianForm t).2.1 : ℝ) ≤ ((hessianForm t).1 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hba2 hlam2_pos.le
      rwa [div_mul_cancel₀ _ hlam2_pos.ne', div_mul_cancel₀ _ hlam2_pos.ne'] at this
    have heq_Z : (hessianForm t).1 = (hessianForm t).2.2 → 0 ≤ (hessianForm t).2.1 := by
      intro hEqZ
      have h0 := heq (by rw [hEqZ])
      have := mul_nonneg h0 hlam2_pos.le
      rw [div_mul_cancel₀ _ hlam2_pos.ne'] at this
      exact_mod_cast this
    have hD0_R : (0 : ℝ) < (hessianAbsDiscr t : ℝ) := by
      have := mul_pos hD0 hX_pos
      rwa [div_mul_cancel₀ _ hX_pos.ne'] at this
    have hDX_R : (hessianAbsDiscr t : ℝ) ≤ (X : ℝ) := (div_le_one hX_pos).mp hDX
    refine ⟨⟨⟨⟨by exact_mod_cast hp_pos_R, by exact_mod_cast ha_R, by exact_mod_cast hac_R,
      by exact_mod_cast hba1_R, by exact_mod_cast hba2_R, heq_Z, by exact_mod_cast hD0_R⟩,
      by exact_mod_cast hDX_R⟩, hmod⟩, hεp'⟩

private def latticeTuple (M : ℕ) (t₀ : ZMod M × ZMod M × ZMod M × ZMod M)
    (k : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  ((t₀.1.val : ℤ) + (M : ℤ) * k.1,
   (t₀.2.1.val : ℤ) + (M : ℤ) * k.2.1,
   (t₀.2.2.1.val : ℤ) + (M : ℤ) * k.2.2.1,
   (t₀.2.2.2.val : ℤ) + (M : ℤ) * k.2.2.2)

private def invLatticeTuple (M : ℕ) (t₀ : ZMod M × ZMod M × ZMod M × ZMod M)
    (t : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  ((t.1 - (t₀.1.val : ℤ)) / (M : ℤ),
   (t.2.1 - (t₀.2.1.val : ℤ)) / (M : ℤ),
   (t.2.2.1 - (t₀.2.2.1.val : ℤ)) / (M : ℤ),
   (t.2.2.2 - (t₀.2.2.2.val : ℤ)) / (M : ℤ))

private theorem invLatticeTuple_latticeTuple (M : ℕ) [NeZero M]
    (t₀ : ZMod M × ZMod M × ZMod M × ZMod M) (k : ℤ × ℤ × ℤ × ℤ) :
    invLatticeTuple M t₀ (latticeTuple M t₀ k) = k := by
  have hM : (M : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rcases k with ⟨k₁, k₂, k₃, k₄⟩
  unfold invLatticeTuple latticeTuple
  dsimp only
  simp [add_sub_cancel_left, Int.mul_ediv_cancel_left _ hM]

private theorem zmod_val_add_mul_ediv {M : ℕ} [NeZero M] (z : ZMod M) (n : ℤ)
    (h : (n : ZMod M) = z) :
    (z.val : ℤ) + (M : ℤ) * ((n - (z.val : ℤ)) / (M : ℤ)) = n := by
  have h0 : ((n - (z.val : ℤ) : ℤ) : ZMod M) = 0 := by
    push_cast; rw [h, ZMod.natCast_zmod_val, sub_self]
  have hdvd : (M : ℤ) ∣ (n - (z.val : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp h0
  rw [Int.mul_ediv_cancel' hdvd]
  ring

private theorem latticeTuple_invLatticeTuple {M : ℕ} [NeZero M]
    (t₀ : ZMod M × ZMod M × ZMod M × ZMod M) {t : ℤ × ℤ × ℤ × ℤ}
    (ht : toZModTuple M t = t₀) :
    latticeTuple M t₀ (invLatticeTuple M t₀ t) = t := by
  rcases t with ⟨p, q₁, r₁, s⟩
  rcases t₀ with ⟨z₁, z₂, z₃, z₄⟩
  unfold toZModTuple at ht
  have h1 : (p : ZMod M) = z₁ := congr_arg Prod.fst ht
  have h2 : (q₁ : ZMod M) = z₂ := congr_arg (Prod.fst ∘ Prod.snd) ht
  have h3 : (r₁ : ZMod M) = z₃ := congr_arg (Prod.fst ∘ Prod.snd ∘ Prod.snd) ht
  have h4 : (s : ZMod M) = z₄ := congr_arg (Prod.snd ∘ Prod.snd ∘ Prod.snd) ht
  unfold latticeTuple invLatticeTuple
  dsimp only
  rw [zmod_val_add_mul_ediv z₁ p h1, zmod_val_add_mul_ediv z₂ q₁ h2,
    zmod_val_add_mul_ediv z₃ r₁ h3, zmod_val_add_mul_ediv z₄ s h4]

private theorem toZModTuple_latticeTuple (M : ℕ) [NeZero M]
    (t₀ : ZMod M × ZMod M × ZMod M × ZMod M) (k : ℤ × ℤ × ℤ × ℤ) :
    toZModTuple M (latticeTuple M t₀ k) = t₀ := by
  rcases t₀ with ⟨z₁, z₂, z₃, z₄⟩
  rcases k with ⟨k₁, k₂, k₃, k₄⟩
  unfold toZModTuple latticeTuple
  dsimp only
  push_cast
  simp

/-- Half-open 4D grid cube of side length `M / X^{1/4}` anchored at `scaleTuple (X^{1/4}) (latticeTuple M t₀ k)`. -/
private noncomputable def gridCube (M : ℕ) (t₀ : ZMod M × ZMod M × ZMod M × ZMod M)
    (X : ℕ) (k : ℤ × ℤ × ℤ × ℤ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  let lam := (X : ℝ) ^ ((1 : ℝ) / 4)
  let h := (M : ℝ) / lam
  let x := scaleTuple lam (latticeTuple M t₀ k)
  Set.Ico x.1 (x.1 + h) ×ˢ
    (Set.Ico x.2.1 (x.2.1 + h) ×ˢ
      (Set.Ico x.2.2.1 (x.2.2.1 + h) ×ˢ Set.Ico x.2.2.2 (x.2.2.2 + h)))

private noncomputable def gridIndex (M : ℕ) (t₀ : ZMod M × ZMod M × ZMod M × ZMod M)
    (X : ℕ) (y : ℝ × ℝ × ℝ × ℝ) : ℤ × ℤ × ℤ × ℤ :=
  let lam := (X : ℝ) ^ ((1 : ℝ) / 4)
  (Int.floor ((y.1 * lam - (t₀.1.val : ℝ)) / (M : ℝ)),
   Int.floor ((y.2.1 * lam - (t₀.2.1.val : ℝ)) / (M : ℝ)),
   Int.floor ((y.2.2.1 * lam - (t₀.2.2.1.val : ℝ)) / (M : ℝ)),
   Int.floor ((y.2.2.2 * lam - (t₀.2.2.2.val : ℝ)) / (M : ℝ)))

private theorem measurableSet_gridCube (M : ℕ) (t₀ : ZMod M × ZMod M × ZMod M × ZMod M)
    (X : ℕ) (k : ℤ × ℤ × ℤ × ℤ) :
    MeasurableSet (gridCube M t₀ X k) :=
  measurableSet_Ico.prod (measurableSet_Ico.prod (measurableSet_Ico.prod measurableSet_Ico))

private theorem volume_gridCube {M X : ℕ} [NeZero M] (hX : 1 ≤ X)
    (t₀ : ZMod M × ZMod M × ZMod M × ZMod M) (k : ℤ × ℤ × ℤ × ℤ) :
    volume (gridCube M t₀ X k) = ENNReal.ofReal ((M : ℝ) ^ 4 / (X : ℝ)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  set lam : ℝ := (X : ℝ) ^ ((1 : ℝ) / 4)
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hlam4 : lam ^ (4 : ℕ) = (X : ℝ) := by
    dsimp [lam]; rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]; norm_num
  set h : ℝ := (M : ℝ) / lam
  have hh_nn : 0 ≤ h := by dsimp [h]; positivity
  unfold gridCube
  dsimp only
  change volume (Set.Ico _ (_ + h) ×ˢ (Set.Ico _ (_ + h) ×ˢ
    (Set.Ico _ (_ + h) ×ˢ Set.Ico _ (_ + h)))) = _
  rw [show (volume : Measure (ℝ × ℝ × ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod _ _,
    Measure.prod_prod,
    show (volume : Measure (ℝ × ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod _ _,
    Measure.prod_prod,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod _ _,
    Measure.prod_prod]
  simp only [Real.volume_Ico, add_sub_cancel_left]
  rw [← ENNReal.ofReal_mul hh_nn, ← ENNReal.ofReal_mul hh_nn, ← ENNReal.ofReal_mul hh_nn]
  congr 1
  calc h * (h * (h * h)) = h ^ (4 : ℕ) := by ring
    _ = (M : ℝ) ^ 4 / lam ^ (4 : ℕ) := by dsimp [h]; rw [div_pow]
    _ = (M : ℝ) ^ 4 / (X : ℝ) := by rw [hlam4]

private theorem mem_Ico_grid_iff {M : ℕ} [NeZero M] {lam : ℝ} (hlam : 0 < lam)
    (z : ZMod M) (ki : ℤ) (yi : ℝ) :
    yi ∈ Set.Ico ((((z.val : ℤ) + (M : ℤ) * ki : ℤ) : ℝ) / lam)
        ((((z.val : ℤ) + (M : ℤ) * ki : ℤ) : ℝ) / lam + (M : ℝ) / lam) ↔
      ki = Int.floor ((yi * lam - (z.val : ℝ)) / (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  rw [eq_comm, Int.floor_eq_iff, Set.mem_Ico]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (z.val : ℝ) + (M : ℝ) * (ki : ℝ) ≤ yi * lam := (div_le_iff₀ hlam).mp h1
    have h2' : yi * lam < (z.val : ℝ) + (M : ℝ) * (ki : ℝ) + (M : ℝ) := by
      have : (((z.val : ℝ) + (M : ℝ) * (ki : ℝ)) / lam + (M : ℝ) / lam) =
          ((z.val : ℝ) + (M : ℝ) * (ki : ℝ) + (M : ℝ)) / lam := by ring
      rw [this] at h2
      exact (lt_div_iff₀ hlam).mp h2
    refine ⟨(le_div_iff₀ hM_pos).mpr (by linarith), (div_lt_iff₀ hM_pos).mpr (by linarith)⟩
  · rintro ⟨h1, h2⟩
    have h1' := (le_div_iff₀ hM_pos).mp h1
    have h2' := (div_lt_iff₀ hM_pos).mp h2
    refine ⟨(div_le_iff₀ hlam).mpr (by linarith), ?_⟩
    have : (((z.val : ℝ) + (M : ℝ) * (ki : ℝ)) / lam + (M : ℝ) / lam) =
        ((z.val : ℝ) + (M : ℝ) * (ki : ℝ) + (M : ℝ)) / lam := by ring
    rw [this]
    exact (lt_div_iff₀ hlam).mpr (by linarith)

private theorem mem_gridCube_iff_eq_gridIndex {M X : ℕ} [NeZero M] (hX : 1 ≤ X)
    (t₀ : ZMod M × ZMod M × ZMod M × ZMod M) (k : ℤ × ℤ × ℤ × ℤ)
    (y : ℝ × ℝ × ℝ × ℝ) :
    y ∈ gridCube M t₀ X k ↔ k = gridIndex M t₀ X y := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hX)
  have hlam : 0 < (X : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hX_pos _
  rcases k with ⟨k₁, k₂, k₃, k₄⟩
  rcases y with ⟨y₁, y₂, y₃, y₄⟩
  unfold gridCube gridIndex scaleTuple latticeTuple
  simp only [Set.mem_prod, mem_Ico_grid_iff hlam, Prod.mk.injEq]

private theorem dist_lt_of_mem_gridCube {M X : ℕ} [NeZero M] (_hX : 1 ≤ X)
    (t₀ : ZMod M × ZMod M × ZMod M × ZMod M) (k : ℤ × ℤ × ℤ × ℤ)
    {y : ℝ × ℝ × ℝ × ℝ} (hy : y ∈ gridCube M t₀ X k) :
    dist y (scaleTuple ((X : ℝ) ^ ((1 : ℝ) / 4)) (latticeTuple M t₀ k)) <
      (M : ℝ) / (X : ℝ) ^ ((1 : ℝ) / 4) := by
  set lam : ℝ := (X : ℝ) ^ ((1 : ℝ) / 4)
  set h : ℝ := (M : ℝ) / lam
  set x := scaleTuple lam (latticeTuple M t₀ k)
  have h1d : ∀ {a b : ℝ}, b ∈ Set.Ico a (a + h) → dist b a < h := by
    intro a b hb
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hb.1])]
    linarith [hb.2]
  rcases hy with ⟨hy1, hy2, hy3, hy4⟩
  rw [Prod.dist_eq, max_lt_iff]
  refine ⟨h1d hy1, ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  refine ⟨h1d hy2, ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨h1d hy3, h1d hy4⟩

/-- Fixed-`ε` 4D geometry-of-numbers asymptotic in a residue class modulo `M`:
`#(posHessianModTruncFinset M t₀ ε X) / X → (volume (K_open ε)).toReal / M⁴`. -/
private theorem tendsto_card_posHessianModTruncFinset_div (M : ℕ) [NeZero M]
    (t₀ : ZMod M × ZMod M × ZMod M × ZMod M) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Tendsto (fun X : ℕ => ((posHessianModTruncFinset M t₀ ε X).card : ℝ) / (X : ℝ))
      atTop (𝓝 ((volume (K_open ε)).toReal / (M : ℝ) ^ 4)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hM4_pos : (0 : ℝ) < (M : ℝ) ^ 4 := pow_pos hM_pos 4
  -- Inner sequence `G n` and outer sequence `F n`
  let G : ℕ → Set (ℝ × ℝ × ℝ × ℝ) := fun n =>
    {x | ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) < Metric.infEDist x (K_open ε)ᶜ}
  let F : ℕ → Set (ℝ × ℝ × ℝ × ℝ) := fun n =>
    {x | Metric.infEDist x (K_closed ε) < ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ))}
  have hG_mono : Monotone G := by
    intro m n hmn x hx
    dsimp [G] at hx ⊢
    refine lt_of_le_of_lt ?_ hx
    refine ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) ?_)
    exact_mod_cast Nat.add_le_add_right hmn 1
  have hG_union : (⋃ n : ℕ, G n) = K_open ε := by
    ext x
    simp only [Set.mem_iUnion, G, Set.mem_ofPred]
    constructor
    · rintro ⟨n, hn⟩
      by_contra hnot
      have h0 : Metric.infEDist x (K_open ε)ᶜ ≤ edist x x :=
        Metric.infEDist_le_edist_of_mem hnot
      rw [edist_self] at h0
      exact not_lt_of_ge h0 (lt_of_le_of_lt zero_le hn)
    · intro hx
      have hclosed : IsClosed (K_open ε)ᶜ := (isOpen_K_open ε).isClosed_compl
      have hnot_cl : x ∉ closure (K_open ε)ᶜ := by
        rw [hclosed.closure_eq]; exact fun h => h hx
      have hne0 : Metric.infEDist x (K_open ε)ᶜ ≠ 0 :=
        mt Metric.mem_closure_iff_infEDist_zero.mpr hnot_cl
      by_cases htop : Metric.infEDist x (K_open ε)ᶜ = ⊤
      · refine ⟨0, ?_⟩; rw [htop]; exact ENNReal.ofReal_lt_top
      · set d : ℝ := (Metric.infEDist x (K_open ε)ᶜ).toReal
        have hd_pos : 0 < d := ENNReal.toReal_pos hne0 htop
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
        refine ⟨n, ?_⟩
        rw [← ENNReal.ofReal_toReal htop]
        refine ENNReal.ofReal_lt_ofReal_iff hd_pos |>.mpr ?_
        rw [div_lt_iff₀ (by positivity)]
        have hlt : 1 / d < ((n + 1 : ℕ) : ℝ) := lt_trans hn (by push_cast; linarith)
        have hmul := (div_lt_iff₀ hd_pos).mp hlt
        linarith
  have hF_open : ∀ n : ℕ, IsOpen (F n) := fun n =>
    isOpen_lt Metric.continuous_infEDist continuous_const
  have hF_anti : Antitone F := by
    intro m n hmn x hx
    dsimp [F] at hx ⊢
    refine lt_of_lt_of_le hx ?_
    refine ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) ?_)
    exact_mod_cast Nat.add_le_add_right hmn 1
  -- `F 0` is contained in `[-B, B]⁴` with `B = 32 / ε⁸ + 1`, hence has finite 4D measure
  let B : ℝ := 32 / ε ^ 8 + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hF0_sub : F 0 ⊆
      Set.Icc (-B) B ×ˢ (Set.Icc (-B) B ×ˢ (Set.Icc (-B) B ×ˢ Set.Icc (-B) B)) := by
    intro y hy
    dsimp [F] at hy
    simp only [Nat.cast_one, div_one] at hy
    obtain ⟨x, hx, hedist⟩ := Metric.infEDist_lt_iff.mp hy
    rw [edist_dist] at hedist
    have hdist : dist y x < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hedist
    obtain ⟨hx1, hx2, hx3, hx4⟩ := K_closed_coord_bounds hε0 hε1 hx
    have hd1 : |y.1 - x.1| < 1 := by
      rw [← Real.dist_eq]
      exact lt_of_le_of_lt (le_max_left _ _) (by rwa [← Prod.dist_eq])
    have hd_rest1 : dist y.2 x.2 < 1 :=
      lt_of_le_of_lt (le_max_right _ _) (by rwa [← Prod.dist_eq])
    have hd2 : |y.2.1 - x.2.1| < 1 := by
      rw [← Real.dist_eq]
      exact lt_of_le_of_lt (le_max_left _ _) (by rwa [← Prod.dist_eq])
    have hd_rest2 : dist y.2.2 x.2.2 < 1 :=
      lt_of_le_of_lt (le_max_right _ _) (by rwa [← Prod.dist_eq])
    have hd3 : |y.2.2.1 - x.2.2.1| < 1 := by
      rw [← Real.dist_eq]
      exact lt_of_le_of_lt (le_max_left _ _) (by rwa [← Prod.dist_eq])
    have hd4 : |y.2.2.2 - x.2.2.2| < 1 := by
      rw [← Real.dist_eq]
      exact lt_of_le_of_lt (le_max_right _ _) (by rwa [← Prod.dist_eq])
    have hbox : ∀ {u v : ℝ}, |u - v| < 1 → |v| ≤ 32 / ε ^ 8 → u ∈ Set.Icc (-B) B := by
      intro u v huv hv
      rw [abs_lt] at huv
      rw [abs_le] at hv
      exact ⟨by dsimp [B]; linarith, by dsimp [B]; linarith⟩
    exact ⟨hbox hd1 hx1, hbox hd2 hx2, hbox hd3 hx3, hbox hd4 hx4⟩
  have hF0_ne_top : volume (F 0) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hF0_sub)
    rw [show (volume : Measure (ℝ × ℝ × ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod _ _,
      Measure.prod_prod,
      show (volume : Measure (ℝ × ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod _ _,
      Measure.prod_prod,
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod _ _,
      Measure.prod_prod]
    simp only [Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
  have hFn_ne_top : ∀ n : ℕ, volume (F n) ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top hF0_ne_top (measure_mono (hF_anti (Nat.zero_le n)))
  have hKc_sub_F0 : K_closed ε ⊆ F 0 := by
    intro x hx
    dsimp [F]
    have h0 : Metric.infEDist x (K_closed ε) ≤ edist x x := Metric.infEDist_le_edist_of_mem hx
    rw [edist_self] at h0
    exact lt_of_le_of_lt h0 (by simp)
  have hKc_ne_top : volume (K_closed ε) ≠ ⊤ :=
    ne_top_of_le_ne_top hF0_ne_top (measure_mono hKc_sub_F0)
  have hKo_ne_top : volume (K_open ε) ≠ ⊤ := by
    rw [volume_K_open_eq_volume_K_closed hε0]; exact hKc_ne_top
  have hGn_ne_top : ∀ n : ℕ, volume (G n) ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top hKo_ne_top
      (measure_mono (by rw [← hG_union]; exact Set.subset_iUnion G n))
  have hF_inter : (⋂ n : ℕ, F n) = K_closed ε := by
    ext x
    simp only [Set.mem_iInter, F, Set.mem_ofPred]
    constructor
    · intro hall
      rw [← (isClosed_K_closed ε).closure_eq, Metric.mem_closure_iff_infEDist_zero]
      by_contra hne0
      by_cases htop : Metric.infEDist x (K_closed ε) = ⊤
      · have h0 := hall 0; rw [htop] at h0; exact not_top_lt h0
      · set d : ℝ := (Metric.infEDist x (K_closed ε)).toReal
        have hd_pos : 0 < d := ENNReal.toReal_pos hne0 htop
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
        have hn_lt := hall n
        rw [← ENNReal.ofReal_toReal htop] at hn_lt
        have hd_lt : d < 1 / ((n + 1 : ℕ) : ℝ) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hn_lt
        have hmul1 : d * ((n + 1 : ℕ) : ℝ) < 1 := (lt_div_iff₀ (by positivity)).mp hd_lt
        have hlt2 : 1 / d < ((n + 1 : ℕ) : ℝ) := lt_trans hn (by push_cast; linarith)
        have hmul2 : 1 < ((n + 1 : ℕ) : ℝ) * d := (div_lt_iff₀ hd_pos).mp hlt2
        linarith
    · intro hx n
      have h0 : Metric.infEDist x (K_closed ε) ≤ edist x x := Metric.infEDist_le_edist_of_mem hx
      rw [edist_self] at h0
      exact lt_of_le_of_lt h0 (ENNReal.ofReal_pos.mpr (by positivity))
  -- Real volume convergence of `G n` and `F n` to `(volume (K_open ε)).toReal`
  have hlim_G : Tendsto (fun n : ℕ => (volume (G n)).toReal) atTop
      (𝓝 (volume (K_open ε)).toReal) := by
    have h1 : Tendsto (volume ∘ G) atTop (𝓝 (volume (K_open ε))) := by
      rw [← hG_union]; exact tendsto_measure_iUnion_atTop hG_mono
    exact (ENNReal.tendsto_toReal hKo_ne_top).comp h1
  have hlim_F : Tendsto (fun n : ℕ => (volume (F n)).toReal) atTop
      (𝓝 (volume (K_open ε)).toReal) := by
    have h1 : Tendsto (volume ∘ F) atTop (𝓝 (volume (K_closed ε))) := by
      rw [← hF_inter]
      exact tendsto_measure_iInter_atTop (fun n => (hF_open n).nullMeasurableSet) hF_anti
        ⟨0, hF0_ne_top⟩
    rw [← volume_K_open_eq_volume_K_closed hε0] at h1
    exact (ENNReal.tendsto_toReal hKo_ne_top).comp h1
  -- Sandwich `#(posHessianModTruncFinset M t₀ ε X) * (M⁴ / X)` between `(volume (G n)).toReal` and `(volume (F n)).toReal`
  suffices hmul_lim : Tendsto
      (fun X : ℕ => ((posHessianModTruncFinset M t₀ ε X).card : ℝ) * ((M : ℝ) ^ 4 / (X : ℝ)))
      atTop (𝓝 (volume (K_open ε)).toReal) by
    have hdiv := hmul_lim.mul_const ((M : ℝ) ^ 4)⁻¹
    rw [div_eq_mul_inv]
    refine hdiv.congr fun X => ?_
    field_simp [hM4_pos.ne']
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim_G) η hη
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hlim_F) η hη
  let n : ℕ := max N₁ N₂
  have hG_close : (volume (K_open ε)).toReal - η < (volume (G n)).toReal := by
    have h := hN₁ n (le_max_left _ _)
    rw [Real.dist_eq, abs_lt] at h; linarith
  have hF_close : (volume (F n)).toReal < (volume (K_open ε)).toReal + η := by
    have h := hN₂ n (le_max_right _ _)
    rw [Real.dist_eq, abs_lt] at h; linarith
  let X₀ : ℕ := max 1 ((M * (n + 1)) ^ 4)
  refine ⟨X₀, fun X hXX₀ => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hXX₀
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  set lam : ℝ := (X : ℝ) ^ ((1 : ℝ) / 4)
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hh_le : (M : ℝ) / lam ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
    have hpow : (((M * (n + 1) : ℕ) : ℝ) ^ (4 : ℕ)) ≤ (X : ℝ) := by
      have : (M * (n + 1)) ^ 4 ≤ X := le_trans (le_max_right _ _) hXX₀
      exact_mod_cast this
    have hr := Real.rpow_le_rpow (by positivity) hpow (show (0 : ℝ) ≤ (1 : ℝ) / 4 by norm_num)
    have hrew : ((((M * (n + 1) : ℕ) : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4)) =
        (M : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    rw [hrew] at hr
    rw [div_le_div_iff₀ hlam_pos (by positivity)]
    linarith
  classical
  let T_fin := posHessianModTruncFinset M t₀ ε X
  let K_fin : Finset (ℤ × ℤ × ℤ × ℤ) := T_fin.image (invLatticeTuple M t₀)
  have hcard_K : K_fin.card = T_fin.card := by
    refine Finset.card_image_of_injOn fun t₁ ht₁ t₂ ht₂ heq => ?_
    have hm₁ := (mem_posHessianModTruncFinset_iff_K_exact hX1 hε0 t₀ t₁).mp
      (Finset.mem_coe.mp ht₁) |>.1
    have hm₂ := (mem_posHessianModTruncFinset_iff_K_exact hX1 hε0 t₀ t₂).mp
      (Finset.mem_coe.mp ht₂) |>.1
    calc t₁ = latticeTuple M t₀ (invLatticeTuple M t₀ t₁) :=
          (latticeTuple_invLatticeTuple t₀ hm₁).symm
      _ = latticeTuple M t₀ (invLatticeTuple M t₀ t₂) := by rw [heq]
      _ = t₂ := latticeTuple_invLatticeTuple t₀ hm₂
  -- 1. `G n` is covered by `⋃ k ∈ K_fin, gridCube M t₀ X k`
  have hG_sub : G n ⊆ ⋃ k ∈ K_fin, gridCube M t₀ X k := by
    intro y hy
    let k := gridIndex M t₀ X y
    have hy_cube : y ∈ gridCube M t₀ X k :=
      (mem_gridCube_iff_eq_gridIndex hX1 t₀ k y).mpr rfl
    have hdist_lt : dist y (scaleTuple lam (latticeTuple M t₀ k)) < 1 / ((n + 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le (dist_lt_of_mem_gridCube hX1 t₀ k hy_cube) hh_le
    have hxk_open : scaleTuple lam (latticeTuple M t₀ k) ∈ K_open ε := by
      by_contra hnot
      have hle_inf : Metric.infEDist y (K_open ε)ᶜ ≤
          edist y (scaleTuple lam (latticeTuple M t₀ k)) :=
        Metric.infEDist_le_edist_of_mem hnot
      rw [edist_dist] at hle_inf
      have hle_r : ENNReal.ofReal (dist y (scaleTuple lam (latticeTuple M t₀ k))) ≤
          ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) :=
        ENNReal.ofReal_le_ofReal hdist_lt.le
      exact not_lt_of_ge (le_trans hle_inf hle_r) hy
    have hlat_mem : latticeTuple M t₀ k ∈ T_fin :=
      (mem_posHessianModTruncFinset_iff_K_exact hX1 hε0 t₀ _).mpr
        ⟨toZModTuple_latticeTuple M t₀ k, K_open_subset_K_exact ε hxk_open⟩
    have hk_mem : k ∈ K_fin := by
      refine Finset.mem_image.mpr ⟨latticeTuple M t₀ k, hlat_mem, ?_⟩
      exact invLatticeTuple_latticeTuple M t₀ k
    exact Set.mem_iUnion₂.mpr ⟨k, hk_mem, hy_cube⟩
  -- 2. Disjoint union `⋃ k ∈ K_fin, gridCube M t₀ X k` is contained in `F n`
  have hcube_sub_F : (⋃ k ∈ K_fin, gridCube M t₀ X k) ⊆ F n := by
    intro y hy
    obtain ⟨k, hk_mem, hy_cube⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨t, ht_mem, rfl⟩ := Finset.mem_image.mp hk_mem
    obtain ⟨hmod, hscale⟩ := (mem_posHessianModTruncFinset_iff_K_exact hX1 hε0 t₀ t).mp ht_mem
    have hdist_lt : dist y (scaleTuple lam t) < 1 / ((n + 1 : ℕ) : ℝ) := by
      have hc := dist_lt_of_mem_gridCube hX1 t₀ (invLatticeTuple M t₀ t) hy_cube
      rw [latticeTuple_invLatticeTuple t₀ hmod] at hc
      exact lt_of_lt_of_le hc hh_le
    have hxk_closed : scaleTuple lam t ∈ K_closed ε := K_exact_subset_K_closed hε0 hscale
    dsimp [F]
    calc Metric.infEDist y (K_closed ε)
        ≤ edist y (scaleTuple lam t) := Metric.infEDist_le_edist_of_mem hxk_closed
      _ = ENNReal.ofReal (dist y (scaleTuple lam t)) := edist_dist y (scaleTuple lam t)
      _ < ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hdist_lt
  have hdisj : Set.PairwiseDisjoint (K_fin : Set (ℤ × ℤ × ℤ × ℤ)) (gridCube M t₀ X) := by
    intro k₁ _ k₂ _ hne
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ => hne ?_
    rw [(mem_gridCube_iff_eq_gridIndex hX1 t₀ k₁ y).mp hy₁,
      (mem_gridCube_iff_eq_gridIndex hX1 t₀ k₂ y).mp hy₂]
  have hunion_vol : volume (⋃ k ∈ K_fin, gridCube M t₀ X k) =
      ENNReal.ofReal ((T_fin.card : ℝ) * ((M : ℝ) ^ 4 / (X : ℝ))) := by
    rw [measure_biUnion_finset hdisj (fun k _ => measurableSet_gridCube M t₀ X k)]
    simp only [volume_gridCube hX1 t₀, Finset.sum_const, hcard_K, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hlo_enn : volume (G n) ≤ ENNReal.ofReal ((T_fin.card : ℝ) * ((M : ℝ) ^ 4 / (X : ℝ))) := by
    rw [← hunion_vol]; exact measure_mono hG_sub
  have hhi_enn : ENNReal.ofReal ((T_fin.card : ℝ) * ((M : ℝ) ^ 4 / (X : ℝ))) ≤ volume (F n) := by
    rw [← hunion_vol]; exact measure_mono hcube_sub_F
  have hlo_R : (volume (G n)).toReal ≤ (T_fin.card : ℝ) * ((M : ℝ) ^ 4 / (X : ℝ)) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlo_enn
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hhi_R : (T_fin.card : ℝ) * ((M : ℝ) ^ 4 / (X : ℝ)) ≤ (volume (F n)).toReal := by
    have h := ENNReal.toReal_mono (hFn_ne_top n) hhi_enn
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Full residue-class asymptotic** (removing the cusp cutoff via `card_posHessianCuspStrip_le`):
for every modulus `M ≥ 1` and every residue class `t₀ ∈ (ZMod M)⁴`,
`#(posHessianModFinset M t₀ X) / X → (π² / 12) / M⁴` as `X → ∞`. -/
theorem tendsto_card_posHessianModFinset_div (M : ℕ) [NeZero M]
    (t₀ : ZMod M × ZMod M × ZMod M × ZMod M) :
    Tendsto (fun X : ℕ => ((posHessianModFinset M t₀ X).card : ℝ) / (X : ℝ))
      atTop (𝓝 ((Real.pi ^ 2 / 12) / (M : ℝ) ^ 4)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hM4_pos : (0 : ℝ) < (M : ℝ) ^ 4 := pow_pos hM_pos 4
  have hvol_lim : Tendsto
      (fun m : ℕ => (volume (K_open (1 / ((m + 2 : ℕ) : ℝ)))).toReal / (M : ℝ) ^ 4)
      atTop (𝓝 ((Real.pi ^ 2 / 12) / (M : ℝ) ^ 4)) := by
    have htr := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp tendsto_volume_K_open
    rw [ENNReal.toReal_ofReal (by positivity)] at htr
    exact htr.div_const ((M : ℝ) ^ 4)
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨m₁, hm₁⟩ := (Metric.tendsto_atTop.mp hvol_lim) (η / 4) (by positivity)
  let δ : ℝ := min 1 (η / 9000)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_η : δ ≤ η / 9000 := min_le_right _ _
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt (1 / δ ^ (3 : ℕ))
  let m : ℕ := max m₁ m₂
  let ε_m : ℝ := 1 / ((m + 2 : ℕ) : ℝ)
  have hε_pos : 0 < ε_m := by dsimp [ε_m]; positivity
  have hε_le1 : ε_m ≤ 1 := by
    dsimp [ε_m]
    refine div_le_one_of_le₀ ?_ (by positivity)
    have : (1 : ℕ) ≤ m + 2 := by omega
    exact_mod_cast this
  have hvol_close : |(volume (K_open ε_m)).toReal / (M : ℝ) ^ 4 -
      (Real.pi ^ 2 / 12) / (M : ℝ) ^ 4| < η / 4 := by
    have h := hm₁ m (le_max_left _ _)
    rwa [Real.dist_eq] at h
  have hε_lt_δ3 : ε_m ≤ δ ^ (3 : ℕ) := by
    dsimp [ε_m]
    rw [div_le_iff₀ (by positivity)]
    have hm_gt : 1 / δ ^ (3 : ℕ) < ((m + 2 : ℕ) : ℝ) := by
      have hm2_lt : m₂ < m + 2 :=
        lt_of_le_of_lt (le_max_right m₁ m₂) (Nat.lt_add_of_pos_right (by decide))
      have : (m₂ : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hm2_lt
      exact lt_trans hm₂ this
    have hmul := (div_lt_iff₀ (pow_pos hδ_pos 3)).mp hm_gt
    linarith
  have hcusp_ε : 2000 * ε_m ^ ((2 : ℝ) / 3) < η / 4 := by
    have hr := Real.rpow_le_rpow hε_pos.le hε_lt_δ3 (show (0 : ℝ) ≤ (2 : ℝ) / 3 by norm_num)
    have hrew : (δ ^ (3 : ℕ)) ^ ((2 : ℝ) / 3) = δ ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast δ 3, ← Real.rpow_mul hδ_pos.le, ← Real.rpow_natCast δ 2]
      norm_num
    rw [hrew] at hr
    have hδ2 : δ ^ (2 : ℕ) ≤ δ := by nlinarith
    linarith
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp
    (tendsto_card_posHessianModTruncFinset_div M t₀ hε_pos hε_le1)) (η / 4) (by positivity)
  let B_X : ℝ := max 1 (3000 / η)
  have hBX_pos : 0 < B_X := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let X₀ : ℕ := max 1 (max X₁ (Nat.ceil (B_X ^ (4 : ℕ))))
  refine ⟨X₀, fun X hXX₀ => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hXX₀
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hXX₁ : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hXX₀
  have htrunc_close : |((posHessianModTruncFinset M t₀ ε_m X).card : ℝ) / (X : ℝ) -
      (volume (K_open ε_m)).toReal / (M : ℝ) ^ 4| < η / 4 := by
    have h := hX₁ X hXX₁
    rwa [Real.dist_eq] at h
  -- Bound the cusp strip `posHessianModFinset \ posHessianModTruncFinset`
  let P : ℕ := Nat.floor (ε_m * (X : ℝ) ^ ((1 : ℝ) / 4))
  have hP_le : (P : ℝ) ≤ ε_m * (X : ℝ) ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hdiff_sub : posHessianModFinset M t₀ X \ posHessianModTruncFinset M t₀ ε_m X ⊆
      (posHessianBoxFinset X).filter (fun t => t.1 ≤ (P : ℤ)) := by
    classical
    intro t ht
    obtain ⟨htM, htnot⟩ := Finset.mem_sdiff.mp ht
    unfold posHessianModTruncFinset at htnot
    rw [Finset.mem_filter] at htnot
    have hlt : (t.1 : ℝ) < ε_m * (X : ℝ) ^ ((1 : ℝ) / 4) :=
      lt_of_not_ge fun hge => htnot ⟨htM, hge⟩
    have htB : t ∈ posHessianBoxFinset X := (Finset.mem_filter.mp htM).1
    have hp_pos : 0 < t.1 := ((mem_posHessianBoxFinset_iff X t).mp htB).1.1
    have hfl : t.1.toNat ≤ P := Nat.le_floor (by
      have : (t.1.toNat : ℝ) = (t.1 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hp_pos.le
      rw [this]; exact hlt.le)
    have hZ : (t.1.toNat : ℤ) ≤ (P : ℤ) := by exact_mod_cast hfl
    rw [Int.toNat_of_nonneg hp_pos.le] at hZ
    exact Finset.mem_filter.mpr ⟨htB, hZ⟩
  have hsub_mod : posHessianModTruncFinset M t₀ ε_m X ⊆ posHessianModFinset M t₀ X := by
    classical exact Finset.filter_subset _ _
  have hcard_diff_nat : (posHessianModFinset M t₀ X).card -
      (posHessianModTruncFinset M t₀ ε_m X).card ≤
      ((posHessianBoxFinset X).filter (fun t => t.1 ≤ (P : ℤ))).card := by
    rw [← Finset.card_sdiff_of_subset hsub_mod]
    exact Finset.card_le_card hdiff_sub
  have hcard_le : (posHessianModTruncFinset M t₀ ε_m X).card ≤
      (posHessianModFinset M t₀ X).card := Finset.card_le_card hsub_mod
  have hcs := card_posHessianCuspStrip_le hX1 P
  have hP_rpow : (P : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) ≤
      ε_m ^ ((2 : ℝ) / 3) * (X : ℝ) := by
    calc (P : ℝ) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6)
        ≤ (ε_m * (X : ℝ) ^ ((1 : ℝ) / 4)) ^ ((2 : ℝ) / 3) * (X : ℝ) ^ ((5 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Nat.cast_nonneg _) hP_le (by norm_num))
            (by positivity)
      _ = ε_m ^ ((2 : ℝ) / 3) * (((X : ℝ) ^ ((1 : ℝ) / 4)) ^ ((2 : ℝ) / 3) *
            (X : ℝ) ^ ((5 : ℝ) / 6)) := by
          rw [Real.mul_rpow hε_pos.le (by positivity)]; ring
      _ = ε_m ^ ((2 : ℝ) / 3) * (X : ℝ) := by
          rw [← Real.rpow_mul hX_pos.le, ← Real.rpow_add hX_pos]; norm_num
  have h620_lt : 620 * (X : ℝ) ^ ((3 : ℝ) / 4) / (X : ℝ) < η / 4 := by
    have hBX_le : B_X ^ (4 : ℕ) ≤ (X : ℝ) := by
      have : Nat.ceil (B_X ^ (4 : ℕ)) ≤ X :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hXX₀
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
    have hr := Real.rpow_le_rpow (by positivity) hBX_le (show (0 : ℝ) ≤ (1 : ℝ) / 4 by norm_num)
    have hrew : (B_X ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = B_X := by
      rw [← Real.rpow_natCast B_X 4, ← Real.rpow_mul hBX_pos.le]; norm_num
    rw [hrew] at hr
    have h3000 : 3000 / η ≤ (X : ℝ) ^ ((1 : ℝ) / 4) := le_trans (le_max_right _ _) hr
    have hmul1 : 3000 ≤ (X : ℝ) ^ ((1 : ℝ) / 4) * η := (div_le_iff₀ hη).mp h3000
    rw [div_lt_iff₀ hX_pos]
    have hX_split : (X : ℝ) = (X : ℝ) ^ ((3 : ℝ) / 4) * (X : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have hX34_pos : 0 < (X : ℝ) ^ ((3 : ℝ) / 4) := by positivity
    nlinarith
  have hdiff_R : |((posHessianModFinset M t₀ X).card : ℝ) / (X : ℝ) -
      ((posHessianModTruncFinset M t₀ ε_m X).card : ℝ) / (X : ℝ)| < η / 2 := by
    have hnn : ((posHessianModTruncFinset M t₀ ε_m X).card : ℝ) ≤
        ((posHessianModFinset M t₀ X).card : ℝ) := by exact_mod_cast hcard_le
    have hsub_R : ((posHessianModFinset M t₀ X).card : ℝ) -
        ((posHessianModTruncFinset M t₀ ε_m X).card : ℝ) ≤
        2000 * ε_m ^ ((2 : ℝ) / 3) * (X : ℝ) + 620 * (X : ℝ) ^ ((3 : ℝ) / 4) := by
      have h1 : (((posHessianModFinset M t₀ X).card -
          (posHessianModTruncFinset M t₀ ε_m X).card : ℕ) : ℝ) ≤
          (((posHessianBoxFinset X).filter (fun t => t.1 ≤ (P : ℤ))).card : ℝ) := by
        exact_mod_cast hcard_diff_nat
      rw [Nat.cast_sub hcard_le] at h1
      linarith
    have hdiv_le : (((posHessianModFinset M t₀ X).card : ℝ) -
        ((posHessianModTruncFinset M t₀ ε_m X).card : ℝ)) / (X : ℝ) ≤
        2000 * ε_m ^ ((2 : ℝ) / 3) + 620 * (X : ℝ) ^ ((3 : ℝ) / 4) / (X : ℝ) := by
      have h := div_le_div_of_nonneg_right hsub_R hX_pos.le
      have hrew : (2000 * ε_m ^ ((2 : ℝ) / 3) * (X : ℝ) + 620 * (X : ℝ) ^ ((3 : ℝ) / 4)) / (X : ℝ) =
          2000 * ε_m ^ ((2 : ℝ) / 3) + 620 * (X : ℝ) ^ ((3 : ℝ) / 4) / (X : ℝ) := by
        field_simp [hX_pos.ne']
      rwa [hrew] at h
    rw [← sub_div, abs_of_nonneg (div_nonneg (by linarith) hX_pos.le)]
    linarith
  rw [Real.dist_eq]
  calc |((posHessianModFinset M t₀ X).card : ℝ) / (X : ℝ) - (Real.pi ^ 2 / 12) / (M : ℝ) ^ 4|
      ≤ |((posHessianModFinset M t₀ X).card : ℝ) / (X : ℝ) -
          ((posHessianModTruncFinset M t₀ ε_m X).card : ℝ) / (X : ℝ)| +
        |((posHessianModTruncFinset M t₀ ε_m X).card : ℝ) / (X : ℝ) -
          (volume (K_open ε_m)).toReal / (M : ℝ) ^ 4| +
        |(volume (K_open ε_m)).toReal / (M : ℝ) ^ 4 - (Real.pi ^ 2 / 12) / (M : ℝ) ^ 4| := by
        have h1 := abs_sub_le (((posHessianModFinset M t₀ X).card : ℝ) / (X : ℝ))
          (((posHessianModTruncFinset M t₀ ε_m X).card : ℝ) / (X : ℝ))
          ((Real.pi ^ 2 / 12) / (M : ℝ) ^ 4)
        have h2 := abs_sub_le (((posHessianModTruncFinset M t₀ ε_m X).card : ℝ) / (X : ℝ))
          ((volume (K_open ε_m)).toReal / (M : ℝ) ^ 4)
          ((Real.pi ^ 2 / 12) / (M : ℝ) ^ 4)
        linarith
    _ < η := by linarith

/-! ### Section 3: Sieve assembly and unconditional `C₃` Cohen–Lenstra moments -/

/-- At each fixed prime cutoff `Z`, `#(sievedPosHessianFinset Z X) / X` converges to
`(π² / 12) * cubicSieveDensity Z`. -/
theorem tendsto_card_sievedPosHessianFinset_div (Z : ℕ) :
    Tendsto (fun X : ℕ => ((sievedPosHessianFinset Z X).card : ℝ) / (X : ℝ))
      atTop (𝓝 ((Real.pi ^ 2 / 12) * cubicSieveDensity Z)) := by
  let M := cubicSieveModulus Z
  have hpart : ∀ X : ℕ,
      ((sievedPosHessianFinset Z X).card : ℝ) / (X : ℝ) =
        ∑ t₀ ∈ admissibleSieveFinset Z, ((posHessianModFinset M t₀ X).card : ℝ) / (X : ℝ) := by
    intro X
    have hbiU : sievedPosHessianFinset Z X =
        (admissibleSieveFinset Z).biUnion (fun t₀ => posHessianModFinset M t₀ X) := by
      ext t
      simp only [sievedPosHessianFinset, posHessianModFinset, Finset.mem_biUnion,
        Finset.mem_filter, M]
      constructor
      · rintro ⟨htB, hadm⟩
        exact ⟨toZModTuple (cubicSieveModulus Z) t, hadm, htB, rfl⟩
      · rintro ⟨t₀, ht₀, htB, rfl⟩
        exact ⟨htB, ht₀⟩
    have hdisj : Set.PairwiseDisjoint
        (admissibleSieveFinset Z : Set (ZMod M × ZMod M × ZMod M × ZMod M))
        (fun t₀ => posHessianModFinset M t₀ X) := by
      intro t₁ _ t₂ _ hne
      refine Finset.disjoint_left.mpr fun t ht₁ ht₂ => hne ?_
      rw [← (Finset.mem_filter.mp ht₁).2, ← (Finset.mem_filter.mp ht₂).2]
    rw [hbiU, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_div]
  have hsum := tendsto_finsetSum (admissibleSieveFinset Z) fun t₀ _ =>
    tendsto_card_posHessianModFinset_div M t₀
  have htarget :
      (∑ _t₀ ∈ admissibleSieveFinset Z, (Real.pi ^ 2 / 12) / (M : ℝ) ^ 4) =
        (Real.pi ^ 2 / 12) * cubicSieveDensity Z := by
    rw [Finset.sum_const, nsmul_eq_mul]
    unfold cubicSieveDensity
    dsimp [M]
    ring
  rw [htarget] at hsum
  exact hsum.congr fun X => (hpart X).symm

/-- **Fundamental-discriminant Davenport–Heilbronn density theorem**:
`#(posHessianFundFinset X) / X → (π² / 12) * (36 / π⁴) = 3 / π²` as `X → ∞`. -/
theorem tendsto_card_posHessianFundFinset_div :
    Tendsto (fun X : ℕ => ((posHessianFundFinset X).card : ℝ) / (X : ℝ))
      atTop (𝓝 (3 / Real.pi ^ 2)) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsieve_lim : Tendsto (fun Z : ℕ => (Real.pi ^ 2 / 12) * cubicSieveDensity Z)
      atTop (𝓝 (3 / Real.pi ^ 2)) := by
    have hm := tendsto_cubicSieveDensity.const_mul (Real.pi ^ 2 / 12)
    have hEq : (Real.pi ^ 2 / 12) * (36 / Real.pi ^ 4) = 3 / Real.pi ^ 2 := by
      field_simp [hpi_ne]; ring
    rwa [hEq] at hm
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨Z₁, hZ₁⟩ := (Metric.tendsto_atTop.mp hsieve_lim) (η / 3) (by positivity)
  let Z : ℕ := max 4 (max Z₁ (Nat.ceil (900000 / η) + 1))
  have hZ4 : 4 ≤ Z := le_max_left _ _
  have hZZ₁ : Z₁ ≤ Z := le_trans (le_max_left _ _) (le_max_right _ _)
  have hZ_pos : (0 : ℝ) < (Z : ℝ) := by positivity
  have hsieve_close : |(Real.pi ^ 2 / 12) * cubicSieveDensity Z - 3 / Real.pi ^ 2| < η / 3 := by
    have h := hZ₁ Z hZZ₁
    rwa [Real.dist_eq] at h
  have hZ_tail : 150000 / (Z : ℝ) ≤ η / 6 := by
    have hceil : 900000 / η ≤ (Z : ℝ) := by
      have : Nat.ceil (900000 / η) ≤ Z :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
    have hmul : 900000 ≤ (Z : ℝ) * η := (div_le_iff₀ hη).mp hceil
    rw [div_le_div_iff₀ hZ_pos (by norm_num)]
    linarith
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp
    (tendsto_card_sievedPosHessianFinset_div Z)) (η / 3) (by positivity)
  let B : ℝ := max 1 (15000 / η)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let X₀ : ℕ := max 1 (max X₁ (Nat.ceil (B ^ (20 : ℕ))))
  refine ⟨X₀, fun X hXX₀ => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hXX₀
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hXX₁ : X₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hXX₀
  have hsieved_X_close : |((sievedPosHessianFinset Z X).card : ℝ) / (X : ℝ) -
      (Real.pi ^ 2 / 12) * cubicSieveDensity Z| < η / 3 := by
    have h := hX₁ X hXX₁
    rwa [Real.dist_eq] at h
  -- Bound `#(squarefulTailFinset Z X) / X ≤ η / 3`
  have hBX : B ^ (20 : ℕ) ≤ (X : ℝ) := by
    have : Nat.ceil (B ^ (20 : ℕ)) ≤ X :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hXX₀
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast this)
  have hr := Real.rpow_le_rpow (by positivity) hBX (show (0 : ℝ) ≤ (1 : ℝ) / 20 by norm_num)
  have hrew : (B ^ (20 : ℕ)) ^ ((1 : ℝ) / 20) = B := by
    rw [← Real.rpow_natCast B 20, ← Real.rpow_mul hB_pos.le]; norm_num
  rw [hrew] at hr
  have h15000 : 15000 ≤ (X : ℝ) ^ ((1 : ℝ) / 20) * η :=
    (div_le_iff₀ hη).mp (le_trans (le_max_right _ _) hr)
  have h2500_le : 2500 * (X : ℝ) ^ ((19 : ℝ) / 20) / (X : ℝ) ≤ η / 6 := by
    rw [div_le_iff₀ hX_pos]
    have hX_split : (X : ℝ) = (X : ℝ) ^ ((19 : ℝ) / 20) * (X : ℝ) ^ ((1 : ℝ) / 20) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have hX19_nn : 0 ≤ (X : ℝ) ^ ((19 : ℝ) / 20) := by positivity
    nlinarith
  have htail_div : ((squarefulTailFinset Z X).card : ℝ) / (X : ℝ) ≤ η / 3 := by
    have htail := div_le_div_of_nonneg_right (card_squarefulTailFinset_le hZ4 hX1) hX_pos.le
    have hsplit : (150000 * (X : ℝ) / (Z : ℝ) + 2500 * (X : ℝ) ^ ((19 : ℝ) / 20)) / (X : ℝ) =
        150000 / (Z : ℝ) + 2500 * (X : ℝ) ^ ((19 : ℝ) / 20) / (X : ℝ) := by
      field_simp [hX_pos.ne', hZ_pos.ne']
    rw [hsplit] at htail
    linarith
  have hfund_sieved : |((posHessianFundFinset X).card : ℝ) / (X : ℝ) -
      ((sievedPosHessianFinset Z X).card : ℝ) / (X : ℝ)| ≤ η / 3 := by
    rw [← sub_div, abs_div, abs_of_pos hX_pos]
    exact le_trans
      (div_le_div_of_nonneg_right (abs_card_posHessianFundFinset_sub_sieved_le Z X) hX_pos.le)
      htail_div
  rw [Real.dist_eq]
  calc |((posHessianFundFinset X).card : ℝ) / (X : ℝ) - 3 / Real.pi ^ 2|
      ≤ |((posHessianFundFinset X).card : ℝ) / (X : ℝ) -
          ((sievedPosHessianFinset Z X).card : ℝ) / (X : ℝ)| +
        |((sievedPosHessianFinset Z X).card : ℝ) / (X : ℝ) -
          (Real.pi ^ 2 / 12) * cubicSieveDensity Z| +
        |(Real.pi ^ 2 / 12) * cubicSieveDensity Z - 3 / Real.pi ^ 2| := by
        have h1 := abs_sub_le (((posHessianFundFinset X).card : ℝ) / (X : ℝ))
          (((sievedPosHessianFinset Z X).card : ℝ) / (X : ℝ))
          (3 / Real.pi ^ 2)
        have h2 := abs_sub_le (((sievedPosHessianFinset Z X).card : ℝ) / (X : ℝ))
          ((Real.pi ^ 2 / 12) * cubicSieveDensity Z)
          (3 / Real.pi ^ 2)
        linarith
    _ < η := by linarith

/-- **Unconditional Davenport–Heilbronn `C₃`-surjection moment theorem**:
as `X → ∞`, the average number of surjective homomorphisms
`Cl(𝓞_{ℚ(√d)}) →* Multiplicative (ZMod 3)` across `d ∈ imagQuadRadicands X` converges to `1`. -/
theorem tendsto_imagQuadSurjMoment_zmod_three :
    Tendsto (imagQuadSurjMoment (Multiplicative (ZMod 3))) atTop (𝓝 (1 : ℝ)) := by
  rw [tendsto_imagQuadSurjMoment_iff_total_asymptotic]
  obtain ⟨C, hC⟩ := exists_const_abs_sum_surjCount_zmod_three_sub_card_le
  have herr_lim : Tendsto (fun X : ℕ => (C : ℝ) / (X : ℝ)) atTop (𝓝 0) := by
    have h0 := tendsto_one_div_atTop_nhds_zero_nat.const_mul (C : ℝ)
    rw [mul_zero] at h0
    exact h0.congr fun X => by ring
  have hdiff_lim : Tendsto
      (fun X : ℕ =>
        (∑ d ∈ imagQuadRadicands X,
          (imagQuadClassSurjCount (Multiplicative (ZMod 3)) d : ℝ)) / (X : ℝ) -
        ((posHessianFundFinset X).card : ℝ) / (X : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr_lim
    filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hX_pos]
    exact div_le_div_of_nonneg_right (hC X) hX_pos.le
  have hsum := tendsto_card_posHessianFundFinset_div.add hdiff_lim
  rw [add_zero] at hsum
  exact hsum.congr fun X => by ring

/-- Every subsingleton finite commutative group `L` has `imagQuadSurjMoment L → 1`. -/
theorem tendsto_imagQuadSurjMoment_of_subsingleton (L : Type) [CommGroup L] [Subsingleton L] :
    Tendsto (imagQuadSurjMoment L) atTop (𝓝 (1 : ℝ)) := by
  rw [tendsto_imagQuadSurjMoment_iff_total_asymptotic]
  have hsurj_one : ∀ A : Type, [Group A] → surjCount A L = 1 := by
    intro A _
    unfold surjCount
    have : Unique {f : A →* L // Function.Surjective f} :=
      { default := ⟨1, fun y => ⟨1, Subsingleton.elim _ _⟩⟩
        uniq := fun g => Subtype.ext (MonoidHom.ext fun _ => Subsingleton.elim _ _) }
    exact Nat.card_unique
  refine tendsto_card_imagQuadRadicands_div.congr fun X => ?_
  congr 1
  have hsum : (∑ d ∈ imagQuadRadicands X, (imagQuadClassSurjCount L d : ℝ)) =
      ∑ _d ∈ imagQuadRadicands X, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_neg : d < 0 := ((mem_imagQuadRadicands_iff X d).mp hd).1
    unfold imagQuadClassSurjCount
    simp only [hd_neg, ↓reduceDIte]
    let _ := imagQuadField_fact hd_neg
    let _ := imagQuadField_numberField hd_neg
    exact_mod_cast (hsurj_one (ClassGroup (NumberField.RingOfIntegers (ImagQuadField d))))
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Exact subgroup count `|Subgroup (Multiplicative (ZMod 3))| = 2`. -/
theorem card_subgroup_zmod_three :
    Fintype.card (Subgroup (Multiplicative (ZMod 3))) = 2 := by
  classical
  have hcard_G : Fintype.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Fintype.card_multiplicative, ZMod.card 3]
  have huniv : (Finset.univ : Finset (Subgroup (Multiplicative (ZMod 3)))) = {⊥, ⊤} := by
    ext L
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hdvd : Fintype.card L ∣ 3 := by
      have hnat := Subgroup.card_subgroup_dvd_card L
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_G] at hnat
      exact hnat
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
    · left
      have hnat : Nat.card L ≤ 1 := by rw [Nat.card_eq_fintype_card, h1]
      exact (Subgroup.card_le_one_iff_eq_bot L).mp hnat
    · right
      refine Subgroup.eq_top_of_card_eq L ?_
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_G, h3]
  have hbot_ne_top : (⊥ : Subgroup (Multiplicative (ZMod 3))) ≠ ⊤ := by
    have hg1_ne : (Multiplicative.ofAdd (1 : ZMod 3)) ≠ 1 := by decide
    intro heq
    have hmem : Multiplicative.ofAdd (1 : ZMod 3) ∈ (⊥ : Subgroup (Multiplicative (ZMod 3))) := by
      rw [heq]; trivial
    exact hg1_ne ((Subgroup.mem_bot).mp hmem)
  rw [← Finset.card_univ, huniv, Finset.card_pair hbot_ne_top]

/-- **Unconditional Davenport–Heilbronn `C₃`-homomorphism moment theorem**:
as `X → ∞`, the average number of homomorphisms
`Multiplicative (ZMod 3) →* Cl(𝓞_{ℚ(√d)})` across `d ∈ imagQuadRadicands X` converges to
`|Subgroup (Multiplicative (ZMod 3))| = 2` (equivalently, average `3`-torsion size `|Cl(K_d)[3]| → 2`). -/
theorem tendsto_imagQuadHomMoment_zmod_three :
    Tendsto (imagQuadHomMoment (Multiplicative (ZMod 3))) atTop (𝓝 (2 : ℝ)) := by
  classical
  have hcard_G : Fintype.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Fintype.card_multiplicative, ZMod.card 3]
  have hall_L : ∀ L : Subgroup (Multiplicative (ZMod 3)),
      Tendsto (imagQuadSurjMoment L) atTop (𝓝 (1 : ℝ)) := by
    intro L
    have hdvd : Fintype.card L ∣ 3 := by
      have hnat := Subgroup.card_subgroup_dvd_card L
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_G] at hnat
      exact hnat
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
    · have : Subsingleton L := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact tendsto_imagQuadSurjMoment_of_subsingleton L
    · have htop : L = ⊤ := by
        refine Subgroup.eq_top_of_card_eq L ?_
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_G, h3]
      have heq : imagQuadSurjMoment L = imagQuadSurjMoment (Multiplicative (ZMod 3)) := by
        funext X
        unfold imagQuadSurjMoment imagQuadClassSurjCount
        congr 1
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hd : d < 0
        · simp only [hd, ↓reduceDIte]
          let _ := imagQuadField_fact hd
          let _ := imagQuadField_numberField hd
          subst htop
          exact congrArg Nat.cast (surjCount_congr (MulEquiv.refl _) Subgroup.topEquiv)
        · simp [hd]
      rw [heq]
      exact tendsto_imagQuadSurjMoment_zmod_three
  have hsum : Tendsto
      (fun X : ℕ => ∑ L : Subgroup (Multiplicative (ZMod 3)), imagQuadSurjMoment L X)
      atTop (𝓝 (∑ _L : Subgroup (Multiplicative (ZMod 3)), (1 : ℝ))) :=
    tendsto_finsetSum Finset.univ fun L _ => hall_L L
  simp only [Finset.sum_const, Finset.card_univ, card_subgroup_zmod_three,
    nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hsum
  exact hsum.congr fun X => (imagQuadHomMoment_eq_sum_subgroup_surjMoment _ X).symm

/-- Exact automorphism count `|Aut(Multiplicative (ZMod 3))| = 2` (for any `Fintype` instance). -/
theorem card_aut_zmod_three
    (inst : Fintype (Multiplicative (ZMod 3) ≃* Multiplicative (ZMod 3))) :
    @Fintype.card (Multiplicative (ZMod 3) ≃* Multiplicative (ZMod 3)) inst = 2 := by
  classical
  let g₁ : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
  have hg1_ne1 : g₁ ≠ 1 := by decide
  have hg1_ne_inv : g₁ ≠ g₁⁻¹ := by decide
  have h3 : ∀ x : Multiplicative (ZMod 3), x = 1 ∨ x = g₁ ∨ x = g₁⁻¹ := by decide
  let e_neg : Multiplicative (ZMod 3) ≃* Multiplicative (ZMod 3) :=
    MulEquiv.inv (Multiplicative (ZMod 3))
  have hne : MulEquiv.refl (Multiplicative (ZMod 3)) ≠ e_neg := by
    intro heq
    exact hg1_ne_inv (MulEquiv.congr_fun heq g₁)
  have huniv : (@Finset.univ (Multiplicative (ZMod 3) ≃* Multiplicative (ZMod 3)) inst) =
      {MulEquiv.refl _, e_neg} := by
    ext e
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases h3 (e g₁) with h1 | hg | hinv
    · exfalso
      exact hg1_ne1 (e.injective (h1.trans e.map_one.symm))
    · left
      ext x
      rcases h3 x with rfl | rfl | rfl
      · simp
      · exact hg
      · simp [hg]
    · right
      ext x
      rcases h3 x with rfl | rfl | rfl
      · simp [e_neg]
      · exact hinv
      · simp [e_neg, hinv]
  rw [← @Finset.card_univ _ inst, huniv, Finset.card_pair hne]

/-- **Unconditional Davenport–Heilbronn unramified-cubic-extension mean theorem**:
as `X → ∞`, the average number of unmarked everywhere-unramified cyclic cubic extensions
`L / ℚ(√d)` (`L ⊂ ℂ`) per imaginary quadratic field `ℚ(√d)` (`|disc(ℚ(√d))| ≤ X`) converges to
`1 / 2`. -/
theorem tendsto_imagQuadUnramifiedCubicExt_mean :
    Tendsto
      (fun X : ℕ =>
        (∑ d ∈ imagQuadRadicands X,
          (imagQuadUnramifiedExtCount (Multiplicative (ZMod 3)) d : ℝ)) /
          ((imagQuadRadicands X).card : ℝ))
      atTop (𝓝 ((1 : ℝ) / 2)) := by
  have h := (tendsto_imagQuadSurjMoment_iff_unramifiedExt_mean (Multiplicative (ZMod 3))).mp
    tendsto_imagQuadSurjMoment_zmod_three
  rw [card_aut_zmod_three _] at h
  simpa using h

/-- **Unconditional Davenport–Heilbronn unramified-cubic-extension total asymptotic**:
as `X → ∞`, the total number of unmarked everywhere-unramified cyclic cubic extensions
`L / ℚ(√d)` (`|disc(ℚ(√d))| ≤ X`) divided by `X` converges to `3 / (2 π²)`. -/
theorem tendsto_imagQuadUnramifiedCubicExt_total :
    Tendsto
      (fun X : ℕ =>
        (∑ d ∈ imagQuadRadicands X,
          (imagQuadUnramifiedExtCount (Multiplicative (ZMod 3)) d : ℝ)) / (X : ℝ))
      atTop (𝓝 (3 / (2 * Real.pi ^ 2))) := by
  have h := (tendsto_imagQuadSurjMoment_iff_unramifiedExt_total (Multiplicative (ZMod 3))).mp
    tendsto_imagQuadSurjMoment_zmod_three
  rw [card_aut_zmod_three _] at h
  have hrew : (3 : ℝ) / (Real.pi ^ 2 * ((2 : ℕ) : ℝ)) = 3 / (2 * Real.pi ^ 2) := by
    push_cast; ring
  rwa [hrew] at h

/-- Every finite commutative group `H` of cardinality `3` is isomorphic to
`Multiplicative (ZMod 3)`. -/
theorem nonempty_mulEquiv_zmod_three_of_card_eq_three
    (H : Type) [CommGroup H] [Fintype H] (hcard : Fintype.card H = 3) :
    Nonempty (Multiplicative (ZMod 3) ≃* H) := by
  classical
  have hgt : 1 < Fintype.card H := by omega
  obtain ⟨g, hg_ne⟩ := Fintype.exists_ne_of_one_lt_card hgt (1 : H)
  have hg3 : g ^ 3 = 1 := by
    rw [← hcard]
    exact pow_card_eq_one
  let φ : Multiplicative (ZMod 3) →* H :=
    { toFun := fun x => g ^ (Multiplicative.toAdd x).val
      map_one' := by
        change g ^ (0 : ZMod 3).val = 1
        simp
      map_mul' := fun x y => by
        change g ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
          g ^ (Multiplicative.toAdd x).val * g ^ (Multiplicative.toAdd y).val
        rw [ZMod.val_add]
        have hmod := Nat.div_add_mod
          ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) 3
        conv_rhs => rw [← pow_add, ← hmod]
        rw [pow_add, pow_mul, hg3, one_pow, one_mul] }
  have h3 : ∀ x : Multiplicative (ZMod 3),
      x = 1 ∨ x = Multiplicative.ofAdd 1 ∨ x = Multiplicative.ofAdd 2 := by decide
  have hinj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    rcases h3 x with rfl | rfl | rfl
    · rfl
    · exfalso
      have hval : (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 3))).val = 1 := rfl
      change g ^ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 3))).val = 1 at hx
      rw [hval, pow_one] at hx
      exact hg_ne hx
    · exfalso
      have hval : (Multiplicative.toAdd (Multiplicative.ofAdd (2 : ZMod 3))).val = 2 := rfl
      change g ^ (Multiplicative.toAdd (Multiplicative.ofAdd (2 : ZMod 3))).val = 1 at hx
      rw [hval] at hx
      have hg1 : g = 1 := by
        calc
          g = g * 1 := (mul_one g).symm
          _ = g * g ^ 2 := by rw [hx]
          _ = g ^ 3 := by group
          _ = 1 := hg3
      exact hg_ne hg1
  have hcard_z3 : Fintype.card (Multiplicative (ZMod 3)) = Fintype.card H := by
    rw [Fintype.card_multiplicative, ZMod.card 3, hcard]
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard_z3⟩
  exact ⟨MulEquiv.ofBijective φ hbij⟩

/-- Isomorphic target groups have identical empirical surjection moments. -/
theorem imagQuadSurjMoment_congr {H₁ H₂ : Type} [CommGroup H₁] [CommGroup H₂]
    (e : H₁ ≃* H₂) (X : ℕ) :
    imagQuadSurjMoment H₁ X = imagQuadSurjMoment H₂ X := by
  unfold imagQuadSurjMoment imagQuadClassSurjCount
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : d < 0
  · simp only [hd, ↓reduceDIte]
    let _ := imagQuadField_fact hd
    let _ := imagQuadField_numberField hd
    exact congrArg Nat.cast (surjCount_congr (MulEquiv.refl _) e)
  · simp [hd]

/-- Isomorphic source groups have identical empirical homomorphism moments. -/
theorem imagQuadHomMoment_congr {H₁ H₂ : Type} [CommGroup H₁] [CommGroup H₂]
    (e : H₁ ≃* H₂) (X : ℕ) :
    imagQuadHomMoment H₁ X = imagQuadHomMoment H₂ X := by
  unfold imagQuadHomMoment imagQuadClassHomCount
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : d < 0
  · simp only [hd, ↓reduceDIte]
    let _ := imagQuadField_fact hd
    let _ := imagQuadField_numberField hd
    refine congrArg Nat.cast (Nat.card_congr ?_)
    exact
      { toFun := fun f => f.comp e.symm.toMonoidHom
        invFun := fun g => g.comp e.toMonoidHom
        left_inv := fun f => by ext x; simp
        right_inv := fun g => by ext x; simp }
  · simp [hd]

/-- Unconditional homomorphism-moment convergence `imagQuadHomMoment H → |Subgroup H|` for every
trivial (`|H| = 1`) commutative group `H`. -/
theorem tendsto_imagQuadHomMoment_of_card_eq_one
    (H : Type) [CommGroup H] [Fintype H] (hcard : Fintype.card H = 1) :
    Tendsto (imagQuadHomMoment H) atTop (𝓝 (Fintype.card (Subgroup H) : ℝ)) := by
  classical
  have hsum :
      Tendsto (fun X : ℕ => ∑ L : Subgroup H, imagQuadSurjMoment L X) atTop
        (𝓝 (∑ _L : Subgroup H, (1 : ℝ))) := by
    refine tendsto_finsetSum Finset.univ fun L _ => ?_
    have hL : Fintype.card L ≤ 1 := by
      have hle : Fintype.card L ≤ Fintype.card H := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      omega
    have : Subsingleton L := Fintype.card_le_one_iff_subsingleton.mp hL
    exact tendsto_imagQuadSurjMoment_of_subsingleton L
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
  exact hsum.congr fun X => (imagQuadHomMoment_eq_sum_subgroup_surjMoment H X).symm

/-- Unconditional Davenport–Heilbronn homomorphism-moment convergence
`imagQuadHomMoment H → |Subgroup H|` for every commutative group `H` of order `3`. -/
theorem tendsto_imagQuadHomMoment_of_card_eq_three
    (H : Type) [CommGroup H] [Fintype H] (hcard : Fintype.card H = 3) :
    Tendsto (imagQuadHomMoment H) atTop (𝓝 (Fintype.card (Subgroup H) : ℝ)) := by
  obtain ⟨e⟩ := nonempty_mulEquiv_zmod_three_of_card_eq_three H hcard
  have hsub_card : Fintype.card (Subgroup H) = 2 := by
    rw [← card_subgroup_zmod_three]
    exact Fintype.card_congr (MulEquiv.mapSubgroup e).symm.toEquiv
  rw [hsub_card, Nat.cast_ofNat]
  exact tendsto_imagQuadHomMoment_zmod_three.congr (imagQuadHomMoment_congr e)

end TruthMines.CohenLenstraImaginaryQuadratic
