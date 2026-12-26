module

public import TruthMines.Results.MultiSectorBlackHoleInextendibility.WitnessExteriorMultiSector
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.MeasureTheory.Group.Measure

/-!
# Witness 4b-i: Two-Sided `L¹`-Singular Nonzero-Shift Positive-Area Double-Null Corner

Constructs an explicit globally hyperbolic 4D spacetime `(U_cor, etaOpenMetric4 U_cor,
etaOpenTimeOrient4 U_cor)` over `(S2CornerWit, hS2CornerWit)` carrying a global
(`P.collarSet = Set.univ`) `PositiveAreaDoubleNullCorner4` structure with:
- elementary closed-form algebraic null profile bijection
  `GProf s = -((-s + √(s² - 4 s))²) / 4` (`s ∈ (-1 / 2, 0)`) and inverse
  `GInv y = y / (1 + √(-y))` (`y ∈ (-1, 0)`), whose derivative `dGProf s ∈ (1, 4)` is bounded
  above and below while `d2GProf s → -∞` (`s ↑ 0⁻`) with `|d2GProf| ∈ L¹(-1 / 2, 0)`;
- genuinely nonzero incoming shift `b_v u v ϑ = rotFlowVec ϑ ≠ 0` at `equatorS2Corner` generated
  by azimuthal rotation `rotZ3 (-v)` around the `x₃`-axis;
- two-sided unbounded lapse derivatives `∂_u Ω² → -∞` (`u ↑ 0⁻`) and `∂_v Ω² → -∞` (`v ↑ 0⁻`);
- proper `C⁰ ∩ W^{1,1}_loc` extension `(Vec4, etaExt4, Subtype.val)` admitting the corner future
  boundary point `pCornerExt4 = (0, 0, 0, 2) ∈ futureBoundary4 g T etaExt4 Subtype.val`
  approached along `(u, v) → (0, 0)`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators NNReal ENNReal RealInnerProductSpace

namespace TruthMines.Results.MultiSectorBlackHoleInextendibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "I₂" => 𝓘(ℝ, Vec2)

/-! ## Section 1: Closed-Form Algebraic Null Profile `GProf` and Inverse `GInv` -/

/-- Closed-form algebraic null profile `(-1 / 2, 0) → (-1, 0)` with `GProf'(s) ∈ (1, 4)` and
`GProf''(s) ∼ -(3 / 8) (-s)^{-1 / 2} → -∞` as `s ↑ 0⁻`. -/
def GProf (s : ℝ) : ℝ :=
  -((-s + Real.sqrt (s ^ 2 - 4 * s)) ^ 2) / 4

/-- Exact closed-form inverse `(-1, 0) → (-1 / 2, 0)` of `GProf`. -/
def GInv (y : ℝ) : ℝ :=
  y / (1 + Real.sqrt (-y))

/-- First derivative of `GProf` on `(-1 / 2, 0)`. -/
def dGProf (s : ℝ) : ℝ :=
  1 - s + s * (s - 3) / Real.sqrt (s ^ 2 - 4 * s)

/-- Second derivative of `GProf` on `(-1 / 2, 0)`. -/
def d2GProf (s : ℝ) : ℝ :=
  -1 + s * (s ^ 2 - 6 * s + 6) / (Real.sqrt (s ^ 2 - 4 * s)) ^ 3

lemma discGProf_pos {s : ℝ} (hs : s < 0) : 0 < s ^ 2 - 4 * s := by
  nlinarith [sq_nonneg s]

lemma GProf_eq_expanded {s : ℝ} (hs : s < 0) :
    GProf s = s - (1 / 2 : ℝ) * s ^ 2 + (1 / 2 : ℝ) * s * Real.sqrt (s ^ 2 - 4 * s) := by
  unfold GProf
  have hsq : (Real.sqrt (s ^ 2 - 4 * s)) ^ 2 = s ^ 2 - 4 * s :=
    Real.sq_sqrt (discGProf_pos hs).le
  nlinarith [hsq]

lemma GProf_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) 0) :
    GProf s ∈ Set.Ioo (-1 : ℝ) 0 := by
  have hd_pos : 0 < s ^ 2 - 4 * s := discGProf_pos hs.2
  have hrt_pos : 0 < Real.sqrt (s ^ 2 - 4 * s) := Real.sqrt_pos.mpr hd_pos
  let τ : ℝ := (-s + Real.sqrt (s ^ 2 - 4 * s)) / 2
  have hτ_pos : 0 < τ := by dsimp [τ]; linarith [hs.2, hrt_pos]
  have hτ_lt1 : τ < 1 := by
    have hlt_sq : s ^ 2 - 4 * s < (2 + s) ^ 2 := by nlinarith [hs.1]
    have hrt_lt : Real.sqrt (s ^ 2 - 4 * s) < 2 + s := by
      have h1 := Real.sqrt_lt_sqrt hd_pos.le hlt_sq
      rwa [Real.sqrt_sq (by linarith [hs.1] : 0 ≤ 2 + s)] at h1
    dsimp [τ]; linarith
  have hG : GProf s = -(τ ^ 2) := by unfold GProf; dsimp [τ]; ring
  rw [hG]
  exact ⟨by nlinarith [hτ_pos, hτ_lt1], by nlinarith [sq_pos_of_pos hτ_pos]⟩

lemma GInv_mem_Ioo {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 0) :
    GInv y ∈ Set.Ioo (-1 / 2 : ℝ) 0 := by
  let t : ℝ := Real.sqrt (-y)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith [hy.2])
  have ht_lt1 : t < 1 := by
    have h1 := Real.sqrt_lt_sqrt (by linarith [hy.2]) (by linarith [hy.1] : -y < 1)
    rwa [Real.sqrt_one] at h1
  have hy_eq : y = -(t ^ 2) := by
    have hsq : t ^ 2 = -y := Real.sq_sqrt (by linarith [hy.2])
    linarith
  unfold GInv
  change y / (1 + t) ∈ Set.Ioo (-1 / 2 : ℝ) 0
  rw [hy_eq]
  have hden : 0 < 1 + t := by linarith
  refine ⟨?_, div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos ht_pos]) hden⟩
  rw [lt_div_iff₀ hden]
  nlinarith [ht_pos, ht_lt1]

lemma GProf_GInv {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 0) :
    GProf (GInv y) = y := by
  let t : ℝ := Real.sqrt (-y)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith [hy.2])
  have hden : 0 < 1 + t := by linarith
  have ht_sq : t ^ 2 = -y := Real.sq_sqrt (by linarith [hy.2])
  have hs_eq : GInv y = -(t ^ 2) / (1 + t) := by
    unfold GInv
    change y / (1 + t) = -(t ^ 2) / (1 + t)
    rw [show y = -(t ^ 2) by linarith [ht_sq]]
  have hdisc : (GInv y) ^ 2 - 4 * (GInv y) = (t * (t + 2) / (1 + t)) ^ 2 := by
    rw [hs_eq]
    field_simp [hden.ne']
    ring
  have hrt : Real.sqrt ((GInv y) ^ 2 - 4 * (GInv y)) = t * (t + 2) / (1 + t) := by
    rw [hdisc, Real.sqrt_sq (by positivity)]
  unfold GProf
  rw [hrt, hs_eq]
  have hsum : -(-(t ^ 2) / (1 + t)) + t * (t + 2) / (1 + t) = 2 * t := by
    field_simp [hden.ne']; ring
  rw [hsum]
  nlinarith [ht_sq]

lemma GInv_GProf {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) 0) :
    GInv (GProf s) = s := by
  have hd_pos : 0 < s ^ 2 - 4 * s := discGProf_pos hs.2
  have hrt_pos : 0 < Real.sqrt (s ^ 2 - 4 * s) := Real.sqrt_pos.mpr hd_pos
  let τ : ℝ := (-s + Real.sqrt (s ^ 2 - 4 * s)) / 2
  have hτ_pos : 0 < τ := by dsimp [τ]; linarith [hs.2, hrt_pos]
  have hG : GProf s = -(τ ^ 2) := by unfold GProf; dsimp [τ]; ring
  have hrt_G : Real.sqrt (-GProf s) = τ := by
    rw [hG, neg_neg, Real.sqrt_sq hτ_pos.le]
  have hτ_quad : τ ^ 2 = (-s) * (1 + τ) := by
    dsimp [τ]
    have hsq := Real.sq_sqrt hd_pos.le
    nlinarith [hsq]
  unfold GInv
  rw [hrt_G, hG]
  have hden : (1 + τ) ≠ 0 := by linarith
  field_simp [hden]
  linarith [hτ_quad]

lemma contDiffOn_GProf : ContDiffOn ℝ ∞ GProf (Set.Ioo (-1 / 2 : ℝ) 0) := by
  intro s hs
  have hd_ne : s ^ 2 - 4 * s ≠ 0 := (discGProf_pos hs.2).ne'
  have hpoly : ContDiffAt ℝ ∞ (fun r : ℝ => r ^ 2 - 4 * r) s :=
    (contDiffAt_id.pow 2).sub (contDiffAt_const.mul contDiffAt_id)
  have hrt : ContDiffAt ℝ ∞ (fun r : ℝ => Real.sqrt (r ^ 2 - 4 * r)) s :=
    (Real.contDiffAt_sqrt hd_ne).comp s hpoly
  exact ((((contDiffAt_id.neg.add hrt).pow 2).neg).div_const 4).contDiffWithinAt

lemma contDiffOn_GInv : ContDiffOn ℝ ∞ GInv (Set.Ioo (-1 : ℝ) 0) := by
  intro y hy
  have hneg_ne : -y ≠ 0 := by linarith [hy.2]
  have hrt : ContDiffAt ℝ ∞ (fun r : ℝ => Real.sqrt (-r)) y :=
    (Real.contDiffAt_sqrt hneg_ne).comp y contDiffAt_id.neg
  have hden_ne : 1 + Real.sqrt (-y) ≠ 0 := by
    have : 0 ≤ Real.sqrt (-y) := Real.sqrt_nonneg _
    linarith
  exact (contDiffAt_id.div (contDiffAt_const.add hrt) hden_ne).contDiffWithinAt

lemma hasDerivAt_GProf {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) 0) :
    HasDerivAt GProf (dGProf s) s := by
  have hd_pos : 0 < s ^ 2 - 4 * s := discGProf_pos hs.2
  have hrt_pos : 0 < Real.sqrt (s ^ 2 - 4 * s) := Real.sqrt_pos.mpr hd_pos
  have hev : GProf =ᶠ[𝓝 s]
      fun r : ℝ => r - (1 / 2 : ℝ) * r ^ 2 + (1 / 2 : ℝ) * r * Real.sqrt (r ^ 2 - 4 * r) := by
    filter_upwards [isOpen_Iio.mem_nhds hs.2] with r hr
    exact GProf_eq_expanded hr
  have hpoly : HasDerivAt (fun r : ℝ => r ^ 2 - 4 * r) (2 * s - 4) s := by
    have h1 := hasDerivAt_pow 2 s
    have h2 := (hasDerivAt_id' s).const_mul (4 : ℝ)
    exact (h1.sub h2).congr_deriv (by ring)
  have hrt : HasDerivAt (fun r : ℝ => Real.sqrt (r ^ 2 - 4 * r))
      ((2 * s - 4) / (2 * Real.sqrt (s ^ 2 - 4 * s))) s :=
    hpoly.sqrt hd_pos.ne'
  have hterm1 : HasDerivAt (fun r : ℝ => r - (1 / 2 : ℝ) * r ^ 2) (1 - s) s := by
    have h1 := hasDerivAt_id' s
    have h2 := (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)
    exact (h1.sub h2).congr_deriv (by ring)
  have hterm2 : HasDerivAt (fun r : ℝ => (1 / 2 : ℝ) * r * Real.sqrt (r ^ 2 - 4 * r))
      ((1 / 2 : ℝ) * Real.sqrt (s ^ 2 - 4 * s) +
        (1 / 2 : ℝ) * s * ((2 * s - 4) / (2 * Real.sqrt (s ^ 2 - 4 * s)))) s := by
    have hlin : HasDerivAt (fun r : ℝ => (1 / 2 : ℝ) * r) (1 / 2 : ℝ) s := by
      simpa using (hasDerivAt_id' s).const_mul (1 / 2 : ℝ)
    exact (hlin.mul hrt).congr_deriv (by ring)
  refine ((hterm1.add hterm2).congr_of_eventuallyEq hev).congr_deriv ?_
  unfold dGProf
  let R : ℝ := Real.sqrt (s ^ 2 - 4 * s)
  have hR_ne : R ≠ 0 := hrt_pos.ne'
  have hR_sq : R ^ 2 = s ^ 2 - 4 * s := Real.sq_sqrt hd_pos.le
  rw [show Real.sqrt (s ^ 2 - 4 * s) = R from rfl]
  congr 1
  have h1 : (1 / 2 : ℝ) * R + (1 / 2 : ℝ) * s * ((2 * s - 4) / (2 * R)) =
      (R ^ 2 + s * (s - 2)) / (2 * R) := by
    field_simp [hR_ne]; ring
  rw [h1, hR_sq]
  field_simp [hR_ne]
  ring

lemma contDiffOn_dGProf : ContDiffOn ℝ ∞ dGProf (Set.Ioo (-1 / 2 : ℝ) 0) := by
  intro s hs
  have hd_pos : 0 < s ^ 2 - 4 * s := discGProf_pos hs.2
  have hrt_ne : Real.sqrt (s ^ 2 - 4 * s) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  have hpoly : ContDiffAt ℝ ∞ (fun r : ℝ => r ^ 2 - 4 * r) s :=
    (contDiffAt_id.pow 2).sub (contDiffAt_const.mul contDiffAt_id)
  have hrt : ContDiffAt ℝ ∞ (fun r : ℝ => Real.sqrt (r ^ 2 - 4 * r)) s :=
    (Real.contDiffAt_sqrt hd_pos.ne').comp s hpoly
  have hnum : ContDiffAt ℝ ∞ (fun r : ℝ => r * (r - 3)) s :=
    contDiffAt_id.mul (contDiffAt_id.sub contDiffAt_const)
  exact ((contDiffAt_const.sub contDiffAt_id).add (hnum.div hrt hrt_ne)).contDiffWithinAt

lemma dGProf_bounds {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) 0) :
    1 < dGProf s ∧ dGProf s < 4 := by
  have hd_pos : 0 < s ^ 2 - 4 * s := discGProf_pos hs.2
  have hrt_pos : 0 < Real.sqrt (s ^ 2 - 4 * s) := Real.sqrt_pos.mpr hd_pos
  have hnum_pos : 0 < s * (s - 3) := by nlinarith [hs.2]
  unfold dGProf
  refine ⟨?_, ?_⟩
  · have hq : 0 < s * (s - 3) / Real.sqrt (s ^ 2 - 4 * s) := div_pos hnum_pos hrt_pos
    linarith [hs.2, hq]
  · have hq_lt2 : s * (s - 3) / Real.sqrt (s ^ 2 - 4 * s) < 2 := by
      rw [div_lt_iff₀ hrt_pos]
      have hsq_lt : (s * (s - 3)) ^ 2 < (2 * Real.sqrt (s ^ 2 - 4 * s)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hd_pos.le]
        have h1 : 0 < -s := by linarith [hs.2]
        have h2 : (-s) * (s ^ 3 - 6 * s ^ 2 + 5 * s + 16) > 0 := by
          have hpoly : 0 < s ^ 3 - 6 * s ^ 2 + 5 * s + 16 := by
            have hs2 : 0 < s ^ 2 := sq_pos_of_neg hs.2
            have hs2_lt1 : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
            have hs3 : -1 < s ^ 3 := by nlinarith [hs.1, hs.2, hs2]
            linarith [hs.1, hs2_lt1, hs3]
          exact mul_pos h1 hpoly
        nlinarith [h2]
      have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
      rwa [Real.sqrt_sq hnum_pos.le, Real.sqrt_sq (by positivity)] at h1
    linarith [hs.1, hq_lt2]

lemma hasDerivAt_dGProf {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) 0) :
    HasDerivAt dGProf (d2GProf s) s := by
  have hd_pos : 0 < s ^ 2 - 4 * s := discGProf_pos hs.2
  have hrt_pos : 0 < Real.sqrt (s ^ 2 - 4 * s) := Real.sqrt_pos.mpr hd_pos
  have hpoly : HasDerivAt (fun r : ℝ => r ^ 2 - 4 * r) (2 * s - 4) s := by
    have h1 := hasDerivAt_pow 2 s
    have h2 := (hasDerivAt_id' s).const_mul (4 : ℝ)
    exact (h1.sub h2).congr_deriv (by ring)
  have hrt : HasDerivAt (fun r : ℝ => Real.sqrt (r ^ 2 - 4 * r))
      ((2 * s - 4) / (2 * Real.sqrt (s ^ 2 - 4 * s))) s :=
    hpoly.sqrt hd_pos.ne'
  have hnum : HasDerivAt (fun r : ℝ => r * (r - 3)) (2 * s - 3) s := by
    have h1 := hasDerivAt_id' s
    have h2 := (hasDerivAt_id' s).sub_const (3 : ℝ)
    exact (h1.mul h2).congr_deriv (by ring)
  have hquot := hnum.div hrt hrt_pos.ne'
  have hlin : HasDerivAt (fun r : ℝ => 1 - r) (-1 : ℝ) s := by
    simpa using (hasDerivAt_id' s).const_sub (1 : ℝ)
  refine (hlin.add hquot).congr_deriv ?_
  unfold d2GProf
  let R : ℝ := Real.sqrt (s ^ 2 - 4 * s)
  have hR_ne : R ≠ 0 := hrt_pos.ne'
  have hR_sq : R ^ 2 = s ^ 2 - 4 * s := Real.sq_sqrt hd_pos.le
  rw [show Real.sqrt (s ^ 2 - 4 * s) = R from rfl]
  congr 1
  rw [div_eq_div_iff (pow_ne_zero 2 hR_ne) (pow_ne_zero 3 hR_ne)]
  have h1 : ((2 * s - 3) * R - s * (s - 3) * ((2 * s - 4) / (2 * R))) * R ^ 3 =
      ((2 * s - 3) * R ^ 2 - s * (s - 3) * (s - 2)) * R ^ 2 := by
    field_simp [hR_ne]; ring
  rw [h1, hR_sq]
  ring

lemma d2GProf_bounds {s : ℝ} (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) 0) :
    d2GProf s ≤ -1 - 2 / (9 * Real.sqrt (-s)) ∧
    |d2GProf s| ≤ 1 + 2 / Real.sqrt (-s) := by
  have hneg_pos : 0 < -s := by linarith [hs.2]
  have h4_pos : 0 < 4 - s := by linarith [hs.2]
  have hrt_neg_pos : 0 < Real.sqrt (-s) := Real.sqrt_pos.mpr hneg_pos
  have hrt_4_pos : 0 < Real.sqrt (4 - s) := Real.sqrt_pos.mpr h4_pos
  have hdisc_fact : s ^ 2 - 4 * s = (-s) * (4 - s) := by ring
  have hrt_fact : Real.sqrt (s ^ 2 - 4 * s) = Real.sqrt (-s) * Real.sqrt (4 - s) := by
    rw [hdisc_fact, Real.sqrt_mul hneg_pos.le]
  have hcube : (Real.sqrt (s ^ 2 - 4 * s)) ^ 3 =
      (-s) * Real.sqrt (-s) * ((4 - s) * Real.sqrt (4 - s)) := by
    rw [hrt_fact]
    have h1 : (Real.sqrt (-s)) ^ 2 = -s := Real.sq_sqrt hneg_pos.le
    have h2 : (Real.sqrt (4 - s)) ^ 2 = 4 - s := Real.sq_sqrt h4_pos.le
    calc (Real.sqrt (-s) * Real.sqrt (4 - s)) ^ 3
        = (Real.sqrt (-s)) ^ 2 * Real.sqrt (-s) * ((Real.sqrt (4 - s)) ^ 2 * Real.sqrt (4 - s)) := by
          ring
      _ = (-s) * Real.sqrt (-s) * ((4 - s) * Real.sqrt (4 - s)) := by rw [h1, h2]
  have hd2_simp : d2GProf s =
      -1 - (s ^ 2 - 6 * s + 6) / ((4 - s) * Real.sqrt (4 - s) * Real.sqrt (-s)) := by
    unfold d2GProf
    rw [hcube]
    field_simp [hs.2.ne, hneg_pos.ne', hrt_neg_pos.ne', h4_pos.ne', hrt_4_pos.ne']
    ring
  have hrt4_gt2 : 2 < Real.sqrt (4 - s) := by
    have h1 := Real.sqrt_lt_sqrt (by norm_num) (by linarith [hs.2] : (4 : ℝ) < 4 - s)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h4] at h1
  have hrt4_lt3 : Real.sqrt (4 - s) < 3 := by
    have h1 := Real.sqrt_lt_sqrt h4_pos.le (by linarith [hs.1] : 4 - s < 9)
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [h9] at h1
  have hnum_gt6 : 6 < s ^ 2 - 6 * s + 6 := by nlinarith [sq_nonneg s, hs.2]
  have hnum_lt10 : s ^ 2 - 6 * s + 6 < 10 := by nlinarith [hs.1, hs.2]
  have hden_gt8 : 8 * Real.sqrt (-s) < (4 - s) * Real.sqrt (4 - s) * Real.sqrt (-s) := by
    have : (8 : ℝ) < (4 - s) * Real.sqrt (4 - s) := by nlinarith [hs.2, hrt4_gt2]
    exact mul_lt_mul_of_pos_right this hrt_neg_pos
  have hden_lt27 : (4 - s) * Real.sqrt (4 - s) * Real.sqrt (-s) < 27 * Real.sqrt (-s) := by
    have : (4 - s) * Real.sqrt (4 - s) < 27 := by nlinarith [hs.1, hrt4_lt3, h4_pos]
    exact mul_lt_mul_of_pos_right this hrt_neg_pos
  have hfrac_pos : 0 < (s ^ 2 - 6 * s + 6) /
      ((4 - s) * Real.sqrt (4 - s) * Real.sqrt (-s)) := by positivity
  have hfrac_ge : 2 / (9 * Real.sqrt (-s)) ≤
      (s ^ 2 - 6 * s + 6) / ((4 - s) * Real.sqrt (4 - s) * Real.sqrt (-s)) := by
    have h1 : 6 / (27 * Real.sqrt (-s)) ≤
        6 / ((4 - s) * Real.sqrt (4 - s) * Real.sqrt (-s)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_lt27.le
    have h2 : 6 / ((4 - s) * Real.sqrt (4 - s) * Real.sqrt (-s)) ≤
        (s ^ 2 - 6 * s + 6) / ((4 - s) * Real.sqrt (4 - s) * Real.sqrt (-s)) :=
      div_le_div_of_nonneg_right hnum_gt6.le (by positivity)
    have heq : (2 : ℝ) / (9 * Real.sqrt (-s)) = 6 / (27 * Real.sqrt (-s)) := by
      field_simp [hrt_neg_pos.ne']; ring
    linarith
  have hfrac_le : (s ^ 2 - 6 * s + 6) /
      ((4 - s) * Real.sqrt (4 - s) * Real.sqrt (-s)) ≤ 2 / Real.sqrt (-s) := by
    have h1 : (s ^ 2 - 6 * s + 6) / ((4 - s) * Real.sqrt (4 - s) * Real.sqrt (-s)) ≤
        10 / (8 * Real.sqrt (-s)) := by
      have ha : (s ^ 2 - 6 * s + 6) / ((4 - s) * Real.sqrt (4 - s) * Real.sqrt (-s)) ≤
          10 / ((4 - s) * Real.sqrt (4 - s) * Real.sqrt (-s)) :=
        div_le_div_of_nonneg_right hnum_lt10.le (by positivity)
      have hb : 10 / ((4 - s) * Real.sqrt (4 - s) * Real.sqrt (-s)) ≤
          10 / (8 * Real.sqrt (-s)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_gt8.le
      exact ha.trans hb
    have h2 : 10 / (8 * Real.sqrt (-s)) ≤ 2 / Real.sqrt (-s) := by
      rw [div_le_div_iff₀ (by positivity) hrt_neg_pos]
      linarith
    exact h1.trans h2
  rw [hd2_simp]
  refine ⟨by linarith [hfrac_ge], ?_⟩
  rw [abs_of_neg (by linarith [hfrac_pos])]
  linarith [hfrac_le]

lemma tendsto_const_mul_d2GProf_atBot {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s : ℝ => c * d2GProf s) (𝓝[<] (0 : ℝ)) atBot := by
  rw [Filter.tendsto_atBot]
  intro B
  let M : ℝ := max 1 ((|B| + 1) / c)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ : ℝ := min (1 / 2 : ℝ) ((2 / (9 * M)) ^ 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Ioo_mem_nhds (by linarith : -δ < 0) hδ_pos] with s hs_ball hs_neg
  have hs_lt0 : s < 0 := hs_neg
  have hδ_le_half : (-1 / 2 : ℝ) ≤ -δ := by
    have : δ ≤ (1 / 2 : ℝ) := min_le_left _ _
    linarith
  have hs_ioo : s ∈ Set.Ioo (-1 / 2 : ℝ) 0 :=
    ⟨lt_of_le_of_lt hδ_le_half hs_ball.1, hs_lt0⟩
  have hbd := (d2GProf_bounds hs_ioo).1
  have hneg_lt : -s < (2 / (9 * M)) ^ 2 := by
    have : -s < δ := by linarith [hs_ball.1]
    exact lt_of_lt_of_le this (min_le_right _ _)
  have hrt_lt : Real.sqrt (-s) < 2 / (9 * M) := by
    have h1 := Real.sqrt_lt_sqrt (by linarith [hs_lt0]) hneg_lt
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hM_le : M ≤ 2 / (9 * Real.sqrt (-s)) := by
    have hrt_pos : 0 < Real.sqrt (-s) := Real.sqrt_pos.mpr (by linarith [hs_lt0])
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_lt_mul_of_pos_left hrt_lt (by positivity : 0 < 9 * M)
    have hsimp : (9 * M) * (2 / (9 * M)) = 2 := by field_simp [hM_pos.ne']
    rw [hsimp] at hmul
    nlinarith [hmul]
  have hd2_le : d2GProf s ≤ -M := by linarith [hbd, hM_le]
  have hcd2 : c * d2GProf s ≤ -c * M := by nlinarith [hc, hd2_le]
  have hcM_ge : |B| + 1 ≤ c * M := by
    have : (|B| + 1) / c ≤ M := le_max_right _ _
    have hm := mul_le_mul_of_nonneg_left this hc.le
    have hsimp : c * ((|B| + 1) / c) = |B| + 1 := by field_simp [hc.ne']
    linarith
  have hB_abs : -|B| ≤ B := neg_abs_le B
  linarith

lemma integrableOn_cornerEnvelope {s₁ : ℝ} (hs₁ : s₁ < 0) (C : ℝ) :
    IntegrableOn (fun s : ℝ => C + 2 / Real.sqrt (-s)) (Set.Ioo s₁ 0) volume := by
  have hc_int : IntegrableOn (fun _ : ℝ => C) (Set.Ioo s₁ 0) volume := by
    rw [integrableOn_const_iff]
    right
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hpos : 0 < -s₁ := neg_pos.mpr hs₁
  have hrpow := flrw_integrableOn_inv_rpow (p := (1 / 2 : ℝ)) (by norm_num) hpos
  have hsqrt_pos : IntegrableOn (fun τ : ℝ => 2 / Real.sqrt τ) (Set.Ioo 0 (-s₁)) volume := by
    have h2 : IntegrableOn (fun τ : ℝ => 2 * (Real.rpow τ (1 / 2 : ℝ))⁻¹)
        (Set.Ioo 0 (-s₁)) volume := hrpow.const_mul (2 : ℝ)
    refine h2.congr_fun (fun τ _ => ?_) measurableSet_Ioo
    change 2 * (Real.rpow τ (1 / 2 : ℝ))⁻¹ = 2 / Real.sqrt τ
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv]
    rfl
  have hemb : MeasurableEmbedding (fun s : ℝ => -s) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hmp : MeasurePreserving (fun s : ℝ => -s) volume volume :=
    Measure.measurePreserving_neg volume
  have hcomp : IntegrableOn (fun s : ℝ => 2 / Real.sqrt (-s))
      ((fun s : ℝ => -s) ⁻¹' Set.Ioo 0 (-s₁)) volume :=
    (hmp.integrableOn_comp_preimage hemb).mpr hsqrt_pos
  have hpre : (fun s : ℝ => -s) ⁻¹' Set.Ioo 0 (-s₁) = Set.Ioo s₁ 0 := by
    ext s; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;>
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
  rw [hpre] at hcomp
  exact hc_int.add hcomp

/-! ## Section 2: Azimuthal Rotation `rotZ3`, Sphere Flow `rotFlowVec`, and Shift Smoothness -/

/-- Planar rotation around the `x₃`-axis on `Vec3`. -/
def rotZ3 (θ : ℝ) (ξ : Vec3) : Vec3 :=
  (Real.cos θ * ξ 0 - Real.sin θ * ξ 1) • EuclideanSpace.single 0 (1 : ℝ) +
  (Real.sin θ * ξ 0 + Real.cos θ * ξ 1) • EuclideanSpace.single 1 (1 : ℝ) +
  (ξ 2) • EuclideanSpace.single 2 (1 : ℝ)

/-- Infinitesimal generator `J_z(ξ₀, ξ₁, ξ₂) = (-ξ₁, ξ₀, 0)` of `rotZ3`. -/
def Jz3 (ξ : Vec3) : Vec3 :=
  (-ξ 1) • EuclideanSpace.single 0 (1 : ℝ) +
  (ξ 0) • EuclideanSpace.single 1 (1 : ℝ)

@[simp] lemma rotZ3_zero (ξ : Vec3) : rotZ3 0 ξ = ξ := by
  ext i; fin_cases i <;> simp [rotZ3]

lemma inner_rotZ3 (θ : ℝ) (ξ₁ ξ₂ : Vec3) :
    ⟪rotZ3 θ ξ₁, rotZ3 θ ξ₂⟫ = ⟪ξ₁, ξ₂⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    star_trivial, rotZ3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    single_vec_apply, Fin.isValue, ↓reduceIte,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  have hcs := Real.cos_sq_add_sin_sq θ
  linear_combination (ξ₁ 0 * ξ₂ 0 + ξ₁ 1 * ξ₂ 1) * hcs

lemma norm_rotZ3 (θ : ℝ) (ξ : Vec3) : ‖rotZ3 θ ξ‖ = ‖ξ‖ := by
  have hsq : ‖rotZ3 θ ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_rotZ3]
  have h1 := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1

lemma rotZ3_add (θ₁ θ₂ : ℝ) (ξ : Vec3) :
    rotZ3 (θ₁ + θ₂) ξ = rotZ3 θ₁ (rotZ3 θ₂ ξ) := by
  ext i
  fin_cases i <;>
    simp [rotZ3, Real.cos_add, Real.sin_add] <;> ring

lemma rotZ3_neg_rotZ3 (θ : ℝ) (ξ : Vec3) : rotZ3 (-θ) (rotZ3 θ ξ) = ξ := by
  rw [← rotZ3_add, neg_add_cancel, rotZ3_zero]

lemma rotZ3_rotZ3_neg (θ : ℝ) (ξ : Vec3) : rotZ3 θ (rotZ3 (-θ) ξ) = ξ := by
  rw [← rotZ3_add, add_neg_cancel, rotZ3_zero]

lemma rotZ3_Jz3_comm (θ : ℝ) (ξ : Vec3) : rotZ3 θ (Jz3 ξ) = Jz3 (rotZ3 θ ξ) := by
  ext i; fin_cases i <;> simp [rotZ3, Jz3] <;> ring

lemma inner_self_Jz3 (ξ : Vec3) : ⟪ξ, Jz3 ξ⟫ = 0 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, Jz3]
  ring

lemma rotZ3_northPole (θ : ℝ) :
    rotZ3 θ (iotaS2Corner northPoleS2Corner) = iotaS2Corner northPoleS2Corner := by
  ext i; fin_cases i <;> simp [rotZ3, iotaS2Corner, northPoleS2Corner]

/-- Continuous linear map `ξ ↦ rotZ3 θ ξ`. -/
def rotZ3L (θ : ℝ) : Vec3 →L[ℝ] Vec3 :=
  ((Real.cos θ) • (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ) -
   (Real.sin θ) • (EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ)).smulRight
    (EuclideanSpace.single 0 (1 : ℝ)) +
  ((Real.sin θ) • (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ) +
   (Real.cos θ) • (EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ)).smulRight
    (EuclideanSpace.single 1 (1 : ℝ)) +
  (EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).smulRight
    (EuclideanSpace.single 2 (1 : ℝ))

lemma rotZ3L_apply (θ : ℝ) (ξ : Vec3) : rotZ3L θ ξ = rotZ3 θ ξ := by
  ext i; fin_cases i <;> simp [rotZ3L, rotZ3]

lemma hasDerivAt_rotZ3_angle (θ : ℝ) (ξ : Vec3) :
    HasDerivAt (fun s : ℝ => rotZ3 s ξ) (Jz3 (rotZ3 θ ξ)) θ := by
  have hc0 : HasDerivAt (fun s : ℝ => Real.cos s * ξ 0 - Real.sin s * ξ 1)
      (-Real.sin θ * ξ 0 - Real.cos θ * ξ 1) θ := by
    have h1 := (Real.hasDerivAt_cos θ).mul_const (ξ 0)
    have h2 := (Real.hasDerivAt_sin θ).mul_const (ξ 1)
    exact (h1.sub h2).congr_deriv (by ring)
  have hc1 : HasDerivAt (fun s : ℝ => Real.sin s * ξ 0 + Real.cos s * ξ 1)
      (Real.cos θ * ξ 0 - Real.sin θ * ξ 1) θ := by
    have h1 := (Real.hasDerivAt_sin θ).mul_const (ξ 0)
    have h2 := (Real.hasDerivAt_cos θ).mul_const (ξ 1)
    exact (h1.add h2).congr_deriv (by ring)
  have hc2 : HasDerivAt (fun _ : ℝ => ξ 2) 0 θ := hasDerivAt_const θ (ξ 2)
  have hsum := ((hc0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    (hc1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
    (hc2.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  refine hsum.congr_deriv ?_
  ext i; fin_cases i <;> (simp [Jz3, rotZ3]; try ring)

lemma hasDerivAt_rotZ3_neg_angle (v : ℝ) (ξ : Vec3) :
    HasDerivAt (fun s : ℝ => rotZ3 (-s) ξ) (-Jz3 (rotZ3 (-v) ξ)) v := by
  have hcomp : HasDerivAt ((fun r : ℝ => rotZ3 r ξ) ∘ fun s : ℝ => -s)
      ((-1 : ℝ) • Jz3 (rotZ3 (-v) ξ)) v :=
    HasDerivAt.scomp v (hasDerivAt_rotZ3_angle (-v) ξ) (hasDerivAt_id' v).neg
  have h1 : (-1 : ℝ) • Jz3 (rotZ3 (-v) ξ) = -Jz3 (rotZ3 (-v) ξ) := neg_one_smul ℝ _
  rw [h1] at hcomp
  exact hcomp

/-- Smooth `SO(2)` rotation action on `S2CornerWit`. -/
def rotZ3S2 (θ : ℝ) (ϑ : S2CornerWit) : S2CornerWit :=
  ⟨rotZ3 θ (iotaS2Corner ϑ), by
    rw [mem_sphere_zero_iff_norm, norm_rotZ3]
    exact norm_eq_of_mem_sphere ϑ⟩

@[simp] lemma rotZ3S2_zero (ϑ : S2CornerWit) : rotZ3S2 0 ϑ = ϑ := by
  apply Subtype.ext; exact rotZ3_zero ϑ.1

lemma contDiff_rotZ3_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {g : E → Vec3} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x : E => rotZ3 (f x) (g x)) := by
  have hcos : ContDiff ℝ ∞ (fun x : E => Real.cos (f x)) := Real.contDiff_cos.comp hf
  have hsin : ContDiff ℝ ∞ (fun x : E => Real.sin (f x)) := Real.contDiff_sin.comp hf
  have hg0 : ContDiff ℝ ∞ (fun x : E => g x 0) :=
    (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff.comp hg
  have hg1 : ContDiff ℝ ∞ (fun x : E => g x 1) :=
    (EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff.comp hg
  have hg2 : ContDiff ℝ ∞ (fun x : E => g x 2) :=
    (EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff.comp hg
  have he0 : ContDiff ℝ ∞ (fun _ : E => (EuclideanSpace.single 0 (1 : ℝ) : Vec3)) :=
    contDiff_const
  have he1 : ContDiff ℝ ∞ (fun _ : E => (EuclideanSpace.single 1 (1 : ℝ) : Vec3)) :=
    contDiff_const
  have he2 : ContDiff ℝ ∞ (fun _ : E => (EuclideanSpace.single 2 (1 : ℝ) : Vec3)) :=
    contDiff_const
  exact ((((hcos.mul hg0).sub (hsin.mul hg1)).smul he0).add
    (((hsin.mul hg0).add (hcos.mul hg1)).smul he1)).add
    (hg2.smul he2)

lemma contMDiff_rotZ3S2_of_manifold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {f : M → ℝ} {g : M → S2CornerWit}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff 𝓘(ℝ, E) I₂ ∞ g) :
    ContMDiff 𝓘(ℝ, E) I₂ ∞ (fun x : M => rotZ3S2 (f x) (g x)) := by
  have hiota : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Vec3) ∞ (fun x : M => iotaS2Corner (g x)) :=
    contMDiff_iotaS2Corner.comp hg
  have hcos : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : M => Real.cos (f x)) :=
    Real.contDiff_cos.contMDiff.comp hf
  have hsin : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : M => Real.sin (f x)) :=
    Real.contDiff_sin.contMDiff.comp hf
  have hg_k : ∀ k : Fin 3, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun x : M => (iotaS2Corner (g x)) k) := fun k =>
    (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff.contMDiff.comp hiota
  have he0 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Vec3) ∞
      (fun _ : M => (EuclideanSpace.single 0 (1 : ℝ) : Vec3)) := contMDiff_const
  have he1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Vec3) ∞
      (fun _ : M => (EuclideanSpace.single 1 (1 : ℝ) : Vec3)) := contMDiff_const
  have he2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Vec3) ∞
      (fun _ : M => (EuclideanSpace.single 2 (1 : ℝ) : Vec3)) := contMDiff_const
  have hrot : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Vec3) ∞
      (fun x : M => rotZ3 (f x) (iotaS2Corner (g x))) :=
    ((((hcos.mul (hg_k 0)).sub (hsin.mul (hg_k 1))).smul he0).add
      (((hsin.mul (hg_k 0)).add (hcos.mul (hg_k 1))).smul he1)).add
      ((hg_k 2).smul he2)
  exact hrot.codRestrict_sphere (n := 2) fun x => (rotZ3S2 (f x) (g x)).2

lemma contMDiff_rotZ3S2_curve (ϑ : S2CornerWit) :
    ContMDiff 𝓘(ℝ, ℝ) I₂ ∞ (fun s : ℝ => rotZ3S2 s ϑ) :=
  contMDiff_rotZ3S2_of_manifold contMDiff_id contMDiff_const

/-- Smooth azimuthal Killing vector field `∂_φ` on `S2CornerWit`. -/
def rotFlowVec (ϑ : S2CornerWit) : TangentSpace I₂ ϑ :=
  curveVelocity (I := I₂) (fun s : ℝ => rotZ3S2 s ϑ) 0

lemma dIotaS2Corner_rotFlowVec (ϑ : S2CornerWit) :
    dIotaS2Corner ϑ (rotFlowVec ϑ) = Jz3 (iotaS2Corner ϑ) := by
  have hcomp := mfderiv_comp (0 : ℝ)
    ((contMDiff_iotaS2Corner (rotZ3S2 0 ϑ)).mdifferentiableAt (by simp))
    (((contMDiff_rotZ3S2_curve ϑ) 0).mdifferentiableAt (by simp))
  have h1 := DFunLike.congr_fun hcomp ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
  have hd : HasDerivAt (fun s : ℝ => rotZ3 s (iotaS2Corner ϑ)) (Jz3 (iotaS2Corner ϑ)) 0 := by
    simpa [rotZ3_zero] using hasDerivAt_rotZ3_angle 0 (iotaS2Corner ϑ)
  have hlhs : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) (iotaS2Corner ∘ fun s : ℝ => rotZ3S2 s ϑ) 0
      ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) = Jz3 (iotaS2Corner ϑ) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun s : ℝ => rotZ3 s (iotaS2Corner ϑ)) 0 (1 : ℝ) = _
    rw [hd.hasFDerivAt.fderiv]
    simp
  rw [rotZ3S2_zero] at h1
  exact h1.symm.trans hlhs

lemma rotFlowVec_equator_ne_zero : rotFlowVec equatorS2Corner ≠ 0 := by
  intro h0
  have hd := dIotaS2Corner_rotFlowVec equatorS2Corner
  rw [h0, map_zero] at hd
  have h1 := congrArg (fun x : Vec3 => x 1) hd
  simp [Jz3, iotaS2Corner, equatorS2Corner] at h1

/-- Projection `(s, y₀, y₁) ↦ (y₀, y₁)` from `Vec3` to `Vec2`. -/
def proj23L : Vec3 →L[ℝ] Vec2 :=
  (EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
  (EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 (1 : ℝ))

/-- Inclusion `(y₀, y₁) ↦ (0, y₀, y₁)` from `Vec2` into `Vec3`. -/
def emb23L : Vec2 →L[ℝ] Vec3 :=
  (EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 (1 : ℝ)) +
  (EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 2 (1 : ℝ))

@[simp] lemma proj23L_emb23L_add_s (y : Vec2) (s : ℝ) :
    proj23L (emb23L y + s • (EuclideanSpace.single 0 (1 : ℝ) : Vec3)) = y := by
  ext a; fin_cases a <;> simp [proj23L, emb23L]

@[simp] lemma zero_emb23L_add_s (y : Vec2) (s : ℝ) :
    (emb23L y + s • (EuclideanSpace.single 0 (1 : ℝ) : Vec3)) (0 : Fin 3) = s := by
  simp [emb23L]

@[simp] lemma proj23L_emb23L (y : Vec2) : proj23L (emb23L y) = y := by
  simpa using proj23L_emb23L_add_s y 0

@[simp] lemma zero_emb23L (y : Vec2) : (emb23L y) (0 : Fin 3) = 0 := by
  simpa using zero_emb23L_add_s y 0

/-- Local chart flow map `(s, y₀, y₁) ↦ c (rotZ3S2 s (c.symm (y₀, y₁)))` on `Vec3`. -/
def rotChartFlow3 (c : OpenPartialHomeomorph S2CornerWit Vec2) (z : Vec3) : Vec2 :=
  c (rotZ3S2 (z 0) (c.symm (proj23L z)))

lemma contDiffAt_rotChartFlow3 (c : OpenPartialHomeomorph S2CornerWit Vec2)
    (hc : c ∈ IsManifold.maximalAtlas I₂ ∞ S2CornerWit)
    {z : Vec3} (hz_tgt : proj23L z ∈ c.target)
    (hz_src : rotZ3S2 (z 0) (c.symm (proj23L z)) ∈ c.source) :
    ContDiffAt ℝ ∞ (rotChartFlow3 c) z := by
  let W : TopologicalSpace.Opens Vec3 :=
    ⟨proj23L ⁻¹' c.target, c.open_target.preimage proj23L.continuous⟩
  have hval : ContMDiff 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞ (Subtype.val : W → Vec3) := fun x =>
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
      (mem_chart_source Vec3 x)
  have hcsymm : ContMDiff 𝓘(ℝ, Vec3) I₂ ∞ (fun w : W => c.symm (proj23L w.1)) := fun w =>
    (contMDiffAt_symm_of_mem_maximalAtlas hc w.2).comp w
      (proj23L.contDiff.contMDiff.contMDiffAt.comp w (hval w))
  have hθ : ContMDiff 𝓘(ℝ, Vec3) 𝓘(ℝ, ℝ) ∞ (fun w : W => w.1 0) :=
    (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff.contMDiff.comp hval
  have hrot_W : ContMDiff 𝓘(ℝ, Vec3) I₂ ∞
      (fun w : W => rotZ3S2 (w.1 0) (c.symm (proj23L w.1))) :=
    contMDiff_rotZ3S2_of_manifold hθ hcsymm
  let zW : W := ⟨z, hz_tgt⟩
  have hz_chart : z ∈ (chartAt Vec3 zW).target :=
    (chartAt Vec3 zW).map_source (mem_chart_source Vec3 zW)
  have hsymm_W : ContMDiffAt 𝓘(ℝ, Vec3) 𝓘(ℝ, Vec3) ∞ (chartAt Vec3 zW).symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas zW) hz_chart
  have hrot_s2 : ContMDiffAt 𝓘(ℝ, Vec3) I₂ ∞
      (fun w : Vec3 => rotZ3S2 (w 0) (c.symm (proj23L w))) z := by
    refine ((hrot_W ((chartAt Vec3 zW).symm z)).comp z hsymm_W).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt Vec3 zW).open_target.mem_nhds hz_chart] with w hw
    have hright : ((chartAt Vec3 zW).symm w : Vec3) = w := (chartAt Vec3 zW).right_inv hw
    simp [hright]
  exact contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_of_mem_maximalAtlas hc hz_src).comp z hrot_s2)

lemma mfderiv_chart_rotFlowVec (c : OpenPartialHomeomorph S2CornerWit Vec2)
    (hc : c ∈ IsManifold.maximalAtlas I₂ ∞ S2CornerWit)
    {y : Vec2} (hy : y ∈ c.target) :
    mfderiv I₂ I₂ c (c.symm y) (rotFlowVec (c.symm y)) =
      fderiv ℝ (rotChartFlow3 c) (emb23L y) (EuclideanSpace.single 0 (1 : ℝ)) := by
  let ϑ := c.symm y
  have hϑ_src : ϑ ∈ c.source := c.map_target hy
  have hcomp := mfderiv_comp (0 : ℝ)
    ((contMDiffAt_of_mem_maximalAtlas hc (by simpa [rotZ3S2_zero] using hϑ_src)).mdifferentiableAt
      (by simp))
    (((contMDiff_rotZ3S2_curve ϑ) 0).mdifferentiableAt (by simp))
  have h1 := DFunLike.congr_fun hcomp ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
  rw [rotZ3S2_zero] at h1
  have hz_tgt : proj23L (emb23L y) ∈ c.target := by simpa using hy
  have hz_src : rotZ3S2 ((emb23L y) 0) (c.symm (proj23L (emb23L y))) ∈ c.source := by
    simpa [ϑ] using hϑ_src
  have hfd : HasFDerivAt (rotChartFlow3 c) (fderiv ℝ (rotChartFlow3 c) (emb23L y)) (emb23L y) :=
    ((contDiffAt_rotChartFlow3 c hc hz_tgt hz_src).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => emb23L y + s • (EuclideanSpace.single 0 (1 : ℝ) : Vec3))
      (EuclideanSpace.single 0 (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single 0 (1 : ℝ) : Vec3)).const_add (emb23L y)
  have hfd0 : HasFDerivAt (rotChartFlow3 c) (fderiv ℝ (rotChartFlow3 c) (emb23L y))
      (emb23L y + (0 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) : Vec3)) := by
    simpa using hfd
  have hchain := HasFDerivAt.comp_hasDerivAt (0 : ℝ) hfd0 hline
  have hfun_eq : ((rotChartFlow3 c) ∘ fun s : ℝ =>
      emb23L y + s • (EuclideanSpace.single 0 (1 : ℝ) : Vec3)) =
      (c ∘ fun s : ℝ => rotZ3S2 s ϑ) := by
    funext s
    simp [Function.comp, rotChartFlow3, ϑ]
  rw [hfun_eq] at hchain
  have hmf : mfderiv 𝓘(ℝ, ℝ) I₂ (c ∘ fun s : ℝ => rotZ3S2 s ϑ) 0
      ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ)) =
      fderiv ℝ (rotChartFlow3 c) (emb23L y) (EuclideanSpace.single 0 (1 : ℝ)) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (c ∘ fun s : ℝ => rotZ3S2 s ϑ) 0 (1 : ℝ) = _
    rw [hchain.hasFDerivAt.fderiv]
    simp
  exact h1.symm.trans hmf

lemma contDiffOn_chart_rotFlowVec (c : OpenPartialHomeomorph S2CornerWit Vec2)
    (hc : c ∈ IsManifold.maximalAtlas I₂ ∞ S2CornerWit) :
    ContDiffOn ℝ ∞ (fun y : Vec2 => mfderiv I₂ I₂ c (c.symm y) (rotFlowVec (c.symm y)))
      c.target := by
  have hEq : Set.EqOn
      (fun y : Vec2 => mfderiv I₂ I₂ c (c.symm y) (rotFlowVec (c.symm y)))
      (fun y : Vec2 => fderiv ℝ (rotChartFlow3 c) (emb23L y) (EuclideanSpace.single 0 (1 : ℝ)))
      c.target := fun y hy => mfderiv_chart_rotFlowVec c hc hy
  refine ContDiffOn.congr ?_ hEq
  intro y hy
  have hO : ∀ᶠ z in 𝓝 (emb23L y),
      proj23L z ∈ c.target ∧ rotZ3S2 (z 0) (c.symm (proj23L z)) ∈ c.source := by
    have h1 : ∀ᶠ z in 𝓝 (emb23L y), proj23L z ∈ c.target :=
      proj23L.continuous.continuousAt.preimage_mem_nhds
        (c.open_target.mem_nhds (by simpa using hy))
    have hrot_cont : ContinuousAt
        (fun z : Vec3 => rotZ3S2 (z 0) (c.symm (proj23L z))) (emb23L y) := by
      have hcsymm : ContinuousAt (fun z : Vec3 => c.symm (proj23L z)) (emb23L y) :=
        (c.continuousOn_symm.continuousAt
          (c.open_target.mem_nhds (by simpa using hy))).comp proj23L.continuous.continuousAt
      refine Topology.IsInducing.subtypeVal.continuousAt_iff.mpr ?_
      have hiota : ContinuousAt
          (fun z : Vec3 => iotaS2Corner (c.symm (proj23L z))) (emb23L y) :=
        continuous_subtype_val.continuousAt.comp hcsymm
      have hθ : ContinuousAt (fun z : Vec3 => z 0) (emb23L y) :=
        (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ).continuous.continuousAt
      have hcos : ContinuousAt (fun z : Vec3 => Real.cos (z 0)) (emb23L y) :=
        Real.continuous_cos.continuousAt.comp hθ
      have hsin : ContinuousAt (fun z : Vec3 => Real.sin (z 0)) (emb23L y) :=
        Real.continuous_sin.continuousAt.comp hθ
      have hk : ∀ k : Fin 3, ContinuousAt
          (fun z : Vec3 => (iotaS2Corner (c.symm (proj23L z))) k) (emb23L y) := fun k =>
        (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).continuous.continuousAt.comp hiota
      have he0 : ContinuousAt (fun _ : Vec3 => (EuclideanSpace.single 0 (1 : ℝ) : Vec3))
          (emb23L y) := continuousAt_const
      have he1 : ContinuousAt (fun _ : Vec3 => (EuclideanSpace.single 1 (1 : ℝ) : Vec3))
          (emb23L y) := continuousAt_const
      have he2 : ContinuousAt (fun _ : Vec3 => (EuclideanSpace.single 2 (1 : ℝ) : Vec3))
          (emb23L y) := continuousAt_const
      exact ((((hcos.mul (hk 0)).sub (hsin.mul (hk 1))).smul he0).add
        (((hsin.mul (hk 0)).add (hcos.mul (hk 1))).smul he1)).add
        ((hk 2).smul he2)
    have h2 : ∀ᶠ z in 𝓝 (emb23L y),
        rotZ3S2 (z 0) (c.symm (proj23L z)) ∈ c.source :=
      hrot_cont.preimage_mem_nhds
        (c.open_source.mem_nhds (by simpa using c.map_target hy))
    exact h1.and h2
  obtain ⟨W, hW_sub, hW_open, hW_mem⟩ := eventually_nhds_iff.mp hO
  have hcd_W : ContDiffOn ℝ ∞ (rotChartFlow3 c) W := fun z hz =>
    (contDiffAt_rotChartFlow3 c hc (hW_sub z hz).1 (hW_sub z hz).2).contDiffWithinAt
  have hfd_W : ContDiffAt ℝ ∞ (fderiv ℝ (rotChartFlow3 c)) (emb23L y) :=
    (hcd_W.fderiv_of_isOpen hW_open (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).contDiffAt
      (hW_open.mem_nhds hW_mem)
  exact ((hfd_W.comp y emb23L.contDiff.contDiffAt).clm_apply
    contDiffAt_const).contDiffWithinAt

lemma contMDiff_rotFlowVec_section :
    ContMDiff I₂ (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) ∞
      (fun ϑ : S2CornerWit =>
        TotalSpace.mk' (E := TangentSpace I₂) Vec2 ϑ (rotFlowVec ϑ)) := by
  intro ϑ₀
  let c := chartAt Vec2 ϑ₀
  have hc : c ∈ IsManifold.maximalAtlas I₂ ∞ S2CornerWit :=
    IsManifold.chart_mem_maximalAtlas ϑ₀
  refine (contMDiffAt_totalSpace
    (f := fun ϑ : S2CornerWit =>
      TotalSpace.mk' (E := TangentSpace I₂) Vec2 ϑ (rotFlowVec ϑ))
    (x₀ := ϑ₀)).mpr ⟨contMDiffAt_id, ?_⟩
  have hcd_y : ContDiffAt ℝ ∞
      (fun y : Vec2 => mfderiv I₂ I₂ c (c.symm y) (rotFlowVec (c.symm y))) (c ϑ₀) :=
    (contDiffOn_chart_rotFlowVec c hc).contDiffAt
      (c.open_target.mem_nhds (mem_chart_target Vec2 ϑ₀))
  have hcomp_cm : ContMDiffAt I₂ I₂ ∞
      (fun ϑ : S2CornerWit => mfderiv I₂ I₂ c (c.symm (c ϑ)) (rotFlowVec (c.symm (c ϑ)))) ϑ₀ :=
    (contMDiffAt_iff_contDiffAt.mpr hcd_y).comp ϑ₀
      (contMDiffAt_of_mem_maximalAtlas hc (mem_chart_source Vec2 ϑ₀))
  refine hcomp_cm.congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds (mem_chart_source Vec2 ϑ₀)] with ϑ hϑ
  let htr := trivializationAt Vec2 (TangentSpace I₂) ϑ₀
  have hϑ' : c.symm (c ϑ) ∈ c.source := c.map_target (c.map_source hϑ)
  have hb : c.symm (c ϑ) ∈ htr.baseSet := hϑ'
  have h1 := DFunLike.congr_fun
    (AtlasConnection.mvfderiv_chart_trivialization ϑ₀ (c.symm (c ϑ)) hϑ')
    (rotFlowVec (c.symm (c ϑ)))
  have h2 := h1.trans
    (Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) htr hb
      (rotFlowVec (c.symm (c ϑ))))
  have h3 : TotalSpace.mk' (E := TangentSpace I₂) Vec2 (c.symm (c ϑ))
      (rotFlowVec (c.symm (c ϑ))) =
      TotalSpace.mk' (E := TangentSpace I₂) Vec2 ϑ (rotFlowVec ϑ) :=
    congrArg (fun q : S2CornerWit =>
      TotalSpace.mk' (E := TangentSpace I₂) Vec2 q (rotFlowVec q)) (c.left_inv hϑ)
  exact (h2.trans (congrArg (fun p => (htr p).2) h3)).symm

/-! ## Section 3: Open Minkowski Diamond-Shell `U_cor` and Global Corner Collar `ΦCorner` -/

/-- Open Minkowski spherical diamond-shell
`{w ∈ ℝ^{1,3} | w₀ - ‖x‖ ∈ (-3, -2) ∧ w₀ + ‖x‖ ∈ (1, 2)}`. -/
def U_cor_set : Set Vec4 :=
  {w : Vec4 | w 0 - ‖spatialProj4 w‖ ∈ Set.Ioo (-3 : ℝ) (-2) ∧
    w 0 + ‖spatialProj4 w‖ ∈ Set.Ioo (1 : ℝ) 2}

lemma isOpen_U_cor_set : IsOpen U_cor_set := by
  have c0 : Continuous fun w : Vec4 => w 0 :=
    (EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).continuous
  have cr : Continuous fun w : Vec4 => ‖spatialProj4 w‖ := by
    have heq : (fun w : Vec4 => ‖spatialProj4 w‖) = fun w : Vec4 => ‖spatialProjL4 w‖ :=
      funext fun w => congrArg norm (spatialProjL4_apply w).symm
    rw [heq]
    exact spatialProjL4.continuous.norm
  exact (isOpen_Ioo.preimage (c0.sub cr)).inter (isOpen_Ioo.preimage (c0.add cr))

/-- Open submanifold `U_cor ⊂ Vec4` carrying the witness metric `etaOpenMetric4 U_cor`. -/
def U_cor : TopologicalSpace.Opens Vec4 := ⟨U_cor_set, isOpen_U_cor_set⟩

lemma norm_spatialProj4_bounds_of_mem_U_cor {w : Vec4} (hw : w ∈ U_cor_set) :
    (3 / 2 : ℝ) < ‖spatialProj4 w‖ ∧ ‖spatialProj4 w‖ < (5 / 2 : ℝ) := by
  rcases hw with ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  exact ⟨by linarith, by linarith⟩

lemma norm_single2_vec3 : ‖(EuclideanSpace.single 2 (1 : ℝ) : Vec3)‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single 2 (1 : ℝ) : Vec3)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
  have h1 := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at h1
  exact h1

/-- Explicit basepoint `(-1 / 2, 0, 0, 2) ∈ U_cor`. -/
def cornerBasePoint4 : U_cor :=
  ⟨(-1 / 2 : ℝ) • basisVec4 0 + (2 : ℝ) • basisVec4 3, by
    have h0 : ((-1 / 2 : ℝ) • basisVec4 0 + (2 : ℝ) • basisVec4 3) 0 = -1 / 2 := by
      simp [basisVec4]
    have hsp : spatialProj4 ((-1 / 2 : ℝ) • basisVec4 0 + (2 : ℝ) • basisVec4 3) =
        (2 : ℝ) • (EuclideanSpace.single 2 (1 : ℝ) : Vec3) := by
      ext i; fin_cases i <;> simp [spatialProj4, basisVec4]
    have hnorm : ‖spatialProj4 ((-1 / 2 : ℝ) • basisVec4 0 + (2 : ℝ) • basisVec4 3)‖ = 2 := by
      rw [hsp, norm_smul, norm_single2_vec3]
      norm_num
    change _ ∈ Set.Ioo (-3 : ℝ) (-2) ∧ _ ∈ Set.Ioo (1 : ℝ) 2
    rw [h0, hnorm]
    constructor <;> constructor <;> norm_num⟩

lemma U_cor_ne_univ : (U_cor : Set Vec4) ≠ Set.univ := by
  intro h
  have h0 : (0 : Vec4) ∈ U_cor_set := by
    change (0 : Vec4) ∈ (U_cor : Set Vec4)
    rw [h]; exact mem_univ _
  have hsp : spatialProj4 (0 : Vec4) = 0 := by ext i; simp [spatialProj4]
  have hb := (norm_spatialProj4_bounds_of_mem_U_cor h0).1
  rw [hsp, norm_zero] at hb
  linarith

lemma U_cor_causallyConvex :
    ∀ a ∈ (U_cor : Set Vec4), ∀ b ∈ (U_cor : Set Vec4),
      minkDiamond4 a b ⊆ (U_cor : Set Vec4) := by
  intro a ha b hb w hw
  rcases ha with ⟨⟨ha_u1, _⟩, ⟨ha_v1, _⟩⟩
  rcases hb with ⟨⟨_, hb_u2⟩, ⟨_, hb_v2⟩⟩
  rcases hw with ⟨haw0, hwb0, hw_a, hb_w⟩
  have htr_wa : ‖spatialProj4 w‖ ≤ ‖spatialProj4 a‖ + ‖spatialProj4 w - spatialProj4 a‖ := by
    simpa using norm_add_le (spatialProj4 a) (spatialProj4 w - spatialProj4 a)
  have htr_bw : ‖spatialProj4 b‖ ≤ ‖spatialProj4 w‖ + ‖spatialProj4 b - spatialProj4 w‖ := by
    simpa using norm_add_le (spatialProj4 w) (spatialProj4 b - spatialProj4 w)
  have htr_aw : ‖spatialProj4 a‖ ≤ ‖spatialProj4 w‖ + ‖spatialProj4 w - spatialProj4 a‖ := by
    have h1 := norm_add_le (spatialProj4 w) (spatialProj4 a - spatialProj4 w)
    rw [add_sub_cancel, norm_sub_rev (spatialProj4 a) (spatialProj4 w)] at h1
    exact h1
  have htr_wb : ‖spatialProj4 w‖ ≤ ‖spatialProj4 b‖ + ‖spatialProj4 b - spatialProj4 w‖ := by
    have h1 := norm_add_le (spatialProj4 b) (spatialProj4 w - spatialProj4 b)
    rw [add_sub_cancel, norm_sub_rev (spatialProj4 w) (spatialProj4 b)] at h1
    exact h1
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma contMDiff_val_U_cor : ContMDiff I₄ I₄ ∞ (Subtype.val : U_cor → Vec4) := fun x =>
  contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source Vec4 x)

private lemma contMDiffAt_U_cor_of_val {P : Type*} [TopologicalSpace P]
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    [ChartedSpace HP P] {g : P → U_cor} {p₀ : P}
    (hg : ContMDiffAt IP I₄ ∞ (fun p : P => (g p : Vec4)) p₀) :
    ContMDiffAt IP I₄ ∞ g p₀ := by
  let y₀ : U_cor := g p₀
  have hy_tgt : (y₀ : Vec4) ∈ (chartAt Vec4 y₀).target :=
    (chartAt Vec4 y₀).map_source (mem_chart_source Vec4 y₀)
  have hsymm : ContMDiffAt I₄ I₄ ∞ (chartAt Vec4 y₀).symm (y₀ : Vec4) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y₀) hy_tgt
  have hcomp : ContMDiffAt IP I₄ ∞ ((chartAt Vec4 y₀).symm ∘ fun p => (g p : Vec4)) p₀ :=
    hsymm.comp p₀ hg
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt.preimage_mem_nhds
    ((chartAt Vec4 y₀).open_target.mem_nhds hy_tgt)] with p hp
  exact Subtype.ext ((chartAt Vec4 y₀).right_inv hp).symm

lemma norm_spatialProj4_eq_sqrt (w : Vec4) :
    ‖spatialProj4 w‖ = Real.sqrt (∑ i : Fin 3, (w i.succ) ^ 2) := by
  have hsq : ‖spatialProj4 w‖ ^ 2 = ∑ i : Fin 3, (w i.succ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [spatialProj4, Real.norm_eq_abs, sq_abs]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

lemma contDiffAt_norm_spatialProj4 {w : Vec4} (hw : 0 < ‖spatialProj4 w‖) :
    ContDiffAt ℝ ∞ (fun z : Vec4 => ‖spatialProj4 z‖) w := by
  have heq : (fun z : Vec4 => ‖spatialProj4 z‖) =
      fun z : Vec4 => Real.sqrt (∑ i : Fin 3, (z i.succ) ^ 2) :=
    funext norm_spatialProj4_eq_sqrt
  rw [heq]
  have hsum_pos : 0 < ∑ i : Fin 3, (w i.succ) ^ 2 := by
    have hsq : ‖spatialProj4 w‖ ^ 2 = ∑ i : Fin 3, (w i.succ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => by simp [spatialProj4, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_pos_of_pos hw, hsq]
  have hpoly : ContDiffAt ℝ ∞ (fun z : Vec4 => ∑ i : Fin 3, (z i.succ) ^ 2) w :=
    ContDiffAt.sum fun i _ =>
      ((EuclideanSpace.proj i.succ : Vec4 →L[ℝ] ℝ).contDiff.contDiffAt).pow 2
  exact (Real.contDiffAt_sqrt hsum_pos.ne').comp w hpoly

lemma contMDiff_norm_spatialProj4_U_cor :
    ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ (fun q : U_cor => ‖spatialProj4 q.1‖) := fun q =>
  ((contDiffAt_norm_spatialProj4
    (by linarith [(norm_spatialProj4_bounds_of_mem_U_cor q.2).1])).contMDiffAt).comp q
    (contMDiff_val_U_cor q)

/-- Open `(u, v)` parameter box `(-1 / 2, 0) × (-1 / 2, 0)` in `Vec2`. -/
def cornerUVDom : Set Vec2 :=
  {uv : Vec2 | uv 0 ∈ Set.Ioo (-1 / 2 : ℝ) 0 ∧ uv 1 ∈ Set.Ioo (-1 / 2 : ℝ) 0}

lemma isOpen_cornerUVDom : IsOpen cornerUVDom :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).continuous)

/-- Time profile `tCor(u, v) = (GProf u + GProf v) / 2`. -/
def tCor (u v : ℝ) : ℝ := (GProf u + GProf v) / 2

/-- Positive radial profile `rCor(u, v) = 2 + (GProf v - GProf u) / 2 ∈ (3 / 2, 5 / 2)`. -/
def rCor (u v : ℝ) : ℝ := 2 + (GProf v - GProf u) / 2

lemma rCor_bounds {u v : ℝ} (hu : u ∈ Set.Ioo (-1 / 2 : ℝ) 0)
    (hv : v ∈ Set.Ioo (-1 / 2 : ℝ) 0) :
    (3 / 2 : ℝ) < rCor u v ∧ rCor u v < (5 / 2 : ℝ) := by
  have hGu := GProf_mem_Ioo hu
  have hGv := GProf_mem_Ioo hv
  unfold rCor
  exact ⟨by linarith [hGu.2, hGv.1], by linarith [hGu.1, hGv.2]⟩

/-- Ambient Minkowski embedding `(u, v, ϑ) ↦ (tCor u v, rCor u v • rotZ3 (-v) (ι ϑ))`. -/
def ΦRaw (u v : ℝ) (ϑ : S2CornerWit) : Vec4 :=
  joinTimeSpatial4 (tCor u v) (rCor u v • rotZ3 (-v) (iotaS2Corner ϑ))

lemma ΦRaw_mem_U_cor {u v : ℝ} (hu : u ∈ Set.Ioo (-1 / 2 : ℝ) 0)
    (hv : v ∈ Set.Ioo (-1 / 2 : ℝ) 0) (ϑ : S2CornerWit) :
    ΦRaw u v ϑ ∈ U_cor_set := by
  have hr := rCor_bounds hu hv
  have hr_pos : 0 < rCor u v := by linarith [hr.1]
  have hGu := GProf_mem_Ioo hu
  have hGv := GProf_mem_Ioo hv
  have h0 : (ΦRaw u v ϑ) 0 = tCor u v := by simp [ΦRaw]
  have hsp : ‖spatialProj4 (ΦRaw u v ϑ)‖ = rCor u v := by
    simp only [ΦRaw, spatialProj4_joinTimeSpatial4, norm_smul,
      Real.norm_of_nonneg hr_pos.le, norm_rotZ3]
    rw [show ‖iotaS2Corner ϑ‖ = 1 from norm_eq_of_mem_sphere ϑ, mul_one]
  change (ΦRaw u v ϑ) 0 - ‖spatialProj4 (ΦRaw u v ϑ)‖ ∈ Set.Ioo (-3 : ℝ) (-2) ∧
    (ΦRaw u v ϑ) 0 + ‖spatialProj4 (ΦRaw u v ϑ)‖ ∈ Set.Ioo (1 : ℝ) 2
  rw [h0, hsp]
  unfold tCor rCor
  exact ⟨⟨by linarith [hGu.1], by linarith [hGu.2]⟩,
    ⟨by linarith [hGv.1], by linarith [hGv.2]⟩⟩

/-- Total smooth collar parameterization `(-1 / 2, 0) × (-1 / 2, 0) × S2CornerWit → U_cor`. -/
def ΦCorner (u v : ℝ) (ϑ : S2CornerWit) : U_cor :=
  if h : u ∈ Set.Ioo (-1 / 2 : ℝ) 0 ∧ v ∈ Set.Ioo (-1 / 2 : ℝ) 0 then
    ⟨ΦRaw u v ϑ, ΦRaw_mem_U_cor h.1 h.2 ϑ⟩
  else cornerBasePoint4

lemma ΦCorner_val_of_mem {u v : ℝ} (hu : u ∈ Set.Ioo (-1 / 2 : ℝ) 0)
    (hv : v ∈ Set.Ioo (-1 / 2 : ℝ) 0) (ϑ : S2CornerWit) :
    (ΦCorner u v ϑ : Vec4) = ΦRaw u v ϑ := by
  have h : u ∈ Set.Ioo (-1 / 2 : ℝ) 0 ∧ v ∈ Set.Ioo (-1 / 2 : ℝ) 0 := ⟨hu, hv⟩
  simp [ΦCorner, h]

/-- Outgoing null coordinate `u_coord(q) = GInv ((q₀ - ‖x‖) + 2)` on `U_cor`. -/
def uCoordCorner (q : U_cor) : ℝ :=
  GInv ((q.1 0 - ‖spatialProj4 q.1‖) + 2)

/-- Incoming null coordinate `v_coord(q) = GInv ((q₀ + ‖x‖) - 2)` on `U_cor`. -/
def vCoordCorner (q : U_cor) : ℝ :=
  GInv ((q.1 0 + ‖spatialProj4 q.1‖) - 2)

/-- Untwisted unit radial projection `q ↦ ‖x‖⁻¹ • x ∈ S²` on `U_cor`. -/
def radialS2Corner (q : U_cor) : S2CornerWit :=
  ⟨(‖spatialProj4 q.1‖)⁻¹ • spatialProj4 q.1, by
    have hr_pos : 0 < ‖spatialProj4 q.1‖ := by
      linarith [(norm_spatialProj4_bounds_of_mem_U_cor q.2).1]
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
      inv_mul_cancel₀ hr_pos.ne']⟩

/-- Co-rotating angular coordinate `ϑ_coord(q) = rotZ3S2 (vCoordCorner q) (radialS2Corner q)`. -/
def ϑCoordCorner (q : U_cor) : S2CornerWit :=
  rotZ3S2 (vCoordCorner q) (radialS2Corner q)

lemma contMDiff_uCoordCorner : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ uCoordCorner := by
  intro q
  have hy_mem : (q.1 0 - ‖spatialProj4 q.1‖) + 2 ∈ Set.Ioo (-1 : ℝ) 0 := by
    rcases q.2.1 with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have harg : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞
      (fun z : U_cor => (z.1 0 - ‖spatialProj4 z.1‖) + 2) q := by
    have h0 : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun z : U_cor => z.1 0) q :=
      ((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff.contMDiff.comp
        contMDiff_val_U_cor) q
    exact (h0.sub (contMDiff_norm_spatialProj4_U_cor q)).add contMDiffAt_const
  exact ((contDiffOn_GInv.contDiffAt (isOpen_Ioo.mem_nhds hy_mem)).contMDiffAt).comp q harg

lemma contMDiff_vCoordCorner : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ vCoordCorner := by
  intro q
  have hy_mem : (q.1 0 + ‖spatialProj4 q.1‖) - 2 ∈ Set.Ioo (-1 : ℝ) 0 := by
    rcases q.2.2 with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have harg : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞
      (fun z : U_cor => (z.1 0 + ‖spatialProj4 z.1‖) - 2) q := by
    have h0 : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun z : U_cor => z.1 0) q :=
      ((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff.contMDiff.comp
        contMDiff_val_U_cor) q
    exact (h0.add (contMDiff_norm_spatialProj4_U_cor q)).sub contMDiffAt_const
  exact ((contDiffOn_GInv.contDiffAt (isOpen_Ioo.mem_nhds hy_mem)).contMDiffAt).comp q harg

lemma contMDiff_radialS2Corner : ContMDiff I₄ I₂ ∞ radialS2Corner := by
  have hamb : ContMDiff I₄ 𝓘(ℝ, Vec3) ∞
      (fun q : U_cor => (‖spatialProj4 q.1‖)⁻¹ • spatialProj4 q.1) := by
    intro q
    have hr_ne : ‖spatialProj4 q.1‖ ≠ 0 := by
      linarith [(norm_spatialProj4_bounds_of_mem_U_cor q.2).1]
    have hinv : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun z : U_cor => (‖spatialProj4 z.1‖)⁻¹) q :=
      ((contDiffAt_inv ℝ hr_ne).contMDiffAt).comp q (contMDiff_norm_spatialProj4_U_cor q)
    have hsp : ContMDiffAt I₄ 𝓘(ℝ, Vec3) ∞ (fun z : U_cor => spatialProj4 z.1) q := by
      have heq : (fun z : U_cor => spatialProj4 z.1) = fun z : U_cor => spatialProjL4 z.1 :=
        funext fun z => (spatialProjL4_apply z.1).symm
      rw [heq]
      exact (spatialProjL4.contDiff.contMDiff.comp contMDiff_val_U_cor) q
    exact hinv.smul hsp
  exact hamb.codRestrict_sphere (n := 2) fun q => (radialS2Corner q).2

lemma contMDiff_ϑCoordCorner : ContMDiff I₄ I₂ ∞ ϑCoordCorner :=
  contMDiff_rotZ3S2_of_manifold contMDiff_vCoordCorner contMDiff_radialS2Corner

lemma hΦ_smooth_corner :
    ContMDiffOn (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) I₄ ∞
      (fun p : Vec2 × S2CornerWit => ΦCorner (p.1 0) (p.1 1) p.2)
      (cornerUVDom ×ˢ Set.univ) := by
  intro p₀ hp₀
  apply (contMDiffAt_U_cor_of_val ?_).contMDiffWithinAt
  have hopen : IsOpen (cornerUVDom ×ˢ (Set.univ : Set S2CornerWit)) :=
    isOpen_cornerUVDom.prod isOpen_univ
  have hu : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit => p.1 0) p₀ :=
    ((EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ).contDiff.contMDiff.comp
      contMDiff_fst).contMDiffAt
  have hv : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit => p.1 1) p₀ :=
    ((EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).contDiff.contMDiff.comp
      contMDiff_fst).contMDiffAt
  have hGu : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit => GProf (p.1 0)) p₀ :=
    ((contDiffOn_GProf.contDiffAt (isOpen_Ioo.mem_nhds hp₀.1.1)).contMDiffAt).comp p₀ hu
  have hGv : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit => GProf (p.1 1)) p₀ :=
    ((contDiffOn_GProf.contDiffAt (isOpen_Ioo.mem_nhds hp₀.1.2)).contMDiffAt).comp p₀ hv
  have ht : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit => tCor (p.1 0) (p.1 1)) p₀ :=
    ((hGu.add hGv).mul (contMDiffAt_const (c := (1 / 2 : ℝ)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => by dsimp [tCor]; ring)
  have hr : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit => rCor (p.1 0) (p.1 1)) p₀ :=
    ((contMDiffAt_const (c := (2 : ℝ))).add
      ((hGv.sub hGu).mul (contMDiffAt_const (c := (1 / 2 : ℝ))))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => by dsimp [rCor]; ring)
  have hiota : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, Vec3) ∞
      (fun p : Vec2 × S2CornerWit => iotaS2Corner p.2) p₀ :=
    (contMDiff_iotaS2Corner.comp contMDiff_snd).contMDiffAt
  have hcos : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit => Real.cos (-p.1 1)) p₀ :=
    (Real.contDiff_cos.contMDiff.contMDiffAt).comp p₀ hv.neg
  have hsin : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit => Real.sin (-p.1 1)) p₀ :=
    (Real.contDiff_sin.contMDiff.contMDiffAt).comp p₀ hv.neg
  have hi_k : ∀ k : Fin 3, ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit => (iotaS2Corner p.2) k) p₀ := fun k =>
    (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt.comp p₀ hiota
  have hrot0 : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit =>
        rCor (p.1 0) (p.1 1) *
          (Real.cos (-p.1 1) * iotaS2Corner p.2 0 - Real.sin (-p.1 1) * iotaS2Corner p.2 1)) p₀ :=
    hr.mul ((hcos.mul (hi_k 0)).sub (hsin.mul (hi_k 1)))
  have hrot1 : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit =>
        rCor (p.1 0) (p.1 1) *
          (Real.sin (-p.1 1) * iotaS2Corner p.2 0 + Real.cos (-p.1 1) * iotaS2Corner p.2 1)) p₀ :=
    hr.mul ((hsin.mul (hi_k 0)).add (hcos.mul (hi_k 1)))
  have hrot2 : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit => rCor (p.1 0) (p.1 1) * iotaS2Corner p.2 2) p₀ :=
    hr.mul (hi_k 2)
  have hvec : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) I₄ ∞
      (fun p : Vec2 × S2CornerWit =>
        tCor (p.1 0) (p.1 1) • basisVec4 0 +
          (rCor (p.1 0) (p.1 1) *
            (Real.cos (-p.1 1) * iotaS2Corner p.2 0 - Real.sin (-p.1 1) * iotaS2Corner p.2 1)) •
            basisVec4 1 +
          (rCor (p.1 0) (p.1 1) *
            (Real.sin (-p.1 1) * iotaS2Corner p.2 0 + Real.cos (-p.1 1) * iotaS2Corner p.2 1)) •
            basisVec4 2 +
          (rCor (p.1 0) (p.1 1) * iotaS2Corner p.2 2) • basisVec4 3) p₀ :=
    (((ht.smul contMDiffAt_const).add (hrot0.smul contMDiffAt_const)).add
      (hrot1.smul contMDiffAt_const)).add (hrot2.smul contMDiffAt_const)
  refine hvec.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hp₀] with p hp
  rw [ΦCorner_val_of_mem hp.1.1 hp.1.2 p.2]
  unfold ΦRaw
  rw [joinTimeSpatial4_eq_sum, Fin.sum_univ_three]
  ext μ; fin_cases μ <;> simp [rotZ3, basisVec4]

lemma hΦ_left_inv_corner :
    ∀ u ∈ Set.Ioo (-1 / 2 : ℝ) 0, ∀ v ∈ Set.Ioo (-1 / 2 : ℝ) 0, ∀ ϑ : S2CornerWit,
      let q := ΦCorner u v ϑ
      uCoordCorner q = u ∧ vCoordCorner q = v ∧ ϑCoordCorner q = ϑ := by
  intro u hu v hv ϑ
  dsimp only
  have hval : (ΦCorner u v ϑ : Vec4) = ΦRaw u v ϑ := ΦCorner_val_of_mem hu hv ϑ
  have hr_pos : 0 < rCor u v := by linarith [(rCor_bounds hu hv).1]
  have h0 : (ΦCorner u v ϑ).1 0 = tCor u v := by rw [hval]; simp [ΦRaw]
  have hsp : spatialProj4 (ΦCorner u v ϑ).1 = rCor u v • rotZ3 (-v) (iotaS2Corner ϑ) := by
    rw [hval]; simp [ΦRaw]
  have hnorm : ‖spatialProj4 (ΦCorner u v ϑ).1‖ = rCor u v := by
    rw [hsp, norm_smul, Real.norm_of_nonneg hr_pos.le, norm_rotZ3,
      show ‖iotaS2Corner ϑ‖ = 1 from norm_eq_of_mem_sphere ϑ, mul_one]
  have hu_eq : uCoordCorner (ΦCorner u v ϑ) = u := by
    unfold uCoordCorner
    rw [h0, hnorm]
    have h1 : (tCor u v - rCor u v) + 2 = GProf u := by unfold tCor rCor; ring
    rw [h1]
    exact GInv_GProf hu
  have hv_eq : vCoordCorner (ΦCorner u v ϑ) = v := by
    unfold vCoordCorner
    rw [h0, hnorm]
    have h1 : (tCor u v + rCor u v) - 2 = GProf v := by unfold tCor rCor; ring
    rw [h1]
    exact GInv_GProf hv
  refine ⟨hu_eq, hv_eq, ?_⟩
  unfold ϑCoordCorner radialS2Corner
  rw [hv_eq]
  apply Subtype.ext
  change rotZ3 v ((‖spatialProj4 (ΦCorner u v ϑ).1‖)⁻¹ • spatialProj4 (ΦCorner u v ϑ).1) = ϑ.1
  rw [hnorm, hsp, inv_smul_smul₀ hr_pos.ne', rotZ3_rotZ3_neg]
  rfl

lemma hΦ_right_inv_corner :
    ∀ q ∈ (Set.univ : Set U_cor),
      uCoordCorner q ∈ Set.Ioo (-1 / 2 : ℝ) 0 ∧
      vCoordCorner q ∈ Set.Ioo (-1 / 2 : ℝ) 0 ∧
      ΦCorner (uCoordCorner q) (vCoordCorner q) (ϑCoordCorner q) = q := by
  intro q _
  have hy_u : (q.1 0 - ‖spatialProj4 q.1‖) + 2 ∈ Set.Ioo (-1 : ℝ) 0 := by
    rcases q.2.1 with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  have hy_v : (q.1 0 + ‖spatialProj4 q.1‖) - 2 ∈ Set.Ioo (-1 : ℝ) 0 := by
    rcases q.2.2 with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  have hu_mem : uCoordCorner q ∈ Set.Ioo (-1 / 2 : ℝ) 0 := GInv_mem_Ioo hy_u
  have hv_mem : vCoordCorner q ∈ Set.Ioo (-1 / 2 : ℝ) 0 := GInv_mem_Ioo hy_v
  refine ⟨hu_mem, hv_mem, ?_⟩
  apply Subtype.ext
  rw [ΦCorner_val_of_mem hu_mem hv_mem]
  have hGu : GProf (uCoordCorner q) = (q.1 0 - ‖spatialProj4 q.1‖) + 2 := GProf_GInv hy_u
  have hGv : GProf (vCoordCorner q) = (q.1 0 + ‖spatialProj4 q.1‖) - 2 := GProf_GInv hy_v
  have ht_eq : tCor (uCoordCorner q) (vCoordCorner q) = q.1 0 := by
    unfold tCor; linarith [hGu, hGv]
  have hr_eq : rCor (uCoordCorner q) (vCoordCorner q) = ‖spatialProj4 q.1‖ := by
    unfold rCor; linarith [hGu, hGv]
  have hr_ne : ‖spatialProj4 q.1‖ ≠ 0 := by
    linarith [(norm_spatialProj4_bounds_of_mem_U_cor q.2).1]
  unfold ΦRaw ϑCoordCorner radialS2Corner
  change joinTimeSpatial4 (tCor (uCoordCorner q) (vCoordCorner q))
    (rCor (uCoordCorner q) (vCoordCorner q) •
      rotZ3 (-vCoordCorner q)
        (rotZ3 (vCoordCorner q) ((‖spatialProj4 q.1‖)⁻¹ • spatialProj4 q.1))) = q.1
  rw [ht_eq, hr_eq, rotZ3_neg_rotZ3, smul_inv_smul₀ hr_ne]
  exact eq_joinTimeSpatial4_self q.1

/-- Lapse squared `Ω²(u, v, ϑ) = (1 / 4) dGProf(u) dGProf(v) ∈ (1 / 4, 4)`. -/
def ΩSqCorner (u v : ℝ) (_ : S2CornerWit) : ℝ :=
  (1 / 4 : ℝ) * dGProf u * dGProf v

/-- Nonzero azimuthal incoming shift `b_v(u, v, ϑ) = rotFlowVec ϑ` on `S2CornerWit`. -/
def bvCorner (_ _ : ℝ) (ϑ : S2CornerWit) : TangentSpace I₂ ϑ :=
  rotFlowVec ϑ

/-- Positive-area round screen metric `γ_screen(u, v, ϑ) = rCor(u, v)² h_{S²}(ϑ)`. -/
def γScreenCorner (u v : ℝ) (ϑ : S2CornerWit) :
    TangentSpace I₂ ϑ →L[ℝ] TangentSpace I₂ ϑ →L[ℝ] ℝ :=
  ((rCor u v) ^ 2 • (innerSL ℝ (E := Vec3))).bilinearComp
    (dIotaS2Corner ϑ) (dIotaS2Corner ϑ)

lemma hΩ_pos_corner :
    ∀ u ∈ Set.Ioo (-1 / 2 : ℝ) 0, ∀ v ∈ Set.Ioo (-1 / 2 : ℝ) 0, ∀ ϑ : S2CornerWit,
      0 < ΩSqCorner u v ϑ := by
  intro u hu v hv _
  have hdu := (dGProf_bounds hu).1
  have hdv := (dGProf_bounds hv).1
  unfold ΩSqCorner
  nlinarith

lemma hΩ_smooth_corner :
    ContMDiffOn (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit => ΩSqCorner (p.1 0) (p.1 1) p.2)
      (cornerUVDom ×ˢ Set.univ) := by
  intro p₀ hp₀
  have hu : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit => p.1 0) p₀ :=
    ((EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ).contDiff.contMDiff.comp
      contMDiff_fst).contMDiffAt
  have hv : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit => p.1 1) p₀ :=
    ((EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).contDiff.contMDiff.comp
      contMDiff_fst).contMDiffAt
  have hdu : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit => dGProf (p.1 0)) p₀ :=
    ((contDiffOn_dGProf.contDiffAt (isOpen_Ioo.mem_nhds hp₀.1.1)).contMDiffAt).comp p₀ hu
  have hdv : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit => dGProf (p.1 1)) p₀ :=
    ((contDiffOn_dGProf.contDiffAt (isOpen_Ioo.mem_nhds hp₀.1.2)).contMDiffAt).comp p₀ hv
  exact (((contMDiffAt_const (c := (1 / 4 : ℝ))).mul hdu).mul hdv).contMDiffWithinAt

lemma hb_v_smooth_corner :
    ContMDiffOn (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) ∞
      (fun p : Vec2 × S2CornerWit =>
        TotalSpace.mk' (E := TangentSpace I₂) Vec2 p.2 (bvCorner (p.1 0) (p.1 1) p.2))
      (cornerUVDom ×ˢ Set.univ) :=
  (contMDiff_rotFlowVec_section.comp contMDiff_snd).contMDiffOn

lemma hγ_symm_corner (u v : ℝ) (ϑ : S2CornerWit) (w₁ w₂ : TangentSpace I₂ ϑ) :
    γScreenCorner u v ϑ w₁ w₂ = γScreenCorner u v ϑ w₂ w₁ := by
  change (rCor u v) ^ 2 * ⟪dIotaS2Corner ϑ w₁, dIotaS2Corner ϑ w₂⟫ =
    (rCor u v) ^ 2 * ⟪dIotaS2Corner ϑ w₂, dIotaS2Corner ϑ w₁⟫
  rw [real_inner_comm]

lemma hγ_pos_corner :
    ∀ u ∈ Set.Ioo (-1 / 2 : ℝ) 0, ∀ v ∈ Set.Ioo (-1 / 2 : ℝ) 0, ∀ ϑ : S2CornerWit,
      ∀ w : TangentSpace I₂ ϑ, w ≠ 0 → 0 < γScreenCorner u v ϑ w w := by
  intro u hu v hv ϑ w hw
  have hr_pos : 0 < rCor u v := by linarith [(rCor_bounds hu hv).1]
  have hdw_ne : dIotaS2Corner ϑ w ≠ 0 := fun h0 =>
    hw (injective_dIotaS2Corner ϑ (h0.trans (map_zero (dIotaS2Corner ϑ)).symm))
  have hinner_pos : 0 < ⟪dIotaS2Corner ϑ w, dIotaS2Corner ϑ w⟫ :=
    real_inner_self_pos.mpr hdw_ne
  change 0 < (rCor u v) ^ 2 * ⟪dIotaS2Corner ϑ w, dIotaS2Corner ϑ w⟫
  exact mul_pos (sq_pos_of_pos hr_pos) hinner_pos

lemma hγ_smooth_corner :
    ContMDiffOn (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2))
      (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2 →L[ℝ] Vec2 →L[ℝ] ℝ)) ∞
      (fun p : Vec2 × S2CornerWit =>
        TotalSpace.mk'
          (E := fun ϑ : S2CornerWit => TangentSpace I₂ ϑ →L[ℝ] TangentSpace I₂ ϑ →L[ℝ] ℝ)
          (Vec2 →L[ℝ] Vec2 →L[ℝ] ℝ) p.2 (γScreenCorner (p.1 0) (p.1 1) p.2))
      (cornerUVDom ×ˢ Set.univ) := by
  refine contMDiffOn_pullbackBilinS2Corner
    (isOpen_cornerUVDom.prod isOpen_univ)
    contMDiff_snd.contMDiffOn
    (B := fun p : Vec2 × S2CornerWit => (rCor (p.1 0) (p.1 1)) ^ 2 • (innerSL ℝ (E := Vec3)))
    fun u₃ v₃ p₀ hp₀ => ?_
  have hu : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit => p.1 0) p₀ :=
    ((EuclideanSpace.proj (0 : Fin 2) : Vec2 →L[ℝ] ℝ).contDiff.contMDiff.comp
      contMDiff_fst).contMDiffAt
  have hv : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit => p.1 1) p₀ :=
    ((EuclideanSpace.proj (1 : Fin 2) : Vec2 →L[ℝ] ℝ).contDiff.contMDiff.comp
      contMDiff_fst).contMDiffAt
  have hGu : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit => GProf (p.1 0)) p₀ :=
    ((contDiffOn_GProf.contDiffAt (isOpen_Ioo.mem_nhds hp₀.1.1)).contMDiffAt).comp p₀ hu
  have hGv : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit => GProf (p.1 1)) p₀ :=
    ((contDiffOn_GProf.contDiffAt (isOpen_Ioo.mem_nhds hp₀.1.2)).contMDiffAt).comp p₀ hv
  have hr : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit => rCor (p.1 0) (p.1 1)) p₀ :=
    ((contMDiffAt_const (c := (2 : ℝ))).add
      ((hGv.sub hGu).mul (contMDiffAt_const (c := (1 / 2 : ℝ))))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => by dsimp [rCor]; ring)
  have hmul : ContMDiffAt (𝓘(ℝ, Vec2).prod 𝓘(ℝ, Vec2)) 𝓘(ℝ, ℝ) ∞
      (fun p : Vec2 × S2CornerWit =>
        (((rCor (p.1 0) (p.1 1)) ^ 2 • (innerSL ℝ (E := Vec3))) u₃) v₃) p₀ :=
    ((hr.mul hr).mul (contMDiffAt_const (c := ⟪u₃, v₃⟫))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p => by
        change (rCor (p.1 0) (p.1 1)) ^ 2 * ⟪u₃, v₃⟫ =
          (rCor (p.1 0) (p.1 1) * rCor (p.1 0) (p.1 1)) * ⟪u₃, v₃⟫
        ring)
  exact hmul.contMDiffWithinAt

lemma etaBilin4_joinTimeSpatial4 (t₁ t₂ : ℝ) (x₁ x₂ : Vec3) :
    etaBilin4 (joinTimeSpatial4 t₁ x₁) (joinTimeSpatial4 t₂ x₂) = -t₁ * t₂ + ⟪x₁, x₂⟫ := by
  rw [etaBilin4_apply, joinTimeSpatial4_zero, joinTimeSpatial4_zero,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, joinTimeSpatial4]
  ring

lemma curveVelocity_U_cor_eq {γ : ℝ → U_cor} {s₀ : ℝ} {V : Vec4}
    (hd : HasDerivAt (fun s => (γ s : Vec4)) V s₀)
    (hcd : ContDiffAt ℝ ∞ (fun s => (γ s : Vec4)) s₀) :
    (curveVelocity (I := I₄) γ s₀ : Vec4) = V := by
  have hsm : ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ γ s₀ :=
    contMDiffAt_U_cor_of_val (contMDiffAt_iff_contDiffAt.mpr hcd)
  have hcomp := mfderiv_comp s₀
    ((contMDiff_val_U_cor (γ s₀)).mdifferentiableAt (by simp))
    (hsm.mdifferentiableAt (by simp))
  have hcomp1 := DFunLike.congr_fun hcomp ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s₀)
  have hid : mfderiv I₄ I₄ (Subtype.val : U_cor → Vec4) (γ s₀) =
      ContinuousLinearMap.id ℝ Vec4 :=
    mfderiv_extChartAt_self (I := I₄) (x := γ s₀)
  rw [hid] at hcomp1
  change mfderiv 𝓘(ℝ, ℝ) I₄ (fun s => (γ s : Vec4)) s₀ ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s₀) =
    (curveVelocity (I := I₄) γ s₀ : Vec4) at hcomp1
  rw [mfderiv_eq_fderiv] at hcomp1
  change fderiv ℝ (fun s => (γ s : Vec4)) s₀ (1 : ℝ) =
    (curveVelocity (I := I₄) γ s₀ : Vec4) at hcomp1
  rw [← hcomp1, hd.hasFDerivAt.fderiv]
  simp

lemma du_vec_ΦCorner {u v : ℝ} (hu : u ∈ Set.Ioo (-1 / 2 : ℝ) 0)
    (hv : v ∈ Set.Ioo (-1 / 2 : ℝ) 0) (ϑ : S2CornerWit) :
    (curveVelocity (I := I₄) (fun s => ΦCorner s v ϑ) u : Vec4) =
      joinTimeSpatial4 (dGProf u / 2) ((-dGProf u / 2) • rotZ3 (-v) (iotaS2Corner ϑ)) := by
  have hev : (fun s : ℝ => (ΦCorner s v ϑ : Vec4)) =ᶠ[𝓝 u] fun s => ΦRaw s v ϑ := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
    exact ΦCorner_val_of_mem hs hv ϑ
  have hdt : HasDerivAt (fun s => tCor s v) (dGProf u / 2) u := by
    unfold tCor
    simpa using ((hasDerivAt_GProf hu).add_const (GProf v)).div_const (2 : ℝ)
  have hdr : HasDerivAt (fun s => rCor s v) (-dGProf u / 2) u := by
    unfold rCor
    have h1 := ((hasDerivAt_GProf hu).const_sub (GProf v)).div_const (2 : ℝ)
    simpa [neg_div] using h1.const_add (2 : ℝ)
  have hd_raw : HasDerivAt (fun s => ΦRaw s v ϑ)
      (joinTimeSpatial4 (dGProf u / 2) ((-dGProf u / 2) • rotZ3 (-v) (iotaS2Corner ϑ))) u :=
    hasDerivAt_joinTimeSpatial4_pair hdt (hdr.smul_const (rotZ3 (-v) (iotaS2Corner ϑ)))
  have hcd_raw : ContDiffAt ℝ ∞ (fun s => ΦRaw s v ϑ) u := by
    have hGu : ContDiffAt ℝ ∞ GProf u :=
      contDiffOn_GProf.contDiffAt (isOpen_Ioo.mem_nhds hu)
    have ht_cd : ContDiffAt ℝ ∞ (fun s => tCor s v) u :=
      (hGu.add contDiffAt_const).div_const 2
    have hr_cd : ContDiffAt ℝ ∞ (fun s => rCor s v) u :=
      contDiffAt_const.add ((contDiffAt_const.sub hGu).div_const 2)
    have hsp_cd : ContDiffAt ℝ ∞ (fun s => rCor s v • rotZ3 (-v) (iotaS2Corner ϑ)) u :=
      hr_cd.smul contDiffAt_const
    have heq : (fun s => ΦRaw s v ϑ) = fun s =>
        tCor s v • basisVec4 0 +
          ∑ i : Fin 3, ((rCor s v • rotZ3 (-v) (iotaS2Corner ϑ)) i) • basisVec4 i.succ :=
      funext fun s => joinTimeSpatial4_eq_sum _ _
    rw [heq]
    refine (ht_cd.smul contDiffAt_const).add (ContDiffAt.sum fun i _ => ?_)
    exact (((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp u hsp_cd).smul
      contDiffAt_const)
  exact curveVelocity_U_cor_eq (hd_raw.congr_of_eventuallyEq hev)
    (hcd_raw.congr_of_eventuallyEq hev)

lemma dv_vec_ΦCorner {u v : ℝ} (hu : u ∈ Set.Ioo (-1 / 2 : ℝ) 0)
    (hv : v ∈ Set.Ioo (-1 / 2 : ℝ) 0) (ϑ : S2CornerWit) :
    (curveVelocity (I := I₄) (fun s => ΦCorner u s ϑ) v : Vec4) =
      joinTimeSpatial4 (dGProf v / 2)
        ((dGProf v / 2) • rotZ3 (-v) (iotaS2Corner ϑ) -
          rCor u v • Jz3 (rotZ3 (-v) (iotaS2Corner ϑ))) := by
  have hev : (fun s : ℝ => (ΦCorner u s ϑ : Vec4)) =ᶠ[𝓝 v] fun s => ΦRaw u s ϑ := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with s hs
    exact ΦCorner_val_of_mem hu hs ϑ
  have hdt : HasDerivAt (fun s => tCor u s) (dGProf v / 2) v := by
    unfold tCor
    have h1 := ((hasDerivAt_GProf hv).const_add (GProf u)).div_const (2 : ℝ)
    simpa [add_comm] using h1
  have hdr : HasDerivAt (fun s => rCor u s) (dGProf v / 2) v := by
    unfold rCor
    have h1 := ((hasDerivAt_GProf hv).sub_const (GProf u)).div_const (2 : ℝ)
    simpa using h1.const_add (2 : ℝ)
  have hd_rot : HasDerivAt (fun s => rotZ3 (-s) (iotaS2Corner ϑ))
      (-Jz3 (rotZ3 (-v) (iotaS2Corner ϑ))) v :=
    hasDerivAt_rotZ3_neg_angle v (iotaS2Corner ϑ)
  have hd_sp : HasDerivAt (fun s => rCor u s • rotZ3 (-s) (iotaS2Corner ϑ))
      ((dGProf v / 2) • rotZ3 (-v) (iotaS2Corner ϑ) -
        rCor u v • Jz3 (rotZ3 (-v) (iotaS2Corner ϑ))) v := by
    refine (hdr.smul hd_rot).congr_deriv ?_
    rw [smul_neg, sub_eq_add_neg, add_comm]
  have hd_raw : HasDerivAt (fun s => ΦRaw u s ϑ)
      (joinTimeSpatial4 (dGProf v / 2)
        ((dGProf v / 2) • rotZ3 (-v) (iotaS2Corner ϑ) -
          rCor u v • Jz3 (rotZ3 (-v) (iotaS2Corner ϑ)))) v :=
    hasDerivAt_joinTimeSpatial4_pair hdt hd_sp
  have hcd_raw : ContDiffAt ℝ ∞ (fun s => ΦRaw u s ϑ) v := by
    have hGv : ContDiffAt ℝ ∞ GProf v :=
      contDiffOn_GProf.contDiffAt (isOpen_Ioo.mem_nhds hv)
    have ht_cd : ContDiffAt ℝ ∞ (fun s => tCor u s) v :=
      (contDiffAt_const.add hGv).div_const 2
    have hr_cd : ContDiffAt ℝ ∞ (fun s => rCor u s) v :=
      contDiffAt_const.add ((hGv.sub contDiffAt_const).div_const 2)
    have hrot_cd : ContDiffAt ℝ ∞ (fun s => rotZ3 (-s) (iotaS2Corner ϑ)) v :=
      (contDiff_rotZ3_pair contDiff_id.neg contDiff_const).contDiffAt
    have hsp_cd : ContDiffAt ℝ ∞ (fun s => rCor u s • rotZ3 (-s) (iotaS2Corner ϑ)) v :=
      hr_cd.smul hrot_cd
    have heq : (fun s => ΦRaw u s ϑ) = fun s =>
        tCor u s • basisVec4 0 +
          ∑ i : Fin 3, ((rCor u s • rotZ3 (-s) (iotaS2Corner ϑ)) i) • basisVec4 i.succ :=
      funext fun s => joinTimeSpatial4_eq_sum _ _
    rw [heq]
    refine (ht_cd.smul contDiffAt_const).add (ContDiffAt.sum fun i _ => ?_)
    exact (((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp v hsp_cd).smul
      contDiffAt_const)
  exact curveVelocity_U_cor_eq (hd_raw.congr_of_eventuallyEq hev)
    (hcd_raw.congr_of_eventuallyEq hev)

/-- Continuous linear spatial embedding `ξ ↦ joinTimeSpatial4 0 (rCor u v • rotZ3 (-v) ξ)`. -/
def angEmbedL4 (u v : ℝ) : Vec3 →L[ℝ] Vec4 :=
  ∑ i : Fin 3,
    ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).comp (rCor u v • rotZ3L (-v))).smulRight
      (basisVec4 i.succ)

lemma angEmbedL4_apply (u v : ℝ) (ξ : Vec3) :
    angEmbedL4 u v ξ = joinTimeSpatial4 0 (rCor u v • rotZ3 (-v) ξ) := by
  rw [joinTimeSpatial4_eq_sum, zero_smul, zero_add]
  simp [angEmbedL4, rotZ3L_apply]

lemma mfderiv_ang_ΦCorner {u v : ℝ} (hu : u ∈ Set.Ioo (-1 / 2 : ℝ) 0)
    (hv : v ∈ Set.Ioo (-1 / 2 : ℝ) 0) (ϑ : S2CornerWit) (w : TangentSpace I₂ ϑ) :
    (mfderiv I₂ I₄ (fun z => ΦCorner u v z) ϑ w : Vec4) =
      joinTimeSpatial4 0 (rCor u v • rotZ3 (-v) (dIotaS2Corner ϑ w)) := by
  let L_aff : Vec3 → Vec4 := fun ξ => tCor u v • basisVec4 0 + angEmbedL4 u v ξ
  have hL_fd : HasFDerivAt L_aff (angEmbedL4 u v) (iotaS2Corner ϑ) := by
    simpa [L_aff] using (angEmbedL4 u v).hasFDerivAt.const_add (tCor u v • basisVec4 0)
  have hval_eq : ((Subtype.val : U_cor → Vec4) ∘ fun z : S2CornerWit => ΦCorner u v z) =
      L_aff ∘ iotaS2Corner := by
    funext z
    simp only [Function.comp, ΦCorner_val_of_mem hu hv z, ΦRaw, L_aff, angEmbedL4_apply]
    rw [joinTimeSpatial4_eq_sum (tCor u v), joinTimeSpatial4_eq_sum 0, zero_smul, zero_add]
  have hΦ_z_sm : ContMDiffAt I₂ I₄ ∞ (fun z : S2CornerWit => ΦCorner u v z) ϑ := by
    apply contMDiffAt_U_cor_of_val
    change ContMDiffAt I₂ I₄ ∞
      ((Subtype.val : U_cor → Vec4) ∘ fun z : S2CornerWit => ΦCorner u v z) ϑ
    rw [hval_eq]
    have hL_cd : ContDiff ℝ ∞ L_aff :=
      contDiff_const.add (angEmbedL4 u v).contDiff
    exact hL_cd.contMDiff.contMDiffAt.comp ϑ (contMDiff_iotaS2Corner ϑ)
  have hcomp1 := mfderiv_comp ϑ
    ((contMDiff_val_U_cor (ΦCorner u v ϑ)).mdifferentiableAt (by simp))
    (hΦ_z_sm.mdifferentiableAt (by simp))
  have hid : mfderiv I₄ I₄ (Subtype.val : U_cor → Vec4) (ΦCorner u v ϑ) =
      ContinuousLinearMap.id ℝ Vec4 :=
    mfderiv_extChartAt_self (I := I₄) (x := ΦCorner u v ϑ)
  rw [hid] at hcomp1
  have hcomp2 := mfderiv_comp ϑ
    (hL_fd.differentiableAt.mdifferentiableAt)
    ((contMDiff_iotaS2Corner ϑ).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, hL_fd.fderiv] at hcomp2
  have happ : (mfderiv I₂ I₄ (fun z => ΦCorner u v z) ϑ w : Vec4) =
      angEmbedL4 u v (dIotaS2Corner ϑ w) := by
    have h1 := DFunLike.congr_fun hcomp1 w
    have h2 := DFunLike.congr_fun hcomp2 w
    have h3 : mfderiv I₂ I₄ ((Subtype.val : U_cor → Vec4) ∘ fun z => ΦCorner u v z) ϑ w =
        mfderiv I₂ I₄ (L_aff ∘ iotaS2Corner) ϑ w := by rw [hval_eq]
    exact h1.symm.trans (h3.trans h2)
  exact happ.trans (angEmbedL4_apply u v (dIotaS2Corner ϑ w))

lemma joinTimeSpatial4_add_vec (t₁ t₂ : ℝ) (x₁ x₂ : Vec3) :
    joinTimeSpatial4 t₁ x₁ + joinTimeSpatial4 t₂ x₂ = joinTimeSpatial4 (t₁ + t₂) (x₁ + x₂) := by
  ext μ; fin_cases μ <;> rfl

lemma L_vec_ΦCorner {u v : ℝ} (hu : u ∈ Set.Ioo (-1 / 2 : ℝ) 0)
    (hv : v ∈ Set.Ioo (-1 / 2 : ℝ) 0) (ϑ : S2CornerWit) :
    ((curveVelocity (I := I₄) (fun s => ΦCorner u s ϑ) v +
        mfderiv I₂ I₄ (fun z => ΦCorner u v z) ϑ (bvCorner u v ϑ)) : Vec4) =
      joinTimeSpatial4 (dGProf v / 2) ((dGProf v / 2) • rotZ3 (-v) (iotaS2Corner ϑ)) := by
  rw [show ((curveVelocity (I := I₄) (fun s => ΦCorner u s ϑ) v +
      mfderiv I₂ I₄ (fun z => ΦCorner u v z) ϑ (bvCorner u v ϑ)) : Vec4) =
      (curveVelocity (I := I₄) (fun s => ΦCorner u s ϑ) v : Vec4) +
      (mfderiv I₂ I₄ (fun z => ΦCorner u v z) ϑ (bvCorner u v ϑ) : Vec4) from rfl]
  rw [dv_vec_ΦCorner hu hv ϑ, mfderiv_ang_ΦCorner hu hv ϑ (bvCorner u v ϑ)]
  unfold bvCorner
  rw [dIotaS2Corner_rotFlowVec, rotZ3_Jz3_comm, joinTimeSpatial4_add_vec]
  simp [sub_add_cancel]

lemma hmetric_corner :
    ∀ u ∈ Set.Ioo (-1 / 2 : ℝ) 0, ∀ v ∈ Set.Ioo (-1 / 2 : ℝ) 0, ∀ ϑ : S2CornerWit,
      let q := ΦCorner u v ϑ
      let du_vec := curveVelocity (I := I₄) (fun s => ΦCorner s v ϑ) u
      let dv_vec := curveVelocity (I := I₄) (fun s => ΦCorner u s ϑ) v
      let ι_tan := mfderiv I₂ I₄ (fun z => ΦCorner u v z) ϑ
      let L_vec := dv_vec + ι_tan (bvCorner u v ϑ)
      (etaOpenMetric4 U_cor).form q du_vec du_vec = 0 ∧
      (etaOpenMetric4 U_cor).form q L_vec L_vec = 0 ∧
      (etaOpenMetric4 U_cor).form q du_vec L_vec = -2 * ΩSqCorner u v ϑ ∧
      (∀ w : TangentSpace I₂ ϑ,
        (etaOpenMetric4 U_cor).form q du_vec (ι_tan w) = 0 ∧
        (etaOpenMetric4 U_cor).form q L_vec (ι_tan w) = 0) ∧
      (∀ w₁ w₂ : TangentSpace I₂ ϑ,
        (etaOpenMetric4 U_cor).form q (ι_tan w₁) (ι_tan w₂) = γScreenCorner u v ϑ w₁ w₂) := by
  intro u hu v hv ϑ
  dsimp only
  let n : Vec3 := rotZ3 (-v) (iotaS2Corner ϑ)
  have hn_inner : ⟪n, n⟫ = 1 := by
    dsimp [n]
    rw [inner_rotZ3, real_inner_self_eq_norm_sq,
      show ‖iotaS2Corner ϑ‖ = 1 from norm_eq_of_mem_sphere ϑ, one_pow]
  have hdu := du_vec_ΦCorner hu hv ϑ
  have hL := L_vec_ΦCorner hu hv ϑ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [etaOpenMetric4_form_apply, hdu, etaBilin4_joinTimeSpatial4,
      real_inner_smul_left, real_inner_smul_right, hn_inner]
    ring
  · rw [etaOpenMetric4_form_apply, hL, etaBilin4_joinTimeSpatial4,
      real_inner_smul_left, real_inner_smul_right, hn_inner]
    ring
  · rw [etaOpenMetric4_form_apply, hdu, hL, etaBilin4_joinTimeSpatial4,
      real_inner_smul_left, real_inner_smul_right, hn_inner]
    unfold ΩSqCorner
    ring
  · intro w
    have horth : ⟪n, rotZ3 (-v) (dIotaS2Corner ϑ w)⟫ = 0 := by
      dsimp [n]
      rw [inner_rotZ3]
      exact inner_iotaS2Corner_dIotaS2Corner_self ϑ w
    constructor
    · rw [etaOpenMetric4_form_apply, hdu, mfderiv_ang_ΦCorner hu hv ϑ w,
        etaBilin4_joinTimeSpatial4, real_inner_smul_left, real_inner_smul_right, horth]
      ring
    · rw [etaOpenMetric4_form_apply, hL, mfderiv_ang_ΦCorner hu hv ϑ w,
        etaBilin4_joinTimeSpatial4, real_inner_smul_left, real_inner_smul_right, horth]
      ring
  · intro w₁ w₂
    rw [etaOpenMetric4_form_apply, mfderiv_ang_ΦCorner hu hv ϑ w₁,
      mfderiv_ang_ΦCorner hu hv ϑ w₂, etaBilin4_joinTimeSpatial4,
      real_inner_smul_left, real_inner_smul_right, inner_rotZ3]
    change -0 * 0 + rCor u v * (rCor u v * ⟪dIotaS2Corner ϑ w₁, dIotaS2Corner ϑ w₂⟫) =
      (rCor u v) ^ 2 * ⟪dIotaS2Corner ϑ w₁, dIotaS2Corner ϑ w₂⟫
    ring

lemma hfuture_null_corner :
    ∀ u ∈ Set.Ioo (-1 / 2 : ℝ) 0, ∀ v ∈ Set.Ioo (-1 / 2 : ℝ) 0, ∀ ϑ : S2CornerWit,
      let q := ΦCorner u v ϑ
      let du_vec := curveVelocity (I := I₄) (fun s => ΦCorner s v ϑ) u
      let dv_vec := curveVelocity (I := I₄) (fun s => ΦCorner u s ϑ) v
      let ι_tan := mfderiv I₂ I₄ (fun z => ΦCorner u v z) ϑ
      (etaOpenMetric4 U_cor).form q ((etaOpenTimeOrient4 U_cor).field q) du_vec < 0 ∧
      (etaOpenMetric4 U_cor).form q ((etaOpenTimeOrient4 U_cor).field q)
        (dv_vec + ι_tan (bvCorner u v ϑ)) < 0 := by
  intro u hu v hv ϑ
  dsimp only
  have hT : ((etaOpenTimeOrient4 U_cor).field (ΦCorner u v ϑ) : Vec4) = joinTimeSpatial4 1 0 := by
    rw [etaOpenTimeOrient4_field, joinTimeSpatial4_eq_sum]
    simp
  have hdu_pos : 1 < dGProf u := (dGProf_bounds hu).1
  have hdv_pos : 1 < dGProf v := (dGProf_bounds hv).1
  constructor
  · rw [etaOpenMetric4_form_apply, hT, du_vec_ΦCorner hu hv ϑ, etaBilin4_joinTimeSpatial4,
      inner_zero_left]
    linarith
  · rw [etaOpenMetric4_form_apply, hT, L_vec_ΦCorner hu hv ϑ, etaBilin4_joinTimeSpatial4,
      inner_zero_left]
    linarith

/-- Stereographic chart pullback `y ↦ ι ((eChartS2Corner i)⁻¹ y) ∈ ℝ³`. -/
def ξChartCorner (i : Fin 2) (y : Vec2) : Vec3 :=
  iotaS2Corner ((eChartS2Corner i).symm y)

/-- Coordinate tangent vectors `∂_{y^A} ξChartCorner` in `ℝ³`. -/
def VChartCorner (i : Fin 2) (A : Fin 2) (y : Vec2) : Vec3 :=
  fderiv ℝ (ξChartCorner i) y (EuclideanSpace.single A (1 : ℝ))

/-- Chart components `G_{AB}(y) = ⟪∂_{y^A} ξ, ∂_{y^B} ξ⟫` of the unit round sphere metric. -/
def GChartCorner (i : Fin 2) (A B : Fin 2) (y : Vec2) : ℝ :=
  ∑ k : Fin 3, (VChartCorner i A y k) * (VChartCorner i B y k)

lemma GChartCorner_eq_inner (i : Fin 2) (A B : Fin 2) (y : Vec2) :
    GChartCorner i A B y = ⟪VChartCorner i A y, VChartCorner i B y⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [GChartCorner, dotProduct, star_trivial]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma contDiffOn_ξChartCorner (i : Fin 2) :
    ContDiffOn ℝ ∞ (ξChartCorner i) (eChartS2Corner i).target := by
  intro y hy
  exact (contMDiffAt_iff_contDiffAt.mp
    ((contMDiff_iotaS2Corner ((eChartS2Corner i).symm y)).comp y
      (contMDiffAt_symm_of_mem_maximalAtlas
        (eChartS2Corner_mem_maximalAtlas i) hy))).contDiffWithinAt

lemma contDiffOn_VChartCorner (i : Fin 2) (A : Fin 2) :
    ContDiffOn ℝ ∞ (VChartCorner i A) (eChartS2Corner i).target :=
  ((contDiffOn_ξChartCorner i).fderiv_of_isOpen (eChartS2Corner i).open_target
    (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiffOn_const

lemma contDiffOn_GChartCorner (i : Fin 2) (A B : Fin 2) :
    ContDiffOn ℝ ∞ (GChartCorner i A B) (eChartS2Corner i).target := by
  refine ContDiffOn.sum fun k _ => ?_
  have hA : ContDiffOn ℝ ∞ (fun y => VChartCorner i A y k) (eChartS2Corner i).target :=
    (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn (contDiffOn_VChartCorner i A)
  have hB : ContDiffOn ℝ ∞ (fun y => VChartCorner i B y k) (eChartS2Corner i).target :=
    (EuclideanSpace.proj k : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn (contDiffOn_VChartCorner i B)
  exact hA.mul hB

lemma dIotaS2Corner_symm_eq_fderiv (i : Fin 2) {y : Vec2} (hy : y ∈ (eChartS2Corner i).target)
    (w : Vec2) :
    dIotaS2Corner ((eChartS2Corner i).symm y)
      (mfderiv I₂ I₂ (eChartS2Corner i).symm y w) = fderiv ℝ (ξChartCorner i) y w := by
  have hc := mfderiv_comp y
    ((contMDiff_iotaS2Corner ((eChartS2Corner i).symm y)).mdifferentiableAt (by simp))
    ((contMDiffAt_symm_of_mem_maximalAtlas (eChartS2Corner_mem_maximalAtlas i) hy).mdifferentiableAt
      (by simp))
  rw [mfderiv_eq_fderiv] at hc
  exact (DFunLike.congr_fun hc w).symm

lemma fderiv_ξChartCorner_ne_zero (i : Fin 2) {y : Vec2} (hy : y ∈ (eChartS2Corner i).target)
    {w : Vec2} (hw : w ≠ 0) :
    fderiv ℝ (ξChartCorner i) y w ≠ 0 := by
  rw [← dIotaS2Corner_symm_eq_fderiv i hy w]
  intro h0
  have hm0 : mfderiv I₂ I₂ (eChartS2Corner i).symm y w = 0 :=
    injective_dIotaS2Corner ((eChartS2Corner i).symm y) (by simpa using h0)
  have he_atlas := eChartS2Corner_mem_maximalAtlas i
  have hc2 := mfderiv_comp y
    ((contMDiffAt_of_mem_maximalAtlas he_atlas
      ((eChartS2Corner i).map_target hy)).mdifferentiableAt (by simp))
    ((contMDiffAt_symm_of_mem_maximalAtlas he_atlas hy).mdifferentiableAt (by simp))
  have hev2 : ((eChartS2Corner i) ∘ (eChartS2Corner i).symm) =ᶠ[𝓝 y] (fun z : Vec2 => z) := by
    filter_upwards [(eChartS2Corner i).open_target.mem_nhds hy] with y' hy'
    exact (eChartS2Corner i).right_inv hy'
  have hid2 : mfderiv I₂ I₂ ((eChartS2Corner i) ∘ (eChartS2Corner i).symm) y w = w := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ ((eChartS2Corner i) ∘ (eChartS2Corner i).symm) y w = w
    rw [hev2.fderiv_eq, fderiv_fun_id]
    rfl
  have happ := (DFunLike.congr_fun hc2 w).symm.trans hid2
  change mfderiv I₂ I₂ (eChartS2Corner i) ((eChartS2Corner i).symm y)
    (mfderiv I₂ I₂ (eChartS2Corner i).symm y w) = w at happ
  rw [hm0, map_zero] at happ
  exact hw happ.symm

lemma norm_single0_vec2 : ‖(EuclideanSpace.single 0 (1 : ℝ) : Vec2)‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single 0 (1 : ℝ) : Vec2)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  have h1 := congrArg Real.sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at h1
  exact h1

private lemma deriv_ΩSqCorner_u_le {u v : ℝ}
    (hu : u ∈ Set.Ioo (-1 / 2 : ℝ) 0) (hv : v ∈ Set.Ioo (-1 / 2 : ℝ) 0) (ϑ : S2CornerWit) :
    |deriv (fun s => ΩSqCorner s v ϑ) u| ≤ 1 + 2 / Real.sqrt (-u) := by
  have hdv := dGProf_bounds hv
  have hd_Ωu : HasDerivAt (fun s => ΩSqCorner s v ϑ)
      (((1 / 4 : ℝ) * dGProf v) * d2GProf u) u := by
    have heq : (fun s => ΩSqCorner s v ϑ) = fun s => ((1 / 4 : ℝ) * dGProf v) * dGProf s := by
      funext s; unfold ΩSqCorner; ring
    rw [heq]
    exact (hasDerivAt_dGProf hu).const_mul ((1 / 4 : ℝ) * dGProf v)
  rw [hd_Ωu.deriv, abs_mul, abs_of_pos (by linarith [hdv.1] : 0 < (1 / 4 : ℝ) * dGProf v)]
  have hd2 := (d2GProf_bounds hu).2
  have hcoef_lt1 : (1 / 4 : ℝ) * dGProf v ≤ 1 := by linarith [hdv.2]
  have hmul_le := mul_le_mul hcoef_lt1 hd2 (abs_nonneg _) (by norm_num)
  linarith

private lemma deriv_ΩSqCorner_v_le {u v : ℝ}
    (hu : u ∈ Set.Ioo (-1 / 2 : ℝ) 0) (hv : v ∈ Set.Ioo (-1 / 2 : ℝ) 0) (ϑ : S2CornerWit) :
    |deriv (fun s => ΩSqCorner u s ϑ) v| ≤ 1 + 2 / Real.sqrt (-v) := by
  have hdu := dGProf_bounds hu
  have hd_Ωv : HasDerivAt (fun s => ΩSqCorner u s ϑ)
      (((1 / 4 : ℝ) * dGProf u) * d2GProf v) v := by
    have heq : (fun s => ΩSqCorner u s ϑ) = fun s => ((1 / 4 : ℝ) * dGProf u) * dGProf s := by
      funext s; unfold ΩSqCorner; ring
    rw [heq]
    exact (hasDerivAt_dGProf hv).const_mul ((1 / 4 : ℝ) * dGProf u)
  rw [hd_Ωv.deriv, abs_mul, abs_of_pos (by linarith [hdu.1] : 0 < (1 / 4 : ℝ) * dGProf u)]
  have hd2 := (d2GProf_bounds hv).2
  have hcoef_lt1 : (1 / 4 : ℝ) * dGProf u ≤ 1 := by linarith [hdu.2]
  have hmul_le := mul_le_mul hcoef_lt1 hd2 (abs_nonneg _) (by norm_num)
  linarith

private lemma γc_chart_eq (i : Fin 2) (A B : Fin 2) (u' v' : ℝ) {y' : Vec2}
    (hy' : y' ∈ (eChartS2Corner i).target) :
    γScreenCorner u' v' ((eChartS2Corner i).symm y')
      (mfderiv I₂ I₂ (eChartS2Corner i).symm y' (EuclideanSpace.single A (1 : ℝ)))
      (mfderiv I₂ I₂ (eChartS2Corner i).symm y' (EuclideanSpace.single B (1 : ℝ))) =
      (rCor u' v') ^ 2 * GChartCorner i A B y' := by
  change (rCor u' v') ^ 2 *
    ⟪dIotaS2Corner ((eChartS2Corner i).symm y')
       (mfderiv I₂ I₂ (eChartS2Corner i).symm y' (EuclideanSpace.single A (1 : ℝ))),
     dIotaS2Corner ((eChartS2Corner i).symm y')
       (mfderiv I₂ I₂ (eChartS2Corner i).symm y' (EuclideanSpace.single B (1 : ℝ)))⟫ = _
  rw [dIotaS2Corner_symm_eq_fderiv i hy', dIotaS2Corner_symm_eq_fderiv i hy',
    GChartCorner_eq_inner]
  rfl

private lemma deriv_γc_chart_bounds (i : Fin 2) (A B : Fin 2) {u v M_G : ℝ} {y : Vec2}
    (hu : u ∈ Set.Ioo (-1 / 2 : ℝ) 0) (hv : v ∈ Set.Ioo (-1 / 2 : ℝ) 0)
    (hy : y ∈ (eChartS2Corner i).target)
    (hG : |GChartCorner i A B y| ≤ M_G)
    (hfdG : ‖fderiv ℝ (GChartCorner i A B) y‖ ≤ M_G) :
    |deriv (fun s =>
      γScreenCorner s v ((eChartS2Corner i).symm y)
        (mfderiv I₂ I₂ (eChartS2Corner i).symm y (EuclideanSpace.single A (1 : ℝ)))
        (mfderiv I₂ I₂ (eChartS2Corner i).symm y (EuclideanSpace.single B (1 : ℝ)))) u| ≤
      10 * M_G ∧
    ‖fderiv ℝ (fun y' =>
      γScreenCorner u v ((eChartS2Corner i).symm y')
        (mfderiv I₂ I₂ (eChartS2Corner i).symm y' (EuclideanSpace.single A (1 : ℝ)))
        (mfderiv I₂ I₂ (eChartS2Corner i).symm y' (EuclideanSpace.single B (1 : ℝ)))) y‖ ≤
      7 * M_G ∧
    |deriv (fun s =>
      γScreenCorner u s ((eChartS2Corner i).symm y)
        (mfderiv I₂ I₂ (eChartS2Corner i).symm y (EuclideanSpace.single A (1 : ℝ)))
        (mfderiv I₂ I₂ (eChartS2Corner i).symm y (EuclideanSpace.single B (1 : ℝ)))) v| ≤
      10 * M_G := by
  have hdu := dGProf_bounds hu
  have hdv := dGProf_bounds hv
  have hr := rCor_bounds hu hv
  have hr_sq_lt : (rCor u v) ^ 2 ≤ 7 := by nlinarith [hr.1, hr.2]
  refine ⟨?_, ?_, ?_⟩
  · have hfun_u : (fun s =>
        γScreenCorner s v ((eChartS2Corner i).symm y)
          (mfderiv I₂ I₂ (eChartS2Corner i).symm y (EuclideanSpace.single A (1 : ℝ)))
          (mfderiv I₂ I₂ (eChartS2Corner i).symm y (EuclideanSpace.single B (1 : ℝ)))) =
        fun s => (rCor s v) ^ 2 * GChartCorner i A B y :=
      funext fun s => γc_chart_eq i A B s v hy
    rw [hfun_u]
    have hdr : HasDerivAt (fun s => rCor s v) (-dGProf u / 2) u := by
      unfold rCor
      have h1 := ((hasDerivAt_GProf hu).const_sub (GProf v)).div_const (2 : ℝ)
      simpa [neg_div] using h1.const_add (2 : ℝ)
    have hdsq : HasDerivAt (fun s => (rCor s v) ^ 2 * GChartCorner i A B y)
        (-(rCor u v * dGProf u * GChartCorner i A B y)) u :=
      ((hdr.pow 2).mul_const (GChartCorner i A B y)).congr_deriv (by ring)
    rw [hdsq.deriv, abs_neg, abs_mul, abs_mul,
      abs_of_pos (by linarith [hr.1] : 0 < rCor u v),
      abs_of_pos (by linarith [hdu.1] : 0 < dGProf u)]
    have hprod_le : rCor u v * dGProf u ≤ 10 := by nlinarith [hr.1, hr.2, hdu.1, hdu.2]
    exact mul_le_mul hprod_le hG (abs_nonneg _) (by norm_num)
  · have hev_y : (fun y' =>
        γScreenCorner u v ((eChartS2Corner i).symm y')
          (mfderiv I₂ I₂ (eChartS2Corner i).symm y' (EuclideanSpace.single A (1 : ℝ)))
          (mfderiv I₂ I₂ (eChartS2Corner i).symm y' (EuclideanSpace.single B (1 : ℝ)))) =ᶠ[𝓝 y]
        fun y' => (rCor u v) ^ 2 * GChartCorner i A B y' := by
      filter_upwards [(eChartS2Corner i).open_target.mem_nhds hy] with y' hy'
      exact γc_chart_eq i A B u v hy'
    rw [hev_y.fderiv_eq]
    have hdiff : DifferentiableAt ℝ (GChartCorner i A B) y :=
      ((contDiffOn_GChartCorner i A B).contDiffAt
        ((eChartS2Corner i).open_target.mem_nhds hy)).differentiableAt
        (by decide : (∞ : ℕ∞ω) ≠ 0)
    have hfd_mul : fderiv ℝ (fun y' => (rCor u v) ^ 2 * GChartCorner i A B y') y =
        (rCor u v) ^ 2 • fderiv ℝ (GChartCorner i A B) y :=
      (hdiff.hasFDerivAt.const_mul ((rCor u v) ^ 2)).fderiv
    rw [hfd_mul, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul hr_sq_lt hfdG (norm_nonneg _) (by norm_num)
  · have hfun_v : (fun s =>
        γScreenCorner u s ((eChartS2Corner i).symm y)
          (mfderiv I₂ I₂ (eChartS2Corner i).symm y (EuclideanSpace.single A (1 : ℝ)))
          (mfderiv I₂ I₂ (eChartS2Corner i).symm y (EuclideanSpace.single B (1 : ℝ)))) =
        fun s => (rCor u s) ^ 2 * GChartCorner i A B y :=
      funext fun s => γc_chart_eq i A B u s hy
    rw [hfun_v]
    have hdr : HasDerivAt (fun s => rCor u s) (dGProf v / 2) v := by
      unfold rCor
      have h1 := ((hasDerivAt_GProf hv).sub_const (GProf u)).div_const (2 : ℝ)
      simpa using h1.const_add (2 : ℝ)
    have hdsq : HasDerivAt (fun s => (rCor u s) ^ 2 * GChartCorner i A B y)
        (rCor u v * dGProf v * GChartCorner i A B y) v :=
      ((hdr.pow 2).mul_const (GChartCorner i A B y)).congr_deriv (by ring)
    rw [hdsq.deriv, abs_mul, abs_mul,
      abs_of_pos (by linarith [hr.1] : 0 < rCor u v),
      abs_of_pos (by linarith [hdv.1] : 0 < dGProf v)]
    have hprod_le : rCor u v * dGProf v ≤ 10 := by nlinarith [hr.1, hr.2, hdv.1, hdv.2]
    exact mul_le_mul hprod_le hG (abs_nonneg _) (by norm_num)

lemma hcorner_regularity_corner :
    ∀ (i : Fin 2) (v₁ u₁ : ℝ) (K_ang : Set Vec2),
      -(1 / 2 : ℝ) < v₁ → v₁ < 0 → -1 / 2 < u₁ → u₁ < 0 →
      IsCompact K_ang → K_ang.Nonempty → K_ang ⊆ (eChartS2Corner i).target →
      ∃ (c_0 c_γ C_H : ℝ) (h_u h_corner : ℝ → ℝ),
        0 < c_0 ∧ c_0 ≤ C_H ∧ 0 < c_γ ∧ c_γ ≤ C_H ∧
        ContinuousOn h_u (Set.Ioo u₁ 0) ∧
        IntegrableOn h_u (Set.Ioo u₁ 0) volume ∧
        (∀ u ∈ Set.Ioo u₁ 0, 1 ≤ h_u u) ∧
        ContinuousOn h_corner (Set.Ioo v₁ 0) ∧
        IntegrableOn h_corner (Set.Ioo v₁ 0) volume ∧
        (∀ v ∈ Set.Ioo v₁ 0, 1 ≤ h_corner v) ∧
        (∀ u ∈ Set.Ioo u₁ 0, ∀ v ∈ Set.Ioo v₁ 0, ∀ y ∈ K_ang,
          let ϑ := (eChartS2Corner i).symm y
          let dsymm := mfderiv I₂ I₂ (eChartS2Corner i).symm y
          let bv_c : ℝ → ℝ → Vec2 → Vec2 := fun u' v' y' =>
            mfderiv I₂ I₂ (eChartS2Corner i) ((eChartS2Corner i).symm y')
              (bvCorner u' v' ((eChartS2Corner i).symm y'))
          let Ω_c : ℝ → ℝ → Vec2 → ℝ := fun u' v' y' => ΩSqCorner u' v' ((eChartS2Corner i).symm y')
          let γ_c : Fin 2 → Fin 2 → ℝ → ℝ → Vec2 → ℝ := fun (A B : Fin 2) u' v' y' =>
            let dsymm' := mfderiv I₂ I₂ (eChartS2Corner i).symm y'
            γScreenCorner u' v' ((eChartS2Corner i).symm y')
              (dsymm' (EuclideanSpace.single A (1 : ℝ)))
              (dsymm' (EuclideanSpace.single B (1 : ℝ)))
          c_0 ≤ ΩSqCorner u v ϑ ∧ ΩSqCorner u v ϑ ≤ C_H ∧
          (∀ w : Vec2,
            c_γ * ‖w‖ ^ 2 ≤ γScreenCorner u v ϑ (dsymm w) (dsymm w) ∧
            γScreenCorner u v ϑ (dsymm w) (dsymm w) ≤ C_H * ‖w‖ ^ 2) ∧
          ‖bv_c u v y‖ ≤ C_H ∧
          ‖deriv (fun s => bv_c s v y) u‖ ≤ C_H ∧
          ‖fderiv ℝ (fun y' => bv_c u v y') y‖ ≤ C_H ∧
          |deriv (fun s => Ω_c s v y) u| ≤ h_u u ∧
          ‖fderiv ℝ (fun y' => Ω_c u v y') y‖ ≤ C_H ∧
          (∀ A B : Fin 2,
            |deriv (fun s => γ_c A B s v y) u| ≤ h_u u ∧
            ‖fderiv ℝ (fun y' => γ_c A B u v y') y‖ ≤ C_H) ∧
          |deriv (fun s => Ω_c u s y) v| ≤ h_corner v ∧
          (∀ A B : Fin 2, |deriv (fun s => γ_c A B u s y) v| ≤ h_corner v)) := by
  intro i v₁ u₁ K_ang hv₁_gt hv₁_lt hu₁_gt hu₁_lt hK_cpt hK_ne hK_sub
  let S1 : Set Vec2 := Metric.sphere (0 : Vec2) 1
  have hS1_cpt : IsCompact S1 := isCompact_sphere (0 : Vec2) 1
  have hS1_ne : S1.Nonempty := ⟨EuclideanSpace.single 0 (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm, norm_single0_vec2]⟩
  let KS : Set (Vec2 × Vec2) := K_ang ×ˢ S1
  have hKS_cpt : IsCompact KS := hK_cpt.prod hS1_cpt
  have hKS_ne : KS.Nonempty := hK_ne.prod hS1_ne
  let Q : Vec2 × Vec2 → ℝ := fun p => ‖fderiv ℝ (ξChartCorner i) p.1 p.2‖ ^ 2
  have hfd_ξ_cont : ContinuousOn (fderiv ℝ (ξChartCorner i)) (eChartS2Corner i).target :=
    ((contDiffOn_ξChartCorner i).fderiv_of_isOpen (eChartS2Corner i).open_target
      (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))).continuousOn
  have hQ_cont : ContinuousOn Q KS := by
    have happ : ContinuousOn (fun p : Vec2 × Vec2 => fderiv ℝ (ξChartCorner i) p.1 p.2) KS :=
      ContinuousOn.clm_apply (hfd_ξ_cont.comp continuous_fst.continuousOn
        fun p hp => hK_sub hp.1) continuous_snd.continuousOn
    exact happ.norm.pow 2
  obtain ⟨p_min, hp_min_mem, hp_min⟩ := hKS_cpt.exists_isMinOn hKS_ne hQ_cont
  obtain ⟨p_max, _, hp_max⟩ := hKS_cpt.exists_isMaxOn hKS_ne hQ_cont
  let m_ang : ℝ := Q p_min
  let M_ang : ℝ := Q p_max
  have hm_ang_pos : 0 < m_ang := by
    have hw_ne : p_min.2 ≠ 0 := by
      intro h0
      have h1 : ‖p_min.2‖ = 1 := mem_sphere_zero_iff_norm.mp hp_min_mem.2
      rw [h0, norm_zero] at h1; norm_num at h1
    exact sq_pos_of_pos (norm_pos_iff.mpr
      (fderiv_ξChartCorner_ne_zero i (hK_sub hp_min_mem.1) hw_ne))
  let B_vec : Vec2 → Vec2 := fun y' =>
    mfderiv I₂ I₂ (eChartS2Corner i) ((eChartS2Corner i).symm y')
      (rotFlowVec ((eChartS2Corner i).symm y'))
  have hB_cd : ContDiffOn ℝ ∞ B_vec (eChartS2Corner i).target :=
    contDiffOn_chart_rotFlowVec (eChartS2Corner i) (eChartS2Corner_mem_maximalAtlas i)
  have hB_fd_cd : ContDiffOn ℝ ∞ (fderiv ℝ B_vec) (eChartS2Corner i).target :=
    hB_cd.fderiv_of_isOpen (eChartS2Corner i).open_target (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))
  have hB_sum_cont : ContinuousOn (fun y' => ‖B_vec y'‖ + ‖fderiv ℝ B_vec y'‖) K_ang :=
    (hB_cd.continuousOn.mono hK_sub).norm.add (hB_fd_cd.continuousOn.mono hK_sub).norm
  obtain ⟨y_B, _, hy_B_max⟩ := hK_cpt.exists_isMaxOn hK_ne hB_sum_cont
  let M_bv : ℝ := ‖B_vec y_B‖ + ‖fderiv ℝ B_vec y_B‖
  let gTerm : Fin 2 → Fin 2 → Vec2 → ℝ := fun A B y' =>
    |GChartCorner i A B y'| + ‖fderiv ℝ (GChartCorner i A B) y'‖
  let G_tot : Vec2 → ℝ := fun y' => (gTerm 0 0 y' + gTerm 0 1 y') + (gTerm 1 0 y' + gTerm 1 1 y')
  have hgTerm_cont : ∀ A B : Fin 2, ContinuousOn (gTerm A B) K_ang := fun A B => by
    have hcd := contDiffOn_GChartCorner i A B
    have hfd := hcd.fderiv_of_isOpen (eChartS2Corner i).open_target
      (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))
    exact (hcd.continuousOn.mono hK_sub).abs.add (hfd.continuousOn.mono hK_sub).norm
  have hG_tot_cont : ContinuousOn G_tot K_ang :=
    ((hgTerm_cont 0 0).add (hgTerm_cont 0 1)).add ((hgTerm_cont 1 0).add (hgTerm_cont 1 1))
  obtain ⟨y_G, _, hy_G_max⟩ := hK_cpt.exists_isMaxOn hK_ne hG_tot_cont
  let M_G : ℝ := max 1 (G_tot y_G)
  have hMG_pos : 0 < M_G := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c_0 : ℝ := 1 / 4
  let c_γ : ℝ := (9 / 4 : ℝ) * m_ang
  let C_H : ℝ := max 4 (max c_γ (max (7 * M_ang) (max M_bv (10 * M_G))))
  have hc0_pos : 0 < c_0 := by dsimp [c_0]; norm_num
  have hcγ_pos : 0 < c_γ := mul_pos (by norm_num) hm_ang_pos
  have h4_le_CH : (4 : ℝ) ≤ C_H := le_max_left _ _
  have h1_le_CH : (1 : ℝ) ≤ C_H := le_trans (by norm_num) h4_le_CH
  have hc0_le_CH : c_0 ≤ C_H := le_trans (by change (1 / 4 : ℝ) ≤ 4; norm_num) h4_le_CH
  have hcγ_le_CH : c_γ ≤ C_H := (le_max_left _ _).trans (le_max_right _ _)
  have h7M_le_CH : 7 * M_ang ≤ C_H :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hMbv_le_CH : M_bv ≤ C_H :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have h10MG_le_CH : 10 * M_G ≤ C_H :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)
  have h7MG_le_10MG : 7 * M_G ≤ 10 * M_G := by linarith only [hMG_pos]
  let h_u : ℝ → ℝ := fun u => C_H + 2 / Real.sqrt (-u)
  let h_corner : ℝ → ℝ := fun v => C_H + 2 / Real.sqrt (-v)
  have h_env_cont : ∀ s₁ : ℝ, ContinuousOn (fun s : ℝ => C_H + 2 / Real.sqrt (-s))
      (Set.Ioo s₁ 0) := by
    intro s₁ s hs
    have hs_lt : s < 0 := hs.2
    have hrt_ne : Real.sqrt (-s) ≠ 0 := (Real.sqrt_pos.mpr (by linarith only [hs_lt])).ne'
    exact (continuousAt_const.add
      (continuousAt_const.div (Real.continuous_sqrt.continuousAt.comp continuousAt_neg)
        hrt_ne)).continuousWithinAt
  refine ⟨c_0, c_γ, C_H, h_u, h_corner, hc0_pos, hc0_le_CH, hcγ_pos, hcγ_le_CH,
    h_env_cont u₁, integrableOn_cornerEnvelope hu₁_lt C_H, ?_,
    h_env_cont v₁, integrableOn_cornerEnvelope hv₁_lt C_H, ?_, ?_⟩
  · intro u _
    have hpos : 0 ≤ 2 / Real.sqrt (-u) := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    exact le_trans h1_le_CH (le_add_of_nonneg_right hpos)
  · intro v _
    have hpos : 0 ≤ 2 / Real.sqrt (-v) := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    exact le_trans h1_le_CH (le_add_of_nonneg_right hpos)
  · intro u hu v hv y hy
    have hu_ioo : u ∈ Set.Ioo (-1 / 2 : ℝ) 0 := ⟨lt_trans hu₁_gt hu.1, hu.2⟩
    have hv_ioo : v ∈ Set.Ioo (-1 / 2 : ℝ) 0 :=
      ⟨lt_trans (by linarith only [hv₁_gt]) hv.1, hv.2⟩
    have hdu := dGProf_bounds hu_ioo
    have hdv := dGProf_bounds hv_ioo
    have hr := rCor_bounds hu_ioo hv_ioo
    have hr_sq_gt : (9 / 4 : ℝ) < (rCor u v) ^ 2 := by nlinarith only [hr.1]
    have hr_sq_lt : (rCor u v) ^ 2 < 7 := by nlinarith only [hr.1, hr.2]
    have hy_tgt : y ∈ (eChartS2Corner i).target := hK_sub hy
    have hB_bound : ‖B_vec y‖ + ‖fderiv ℝ B_vec y‖ ≤ M_bv := hy_B_max hy
    have hgTerm_nonneg : ∀ A B : Fin 2, 0 ≤ gTerm A B y := fun A B =>
      add_nonneg (abs_nonneg _) (norm_nonneg _)
    have hG_bound : ∀ A B : Fin 2, gTerm A B y ≤ M_G := by
      intro A B
      have hterm_le : gTerm A B y ≤ G_tot y := by
        have h00 := hgTerm_nonneg 0 0
        have h01 := hgTerm_nonneg 0 1
        have h10 := hgTerm_nonneg 1 0
        have h11 := hgTerm_nonneg 1 1
        have hA : A = 0 ∨ A = 1 := by fin_cases A <;> simp
        have hB : B = 0 ∨ B = 1 := by fin_cases B <;> simp
        change gTerm A B y ≤ (gTerm 0 0 y + gTerm 0 1 y) + (gTerm 1 0 y + gTerm 1 1 y)
        rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
          linarith only [h00, h01, h10, h11]
      exact hterm_le.trans ((hy_G_max hy).trans (le_max_right _ _))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (1 / 4 : ℝ) ≤ ΩSqCorner u v ((eChartS2Corner i).symm y)
      unfold ΩSqCorner
      have hdu1 := hdu.1; have hdv1 := hdv.1
      nlinarith only [hdu1, hdv1]
    · unfold ΩSqCorner
      have hdu1 := hdu.1; have hdu2 := hdu.2; have hdv1 := hdv.1; have hdv2 := hdv.2
      nlinarith only [hdu1, hdu2, hdv1, hdv2, h4_le_CH]
    · intro w
      have hγ_eq : γScreenCorner u v ((eChartS2Corner i).symm y)
          (mfderiv I₂ I₂ (eChartS2Corner i).symm y w)
          (mfderiv I₂ I₂ (eChartS2Corner i).symm y w) =
          (rCor u v) ^ 2 * ‖fderiv ℝ (ξChartCorner i) y w‖ ^ 2 := by
        change (rCor u v) ^ 2 *
          ⟪dIotaS2Corner ((eChartS2Corner i).symm y) (mfderiv I₂ I₂ (eChartS2Corner i).symm y w),
           dIotaS2Corner ((eChartS2Corner i).symm y) (mfderiv I₂ I₂ (eChartS2Corner i).symm y w)⟫ = _
        rw [dIotaS2Corner_symm_eq_fderiv i hy_tgt w, real_inner_self_eq_norm_sq]
      rw [hγ_eq]
      by_cases hw : w = 0
      · subst hw; simp
      · have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
        let uw : Vec2 := ‖w‖⁻¹ • w
        have huw_S1 : uw ∈ S1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hnw_pos.le), inv_mul_cancel₀ hnw_pos.ne']
        have hmin_uw : m_ang ≤ Q (y, uw) := hp_min ⟨hy, huw_S1⟩
        have hmax_uw : Q (y, uw) ≤ M_ang := hp_max ⟨hy, huw_S1⟩
        have hQ_scale : ‖fderiv ℝ (ξChartCorner i) y w‖ ^ 2 = Q (y, uw) * ‖w‖ ^ 2 := by
          have hw_eq : w = ‖w‖ • uw := (smul_inv_smul₀ hnw_pos.ne' w).symm
          conv_lhs => rw [hw_eq]
          rw [map_smul, norm_smul, Real.norm_of_nonneg hnw_pos.le]
          change (‖w‖ * ‖fderiv ℝ (ξChartCorner i) y uw‖) ^ 2 =
            ‖fderiv ℝ (ξChartCorner i) y uw‖ ^ 2 * ‖w‖ ^ 2
          ring
        rw [hQ_scale]
        have hws : 0 ≤ ‖w‖ ^ 2 := sq_nonneg ‖w‖
        constructor
        · have h1 : c_γ ≤ (rCor u v) ^ 2 * Q (y, uw) := by
            change (9 / 4 : ℝ) * m_ang ≤ (rCor u v) ^ 2 * Q (y, uw)
            nlinarith only [hr_sq_gt, hm_ang_pos, hmin_uw]
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 hws
        · have h1 : (rCor u v) ^ 2 * Q (y, uw) ≤ C_H := by
            have hQ_nn : 0 ≤ Q (y, uw) := sq_nonneg _
            have : (rCor u v) ^ 2 * Q (y, uw) ≤ 7 * M_ang := by
              nlinarith only [hr_sq_lt, hr_sq_gt, hmax_uw, hQ_nn]
            exact this.trans h7M_le_CH
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 hws
    · exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) (hB_bound.trans hMbv_le_CH)
    · change ‖deriv (fun _ : ℝ => B_vec y) u‖ ≤ C_H
      rw [deriv_const, norm_zero]
      exact le_trans zero_le_one h1_le_CH
    · exact le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hB_bound.trans hMbv_le_CH)
    · exact (deriv_ΩSqCorner_u_le hu_ioo hv_ioo ((eChartS2Corner i).symm y)).trans
        (add_le_add h1_le_CH (le_refl _))
    · change ‖fderiv ℝ (fun _ : Vec2 => (1 / 4 : ℝ) * dGProf u * dGProf v) y‖ ≤ C_H
      rw [fderiv_const_apply, norm_zero]
      exact le_trans zero_le_one h1_le_CH
    · intro A B
      have hGAB : |GChartCorner i A B y| + ‖fderiv ℝ (GChartCorner i A B) y‖ ≤ M_G := hG_bound A B
      have hG_le : |GChartCorner i A B y| ≤ M_G :=
        le_trans (le_add_of_nonneg_right (norm_nonneg _)) hGAB
      have hfd_le : ‖fderiv ℝ (GChartCorner i A B) y‖ ≤ M_G :=
        le_trans (le_add_of_nonneg_left (abs_nonneg _)) hGAB
      obtain ⟨hdu_γ, hfd_γ, _⟩ := deriv_γc_chart_bounds i A B hu_ioo hv_ioo hy_tgt hG_le hfd_le
      have hpos_rt : 0 ≤ 2 / Real.sqrt (-u) := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
      exact ⟨hdu_γ.trans (h10MG_le_CH.trans (le_add_of_nonneg_right hpos_rt)),
        hfd_γ.trans (h7MG_le_10MG.trans h10MG_le_CH)⟩
    · exact (deriv_ΩSqCorner_v_le hu_ioo hv_ioo ((eChartS2Corner i).symm y)).trans
        (add_le_add h1_le_CH (le_refl _))
    · intro A B
      have hGAB : |GChartCorner i A B y| + ‖fderiv ℝ (GChartCorner i A B) y‖ ≤ M_G := hG_bound A B
      have hG_le : |GChartCorner i A B y| ≤ M_G :=
        le_trans (le_add_of_nonneg_right (norm_nonneg _)) hGAB
      have hfd_le : ‖fderiv ℝ (GChartCorner i A B) y‖ ≤ M_G :=
        le_trans (le_add_of_nonneg_left (abs_nonneg _)) hGAB
      obtain ⟨_, _, hdv_γ⟩ := deriv_γc_chart_bounds i A B hu_ioo hv_ioo hy_tgt hG_le hfd_le
      have hpos_rt : 0 ≤ 2 / Real.sqrt (-v) := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
      exact hdv_γ.trans (h10MG_le_CH.trans (le_add_of_nonneg_right hpos_rt))

private lemma cornerUVDom_eq :
    ({uv : Vec2 | uv 0 ∈ Set.Ioo (-1 / 2 : ℝ) 0 ∧ uv 1 ∈ Set.Ioo (-(1 / 2 : ℝ)) 0} ×ˢ
      (Set.univ : Set S2CornerWit)) = cornerUVDom ×ˢ Set.univ := by
  rw [show (-(1 / 2 : ℝ)) = -1 / 2 by ring]; rfl

private lemma ioo_neg_half_eq : Set.Ioo (-(1 / 2 : ℝ)) 0 = Set.Ioo (-1 / 2 : ℝ) 0 := by
  rw [show (-(1 / 2 : ℝ)) = -1 / 2 by ring]

/-- The complete `PositiveAreaDoubleNullCorner4` structure on `(U_cor, etaOpenMetric4 U_cor,
etaOpenTimeOrient4 U_cor)` over `S2CornerWit`. -/
def cornerStructureWit :
    PositiveAreaDoubleNullCorner4 (etaOpenMetric4 U_cor) (etaOpenTimeOrient4 U_cor)
      S2CornerWit where
  u_min := -1 / 2
  u_f := 0
  δ₀ := 1 / 2
  hu_lt := by norm_num
  hδ₀_pos := by norm_num
  collarSet := Set.univ
  hcollar_open := isOpen_univ
  Φ := ΦCorner
  u_coord := uCoordCorner
  v_coord := vCoordCorner
  ϑ_coord := ϑCoordCorner
  hΦ_smooth := by rw [cornerUVDom_eq]; exact hΦ_smooth_corner
  hu_smooth := contMDiff_uCoordCorner.contMDiffOn
  hv_smooth := contMDiff_vCoordCorner.contMDiffOn
  hϑ_smooth := contMDiff_ϑCoordCorner.contMDiffOn
  hΦ_mem := fun _ _ _ _ _ => mem_univ _
  hΦ_left_inv := by rw [ioo_neg_half_eq]; exact hΦ_left_inv_corner
  hΦ_right_inv := by rw [ioo_neg_half_eq]; exact hΦ_right_inv_corner
  Ω_sq := ΩSqCorner
  b_v := bvCorner
  γ_screen := γScreenCorner
  hΩ_pos := by rw [ioo_neg_half_eq]; exact hΩ_pos_corner
  hΩ_smooth := by rw [cornerUVDom_eq]; exact hΩ_smooth_corner
  hb_v_smooth := by rw [cornerUVDom_eq]; exact hb_v_smooth_corner
  hγ_symm := hγ_symm_corner
  hγ_pos := by rw [ioo_neg_half_eq]; exact hγ_pos_corner
  hγ_smooth := by rw [cornerUVDom_eq]; exact hγ_smooth_corner
  hmetric := by rw [ioo_neg_half_eq]; exact hmetric_corner
  hfuture_null := by rw [ioo_neg_half_eq]; exact hfuture_null_corner
  k_charts := 2
  e_chart := eChartS2Corner
  he_atlas := eChartS2Corner_mem_maximalAtlas
  he_cover := eChartS2Corner_cover
  hcorner_regularity := hcorner_regularity_corner

/-! ## Section 4: Future Corner Boundary Point `pCornerExt4` and Theorem 4b-i -/

/-- Corner future boundary point `(0, 0, 0, 2) ∈ Vec4 \ U_cor`. -/
def pCornerExt4 : Vec4 := (2 : ℝ) • basisVec4 3

/-- Smooth ambient future-timelike curve `s ↦ ((s - 1) / 2, 0, 0, 2)` hitting `pCornerExt4`
at `s = 1`. -/
def γExtCorner (s : ℝ) : Vec4 :=
  ((s - 1) / 2) • basisVec4 0 + (2 : ℝ) • basisVec4 3

lemma spatialProj4_γExtCorner (s : ℝ) :
    spatialProj4 (γExtCorner s) = (2 : ℝ) • (EuclideanSpace.single 2 (1 : ℝ) : Vec3) := by
  ext i; fin_cases i <;> simp [γExtCorner, spatialProj4, basisVec4]

lemma norm_spatialProj4_γExtCorner (s : ℝ) : ‖spatialProj4 (γExtCorner s)‖ = 2 := by
  rw [spatialProj4_γExtCorner, norm_smul, norm_single2_vec3]
  norm_num

lemma γExtCorner_zero_coord (s : ℝ) : (γExtCorner s) 0 = (s - 1) / 2 := by
  simp [γExtCorner, basisVec4]

lemma γExtCorner_mem_U_cor {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    γExtCorner s ∈ U_cor_set := by
  change (γExtCorner s) 0 - ‖spatialProj4 (γExtCorner s)‖ ∈ Set.Ioo (-3 : ℝ) (-2) ∧
    (γExtCorner s) 0 + ‖spatialProj4 (γExtCorner s)‖ ∈ Set.Ioo (1 : ℝ) 2
  rw [γExtCorner_zero_coord, norm_spatialProj4_γExtCorner]
  exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩,
    ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

lemma pCornerExt4_mem_futureBoundary :
    pCornerExt4 ∈ futureBoundary4 (etaOpenMetric4 U_cor) (etaOpenTimeOrient4 U_cor)
      etaExt4 (Subtype.val : U_cor → Vec4) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    have h0 : pCornerExt4 0 = 0 := by simp [pCornerExt4, basisVec4]
    have hsp : spatialProj4 pCornerExt4 = (2 : ℝ) • (EuclideanSpace.single 2 (1 : ℝ) : Vec3) := by
      ext i; fin_cases i <;> simp [pCornerExt4, spatialProj4, basisVec4]
    have hnorm : ‖spatialProj4 pCornerExt4‖ = 2 := by
      rw [hsp, norm_smul, norm_single2_vec3]; norm_num
    have hv := q.2.2.2
    change q.1 0 + ‖spatialProj4 q.1‖ < 2 at hv
    rw [hq, h0, hnorm] at hv
    linarith
  · have hγ_cd : ContDiff ℝ ∞ γExtCorner :=
      ((((contDiff_id.sub contDiff_const).div_const 2).smul contDiff_const).add contDiff_const)
    have hγ_vel : ∀ s : ℝ,
        (curveVelocity (I := I₄) γExtCorner s : Vec4) = (1 / 2 : ℝ) • basisVec4 0 := by
      intro s
      have hd : HasDerivAt γExtCorner ((1 / 2 : ℝ) • basisVec4 0) s := by
        have h1 : HasDerivAt (fun r : ℝ => (r - 1) / 2) (1 / 2) s := by
          simpa using ((hasDerivAt_id s).sub_const (1 : ℝ)).div_const (2 : ℝ)
        exact (h1.smul_const (basisVec4 0)).add_const ((2 : ℝ) • basisVec4 3)
      dsimp [curveVelocity]
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ γExtCorner s (1 : ℝ) = (1 / 2 : ℝ) • basisVec4 0
      rw [hd.hasFDerivAt.fderiv]
      simp
    refine ⟨γExtCorner, hγ_cd.contMDiff, ?_, ?_, ?_⟩
    · simp [γExtCorner, pCornerExt4]
    · intro s _
      rw [etaExt4_form_apply, hγ_vel s]
      simp [map_smul, etaBilin4_basis]
    · intro s hs
      let q_s : U_cor := ⟨γExtCorner s, γExtCorner_mem_U_cor hs⟩
      refine ⟨q_s, rfl, ?_⟩
      have hid : mfderiv I₄ I₄ (Subtype.val : U_cor → Vec4) q_s =
          ContinuousLinearMap.id ℝ Vec4 :=
        mfderiv_extChartAt_self (I := I₄) (x := q_s)
      rw [hid, etaExt4_form_apply, etaOpenTimeOrient4_field, hγ_vel s]
      change etaBilin4 (basisVec4 0) ((1 / 2 : ℝ) • basisVec4 0) < 0
      simp [map_smul, etaBilin4_basis]

/-- Curve `γ_c : ℝ → U_cor` approaching the double-null corner `(u_f, 0) = (0, 0)` as `s ↑ 1⁻`. -/
def γCornerCurve (s : ℝ) : U_cor :=
  if h : s ∈ Set.Ico (0 : ℝ) 1 then ⟨γExtCorner s, γExtCorner_mem_U_cor h⟩ else cornerBasePoint4

lemma continuousAt_GInv_zero : ContinuousAt GInv 0 := by
  unfold GInv
  refine continuousAt_id.div ?_ (by simp)
  exact continuousAt_const.add (Real.continuous_sqrt.continuousAt.comp continuousAt_neg)

/-- **Witness 4b-i**: Global (`P.collarSet = Set.univ`) positive-area double-null corner structure
`P` with nonzero azimuthal shift `b_v ≠ 0`, two-sided unbounded lapse derivatives
`∂_u Ω² → -∞` and `∂_v Ω² → -∞`, proper `C⁰ ∩ W^{1,1}_loc` (in fact smooth flat Minkowski)
extension `(Vec4, etaExt4, Subtype.val)`, and corner future boundary point
`pCornerExt4 ∈ futureBoundary4` approached along `(u, v) → (P.u_f, 0)`. -/
theorem exists_positiveArea_corner_witness :
    ∃ (M : Type) (tsM : TopologicalSpace M),
      letI : TopologicalSpace M := tsM
      ∃ (_ : T2Space M) (csM : ChartedSpace Vec4 M),
        letI : ChartedSpace Vec4 M := csM
        ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M)
          (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
          (S2 : Type) (tsS : TopologicalSpace S2),
          letI : TopologicalSpace S2 := tsS
          ∃ (_ : T2Space S2) (_ : SecondCountableTopology S2)
            (_ : ConnectedSpace S2) (_ : CompactSpace S2)
            (csS : ChartedSpace Vec2 S2),
            letI : ChartedSpace Vec2 S2 := csS
            ∃ (_ : IsManifold 𝓘(ℝ, Vec2) ∞ S2) (msS : MeasurableSpace S2),
              letI : MeasurableSpace S2 := msS
              ∃ (_ : BorelSpace S2)
                (P : PositiveAreaDoubleNullCorner4 g T S2)
                (ϑ₀ : S2)
                (M_ext : Type) (tsE : TopologicalSpace M_ext),
                letI : TopologicalSpace M_ext := tsE
                ∃ (_ : T2Space M_ext) (csE : ChartedSpace Vec4 M_ext),
                  letI : ChartedSpace Vec4 M_ext := csE
                  ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M_ext) (_ : ConnectedSpace M_ext)
                    (g_ext : ContinuousLorentzianMetric4 M_ext) (ι : M → M_ext)
                    (p_corner : M_ext) (γ_c : ℝ → M),
                    P.collarSet = Set.univ ∧
                    IsGloballyHyperbolicSpacetime4 g T ∧
                    (∃ u ∈ Set.Ioo P.u_min P.u_f, ∃ v ∈ Set.Ioo (-P.δ₀) 0, ∃ ϑ : S2,
                      P.b_v u v ϑ ≠ 0) ∧
                    Tendsto (fun u => deriv (fun s => P.Ω_sq s (-P.δ₀ / 2) ϑ₀) u)
                      (nhdsWithin P.u_f (Set.Iio P.u_f)) atBot ∧
                    Tendsto (fun v => deriv (fun s => P.Ω_sq ((P.u_min + P.u_f) / 2) s ϑ₀) v)
                      (nhdsWithin 0 (Set.Iio 0)) atBot ∧
                    IsProperC0W1pLocExtension4 (1 : ℝ≥0∞) g g_ext ι ∧
                    p_corner ∈ futureBoundary4 g T g_ext ι ∧
                    (∀ s ∈ Set.Ico (0 : ℝ) 1, γ_c s ∈ P.collarSet) ∧
                    Tendsto (ι ∘ γ_c) (nhdsWithin 1 (Set.Iio 1)) (nhds p_corner) ∧
                    Tendsto (P.u_coord ∘ γ_c) (nhdsWithin 1 (Set.Iio 1)) (nhds P.u_f) ∧
                    Tendsto (P.v_coord ∘ γ_c) (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  refine ⟨U_cor, inferInstance, inferInstance, inferInstance, inferInstance,
    etaOpenMetric4 U_cor, etaOpenTimeOrient4 U_cor,
    S2CornerWit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    cornerStructureWit, northPoleS2Corner,
    Vec4, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    etaExt4, Subtype.val, pCornerExt4, γCornerCurve,
    rfl,
    isGloballyHyperbolic_etaOpenMetric4 U_cor U_cor_causallyConvex,
    ?_, ?_, ?_,
    isProperC0W1pLocExtension4_etaOpenMetric4 U_cor U_cor_ne_univ 1,
    pCornerExt4_mem_futureBoundary,
    fun _ _ => mem_univ _,
    ?_, ?_, ?_⟩
  · refine ⟨-1 / 4, ⟨by norm_num [cornerStructureWit], by norm_num [cornerStructureWit]⟩,
      -1 / 4, ⟨by norm_num [cornerStructureWit], by norm_num [cornerStructureWit]⟩,
      equatorS2Corner, rotFlowVec_equator_ne_zero⟩
  · change Tendsto (fun u => deriv (fun s => ΩSqCorner s (-(1 / 2 : ℝ) / 2) northPoleS2Corner) u)
      (𝓝[<] (0 : ℝ)) atBot
    have hc_pos : 0 < (1 / 4 : ℝ) * dGProf (-1 / 4) := by
      have hd := (dGProf_bounds (s := -1 / 4) ⟨by norm_num, by norm_num⟩).1
      linarith
    refine (tendsto_const_mul_d2GProf_atBot hc_pos).congr' ?_
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)]
      with u hu_ball hu_neg
    have hu_ioo : u ∈ Set.Ioo (-1 / 2 : ℝ) 0 := ⟨hu_ball.1, hu_neg⟩
    have heq : (fun s => ΩSqCorner s (-(1 / 2 : ℝ) / 2) northPoleS2Corner) =
        fun s => ((1 / 4 : ℝ) * dGProf (-1 / 4)) * dGProf s := by
      funext s; unfold ΩSqCorner
      rw [show (-(1 / 2 : ℝ) / 2) = -1 / 4 by norm_num]; ring
    rw [heq]
    exact ((hasDerivAt_dGProf hu_ioo).const_mul ((1 / 4 : ℝ) * dGProf (-1 / 4))).deriv.symm
  · change Tendsto
      (fun v => deriv (fun s => ΩSqCorner ((-1 / 2 + (0 : ℝ)) / 2) s northPoleS2Corner) v)
      (𝓝[<] (0 : ℝ)) atBot
    have hc_pos : 0 < (1 / 4 : ℝ) * dGProf (-1 / 4) := by
      have hd := (dGProf_bounds (s := -1 / 4) ⟨by norm_num, by norm_num⟩).1
      linarith
    refine (tendsto_const_mul_d2GProf_atBot hc_pos).congr' ?_
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1 / 2)]
      with v hv_ball hv_neg
    have hv_ioo : v ∈ Set.Ioo (-1 / 2 : ℝ) 0 := ⟨hv_ball.1, hv_neg⟩
    have heq : (fun s => ΩSqCorner ((-1 / 2 + (0 : ℝ)) / 2) s northPoleS2Corner) =
        fun s => ((1 / 4 : ℝ) * dGProf (-1 / 4)) * dGProf s := by
      funext s; unfold ΩSqCorner
      rw [show ((-1 / 2 + (0 : ℝ)) / 2) = -1 / 4 by norm_num]
    rw [heq]
    exact ((hasDerivAt_dGProf hv_ioo).const_mul ((1 / 4 : ℝ) * dGProf (-1 / 4))).deriv.symm
  · have hcont : Continuous γExtCorner :=
      ((((continuous_id.sub continuous_const).div_const 2).smul continuous_const).add
        continuous_const)
    have htend : Tendsto γExtCorner (𝓝[<] (1 : ℝ)) (𝓝 pCornerExt4) := by
      have h1 : γExtCorner 1 = pCornerExt4 := by simp [γExtCorner, pCornerExt4]
      rw [← h1]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
      with s hs_ball hs_lt1
    have hs_ico : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs_ball.1.le, hs_lt1⟩
    simp [Function.comp, γCornerCurve, hs_ico]
  · have harg : Tendsto (fun s : ℝ => (s - 1) / 2) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hcont : Continuous (fun s : ℝ => (s - 1) / 2) :=
        (continuous_id.sub continuous_const).div_const 2
      have h0 : ((1 : ℝ) - 1) / 2 = 0 := by norm_num
      rw [← h0]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hG : Tendsto (fun s : ℝ => GInv ((s - 1) / 2)) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hG0 : GInv 0 = 0 := by simp [GInv]
      rw [← hG0]
      exact continuousAt_GInv_zero.tendsto.comp harg
    refine hG.congr' ?_
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
      with s hs_ball hs_lt1
    have hs_ico : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs_ball.1.le, hs_lt1⟩
    change GInv ((s - 1) / 2) = uCoordCorner (γCornerCurve s)
    simp only [γCornerCurve, hs_ico, ↓reduceDIte, uCoordCorner,
      γExtCorner_zero_coord, norm_spatialProj4_γExtCorner]
    congr 1; ring
  · have harg : Tendsto (fun s : ℝ => (s - 1) / 2) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hcont : Continuous (fun s : ℝ => (s - 1) / 2) :=
        (continuous_id.sub continuous_const).div_const 2
      have h0 : ((1 : ℝ) - 1) / 2 = 0 := by norm_num
      rw [← h0]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hG : Tendsto (fun s : ℝ => GInv ((s - 1) / 2)) (𝓝[<] (1 : ℝ)) (𝓝 (0 : ℝ)) := by
      have hG0 : GInv 0 = 0 := by simp [GInv]
      rw [← hG0]
      exact continuousAt_GInv_zero.tendsto.comp harg
    refine hG.congr' ?_
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
      with s hs_ball hs_lt1
    have hs_ico : s ∈ Set.Ico (0 : ℝ) 1 := ⟨hs_ball.1.le, hs_lt1⟩
    change GInv ((s - 1) / 2) = vCoordCorner (γCornerCurve s)
    simp only [γCornerCurve, hs_ico, ↓reduceDIte, vCoordCorner,
      γExtCorner_zero_coord, norm_spatialProj4_γExtCorner]
    congr 1; ring

end TruthMines.Results.MultiSectorBlackHoleInextendibility
