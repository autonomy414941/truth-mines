module

public import Mathlib.Analysis.ODE.ExistUnique
public import TruthMines.Results.VacuumTrappedSurfaces.NeckDecay
public import TruthMines.Results.VacuumTrappedSurfaces.SeedCert

/-!
# Global `C^∞` Einstein vacuum radial seed ODE solution, enclosure, and exponential decay

This module constructs the global `C^∞` smooth radial seed functions
`(seedSigma, seedIsig, seedS1, seedW, seedPi, seedT, seedRho)` on `ℝ`, bridges the
kernel-verified 67-segment integer Chebyshev–Sylvester certificate (`checkAllSeedSegs_eq_true`)
on `[0, 11/2]` to the continuous ODE solution, establishes positive invariance of the flat
6-face box `B_{≥ 11/2} = [1/2, 3/2] × [1/5, 7/5] × [63/1000, 19/250]` for all `t ≥ 11/2`,
concludes that the smooth clamp/cutoff equals `1` identically along the entire trajectory
`t ∈ ℝ` (yielding the exact nonlinear vacuum ODE identities everywhere on `ℝ` and constant
flat-Kasner values for `t ≤ 0`), and proves `O(e^{-t/2})` decay of `W - 1, W', W''` and
`O(e^{-5t/4})` decay of `S₁, S₁'`.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Metric Set
open scoped ContDiff NNReal Real Topology

namespace TruthMines.VacuumTrappedSurfaces

/-! ### 1. `Vec3` component constructors, smooth positive clamp, and 4-step `seedSigma` -/

/-- Construct a `Vec3` from its three Cartesian components via `basisVec3`. -/
private def vec3Mk (x0 x1 x2 : ℝ) : Vec3 :=
  x0 • basisVec3 0 + x1 • basisVec3 1 + x2 • basisVec3 2

@[simp] private lemma vec3Mk_apply_zero (x0 x1 x2 : ℝ) : vec3Mk x0 x1 x2 0 = x0 := by
  simp [vec3Mk, basisVec3_apply]

@[simp] private lemma vec3Mk_apply_one (x0 x1 x2 : ℝ) : vec3Mk x0 x1 x2 1 = x1 := by
  simp [vec3Mk, basisVec3_apply]

@[simp] private lemma vec3Mk_apply_two (x0 x1 x2 : ℝ) : vec3Mk x0 x1 x2 2 = x2 := by
  simp [vec3Mk, basisVec3_apply]

private lemma contDiff_vec3_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} {f : E → Vec3} (hf : ContDiff ℝ n f) (i : Fin 3) :
    ContDiff ℝ n (fun x => f x i) :=
  (coordCLM3 i).contDiff.comp hf

private lemma contDiff_vec3Mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} {f0 f1 f2 : E → ℝ}
    (h0 : ContDiff ℝ n f0) (h1 : ContDiff ℝ n f1) (h2 : ContDiff ℝ n f2) :
    ContDiff ℝ n (fun x => vec3Mk (f0 x) (f1 x) (f2 x)) := by
  unfold vec3Mk
  exact ((h0.smul contDiff_const).add (h1.smul contDiff_const)).add (h2.smul contDiff_const)

private lemma hasDerivAt_vec3_apply {f : ℝ → Vec3} {f' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) (i : Fin 3) :
    HasDerivAt (fun s => f s i) (f' i) t :=
  (coordCLM3 i).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_vec3Mk {f0 f1 f2 : ℝ → ℝ} {d0 d1 d2 t : ℝ}
    (h0 : HasDerivAt f0 d0 t) (h1 : HasDerivAt f1 d1 t) (h2 : HasDerivAt f2 d2 t) :
    HasDerivAt (fun s => vec3Mk (f0 s) (f1 s) (f2 s)) (vec3Mk d0 d1 d2) t := by
  unfold vec3Mk
  exact ((h0.smul_const (basisVec3 0)).add (h1.smul_const (basisVec3 1))).add
    (h2.smul_const (basisVec3 2))

/-- Weighted `L²` diagonal scaling `D = diag(1/8, 1, 2)` on `Vec3`. -/
private def seedDVec (v : Vec3) : Vec3 :=
  vec3Mk (v 0 / 8) (v 1) (2 * v 2)

private lemma norm_seedDVec_le_l1 (v : Vec3) :
    ‖seedDVec v‖ ≤ |v 0| / 8 + |v 1| + 2 * |v 2| := by
  have hnn : 0 ≤ |v 0| / 8 + |v 1| + 2 * |v 2| := by positivity
  rw [← Real.sqrt_sq (norm_nonneg (seedDVec v)), ← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt
  rw [norm_sq_eq_sum_fin3]
  simp only [seedDVec, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
  have h0 : 0 ≤ |v 0| * |v 1| := by positivity
  have h1 : 0 ≤ |v 0| * |v 2| := by positivity
  have h2 : 0 ≤ |v 1| * |v 2| := by positivity
  have hs0 : (v 0) ^ 2 = |v 0| ^ 2 := (sq_abs (v 0)).symm
  have hs1 : (v 1) ^ 2 = |v 1| ^ 2 := (sq_abs (v 1)).symm
  have hs2 : (v 2) ^ 2 = |v 2| ^ 2 := (sq_abs (v 2)).symm
  nlinarith

private lemma abs_comp_le_of_norm_seedDVec_le {v : Vec3} {r : ℝ} (hr : ‖seedDVec v‖ ≤ r) :
    |v 0| ≤ 8 * r ∧ |v 1| ≤ r ∧ |v 2| ≤ r / 2 := by
  have hr_nn : 0 ≤ r := le_trans (norm_nonneg _) hr
  have hsq : ‖seedDVec v‖ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [norm_nonneg (seedDVec v)]) hr
  rw [norm_sq_eq_sum_fin3] at hsq
  simp only [seedDVec, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two] at hsq
  have h0 : (v 0 / 8) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (v 1), sq_nonneg (2 * v 2)]
  have h1 : (v 1) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (v 0 / 8), sq_nonneg (2 * v 2)]
  have h2 : (2 * v 2) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (v 0 / 8), sq_nonneg (v 1)]
  have ha0 : |v 0 / 8| ≤ r := by
    have := sq_le_sq.mp h0; rwa [abs_of_nonneg hr_nn] at this
  have ha1 : |v 1| ≤ r := by
    have := sq_le_sq.mp h1; rwa [abs_of_nonneg hr_nn] at this
  have ha2 : |2 * v 2| ≤ r := by
    have := sq_le_sq.mp h2; rwa [abs_of_nonneg hr_nn] at this
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at ha0
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha2
  exact ⟨by linarith, ha1, by linarith⟩

/-- Smooth global positive clamp `c + smoothTransition((x - c)/c) * (x - c) ≥ c` (`= x` for `x ≥ 2c`). -/
def clampPos (c x : ℝ) : ℝ :=
  c + Real.smoothTransition ((x - c) / c) * (x - c)

lemma contDiff_clampPos (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (clampPos c) := by
  unfold clampPos
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x - c) / c) :=
    (contDiff_id.sub contDiff_const).div_const c
  exact contDiff_const.add
    (((Real.smoothTransition.contDiff (n := ⊤)).comp hlin).mul (contDiff_id.sub contDiff_const))

lemma le_clampPos {c : ℝ} (hc : 0 < c) (x : ℝ) : c ≤ clampPos c x := by
  unfold clampPos
  rcases le_or_gt x c with hle | hgt
  · have hnp : (x - c) / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hc)
    rw [Real.smoothTransition.zero_of_nonpos hnp, zero_mul, add_zero]
  · have hnn : 0 ≤ Real.smoothTransition ((x - c) / c) * (x - c) :=
      mul_nonneg (Real.smoothTransition.nonneg _) (by linarith)
    linarith

lemma clampPos_eq_self {c x : ℝ} (hc : 0 < c) (hx : 2 * c ≤ x) : clampPos c x = x := by
  unfold clampPos
  have h1 : 1 ≤ (x - c) / c := by
    rw [le_div_iff₀ hc]; linarith
  rw [Real.smoothTransition.one_of_one_le h1, one_mul]
  ring

lemma clampPos_le_of_le {c M x : ℝ} (hc : 0 < c) (hcM : c ≤ M) (hx : x ≤ M) :
    clampPos c x ≤ M := by
  unfold clampPos
  rcases le_or_gt x c with hle | hgt
  · have hnp : (x - c) / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hc)
    rw [Real.smoothTransition.zero_of_nonpos hnp, zero_mul, add_zero]
    exact hcM
  · have hle1 : Real.smoothTransition ((x - c) / c) ≤ 1 := Real.smoothTransition.le_one _
    have hmul : Real.smoothTransition ((x - c) / c) * (x - c) ≤ 1 * (x - c) :=
      mul_le_mul_of_nonneg_right hle1 (by linarith)
    linarith

/-- 1D smooth plateau cutoff equal to `1` on `[a1, b1]` and `0` outside `(a0, b0)`. -/
private def smoothBox1D (a0 a1 b1 b0 x : ℝ) : ℝ :=
  Real.smoothTransition ((x - a0) / (a1 - a0)) *
    Real.smoothTransition ((b0 - x) / (b0 - b1))

private lemma contDiff_smoothBox1D (a0 a1 b1 b0 : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothBox1D a0 a1 b1 b0) := by
  unfold smoothBox1D
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x - a0) / (a1 - a0)) :=
    (contDiff_id.sub contDiff_const).div_const _
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (b0 - x) / (b0 - b1)) :=
    (contDiff_const.sub contDiff_id).div_const _
  exact ((Real.smoothTransition.contDiff (n := ⊤)).comp h1).mul
    ((Real.smoothTransition.contDiff (n := ⊤)).comp h2)

private lemma smoothBox1D_nonneg (a0 a1 b1 b0 x : ℝ) : 0 ≤ smoothBox1D a0 a1 b1 b0 x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma smoothBox1D_le_one (a0 a1 b1 b0 x : ℝ) : smoothBox1D a0 a1 b1 b0 x ≤ 1 := by
  unfold smoothBox1D
  calc Real.smoothTransition ((x - a0) / (a1 - a0)) * Real.smoothTransition ((b0 - x) / (b0 - b1))
      ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := mul_one 1

private lemma smoothBox1D_eq_one {a0 a1 b1 b0 x : ℝ}
    (ha : a0 < a1) (hb : b1 < b0) (hx1 : a1 ≤ x) (hx2 : x ≤ b1) :
    smoothBox1D a0 a1 b1 b0 x = 1 := by
  unfold smoothBox1D
  have h1 : 1 ≤ (x - a0) / (a1 - a0) := by rw [le_div_iff₀ (by linarith)]; linarith
  have h2 : 1 ≤ (b0 - x) / (b0 - b1) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, mul_one]

private lemma smoothBox1D_eq_zero_of_le {a0 a1 b1 b0 x : ℝ}
    (ha : a0 < a1) (hx : x ≤ a0) : smoothBox1D a0 a1 b1 b0 x = 0 := by
  unfold smoothBox1D
  have h1 : (x - a0) / (a1 - a0) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]

private lemma smoothBox1D_eq_zero_of_ge {a0 a1 b1 b0 x : ℝ}
    (hb : b1 < b0) (hx : b0 ≤ x) : smoothBox1D a0 a1 b1 b0 x = 0 := by
  unfold smoothBox1D
  have h2 : (b0 - x) / (b0 - b1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos h2, mul_zero]

/-- Compactly supported 3D box cutoff equal to `1` on `[1/2, 8] × [1/5, 3] × [1/25, 11/10]`
and `0` outside `(1/4, 9) × (1/10, 16/5) × (1/50, 6/5)`. -/
private def seedBoxChi (Y : Vec3) : ℝ :=
  smoothBox1D (1 / 4) (1 / 2) 8 9 (Y 0) *
    smoothBox1D (1 / 10) (1 / 5) 3 (16 / 5) (Y 1) *
    smoothBox1D (1 / 50) (1 / 25) (11 / 10) (6 / 5) (Y 2)

private lemma contDiff_seedBoxChi : ContDiff ℝ (⊤ : ℕ∞) seedBoxChi := by
  unfold seedBoxChi
  have c0 := (contDiff_smoothBox1D (1 / 4) (1 / 2) 8 9).comp (contDiff_vec3_apply contDiff_id 0)
  have c1 := (contDiff_smoothBox1D (1 / 10) (1 / 5) 3 (16 / 5)).comp
    (contDiff_vec3_apply contDiff_id 1)
  have c2 := (contDiff_smoothBox1D (1 / 50) (1 / 25) (11 / 10) (6 / 5)).comp
    (contDiff_vec3_apply contDiff_id 2)
  exact (c0.mul c1).mul c2

private lemma seedBoxChi_nonneg (Y : Vec3) : 0 ≤ seedBoxChi Y :=
  mul_nonneg (mul_nonneg (smoothBox1D_nonneg _ _ _ _ _) (smoothBox1D_nonneg _ _ _ _ _))
    (smoothBox1D_nonneg _ _ _ _ _)

private lemma seedBoxChi_le_one (Y : Vec3) : seedBoxChi Y ≤ 1 := by
  unfold seedBoxChi
  have h01 : smoothBox1D (1 / 4) (1 / 2) 8 9 (Y 0) *
      smoothBox1D (1 / 10) (1 / 5) 3 (16 / 5) (Y 1) ≤ 1 := by
    calc _ ≤ 1 * 1 := mul_le_mul (smoothBox1D_le_one _ _ _ _ _) (smoothBox1D_le_one _ _ _ _ _)
            (smoothBox1D_nonneg _ _ _ _ _) zero_le_one
      _ = 1 := mul_one 1
  calc _ ≤ 1 * 1 := mul_le_mul h01 (smoothBox1D_le_one _ _ _ _ _)
          (smoothBox1D_nonneg _ _ _ _ _) zero_le_one
    _ = 1 := mul_one 1

private lemma seedBoxChi_eq_one {Y : Vec3}
    (h0 : (1 / 2 : ℝ) ≤ Y 0 ∧ Y 0 ≤ 8)
    (h1 : (1 / 5 : ℝ) ≤ Y 1 ∧ Y 1 ≤ 3)
    (h2 : (1 / 25 : ℝ) ≤ Y 2 ∧ Y 2 ≤ 11 / 10) :
    seedBoxChi Y = 1 := by
  unfold seedBoxChi
  rw [smoothBox1D_eq_one (by norm_num) (by norm_num) h0.1 h0.2,
    smoothBox1D_eq_one (by norm_num) (by norm_num) h1.1 h1.2,
    smoothBox1D_eq_one (by norm_num) (by norm_num) h2.1 h2.2]
  ring

private lemma seedBoxChi_support_bounds {Y : Vec3} (hne : seedBoxChi Y ≠ 0) :
    (1 / 4 : ℝ) ≤ Y 0 ∧ Y 0 ≤ 9 ∧
    (1 / 10 : ℝ) ≤ Y 1 ∧ Y 1 ≤ 16 / 5 ∧
    (1 / 50 : ℝ) ≤ Y 2 ∧ Y 2 ≤ 6 / 5 := by
  unfold seedBoxChi at hne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra h; exact hne (by
      rw [smoothBox1D_eq_zero_of_le (by norm_num) (le_of_not_ge h)]; ring)
  · by_contra h; exact hne (by
      rw [smoothBox1D_eq_zero_of_ge (by norm_num) (le_of_not_ge h)]; ring)
  · by_contra h; exact hne (by
      rw [smoothBox1D_eq_zero_of_le (a0 := 1 / 10) (by norm_num) (le_of_not_ge h)]; ring)
  · by_contra h; exact hne (by
      rw [smoothBox1D_eq_zero_of_ge (b1 := 3) (by norm_num) (le_of_not_ge h)]; ring)
  · by_contra h; exact hne (by
      rw [smoothBox1D_eq_zero_of_le (a0 := 1 / 50) (by norm_num) (le_of_not_ge h)]; ring)
  · by_contra h; exact hne (by
      rw [smoothBox1D_eq_zero_of_ge (b1 := 11 / 10) (by norm_num) (le_of_not_ge h)]; ring)

/-- 4-step smooth staircase decay rate `σ(t) = (5/16) ∑_{m=0}^3 smoothTransition(T_DEN * (t - m/4))`. -/
def seedSigma (t : ℝ) : ℝ :=
  (5 / 16 : ℝ) *
    ∑ m ∈ Finset.range 4,
      Real.smoothTransition ((seedTDen : ℝ) * (t - (m : ℝ) / 4))

lemma contDiff_seedSigma : ContDiff ℝ (⊤ : ℕ∞) seedSigma := by
  unfold seedSigma
  refine contDiff_const.mul (ContDiff.sum fun m _ => ?_)
  exact (Real.smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))

lemma seedSigma_nonneg (t : ℝ) : 0 ≤ seedSigma t := by
  unfold seedSigma
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Real.smoothTransition.nonneg _)

lemma seedSigma_le (t : ℝ) : seedSigma t ≤ (5 / 4 : ℝ) := by
  unfold seedSigma
  have hsum : ∑ m ∈ Finset.range 4,
      Real.smoothTransition ((seedTDen : ℝ) * (t - (m : ℝ) / 4)) ≤
      ∑ _m ∈ Finset.range 4, (1 : ℝ) :=
    Finset.sum_le_sum fun _ _ => Real.smoothTransition.le_one _
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hsum
  linarith

private lemma seedSigma_monotone : Monotone seedSigma := by
  intro t1 t2 ht
  unfold seedSigma
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum fun m _ => Real.smoothTransition.monotone ?_
  exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt seedTDen_pos)

private lemma seedSigma_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : seedSigma t = 0 := by
  unfold seedSigma
  suffices h : ∑ m ∈ Finset.range 4,
      Real.smoothTransition ((seedTDen : ℝ) * (t - (m : ℝ) / 4)) = 0 by
    rw [h, mul_zero]
  refine Finset.sum_eq_zero fun m _ => Real.smoothTransition.zero_of_nonpos ?_
  have hm : (0 : ℝ) ≤ (m : ℝ) / 4 := by positivity
  exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt seedTDen_pos) (by linarith)

private lemma seedSigma_eq_five_fourths_of_ge {t : ℝ} (ht : (1 : ℝ) ≤ t) :
    seedSigma t = (5 / 4 : ℝ) := by
  unfold seedSigma
  have h1 : ∀ m ∈ Finset.range 4,
      Real.smoothTransition ((seedTDen : ℝ) * (t - (m : ℝ) / 4)) = 1 := by
    intro m hm
    rw [Finset.mem_range] at hm
    apply Real.smoothTransition.one_of_one_le
    have hm3 : (m : ℝ) ≤ 3 := by exact_mod_cast (by omega : m ≤ 3)
    have hdiff : (1 / 4 : ℝ) ≤ t - (m : ℝ) / 4 := by linarith
    have hTD : (4 : ℝ) ≤ (seedTDen : ℝ) := by norm_num [seedTDen]
    nlinarith
  rw [Finset.sum_congr rfl h1]
  norm_num

/-- Cumulative integral `I_σ(t) = ∫_0^t σ(s) ds`. -/
private def seedIsig (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, seedSigma s

private lemma hasDerivAt_seedIsig (t : ℝ) : HasDerivAt seedIsig (seedSigma t) t := by
  have hcont : Continuous seedSigma := contDiff_seedSigma.continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
    hcont.continuousAt

private lemma contDiff_seedIsig : ContDiff ℝ (⊤ : ℕ∞) seedIsig := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    have hd : Differentiable ℝ seedIsig := fun t => (hasDerivAt_seedIsig t).differentiableAt
    exact contDiff_zero.mpr hd.continuous
  | succ n _ =>
    have hderiv_eq : deriv seedIsig = seedSigma := funext fun t => (hasDerivAt_seedIsig t).deriv
    have hdiff : Differentiable ℝ seedIsig := fun t => (hasDerivAt_seedIsig t).differentiableAt
    have hcd : ContDiff ℝ ((n : ℕ) + 1 : ℕ∞ω) seedIsig := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨hdiff, fun h => by simp at h, ?_⟩
      rw [hderiv_eq]
      exact contDiff_seedSigma.of_le (by simp)
    exact_mod_cast hcd

private lemma seedIsig_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : seedIsig t = 0 := by
  have hzero : ∀ s ∈ uIcc (0 : ℝ) t, seedSigma s = 0 := by
    intro s hs
    rw [uIcc_of_ge ht] at hs
    exact seedSigma_eq_zero_of_nonpos hs.2
  unfold seedIsig
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

private lemma seedIsig_sub_bounds {a b : ℝ} (hab : a ≤ b) :
    0 ≤ seedIsig b - seedIsig a ∧ seedIsig b - seedIsig a ≤ (5 / 4 : ℝ) * (b - a) := by
  constructor
  · have hmono : MonotoneOn seedIsig (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      · exact contDiff_seedIsig.continuous.continuousOn
      · exact (show Differentiable ℝ seedIsig from fun t => (hasDerivAt_seedIsig t).differentiableAt).differentiableOn
      · intro t _; rw [(hasDerivAt_seedIsig t).deriv]; exact seedSigma_nonneg t
    exact sub_nonneg.mpr (hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)
  · set g : ℝ → ℝ := fun t => seedIsig t - (5 / 4 : ℝ) * t
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (seedSigma t - (5 / 4 : ℝ)) t :=
      fun t => (hasDerivAt_seedIsig t).sub ((hasDerivAt_id t).const_mul (5 / 4 : ℝ) |>.congr_deriv (by ring))
    have hanti : AntitoneOn g (Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
      · exact (show Differentiable ℝ g from fun t => (hg_deriv t).differentiableAt).continuous.continuousOn
      · exact (show Differentiable ℝ g from fun t => (hg_deriv t).differentiableAt).differentiableOn
      · intro t _; rw [(hg_deriv t).deriv]; linarith [seedSigma_le t]
    have hle := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    dsimp only [g] at hle
    linarith

private lemma seedIsig_linear_on_plateau {a b c : ℝ}
    (hplat : ∀ s ∈ Icc a b, seedSigma s = c) :
    ∀ t ∈ Icc a b, seedIsig t = seedIsig a + c * (t - a) := by
  intro t ht
  set g : ℝ → ℝ := fun s => seedIsig s - (seedIsig a + c * (s - a))
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (seedSigma s - c) s := by
    intro s
    have hlin : HasDerivAt (fun x : ℝ => seedIsig a + c * (x - a)) c s := by
      have h1 : HasDerivAt (fun x : ℝ => c * (x - a)) (c * 1) s :=
        ((hasDerivAt_id s).sub_const a).const_mul c
      simpa using h1.const_add (seedIsig a)
    exact (hasDerivAt_seedIsig s).sub hlin
  have hmono : MonotoneOn g (Icc a t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a t)
    · exact (show Differentiable ℝ g from fun s => (hg_deriv s).differentiableAt).continuous.continuousOn
    · exact (show Differentiable ℝ g from fun s => (hg_deriv s).differentiableAt).differentiableOn
    · intro s hs
      have hmem : s ∈ Icc a b := ⟨(interior_subset hs).1, (interior_subset hs).2.trans ht.2⟩
      rw [(hg_deriv s).deriv, hplat s hmem, sub_self]
  have hanti : AntitoneOn g (Icc a t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a t)
    · exact (show Differentiable ℝ g from fun s => (hg_deriv s).differentiableAt).continuous.continuousOn
    · exact (show Differentiable ℝ g from fun s => (hg_deriv s).differentiableAt).differentiableOn
    · intro s hs
      have hmem : s ∈ Icc a b := ⟨(interior_subset hs).1, (interior_subset hs).2.trans ht.2⟩
      rw [(hg_deriv s).deriv, hplat s hmem, sub_self]
  have hga : g a = 0 := by dsimp only [g]; ring
  have h1 := hmono (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  have h2 := hanti (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  have hgt : g t = 0 := by linarith
  dsimp only [g] at hgt
  linarith

/-- Radial extrinsic-curvature decay amplitude `S₁(t) = -3 exp(-I_σ(t))`. -/
def seedS1 (t : ℝ) : ℝ :=
  -3 * Real.exp (-seedIsig t)

/-- Coupling factor `q(t) S₁(t)² = (21/10)² e^{2t} S₁(t)² = (3969/100) exp(2t - 2 I_σ(t))`. -/
def seedQS1Sq (t : ℝ) : ℝ :=
  (3969 / 100 : ℝ) * Real.exp (2 * t - 2 * seedIsig t)

lemma contDiff_seedS1 : ContDiff ℝ (⊤ : ℕ∞) seedS1 :=
  contDiff_const.mul (Real.contDiff_exp.comp contDiff_seedIsig.neg)

private lemma contDiff_seedQS1Sq : ContDiff ℝ (⊤ : ℕ∞) seedQS1Sq :=
  contDiff_const.mul
    (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).sub (contDiff_const.mul contDiff_seedIsig)))

lemma hasDerivAt_seedS1 (t : ℝ) : HasDerivAt seedS1 (-seedSigma t * seedS1 t) t := by
  have hneg : HasDerivAt (fun s : ℝ => -seedIsig s) (-seedSigma t) t := (hasDerivAt_seedIsig t).neg
  have hexp : HasDerivAt (fun s : ℝ => -3 * Real.exp (-seedIsig s))
      (-3 * (Real.exp (-seedIsig t) * (-seedSigma t))) t := (hneg.exp).const_mul (-3 : ℝ)
  change HasDerivAt (fun s : ℝ => -3 * Real.exp (-seedIsig s)) (-seedSigma t * seedS1 t) t
  convert hexp using 1
  unfold seedS1
  ring

private lemma seedS1_eq_neg_three_of_nonpos {t : ℝ} (ht : t ≤ 0) : seedS1 t = -3 := by
  unfold seedS1
  rw [seedIsig_eq_zero_of_nonpos ht, neg_zero, Real.exp_zero, mul_one]

lemma seedQS1Sq_eq_mul_seedS1_sq (t : ℝ) :
    (21 / 10 : ℝ) ^ 2 * Real.exp (2 * t) * (seedS1 t) ^ 2 = seedQS1Sq t := by
  unfold seedS1 seedQS1Sq
  have hexp : Real.exp (2 * t - 2 * seedIsig t) =
      Real.exp (2 * t) * (Real.exp (-seedIsig t)) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [hexp]
  ring

/-! ### 2. Smoothly clamped ODE vector field `seedVecField` and global `C^∞` solution `seedY` -/

/-- Exact discriminant expression `R(σ, s, T) = T² + (1/2)(3/2 - σ - 3 s T)`. -/
@[expose] def seedDiscRRaw (sig s T : ℝ) : ℝ :=
  T ^ 2 + (1 / 2 : ℝ) * ((3 / 2 : ℝ) - sig - 3 * s * T)

/-- Clamped inverse square root `(clampPos (1/4) W)^{-1/2}`. -/
private def seedClampedS (W : ℝ) : ℝ :=
  (Real.sqrt (clampPos (1 / 4 : ℝ) W))⁻¹

/-- Clamped square-root discriminant `sqrt(clampPos (1/200) R)`. -/
private def seedClampedRho (sig W T : ℝ) : ℝ :=
  Real.sqrt (clampPos (1 / 200 : ℝ) (seedDiscRRaw sig (seedClampedS W) T))

/-- Exact uncutoff vector field evaluated with `(s, ρ)` at `(qS1, σ, W, Π, T)`. -/
private def seedRawFWith (qS1 sig W Pi T s rho : ℝ) : Vec3 :=
  vec3Mk
    ((1 - W) + (1 / 4 : ℝ) * qS1 * Pi * ((2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2))
    ((2 * sig - 3 + 3 * s * T) * Pi + 2 * s * T - 2 * T ^ 2)
    ((sig - 3) * T + s * (3 * s * T + sig - 2 + 4 * rho))

/-- Globally `C^∞`, compactly-supported-in-`Y` regularized vector field `F_ψ : ℝ → Vec3 → Vec3`. -/
private def seedVecField (t : ℝ) (Y : Vec3) : Vec3 :=
  let sig := seedSigma t
  let s := seedClampedS (Y 0)
  let rho := seedClampedRho sig (Y 0) (Y 2)
  seedBoxChi Y • seedRawFWith (seedQS1Sq t) sig (Y 0) (Y 1) (Y 2) s rho

/-- Constant flat-Kasner equilibrium state `Y₀ = (1, 4/3, 1)` for `t ≤ 0`. -/
private def seedY0 : Vec3 :=
  vec3Mk 1 (4 / 3) 1

private lemma contDiff_seedClampedS : ContDiff ℝ (⊤ : ℕ∞) seedClampedS := by
  unfold seedClampedS
  have hpos : ∀ W : ℝ, clampPos (1 / 4 : ℝ) W ≠ 0 :=
    fun W => ne_of_gt (lt_of_lt_of_le (by norm_num) (le_clampPos (by norm_num) W))
  have hsqrt : ContDiff ℝ (⊤ : ℕ∞) (fun W : ℝ => Real.sqrt (clampPos (1 / 4 : ℝ) W)) := by
    rw [contDiff_iff_contDiffAt]
    intro W
    exact (contDiff_clampPos (1 / 4 : ℝ) |>.contDiffAt).sqrt (hpos W)
  rw [contDiff_iff_contDiffAt]
  intro W
  exact hsqrt.contDiffAt.inv (ne_of_gt (Real.sqrt_pos.mpr
    (lt_of_lt_of_le (by norm_num) (le_clampPos (by norm_num) W))))

private lemma contDiff_seedVecField_uncurry :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry seedVecField) := by
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.1) := contDiff_fst
  have hY : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.2) := contDiff_snd
  have hW : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.2 0) := contDiff_vec3_apply hY 0
  have hPi : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.2 1) := contDiff_vec3_apply hY 1
  have hT : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.2 2) := contDiff_vec3_apply hY 2
  have hsig : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => seedSigma p.1) :=
    contDiff_seedSigma.comp ht
  have hq : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => seedQS1Sq p.1) :=
    contDiff_seedQS1Sq.comp ht
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => seedClampedS (p.2 0)) :=
    contDiff_seedClampedS.comp hW
  have hRraw : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => seedDiscRRaw (seedSigma p.1) (seedClampedS (p.2 0)) (p.2 2)) := by
    unfold seedDiscRRaw
    exact (hT.pow 2).add (contDiff_const.mul
      ((contDiff_const.sub hsig).sub ((contDiff_const.mul hs).mul hT)))
  have hRcl : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 =>
        clampPos (1 / 200 : ℝ) (seedDiscRRaw (seedSigma p.1) (seedClampedS (p.2 0)) (p.2 2))) :=
    (contDiff_clampPos (1 / 200 : ℝ)).comp hRraw
  have hrho : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => seedClampedRho (seedSigma p.1) (p.2 0) (p.2 2)) := by
    unfold seedClampedRho
    rw [contDiff_iff_contDiffAt]
    intro p
    exact hRcl.contDiffAt.sqrt (ne_of_gt
      (lt_of_lt_of_le (by norm_num) (le_clampPos (by norm_num) _)))
  have hchi : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => seedBoxChi p.2) :=
    contDiff_seedBoxChi.comp hY
  have hF0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 =>
      (1 - p.2 0) + (1 / 4 : ℝ) * seedQS1Sq p.1 * p.2 1 *
        ((2 * seedSigma p.1 - 3 + 6 * seedClampedS (p.2 0) * p.2 2) * p.2 1 - 4 * p.2 2 ^ 2)) :=
    (contDiff_const.sub hW).add
      (((contDiff_const.mul hq).mul hPi).mul
        (((((contDiff_const.mul hsig).sub contDiff_const).add
          ((contDiff_const.mul hs).mul hT)).mul hPi).sub (contDiff_const.mul (hT.pow 2))))
  have hF1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 =>
      (2 * seedSigma p.1 - 3 + 3 * seedClampedS (p.2 0) * p.2 2) * p.2 1 +
        2 * seedClampedS (p.2 0) * p.2 2 - 2 * p.2 2 ^ 2) :=
    ((((((contDiff_const.mul hsig).sub contDiff_const).add
      ((contDiff_const.mul hs).mul hT)).mul hPi).add
        ((contDiff_const.mul hs).mul hT)).sub (contDiff_const.mul (hT.pow 2)))
  have hF2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 =>
      (seedSigma p.1 - 3) * p.2 2 + seedClampedS (p.2 0) *
        (3 * seedClampedS (p.2 0) * p.2 2 + seedSigma p.1 - 2 +
          4 * seedClampedRho (seedSigma p.1) (p.2 0) (p.2 2))) :=
    ((hsig.sub contDiff_const).mul hT).add
      (hs.mul (((((contDiff_const.mul hs).mul hT).add hsig).sub contDiff_const).add
        (contDiff_const.mul hrho)))
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 =>
    seedBoxChi p.2 • vec3Mk _ _ _)
  exact hchi.smul (contDiff_vec3Mk hF0 hF1 hF2)

private lemma seedVecField_eq_zero_of_norm_ge {t : ℝ} {Y : Vec3} (hY : (15 : ℝ) ≤ ‖Y‖) :
    seedVecField t Y = 0 := by
  by_cases hchi : seedBoxChi Y = 0
  · simp [seedVecField, hchi]
  · exfalso
    obtain ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩ := seedBoxChi_support_bounds hchi
    have hsq : (15 : ℝ) ^ 2 ≤ ‖Y‖ ^ 2 := sq_le_sq' (by linarith) hY
    rw [norm_sq_eq_sum_fin3] at hsq
    nlinarith

private lemma seedVecField_kasner_nonpos {t : ℝ} (ht : t ≤ 0) :
    seedVecField t seedY0 = 0 := by
  unfold seedVecField seedY0
  simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
  rw [seedSigma_eq_zero_of_nonpos ht]
  have hs : seedClampedS 1 = 1 := by
    unfold seedClampedS
    rw [clampPos_eq_self (by norm_num) (by norm_num), Real.sqrt_one, inv_one]
  have hrho : seedClampedRho 0 1 1 = (1 / 2 : ℝ) := by
    unfold seedClampedRho seedDiscRRaw
    rw [hs]
    have hr : (1 : ℝ) ^ 2 + 1 / 2 * (3 / 2 - 0 - 3 * 1 * 1) = (1 / 4 : ℝ) := by norm_num
    rw [hr, clampPos_eq_self (by norm_num) (by norm_num)]
    have hsq : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  rw [hs, hrho]
  unfold seedRawFWith
  have h0 : (1 : ℝ) - 1 + 1 / 4 * seedQS1Sq t * (4 / 3) *
      ((2 * 0 - 3 + 6 * 1 * 1) * (4 / 3) - 4 * 1 ^ 2) = 0 := by ring
  have h1 : ((2 : ℝ) * 0 - 3 + 3 * 1 * 1) * (4 / 3) + 2 * 1 * 1 - 2 * 1 ^ 2 = 0 := by ring
  have h2 : ((0 : ℝ) - 3) * 1 + 1 * (3 * 1 * 1 + 0 - 2 + 4 * (1 / 2)) = 0 := by ring
  rw [h0, h1, h2]
  simp [vec3Mk]

private lemma exists_global_bounds_on_slab (N : ℕ) :
    ∃ L K : ℝ≥0,
      (∀ t ∈ Icc (-(N : ℝ)) (N : ℝ), ∀ Y : Vec3, ‖seedVecField t Y‖ ≤ (L : ℝ)) ∧
      (∀ t ∈ Icc (-(N : ℝ)) (N : ℝ), LipschitzWith K (seedVecField t)) := by
  let S_N : Set (ℝ × Vec3) := Icc (-(N : ℝ)) (N : ℝ) ×ˢ closedBall (0 : Vec3) 16
  have hcomp : IsCompact S_N := isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) 16)
  have hcd1 : ContDiff ℝ 1 (Function.uncurry seedVecField) :=
    contDiff_seedVecField_uncurry.of_le (by simp)
  have hcontF : Continuous (Function.uncurry seedVecField) := hcd1.continuous
  obtain ⟨L0, hL0⟩ := hcomp.exists_bound_of_continuousOn hcontF.continuousOn
  let L : ℝ≥0 := ⟨max L0 0, le_max_right L0 0⟩
  have hnorm_le : ∀ t ∈ Icc (-(N : ℝ)) (N : ℝ), ∀ Y : Vec3, ‖seedVecField t Y‖ ≤ (L : ℝ) := by
    intro t ht Y
    by_cases hY : ‖Y‖ ≤ 16
    · have hmem : (t, Y) ∈ S_N := ⟨ht, by simpa [mem_closedBall, dist_zero_right] using hY⟩
      exact (hL0 (t, Y) hmem).trans (le_max_left L0 0)
    · rw [seedVecField_eq_zero_of_norm_ge (by linarith : (15 : ℝ) ≤ ‖Y‖), norm_zero]
      exact le_max_right L0 0
  have hcontDF : Continuous (fun p : ℝ × Vec3 => fderiv ℝ (Function.uncurry seedVecField) p) :=
    hcd1.continuous_fderiv one_ne_zero
  obtain ⟨K0, hK0⟩ := hcomp.exists_bound_of_continuousOn hcontDF.continuousOn
  let K : ℝ≥0 := ⟨max K0 0, le_max_right K0 0⟩
  have hlip : ∀ t ∈ Icc (-(N : ℝ)) (N : ℝ), LipschitzWith K (seedVecField t) := by
    intro t ht
    rw [← lipschitzOnWith_univ]
    apply convex_univ.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · intro Y _
      have hd : DifferentiableAt ℝ (Function.uncurry seedVecField) (t, Y) :=
        hcd1.differentiable one_ne_zero (t, Y)
      exact hd.comp Y ((differentiableAt_const t).prodMk differentiableAt_id)
    · intro Y _
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      by_cases hY : ‖Y‖ ≤ 16
      · have hmem : (t, Y) ∈ S_N := ⟨ht, by simpa [mem_closedBall, dist_zero_right] using hY⟩
        have hinr : HasFDerivAt (fun Z : Vec3 => (t, Z))
            (ContinuousLinearMap.inr ℝ ℝ Vec3) Y :=
          ((hasFDerivAt_const t Y).prodMk (hasFDerivAt_id Y))
        have hd : DifferentiableAt ℝ (Function.uncurry seedVecField) (t, Y) :=
          hcd1.differentiable one_ne_zero (t, Y)
        have hfeq : fderiv ℝ (seedVecField t) Y =
            (fderiv ℝ (Function.uncurry seedVecField) (t, Y)).comp
              (ContinuousLinearMap.inr ℝ ℝ Vec3) :=
          (hd.hasFDerivAt.comp Y hinr).fderiv
        rw [hfeq]
        calc ‖(fderiv ℝ (Function.uncurry seedVecField) (t, Y)).comp
              (ContinuousLinearMap.inr ℝ ℝ Vec3)‖
            ≤ ‖fderiv ℝ (Function.uncurry seedVecField) (t, Y)‖ *
                ‖(ContinuousLinearMap.inr ℝ ℝ Vec3)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖fderiv ℝ (Function.uncurry seedVecField) (t, Y)‖ * 1 := by
              gcongr
              exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
                simp [Prod.norm_def]
          _ = ‖fderiv ℝ (Function.uncurry seedVecField) (t, Y)‖ := mul_one _
          _ ≤ K0 := hK0 (t, Y) hmem
          _ ≤ (K : ℝ) := le_max_left K0 0
      · have hopen : IsOpen {Z : Vec3 | (15 : ℝ) < ‖Z‖} :=
          isOpen_lt continuous_const continuous_norm
        have hmem15 : Y ∈ {Z : Vec3 | (15 : ℝ) < ‖Z‖} := by
          change (15 : ℝ) < ‖Y‖; linarith
        have hev : seedVecField t =ᶠ[𝓝 Y] (fun _ => (0 : Vec3)) :=
          Filter.eventually_of_mem (hopen.mem_nhds hmem15) fun Z hZ =>
            seedVecField_eq_zero_of_norm_ge (le_of_lt hZ)
        have h0fd : HasFDerivAt (seedVecField t) (0 : Vec3 →L[ℝ] Vec3) Y :=
          (hasFDerivAt_const (0 : Vec3) Y).congr_of_eventuallyEq hev
        rw [h0fd.fderiv, norm_zero]
        exact le_max_right K0 0
  exact ⟨L, K, hnorm_le, hlip⟩

private lemma exists_slab_solution (N : ℕ) :
    ∃ α : ℝ → Vec3, α 0 = seedY0 ∧
      ∀ t ∈ Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ),
        HasDerivWithinAt α (seedVecField t (α t))
          (Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)) t := by
  set M : ℕ := N + 1
  obtain ⟨L, K, hL, hK⟩ := exists_global_bounds_on_slab M
  have h0mem : (0 : ℝ) ∈ Icc (-(M : ℝ)) (M : ℝ) := by
    constructor <;> [linarith [Nat.cast_nonneg (α := ℝ) M]; exact Nat.cast_nonneg M]
  let a : ℝ≥0 := L * (M : ℝ≥0) + 1
  have hpl : IsPicardLindelof seedVecField ⟨0, h0mem⟩ seedY0 a 0 L K :=
    { lipschitzOnWith := fun t ht => (hK t ht).lipschitzOnWith
      continuousOn := fun x _ =>
        (contDiff_seedVecField_uncurry.continuous.comp
          (continuous_id.prodMk (continuous_const (y := x)))).continuousOn
      norm_le := fun t ht x _ => hL t ht x
      mul_max_le := by
        rw [tsub_zero]
        dsimp only [a]
        push_cast
        simp only [sub_zero, zero_sub, neg_neg, max_self]
        linarith }
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private def seedSolSlab (N : ℕ) : ℝ → Vec3 :=
  (exists_slab_solution N).choose

private lemma seedSolSlab_zero (N : ℕ) : seedSolSlab N 0 = seedY0 :=
  (exists_slab_solution N).choose_spec.1

private lemma seedSolSlab_derivWithin (N : ℕ) :
    ∀ t ∈ Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ),
      HasDerivWithinAt (seedSolSlab N) (seedVecField t (seedSolSlab N t))
        (Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)) t :=
  (exists_slab_solution N).choose_spec.2

private lemma seedSolSlab_hasDerivAt (N : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)) :
    HasDerivAt (seedSolSlab N) (seedVecField t (seedSolSlab N t)) t :=
  (seedSolSlab_derivWithin N t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

private lemma seedSolSlab_eqOn {M N : ℕ} (hMN : M ≤ N) :
    EqOn (seedSolSlab M) (seedSolSlab N)
      (Icc (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ)) := by
  obtain ⟨_, K, _, hK⟩ := exists_global_bounds_on_slab (N + 1)
  have hMN1 : ((M + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hMN 1
  have hsub : Icc (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ) ⊆
      Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h0 : (0 : ℝ) ∈ Ioo (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    exact ⟨by linarith, hpos⟩
  apply ODE_solution_unique_of_mem_Icc
    (v := seedVecField) (s := fun _ => Set.univ) (K := K) (t₀ := 0)
  · intro t ht; exact (hK t (hsub ⟨le_of_lt ht.1, le_of_lt ht.2⟩)).lipschitzOnWith
  · exact h0
  · exact (show ContinuousOn (seedSolSlab M) _ from fun t ht => (seedSolSlab_derivWithin M t ht).continuousWithinAt)
  · intro t ht; exact seedSolSlab_hasDerivAt M ht
  · intro _ _; trivial
  · exact (show ContinuousOn (seedSolSlab N) _ from fun t ht => (seedSolSlab_derivWithin N t ht).continuousWithinAt).mono hsub
  · intro t ht
    exact seedSolSlab_hasDerivAt N ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro _ _; trivial
  · rw [seedSolSlab_zero M, seedSolSlab_zero N]

/-- Global `C^∞` trajectory `Y(t) = (W(t), Π(t), T(t))` of `seedVecField` on `ℝ`. -/
private def seedY (t : ℝ) : Vec3 :=
  seedSolSlab (Nat.ceil |t| + 1) t

private lemma seedY_eq_slab_on {N : ℕ} {t : ℝ}
    (ht : t ∈ Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)) :
    seedY t = seedSolSlab N t := by
  unfold seedY
  set M : ℕ := Nat.ceil |t| + 1
  rcases le_total M N with hMN | hNM
  · have habs : |t| ≤ ((M + 1 : ℕ) : ℝ) := by
      have hc : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
      have hm : (Nat.ceil |t| : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
        dsimp only [M]; push_cast; linarith
      exact hc.trans hm
    exact seedSolSlab_eqOn hMN ⟨(abs_le.mp habs).1, (abs_le.mp habs).2⟩
  · exact (seedSolSlab_eqOn hNM ht).symm

private lemma hasDerivAt_seedY (t : ℝ) :
    HasDerivAt seedY (seedVecField t (seedY t)) t := by
  let N : ℕ := Nat.ceil |t| + 1
  have hN : |t| < ((N + 1 : ℕ) : ℝ) := by
    have hc : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
    dsimp only [N]; push_cast; linarith
  have ht_mem : t ∈ Ioo (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) := abs_lt.mp hN
  have hev : seedY =ᶠ[𝓝 t] seedSolSlab N :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht_mem.1 ht_mem.2) fun s hs =>
      seedY_eq_slab_on ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  have hyt : seedY t = seedSolSlab N t := hev.self_of_nhds
  rw [hyt]
  exact (seedSolSlab_hasDerivAt N ht_mem).congr_of_eventuallyEq hev

private lemma contDiff_seedY : ContDiff ℝ (⊤ : ℕ∞) seedY := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    have hd : Differentiable ℝ seedY := fun t => (hasDerivAt_seedY t).differentiableAt
    exact contDiff_zero.mpr hd.continuous
  | succ n ih =>
    have hdiff : Differentiable ℝ seedY := fun t => (hasDerivAt_seedY t).differentiableAt
    have hdeq : deriv seedY = fun t => Function.uncurry seedVecField (t, seedY t) :=
      funext fun t => (hasDerivAt_seedY t).deriv
    have hcd : ContDiff ℝ ((n : ℕ) + 1 : ℕ∞ω) seedY := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨hdiff, fun h => by simp at h, ?_⟩
      rw [hdeq]
      exact (contDiff_seedVecField_uncurry.of_le (by simp)).comp (contDiff_id.prodMk ih)
    exact_mod_cast hcd

private lemma seedY_eq_kasner_of_nonpos {t : ℝ} (ht : t ≤ 0) : seedY t = seedY0 := by
  let N : ℕ := Nat.ceil |t| + 1
  obtain ⟨_, K, _, hK⟩ := exists_global_bounds_on_slab (N + 1)
  have hN : -((N + 1 : ℕ) : ℝ) < t := by
    have hc : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
    have habs := (abs_le.mp hc).1
    dsimp only [N]; push_cast; linarith
  have hsub : Icc (-((N + 1 : ℕ) : ℝ)) 0 ⊆ Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) :=
    fun x hx => ⟨hx.1, hx.2.trans (by positivity)⟩
  have heqOn : EqOn seedY (fun _ => seedY0) (Icc (-((N + 1 : ℕ) : ℝ)) 0) := by
    apply ODE_solution_unique_of_mem_Icc_left
      (v := seedVecField) (s := fun _ => Set.univ) (K := K)
    · intro s hs; exact (hK s (hsub ⟨le_of_lt hs.1, hs.2⟩)).lipschitzOnWith
    · exact contDiff_seedY.continuous.continuousOn
    · intro s hs; exact (hasDerivAt_seedY s).hasDerivWithinAt
    · intro _ _; trivial
    · exact continuousOn_const
    · intro s hs
      rw [seedVecField_kasner_nonpos hs.2]
      exact (hasDerivAt_const s seedY0).hasDerivWithinAt
    · intro _ _; trivial
    · rw [seedY_eq_slab_on (N := 0) (by norm_num), seedSolSlab_zero 0]
  exact heqOn ⟨le_of_lt hN, ht⟩

/-- Radial metric factor `W(t) = seedY t 0`. -/
def seedW (t : ℝ) : ℝ := seedY t 0

/-- Normalized radial trace component `Π(t) = seedY t 1`. -/
def seedPi (t : ℝ) : ℝ := seedY t 1

/-- Scaled tangential component `T(t) = seedY t 2`. -/
def seedT (t : ℝ) : ℝ := seedY t 2

/-- Global weighted jump bound `‖D F_ψ(t, Y)‖₂ ≤ 4000` for all `t ∈ [0, 4/5]` and `Y ∈ ℝ³`. -/
private lemma norm_seedDVec_seedVecField_le_4000 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (4 / 5)) (Y : Vec3) :
    ‖seedDVec (seedVecField t Y)‖ ≤ 4000 := by
  by_cases hchi : seedBoxChi Y = 0
  · simp [seedVecField, seedDVec, hchi, vec3Mk]
  · obtain ⟨hW0, hW1, hPi0, hPi1, hT0, hT1⟩ := seedBoxChi_support_bounds hchi
    have hchi_nn : 0 ≤ seedBoxChi Y := seedBoxChi_nonneg Y
    have hchi_le : seedBoxChi Y ≤ 1 := seedBoxChi_le_one Y
    have hIsig_nn : 0 ≤ seedIsig t := by
      have h0 : seedIsig 0 = 0 := seedIsig_eq_zero_of_nonpos le_rfl
      have hb := (seedIsig_sub_bounds ht.1).1
      linarith
    have hexp_le : Real.exp (2 * t - 2 * seedIsig t) ≤ (8 : ℝ) := by
      have hle85 : 2 * t - 2 * seedIsig t ≤ (8 / 5 : ℝ) := by linarith [ht.2]
      have he25 : Real.exp (2 / 5 : ℝ) ≤ (5 / 3 : ℝ) := by
        have h1 := Real.add_one_le_exp (-(2 / 5 : ℝ))
        have hpos : 0 < Real.exp (2 / 5 : ℝ) := Real.exp_pos _
        have hmul : (3 / 5 : ℝ) * Real.exp (2 / 5 : ℝ) ≤ 1 := by
          calc (3 / 5 : ℝ) * Real.exp (2 / 5 : ℝ)
              = (-(2 / 5 : ℝ) + 1) * Real.exp (2 / 5 : ℝ) := by ring
            _ ≤ Real.exp (-(2 / 5 : ℝ)) * Real.exp (2 / 5 : ℝ) :=
                mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
            _ = 1 := by rw [← Real.exp_add]; norm_num
        linarith
      have h4 : Real.exp (8 / 5 : ℝ) = (Real.exp (2 / 5 : ℝ)) ^ 4 := by
        have : (8 / 5 : ℝ) = ((4 : ℕ) : ℝ) * (2 / 5 : ℝ) := by norm_num
        rw [this, Real.exp_nat_mul]
      calc Real.exp (2 * t - 2 * seedIsig t)
          ≤ Real.exp (8 / 5 : ℝ) := Real.exp_le_exp.mpr hle85
        _ = (Real.exp (2 / 5 : ℝ)) ^ 4 := h4
        _ ≤ (5 / 3 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he25 4
        _ ≤ 8 := by norm_num
    have hq_nn : 0 ≤ seedQS1Sq t := by unfold seedQS1Sq; positivity
    have hq_le : seedQS1Sq t ≤ 320 := by
      unfold seedQS1Sq; linarith
    have hs_nn : 0 ≤ seedClampedS (Y 0) := by unfold seedClampedS; positivity
    have hs_le : seedClampedS (Y 0) ≤ 2 := by
      unfold seedClampedS
      have hcl : (1 / 4 : ℝ) ≤ clampPos (1 / 4 : ℝ) (Y 0) := le_clampPos (by norm_num) (Y 0)
      have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (clampPos (1 / 4 : ℝ) (Y 0)) := by
        have : (1 / 2 : ℝ) = Real.sqrt (1 / 4 : ℝ) := by
          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]; exact Real.sqrt_le_sqrt hcl
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num at hsq ⊢; linarith
    have hsig_nn : 0 ≤ seedSigma t := seedSigma_nonneg t
    have hsig_le : seedSigma t ≤ 5 / 4 := seedSigma_le t
    have hrho_nn : 0 ≤ seedClampedRho (seedSigma t) (Y 0) (Y 2) := by
      unfold seedClampedRho; positivity
    have hrho_le : seedClampedRho (seedSigma t) (Y 0) (Y 2) ≤ 2 := by
      unfold seedClampedRho
      have hR_le : seedDiscRRaw (seedSigma t) (seedClampedS (Y 0)) (Y 2) ≤ 4 := by
        unfold seedDiscRRaw
        have hst_nn : 0 ≤ seedClampedS (Y 0) * Y 2 := mul_nonneg hs_nn (by linarith)
        nlinarith
      have hcl_le : clampPos (1 / 200 : ℝ)
          (seedDiscRRaw (seedSigma t) (seedClampedS (Y 0)) (Y 2)) ≤ 4 :=
        clampPos_le_of_le (by norm_num) (by norm_num) hR_le
      calc Real.sqrt (clampPos (1 / 200 : ℝ) _)
          ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hcl_le
        _ = 2 := by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    apply (norm_seedDVec_le_l1 (seedVecField t Y)).trans
    simp only [seedVecField, seedRawFWith, PiLp.smul_apply, smul_eq_mul,
      vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two, abs_mul, abs_of_nonneg hchi_nn]
    set s := seedClampedS (Y 0)
    set rho := seedClampedRho (seedSigma t) (Y 0) (Y 2)
    have hF0 : |(1 - Y 0) + (1 / 4 : ℝ) * seedQS1Sq t * Y 1 *
        ((2 * seedSigma t - 3 + 6 * s * Y 2) * Y 1 - 4 * (Y 2) ^ 2)| ≤ 20000 := by
      rw [abs_le]
      have hsT0 : 0 ≤ s * Y 2 := mul_nonneg hs_nn (by linarith)
      have hsT1 : s * Y 2 ≤ 12 / 5 := by nlinarith
      have hbrk0 : -36 ≤ (2 * seedSigma t - 3 + 6 * s * Y 2) * Y 1 - 4 * (Y 2) ^ 2 := by nlinarith
      have hbrk1 : (2 * seedSigma t - 3 + 6 * s * Y 2) * Y 1 - 4 * (Y 2) ^ 2 ≤ 60 := by nlinarith
      have hqPi0 : 0 ≤ (1 / 4 : ℝ) * seedQS1Sq t * Y 1 := by positivity
      have hqPi1 : (1 / 4 : ℝ) * seedQS1Sq t * Y 1 ≤ 256 := by nlinarith
      constructor <;> nlinarith
    have hF1 : |(2 * seedSigma t - 3 + 3 * s * Y 2) * Y 1 + 2 * s * Y 2 - 2 * (Y 2) ^ 2| ≤ 60 := by
      rw [abs_le]
      have hsT0 : 0 ≤ s * Y 2 := mul_nonneg hs_nn (by linarith)
      have hsT1 : s * Y 2 ≤ 12 / 5 := by nlinarith
      constructor <;> nlinarith
    have hF2 : |(seedSigma t - 3) * Y 2 + s * (3 * s * Y 2 + seedSigma t - 2 + 4 * rho)| ≤ 60 := by
      rw [abs_le]
      have hsT0 : 0 ≤ s * Y 2 := mul_nonneg hs_nn (by linarith)
      have hsT1 : s * Y 2 ≤ 12 / 5 := by nlinarith
      constructor <;> nlinarith
    nlinarith [abs_nonneg ((1 - Y 0) + (1 / 4 : ℝ) * seedQS1Sq t * Y 1 *
        ((2 * seedSigma t - 3 + 6 * s * Y 2) * Y 1 - 4 * (Y 2) ^ 2)),
      abs_nonneg ((2 * seedSigma t - 3 + 3 * s * Y 2) * Y 1 + 2 * s * Y 2 - 2 * (Y 2) ^ 2),
      abs_nonneg ((seedSigma t - 3) * Y 2 + s * (3 * s * Y 2 + seedSigma t - 2 + 4 * rho))]


/-! ### 3. Soundness of the 67-segment Chebyshev–Sylvester certificate on `[0, 11/2]` -/

/-- Exact uncutoff region `K₁` where all clamps and `seedBoxChi` are identically `1`. -/
private def SeedK1 (t : ℝ) (Y : Vec3) : Prop :=
  (1 / 2 : ℝ) ≤ Y 0 ∧ Y 0 ≤ 8 ∧
  (1 / 5 : ℝ) ≤ Y 1 ∧ Y 1 ≤ 3 ∧
  (1 / 25 : ℝ) ≤ Y 2 ∧ Y 2 ≤ 11 / 10 ∧
  (1 / 100 : ℝ) ≤ seedDiscRRaw (seedSigma t) ((Real.sqrt (Y 0))⁻¹) (Y 2)

private lemma seedVecField_eq_raw_of_SeedK1 {t : ℝ} {Y : Vec3} (hK : SeedK1 t Y) :
    seedVecField t Y =
      seedRawFWith (seedQS1Sq t) (seedSigma t) (Y 0) (Y 1) (Y 2)
        ((Real.sqrt (Y 0))⁻¹)
        (Real.sqrt (seedDiscRRaw (seedSigma t) ((Real.sqrt (Y 0))⁻¹) (Y 2))) := by
  rcases hK with ⟨hW0, hW1, hPi0, hPi1, hT0, hT1, hR⟩
  unfold seedVecField
  dsimp only
  have hs : seedClampedS (Y 0) = (Real.sqrt (Y 0))⁻¹ := by
    unfold seedClampedS
    rw [clampPos_eq_self (by norm_num) (by linarith)]
  have hrho : seedClampedRho (seedSigma t) (Y 0) (Y 2) =
      Real.sqrt (seedDiscRRaw (seedSigma t) ((Real.sqrt (Y 0))⁻¹) (Y 2)) := by
    unfold seedClampedRho
    rw [hs, clampPos_eq_self (by norm_num) (by linarith)]
  have hchi : seedBoxChi Y = 1 :=
    seedBoxChi_eq_one ⟨hW0, hW1⟩ ⟨hPi0, hPi1⟩ ⟨hT0, hT1⟩
  rw [hs, hrho, hchi, one_smul]

/-- Auxiliary kernel-checked plateau & midpoint-radius sanity predicate on `SeedSeg`. -/
private def checkSegExtra (seg : SeedSeg) : Bool :=
  let q := seedTDen / 4
  let jumpOk : Bool := !seg.hasJump || decide (0 ≤ seg.tPrevNs ∧ seg.t0Ns ≤ 3 * q + 1)
  let radOk : Bool := decide (2 ≤ seg.qmSHiCert - seg.qmSLoCert ∧ seg.rNextB < seg.rCapB)
  let platOk : Bool :=
    decide (seg.sig16 = 5 ∧ 1 ≤ seg.t0Ns ∧ seg.t1Ns ≤ q) ||
    decide (seg.sig16 = 10 ∧ q + 1 ≤ seg.t0Ns ∧ seg.t1Ns ≤ 2 * q) ||
    decide (seg.sig16 = 15 ∧ 2 * q + 1 ≤ seg.t0Ns ∧ seg.t1Ns ≤ 3 * q) ||
    decide (seg.sig16 = 20 ∧ 3 * q + 1 ≤ seg.t0Ns)
  jumpOk && radOk && platOk

private theorem seedSegs_extra_ok : (seedSegs.all checkSegExtra) = true := by decide

private lemma seedSigma_on_seg_of_extra {seg : SeedSeg} (hex : checkSegExtra seg = true) :
    ∀ t ∈ Icc ((seg.t0Ns : ℝ) / (seedTDen : ℝ)) ((seg.t1Ns : ℝ) / (seedTDen : ℝ)),
      seedSigma t = (seg.sig16 : ℝ) / 16 := by
  unfold checkSegExtra at hex
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hex
  rcases hex with ⟨⟨_, _⟩, hp⟩
  intro t ht
  have hTD : (seedTDen : ℝ) = 100000000000 := by norm_num [seedTDen]
  have hq : ((seedTDen / 4 : Int) : ℝ) = 25000000000 := by norm_num [seedTDen]
  have hsum4 : ∑ m ∈ Finset.range 4,
      Real.smoothTransition ((seedTDen : ℝ) * (t - (m : ℝ) / 4)) =
      Real.smoothTransition ((seedTDen : ℝ) * (t - 0 / 4)) +
      Real.smoothTransition ((seedTDen : ℝ) * (t - 1 / 4)) +
      Real.smoothTransition ((seedTDen : ℝ) * (t - 2 / 4)) +
      Real.smoothTransition ((seedTDen : ℝ) * (t - 3 / 4)) := by
    simp [Finset.sum_range_succ]
  unfold seedSigma
  rw [hsum4]
  rcases hp with ((⟨hsig, h0, h1⟩ | ⟨hsig, h0, h1⟩) | ⟨hsig, h0, h1⟩) | ⟨hsig, h0⟩
  · have h0R : (1 : ℝ) ≤ (seg.t0Ns : ℝ) := by exact_mod_cast h0
    have h1R : (seg.t1Ns : ℝ) ≤ 25000000000 := by
      have : (seg.t1Ns : ℝ) ≤ ((seedTDen / 4 : Int) : ℝ) := by exact_mod_cast h1
      linarith
    rw [hsig]; push_cast
    rw [Real.smoothTransition.one_of_one_le (by rw [hTD] at ht ⊢; linarith [ht.1]),
      Real.smoothTransition.zero_of_nonpos (by rw [hTD] at ht ⊢; linarith [ht.2]),
      Real.smoothTransition.zero_of_nonpos (by rw [hTD] at ht ⊢; linarith [ht.2]),
      Real.smoothTransition.zero_of_nonpos (by rw [hTD] at ht ⊢; linarith [ht.2])]
    norm_num
  · have h0R : (25000000001 : ℝ) ≤ (seg.t0Ns : ℝ) := by
      have : ((seedTDen / 4 + 1 : Int) : ℝ) ≤ (seg.t0Ns : ℝ) := by exact_mod_cast h0
      norm_num [seedTDen] at this; exact this
    have h1R : (seg.t1Ns : ℝ) ≤ 50000000000 := by
      have : (seg.t1Ns : ℝ) ≤ ((2 * (seedTDen / 4) : Int) : ℝ) := by exact_mod_cast h1
      norm_num [seedTDen] at this; exact this
    rw [hsig]; push_cast
    rw [Real.smoothTransition.one_of_one_le (by rw [hTD] at ht ⊢; linarith [ht.1]),
      Real.smoothTransition.one_of_one_le (by rw [hTD] at ht ⊢; linarith [ht.1]),
      Real.smoothTransition.zero_of_nonpos (by rw [hTD] at ht ⊢; linarith [ht.2]),
      Real.smoothTransition.zero_of_nonpos (by rw [hTD] at ht ⊢; linarith [ht.2])]
    norm_num
  · have h0R : (50000000001 : ℝ) ≤ (seg.t0Ns : ℝ) := by
      have : ((2 * (seedTDen / 4) + 1 : Int) : ℝ) ≤ (seg.t0Ns : ℝ) := by exact_mod_cast h0
      norm_num [seedTDen] at this; exact this
    have h1R : (seg.t1Ns : ℝ) ≤ 75000000000 := by
      have : (seg.t1Ns : ℝ) ≤ ((3 * (seedTDen / 4) : Int) : ℝ) := by exact_mod_cast h1
      norm_num [seedTDen] at this; exact this
    rw [hsig]; push_cast
    rw [Real.smoothTransition.one_of_one_le (by rw [hTD] at ht ⊢; linarith [ht.1]),
      Real.smoothTransition.one_of_one_le (by rw [hTD] at ht ⊢; linarith [ht.1]),
      Real.smoothTransition.one_of_one_le (by rw [hTD] at ht ⊢; linarith [ht.1]),
      Real.smoothTransition.zero_of_nonpos (by rw [hTD] at ht ⊢; linarith [ht.2])]
    norm_num
  · have h0R : (75000000001 : ℝ) ≤ (seg.t0Ns : ℝ) := by
      have : ((3 * (seedTDen / 4) + 1 : Int) : ℝ) ≤ (seg.t0Ns : ℝ) := by exact_mod_cast h0
      norm_num [seedTDen] at this; exact this
    rw [hsig]; push_cast
    rw [Real.smoothTransition.one_of_one_le (by rw [hTD] at ht ⊢; linarith [ht.1]),
      Real.smoothTransition.one_of_one_le (by rw [hTD] at ht ⊢; linarith [ht.1]),
      Real.smoothTransition.one_of_one_le (by rw [hTD] at ht ⊢; linarith [ht.1]),
      Real.smoothTransition.one_of_one_le (by rw [hTD] at ht ⊢; linarith [ht.1])]
    norm_num

private lemma eval3SEndpoint_spec (p : List Int) (uSign : Int) :
    ((eval3SEndpoint p uSign : Int) : ℝ) = 3 * evalIntPoly p (uSign : ℝ) := by
  induction p with
  | nil => simp [eval3SEndpoint, evalIntPoly]
  | cons c cs ih =>
    simp only [eval3SEndpoint, evalIntPoly]
    push_cast
    rw [ih]
    ring

/-- Running continuous invariant represented by `st : SeedState`. -/
private def SeedStateInv (st : SeedState) : Prop :=
  0 ≤ st.tPrevNs ∧
  0 ≤ st.rB ∧
  (∀ τ ∈ Icc (0 : ℝ) ((st.tPrevNs : ℝ) / (seedTDen : ℝ)), SeedK1 τ (seedY τ)) ∧
  (st.is16Lo : ℝ) / (16 * (seedTDen : ℝ)) ≤
    seedIsig ((st.tPrevNs : ℝ) / (seedTDen : ℝ)) ∧
  seedIsig ((st.tPrevNs : ℝ) / (seedTDen : ℝ)) ≤
    (st.is16Hi : ℝ) / (16 * (seedTDen : ℝ)) ∧
  ‖seedDVec (seedY ((st.tPrevNs : ℝ) / (seedTDen : ℝ)) -
      vec3Mk ((st.w3S : ℝ) / (3 * (seedS : ℝ)))
             ((st.pi3S : ℝ) / (3 * (seedS : ℝ)))
             ((st.t3S : ℝ) / (3 * (seedS : ℝ))))‖ ≤
    (st.rB : ℝ) / (seedB : ℝ)

private lemma initSeedState_inv : SeedStateInv initSeedState := by
  have hSR : (seedS : ℝ) ≠ 0 := ne_of_gt seedS_pos
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro τ hτ
    simp only [initSeedState, Int.cast_zero, zero_div] at hτ
    have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
    subst hτ0
    rw [seedY_eq_kasner_of_nonpos le_rfl]
    unfold SeedK1 seedY0 seedDiscRRaw
    simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two,
      seedSigma_eq_zero_of_nonpos le_rfl, Real.sqrt_one, inv_one]
    norm_num
  · simp [initSeedState, seedIsig_eq_zero_of_nonpos le_rfl]
  · simp [initSeedState, seedIsig_eq_zero_of_nonpos le_rfl]
  · simp only [initSeedState, Int.cast_zero, zero_div, seedY_eq_kasner_of_nonpos le_rfl]
    have hw : ((3 * seedS : Int) : ℝ) / (3 * (seedS : ℝ)) = 1 := by push_cast; field_simp [hSR]
    have hpi : ((4 * seedS : Int) : ℝ) / (3 * (seedS : ℝ)) = (4 / 3 : ℝ) := by
      push_cast; field_simp [hSR]
    rw [hw, hpi]
    change ‖seedDVec (seedY0 - seedY0)‖ ≤ 0
    simp [seedDVec, vec3Mk]

private lemma pq_approx_bound
    {qmSLo qmSHi aS pqDiffB dqBCert : Int} {zm α u pqVal : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1)
    (hqPos : 0 < qmSLo)
    (hqRad2 : 2 ≤ qmSHi - qmSLo)
    (hqLo : (qmSLo : ℝ) / (seedS : ℝ) ≤ (3969 / 100 : ℝ) * Real.exp zm)
    (hqHi : (3969 / 100 : ℝ) * Real.exp zm ≤ (qmSHi : ℝ) / (seedS : ℝ))
    (ha_abs : |α| ≤ (1 / 16 : ℝ))
    (haS_lo : (aS : ℝ) / (seedS : ℝ) ≤ α)
    (haS_hi : α ≤ ((aS : ℝ) + 1) / (seedS : ℝ))
    (hpqDiff :
      |pqVal - (((qmSLo + qmSHi) / 2 : Int) : ℝ) / (seedS : ℝ) *
        (1 + ((aS : ℝ) / (seedS : ℝ)) * u +
          (((edivLo (aS * aS) (2 * seedS) : Int) : ℝ) / (seedS : ℝ)) * u ^ 2 +
          (((edivLo (edivLo (aS * aS) (2 * seedS) * aS) (3 * seedS) : Int) : ℝ) / (seedS : ℝ)) * u ^ 3 +
          (((edivLo (edivLo (edivLo (aS * aS) (2 * seedS) * aS) (3 * seedS) * aS) (4 * seedS) : Int) : ℝ) / (seedS : ℝ)) * u ^ 4)| ≤
        (pqDiffB : ℝ) / (seedB : ℝ))
    (hdqCert :
      pqDiffB + edivHi ((qmSHi - qmSLo) * 17 * seedB) (16 * seedS) +
        edivHi (qmSHi * (edivHi ((|aS| + 1) ^ 5) (100 * (seedS ^ 4)) + 7) * seedB)
          (seedS * seedS) ≤ dqBCert) :
    |(3969 / 100 : ℝ) * Real.exp (zm + α * u) - pqVal| ≤
      (dqBCert : ℝ) / (seedB : ℝ) := by
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hS : (0 : Int) < seedS := by decide
  have hu1 : |u| ≤ 1 := abs_le.mpr hu
  set Q : ℝ := (3969 / 100 : ℝ) * Real.exp zm
  set qmMid : Int := (qmSLo + qmSHi) / 2
  set qmRad : Int := qmSHi - qmSLo
  have hQ_nn : 0 ≤ Q := by dsimp only [Q]; positivity
  -- 1) Midpoint error `|Q - qmMid / S| * exp(α u) ≤ edivHi(qmRad * 17 * B, 16 * S) / B`
  have hmid_dist : |Q - (qmMid : ℝ) / (seedS : ℝ)| ≤ ((qmRad : ℝ) + 1) / (2 * (seedS : ℝ)) := by
    have hdiv2 := Int.mul_ediv_add_emod (qmSLo + qmSHi) 2
    have hmod2 : (qmSLo + qmSHi) % 2 < 2 := Int.emod_lt_of_pos _ (by decide)
    have hmod0 : 0 ≤ (qmSLo + qmSHi) % 2 := Int.emod_nonneg _ (by decide)
    have hm1 : 2 * qmMid ≤ qmSLo + qmSHi := by dsimp only [qmMid]; linarith
    have hm2 : qmSLo + qmSHi ≤ 2 * qmMid + 1 := by dsimp only [qmMid]; linarith
    have hm1R : 2 * (qmMid : ℝ) ≤ (qmSLo : ℝ) + (qmSHi : ℝ) := by exact_mod_cast hm1
    have hm2R : (qmSLo : ℝ) + (qmSHi : ℝ) ≤ 2 * (qmMid : ℝ) + 1 := by exact_mod_cast hm2
    have hradR : (qmRad : ℝ) = (qmSHi : ℝ) - (qmSLo : ℝ) := by dsimp only [qmRad]; push_cast; ring
    rw [abs_le]
    have hqLo' : (qmSLo : ℝ) ≤ Q * (seedS : ℝ) := (div_le_iff₀ hSR).mp hqLo
    have hqHi' : Q * (seedS : ℝ) ≤ (qmSHi : ℝ) := (le_div_iff₀ hSR).mp hqHi
    constructor
    · have : -(((qmRad : ℝ) + 1) / (2 * (seedS : ℝ))) * (seedS : ℝ) ≤
          (Q - (qmMid : ℝ) / (seedS : ℝ)) * (seedS : ℝ) := by
        have hlhs : -(((qmRad : ℝ) + 1) / (2 * (seedS : ℝ))) * (seedS : ℝ) =
            -((qmRad : ℝ) + 1) / 2 := by field_simp [ne_of_gt hSR]
        have hrhs : (Q - (qmMid : ℝ) / (seedS : ℝ)) * (seedS : ℝ) =
            Q * (seedS : ℝ) - (qmMid : ℝ) := by field_simp [ne_of_gt hSR]
        rw [hlhs, hrhs]; linarith
      exact le_of_mul_le_mul_right this hSR
    · have : (Q - (qmMid : ℝ) / (seedS : ℝ)) * (seedS : ℝ) ≤
          (((qmRad : ℝ) + 1) / (2 * (seedS : ℝ))) * (seedS : ℝ) := by
        have hrhs : (((qmRad : ℝ) + 1) / (2 * (seedS : ℝ))) * (seedS : ℝ) =
            ((qmRad : ℝ) + 1) / 2 := by field_simp [ne_of_gt hSR]
        have hlhs : (Q - (qmMid : ℝ) / (seedS : ℝ)) * (seedS : ℝ) =
            Q * (seedS : ℝ) - (qmMid : ℝ) := by field_simp [ne_of_gt hSR]
        rw [hlhs, hrhs]; linarith
      exact le_of_mul_le_mul_right this hSR
  have hau_abs : |α * u| ≤ (1 / 16 : ℝ) := by
    rw [abs_mul]
    calc |α| * |u|
        ≤ (1 / 16) * 1 := mul_le_mul ha_abs hu1 (abs_nonneg _) (by norm_num)
      _ = 1 / 16 := mul_one _
  have hexp_au : Real.exp (α * u) ≤ (16 / 15 : ℝ) := by
    have hle : α * u ≤ (1 / 16 : ℝ) := (le_abs_self _).trans hau_abs
    have he16 : Real.exp (1 / 16 : ℝ) ≤ (16 / 15 : ℝ) := by
      have h1 := Real.add_one_le_exp (-(1 / 16 : ℝ))
      have hp : 0 < Real.exp (1 / 16 : ℝ) := Real.exp_pos _
      have hm : (15 / 16 : ℝ) * Real.exp (1 / 16 : ℝ) ≤ 1 := by
        calc (15 / 16 : ℝ) * Real.exp (1 / 16 : ℝ)
            = (-(1 / 16 : ℝ) + 1) * Real.exp (1 / 16 : ℝ) := by ring
          _ ≤ Real.exp (-(1 / 16 : ℝ)) * Real.exp (1 / 16 : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt hp)
          _ = 1 := by rw [← Real.exp_add]; norm_num
      linarith
    exact (Real.exp_le_exp.mpr hle).trans he16
  have hrad_term :
      |(Q - (qmMid : ℝ) / (seedS : ℝ)) * Real.exp (α * u)| ≤
        ((edivHi (qmRad * 17 * seedB) (16 * seedS) : Int) : ℝ) / (seedB : ℝ) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hrad2R : (2 : ℝ) ≤ (qmRad : ℝ) := by exact_mod_cast hqRad2
    have h17 : (((qmRad : ℝ) + 1) / (2 * (seedS : ℝ))) * (16 / 15 : ℝ) ≤
        ((qmRad : ℝ) * 17) / (16 * (seedS : ℝ)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hSR, hrad2R]
    have hhi := div_le_edivHi (qmRad * 17 * seedB) (16 * seedS) (by positivity)
    calc |Q - (qmMid : ℝ) / (seedS : ℝ)| * Real.exp (α * u)
        ≤ (((qmRad : ℝ) + 1) / (2 * (seedS : ℝ))) * (16 / 15 : ℝ) :=
          mul_le_mul hmid_dist hexp_au (le_of_lt (Real.exp_pos _)) (by positivity)
      _ ≤ ((qmRad : ℝ) * 17) / (16 * (seedS : ℝ)) := h17
      _ = (((qmRad * 17 * seedB : Int) : ℝ) / ((16 * seedS : Int) : ℝ)) / (seedB : ℝ) := by
          push_cast; field_simp [ne_of_gt hSR, ne_of_gt hBR]
      _ ≤ ((edivHi (qmRad * 17 * seedB) (16 * seedS) : Int) : ℝ) / (seedB : ℝ) :=
          div_le_div_of_nonneg_right hhi (le_of_lt hBR)
  -- 2) 5-term Taylor + rounding error on `exp(α * u)`
  set a2S : Int := edivLo (aS * aS) (2 * seedS)
  set a3S : Int := edivLo (a2S * aS) (3 * seedS)
  set a4S : Int := edivLo (a3S * aS) (4 * seedS)
  set P4 : ℝ := 1 + ((aS : ℝ) / (seedS : ℝ)) * u + ((a2S : ℝ) / (seedS : ℝ)) * u ^ 2 +
    ((a3S : ℝ) / (seedS : ℝ)) * u ^ 3 + ((a4S : ℝ) / (seedS : ℝ)) * u ^ 4
  have haS_diff : |α - (aS : ℝ) / (seedS : ℝ)| ≤ 1 / (seedS : ℝ) := by
    rw [abs_le]
    constructor
    · have h1S : 0 ≤ 1 / (seedS : ℝ) := by positivity
      linarith [haS_lo]
    · rw [add_div] at haS_hi; linarith
  have haS_bound : |(aS : ℝ) / (seedS : ℝ)| ≤ (1 / 8 : ℝ) := by
    have h1 : |(aS : ℝ) / (seedS : ℝ)| ≤ |α| + |α - (aS : ℝ) / (seedS : ℝ)| := by
      calc |(aS : ℝ) / (seedS : ℝ)| = |α - (α - (aS : ℝ) / (seedS : ℝ))| := by ring_nf
        _ ≤ |α| + |α - (aS : ℝ) / (seedS : ℝ)| := abs_sub _ _
    have h1S : 1 / (seedS : ℝ) ≤ (1 / 16 : ℝ) := by norm_num [seedS]
    linarith
  have hd2 : |α ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ)| ≤ 2 / (seedS : ℝ) := by
    have hlo := edivLo_le_div (aS * aS) (2 * seedS) (by positivity)
    have hhi : ((aS * aS : Int) : ℝ) / ((2 * seedS : Int) : ℝ) ≤ (a2S : ℝ) + 1 := by
      dsimp only [a2S]
      unfold edivLo
      have hd : (0 : Int) < 2 * seedS := by decide
      have hm := Int.emod_lt_of_pos (aS * aS) hd
      have hdiv := Int.mul_ediv_add_emod (aS * aS) (2 * seedS)
      rw [div_le_iff₀ (by exact_mod_cast hd)]
      have hle : aS * aS ≤ ((aS * aS) / (2 * seedS) + 1) * (2 * seedS) := by linarith
      have hc : ((((aS * aS) / (2 * seedS) + 1) * (2 * seedS) : Int) : ℝ) =
          ((((aS * aS) / (2 * seedS) : Int) : ℝ) + 1) * ((2 * seedS : Int) : ℝ) := by
        push_cast; ring
      rw [← hc]; exact_mod_cast hle
    have hround : |((aS : ℝ) / (seedS : ℝ)) ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ)| ≤ 1 / (seedS : ℝ) := by
      have heq : (((aS * aS : Int) : ℝ) / ((2 * seedS : Int) : ℝ)) / (seedS : ℝ) =
          ((aS : ℝ) / (seedS : ℝ)) ^ 2 / 2 := by push_cast; field_simp [ne_of_gt hSR]
      have h1 := div_le_div_of_nonneg_right hlo (le_of_lt hSR)
      have h2 := div_le_div_of_nonneg_right hhi (le_of_lt hSR)
      rw [heq] at h1 h2; rw [add_div] at h2
      rw [abs_le]; constructor <;> linarith
    have halg : |α ^ 2 / 2 - ((aS : ℝ) / (seedS : ℝ)) ^ 2 / 2| ≤ 1 / (seedS : ℝ) := by
      have hfac : α ^ 2 / 2 - ((aS : ℝ) / (seedS : ℝ)) ^ 2 / 2 =
          ((α + (aS : ℝ) / (seedS : ℝ)) / 2) * (α - (aS : ℝ) / (seedS : ℝ)) := by ring
      rw [hfac, abs_mul]
      have hsum : |(α + (aS : ℝ) / (seedS : ℝ)) / 2| ≤ 1 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := abs_add_le α ((aS : ℝ) / (seedS : ℝ)); linarith
      calc _ ≤ 1 * (1 / (seedS : ℝ)) :=
            mul_le_mul hsum haS_diff (abs_nonneg _) zero_le_one
        _ = 1 / (seedS : ℝ) := one_mul _
    calc |α ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ)|
        = |(α ^ 2 / 2 - ((aS : ℝ) / (seedS : ℝ)) ^ 2 / 2) +
            (((aS : ℝ) / (seedS : ℝ)) ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 1 / (seedS : ℝ) + 1 / (seedS : ℝ) := add_le_add halg hround
      _ = 2 / (seedS : ℝ) := by ring
  have ha2_bound : |(a2S : ℝ) / (seedS : ℝ)| ≤ 1 := by
    have h1 : |(a2S : ℝ) / (seedS : ℝ)| ≤ |α ^ 2 / 2| + |α ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ)| := by
      calc |(a2S : ℝ) / (seedS : ℝ)| = |α ^ 2 / 2 - (α ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ))| := by ring_nf
        _ ≤ _ := abs_sub _ _
    have h2 : |α ^ 2 / 2| ≤ (1 / 512 : ℝ) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
      have := pow_le_pow_left₀ (abs_nonneg α) ha_abs 2; linarith
    have h2S : 2 / (seedS : ℝ) ≤ (1 / 2 : ℝ) := by norm_num [seedS]
    linarith
  have helper_edivLo_round : ∀ (num : Int) (k : Int), 0 < k →
      |((num : ℝ) / ((k * seedS : Int) : ℝ)) / (seedS : ℝ) -
        ((edivLo num (k * seedS) : Int) : ℝ) / (seedS : ℝ)| ≤ 1 / (seedS : ℝ) := by
    intro num k hk
    have hks : (0 : Int) < k * seedS := mul_pos hk hS
    have hlo := div_le_div_of_nonneg_right (edivLo_le_div num (k * seedS) hks) (le_of_lt hSR)
    have hhi : (((num : ℝ) / ((k * seedS : Int) : ℝ)) / (seedS : ℝ)) ≤
        (((edivLo num (k * seedS) : Int) : ℝ) + 1) / (seedS : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hSR)
      unfold edivLo
      rw [div_le_iff₀ (by exact_mod_cast hks)]
      have hm := Int.emod_lt_of_pos num hks
      have hdiv := Int.mul_ediv_add_emod num (k * seedS)
      have hle : num ≤ (num / (k * seedS) + 1) * (k * seedS) := by linarith
      have hc : (((num / (k * seedS) + 1) * (k * seedS) : Int) : ℝ) =
          (((num / (k * seedS) : Int) : ℝ) + 1) * ((k * seedS : Int) : ℝ) := by push_cast; ring
      rw [← hc]; exact_mod_cast hle
    rw [add_div] at hhi
    rw [abs_le]; constructor <;> linarith
  have hd3 : |α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ)| ≤ 2 / (seedS : ℝ) := by
    have hr3 := helper_edivLo_round (a2S * aS) 3 (by decide)
    have heq3 : (((a2S * aS : Int) : ℝ) / ((3 * seedS : Int) : ℝ)) / (seedS : ℝ) =
        ((a2S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 3 := by
      push_cast; field_simp [ne_of_gt hSR]
    rw [heq3] at hr3
    have hdiff3 : |α ^ 3 / 6 - ((a2S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 3| ≤
        1 / (seedS : ℝ) := by
      have hid : α ^ 3 / 6 - ((a2S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 3 =
          (α / 3) * (α ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ)) +
          (((a2S : ℝ) / (seedS : ℝ)) / 3) * (α - (aS : ℝ) / (seedS : ℝ)) := by ring
      rw [hid]
      have ha_t1 : |(α / 3) * (α ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ))| ≤
          (1 / 24 : ℝ) * (2 / (seedS : ℝ)) := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact mul_le_mul (by linarith) hd2 (abs_nonneg _) (by norm_num)
      have ha_t2 : |(((a2S : ℝ) / (seedS : ℝ)) / 3) * (α - (aS : ℝ) / (seedS : ℝ))| ≤
          (1 / 3 : ℝ) * (1 / (seedS : ℝ)) := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        exact mul_le_mul (by linarith) haS_diff (abs_nonneg _) (by norm_num)
      have htri := abs_add_le ((α / 3) * (α ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ)))
        ((((a2S : ℝ) / (seedS : ℝ)) / 3) * (α - (aS : ℝ) / (seedS : ℝ)))
      have hcomb : (1 / 24 : ℝ) * (2 / (seedS : ℝ)) + (1 / 3 : ℝ) * (1 / (seedS : ℝ)) ≤
          1 / (seedS : ℝ) := by
        have h1S : 0 ≤ 1 / (seedS : ℝ) := by positivity
        have heq_c : (1 / 24 : ℝ) * (2 / (seedS : ℝ)) + (1 / 3 : ℝ) * (1 / (seedS : ℝ)) =
            (5 / 12 : ℝ) * (1 / (seedS : ℝ)) := by ring
        linarith
      linarith
    have htri := abs_add_le
      (α ^ 3 / 6 - ((a2S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 3)
      (((a2S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 3 - (a3S : ℝ) / (seedS : ℝ))
    have hr3' : |((a2S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 3 -
        (a3S : ℝ) / (seedS : ℝ)| ≤ 1 / (seedS : ℝ) := hr3
    have h2eq : 1 / (seedS : ℝ) + 1 / (seedS : ℝ) = 2 / (seedS : ℝ) := by ring
    have hrew : α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ) =
        (α ^ 3 / 6 - ((a2S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 3) +
        (((a2S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 3 - (a3S : ℝ) / (seedS : ℝ)) := by
      ring
    rw [hrew]; linarith
  have ha3_bound : |(a3S : ℝ) / (seedS : ℝ)| ≤ 1 := by
    have h1 : |(a3S : ℝ) / (seedS : ℝ)| ≤ |α ^ 3 / 6| + |α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ)| := by
      calc |(a3S : ℝ) / (seedS : ℝ)| = |α ^ 3 / 6 - (α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ))| := by ring_nf
        _ ≤ _ := abs_sub _ _
    have h2 : |α ^ 3 / 6| ≤ (1 / 6 : ℝ) := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow]
      have := pow_le_pow_left₀ (abs_nonneg α) (ha_abs.trans (by norm_num : (1 / 16 : ℝ) ≤ 1)) 3
      linarith
    have h2S : 2 / (seedS : ℝ) ≤ (1 / 2 : ℝ) := by norm_num [seedS]
    linarith
  have hd4 : |α ^ 4 / 24 - (a4S : ℝ) / (seedS : ℝ)| ≤ 2 / (seedS : ℝ) := by
    have hr4 := helper_edivLo_round (a3S * aS) 4 (by decide)
    have heq4 : (((a3S * aS : Int) : ℝ) / ((4 * seedS : Int) : ℝ)) / (seedS : ℝ) =
        ((a3S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 4 := by
      push_cast; field_simp [ne_of_gt hSR]
    rw [heq4] at hr4
    have hdiff4 : |α ^ 4 / 24 - ((a3S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 4| ≤
        1 / (seedS : ℝ) := by
      have hid : α ^ 4 / 24 - ((a3S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 4 =
          (α / 4) * (α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ)) +
          (((a3S : ℝ) / (seedS : ℝ)) / 4) * (α - (aS : ℝ) / (seedS : ℝ)) := by ring
      rw [hid]
      have ha_t1 : |(α / 4) * (α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ))| ≤
          (1 / 32 : ℝ) * (2 / (seedS : ℝ)) := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact mul_le_mul (by linarith) hd3 (abs_nonneg _) (by norm_num)
      have ha_t2 : |(((a3S : ℝ) / (seedS : ℝ)) / 4) * (α - (aS : ℝ) / (seedS : ℝ))| ≤
          (1 / 4 : ℝ) * (1 / (seedS : ℝ)) := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact mul_le_mul (by linarith) haS_diff (abs_nonneg _) (by norm_num)
      have htri := abs_add_le ((α / 4) * (α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ)))
        ((((a3S : ℝ) / (seedS : ℝ)) / 4) * (α - (aS : ℝ) / (seedS : ℝ)))
      have hcomb : (1 / 32 : ℝ) * (2 / (seedS : ℝ)) + (1 / 4 : ℝ) * (1 / (seedS : ℝ)) ≤
          1 / (seedS : ℝ) := by
        have h1S : 0 ≤ 1 / (seedS : ℝ) := by positivity
        have heq_c : (1 / 32 : ℝ) * (2 / (seedS : ℝ)) + (1 / 4 : ℝ) * (1 / (seedS : ℝ)) =
            (5 / 16 : ℝ) * (1 / (seedS : ℝ)) := by ring
        linarith
      linarith
    have htri := abs_add_le
      (α ^ 4 / 24 - ((a3S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 4)
      (((a3S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 4 - (a4S : ℝ) / (seedS : ℝ))
    have hr4' : |((a3S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 4 -
        (a4S : ℝ) / (seedS : ℝ)| ≤ 1 / (seedS : ℝ) := hr4
    have h2eq : 1 / (seedS : ℝ) + 1 / (seedS : ℝ) = 2 / (seedS : ℝ) := by ring
    have hrew : α ^ 4 / 24 - (a4S : ℝ) / (seedS : ℝ) =
        (α ^ 4 / 24 - ((a3S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 4) +
        (((a3S : ℝ) / (seedS : ℝ)) * ((aS : ℝ) / (seedS : ℝ)) / 4 - (a4S : ℝ) / (seedS : ℝ)) := by
      ring
    rw [hrew]; linarith
  have hexp5 : |Real.exp (α * u) - P4| ≤
      (((edivHi ((|aS| + 1) ^ 5) (100 * (seedS ^ 4)) + 7 : Int)) : ℝ) / (seedS : ℝ) := by
    have hb5 := Real.exp_bound (hau_abs.trans (by norm_num : (1 / 16 : ℝ) ≤ 1)) (n := 5) (by decide)
    have hsum5 : ∑ m ∈ Finset.range 5, (α * u) ^ m / (m.factorial : ℝ) =
        1 + α * u + (α ^ 2 / 2) * u ^ 2 + (α ^ 3 / 6) * u ^ 3 + (α ^ 4 / 24) * u ^ 4 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      ring
    rw [hsum5] at hb5
    have hfac5 : ((Nat.succ 5 : ℝ) / ((Nat.factorial 5 : ℝ) * ((5 : ℕ) : ℝ))) = (1 / 100 : ℝ) := by
      norm_num [Nat.factorial]
    rw [hfac5] at hb5
    have ha_aAbs : |α| ≤ (((|aS| + 1 : Int) : ℝ) / (seedS : ℝ)) := by
      have h1 : |α| ≤ |α - (aS : ℝ) / (seedS : ℝ)| + |(aS : ℝ) / (seedS : ℝ)| := by
        calc |α| = |(α - (aS : ℝ) / (seedS : ℝ)) + (aS : ℝ) / (seedS : ℝ)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      have h2 : |(aS : ℝ) / (seedS : ℝ)| = |(aS : ℝ)| / (seedS : ℝ) := by
        rw [abs_div, abs_of_pos hSR]
      push_cast; rw [add_div]; linarith
    have hau5 : |α * u| ^ 5 * (1 / 100 : ℝ) ≤
        ((edivHi ((|aS| + 1) ^ 5) (100 * (seedS ^ 4)) : Int) : ℝ) / (seedS : ℝ) := by
      have hp1 : |α * u| ≤ (((|aS| + 1 : Int) : ℝ) / (seedS : ℝ)) := by
        rw [abs_mul]
        calc |α| * |u| ≤ (((|aS| + 1 : Int) : ℝ) / (seedS : ℝ)) * 1 :=
              mul_le_mul ha_aAbs hu1 (abs_nonneg _) (by positivity)
          _ = _ := mul_one _
      have hp5 := pow_le_pow_left₀ (abs_nonneg _) hp1 5
      have hhi := div_le_edivHi ((|aS| + 1) ^ 5) (100 * (seedS ^ 4)) (by positivity)
      calc |α * u| ^ 5 * (1 / 100 : ℝ)
          ≤ ((((|aS| + 1 : Int) : ℝ) / (seedS : ℝ)) ^ 5) * (1 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_right hp5 (by norm_num)
        _ = ((((|aS| + 1) ^ 5 : Int) : ℝ) / ((100 * (seedS ^ 4) : Int) : ℝ)) / (seedS : ℝ) := by
            push_cast; rw [div_pow]; field_simp [ne_of_gt hSR]
        _ ≤ ((edivHi ((|aS| + 1) ^ 5) (100 * (seedS ^ 4)) : Int) : ℝ) / (seedS : ℝ) :=
            div_le_div_of_nonneg_right hhi (le_of_lt hSR)
    have hpoly_round : |(1 + α * u + (α ^ 2 / 2) * u ^ 2 + (α ^ 3 / 6) * u ^ 3 + (α ^ 4 / 24) * u ^ 4) - P4| ≤
        7 / (seedS : ℝ) := by
      dsimp only [P4]
      have hrew : (1 + α * u + (α ^ 2 / 2) * u ^ 2 + (α ^ 3 / 6) * u ^ 3 + (α ^ 4 / 24) * u ^ 4) -
          (1 + ((aS : ℝ) / (seedS : ℝ)) * u + ((a2S : ℝ) / (seedS : ℝ)) * u ^ 2 +
            ((a3S : ℝ) / (seedS : ℝ)) * u ^ 3 + ((a4S : ℝ) / (seedS : ℝ)) * u ^ 4) =
          (α - (aS : ℝ) / (seedS : ℝ)) * u +
          ((α ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ)) * u ^ 2 +
            ((α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ)) * u ^ 3 +
              (α ^ 4 / 24 - (a4S : ℝ) / (seedS : ℝ)) * u ^ 4)) := by ring
      rw [hrew]
      have hu_pow : ∀ k : ℕ, |u ^ k| ≤ 1 := fun k => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) hu1
      have t1 : |(α - (aS : ℝ) / (seedS : ℝ)) * u| ≤ 1 / (seedS : ℝ) := by
        rw [abs_mul]
        exact (mul_le_mul haS_diff hu1 (abs_nonneg _) (by positivity)).trans (mul_one _).le
      have t2 : |(α ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ)) * u ^ 2| ≤ 2 / (seedS : ℝ) := by
        rw [abs_mul]
        exact (mul_le_mul hd2 (hu_pow 2) (abs_nonneg _) (by positivity)).trans (mul_one _).le
      have t3 : |(α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ)) * u ^ 3| ≤ 2 / (seedS : ℝ) := by
        rw [abs_mul]
        exact (mul_le_mul hd3 (hu_pow 3) (abs_nonneg _) (by positivity)).trans (mul_one _).le
      have t4 : |(α ^ 4 / 24 - (a4S : ℝ) / (seedS : ℝ)) * u ^ 4| ≤ 2 / (seedS : ℝ) := by
        rw [abs_mul]
        exact (mul_le_mul hd4 (hu_pow 4) (abs_nonneg _) (by positivity)).trans (mul_one _).le
      have a1 := abs_add_le ((α - (aS : ℝ) / (seedS : ℝ)) * u)
        ((α ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ)) * u ^ 2 +
          ((α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ)) * u ^ 3 +
            (α ^ 4 / 24 - (a4S : ℝ) / (seedS : ℝ)) * u ^ 4))
      have a2 := abs_add_le ((α ^ 2 / 2 - (a2S : ℝ) / (seedS : ℝ)) * u ^ 2)
        ((α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ)) * u ^ 3 +
          (α ^ 4 / 24 - (a4S : ℝ) / (seedS : ℝ)) * u ^ 4)
      have a3 := abs_add_le ((α ^ 3 / 6 - (a3S : ℝ) / (seedS : ℝ)) * u ^ 3)
        ((α ^ 4 / 24 - (a4S : ℝ) / (seedS : ℝ)) * u ^ 4)
      have h7 : 1 / (seedS : ℝ) + (2 / (seedS : ℝ) + (2 / (seedS : ℝ) + 2 / (seedS : ℝ))) =
          7 / (seedS : ℝ) := by ring
      linarith
    have htri := abs_add_le
      (Real.exp (α * u) - (1 + α * u + (α ^ 2 / 2) * u ^ 2 + (α ^ 3 / 6) * u ^ 3 + (α ^ 4 / 24) * u ^ 4))
      ((1 + α * u + (α ^ 2 / 2) * u ^ 2 + (α ^ 3 / 6) * u ^ 3 + (α ^ 4 / 24) * u ^ 4) - P4)
    have hrew : Real.exp (α * u) - P4 =
        (Real.exp (α * u) - (1 + α * u + (α ^ 2 / 2) * u ^ 2 + (α ^ 3 / 6) * u ^ 3 + (α ^ 4 / 24) * u ^ 4)) +
        ((1 + α * u + (α ^ 2 / 2) * u ^ 2 + (α ^ 3 / 6) * u ^ 3 + (α ^ 4 / 24) * u ^ 4) - P4) := by ring
    rw [hrew]
    calc _ ≤ ((edivHi ((|aS| + 1) ^ 5) (100 * (seedS ^ 4)) : Int) : ℝ) / (seedS : ℝ) +
            7 / (seedS : ℝ) := htri.trans (add_le_add (hb5.trans hau5) hpoly_round)
      _ = (((edivHi ((|aS| + 1) ^ 5) (100 * (seedS ^ 4)) + 7 : Int)) : ℝ) / (seedS : ℝ) := by
          push_cast; ring
  have hmid_nn : 0 ≤ (qmMid : ℝ) / (seedS : ℝ) := by
    have hlo_pos : 0 < qmSLo := hqPos
    have hhi_ge : qmSLo ≤ qmSHi := by linarith
    have hm_nn : 0 ≤ qmMid := Int.ediv_nonneg (by linarith) (by decide)
    exact div_nonneg (by exact_mod_cast hm_nn) (le_of_lt hSR)
  have hmid_le_hi : (qmMid : ℝ) / (seedS : ℝ) ≤ (qmSHi : ℝ) / (seedS : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hSR)
    have hhi_ge : qmSLo ≤ qmSHi := by linarith
    have hdiv2 := Int.mul_ediv_add_emod (qmSLo + qmSHi) 2
    have hmod0 : 0 ≤ (qmSLo + qmSHi) % 2 := Int.emod_nonneg _ (by decide)
    have hm_le : qmMid ≤ qmSHi := by dsimp only [qmMid]; linarith
    exact_mod_cast hm_le
  set a5ErrS : Int := edivHi ((|aS| + 1) ^ 5) (100 * (seedS ^ 4)) + 7
  have htail_term : |((qmMid : ℝ) / (seedS : ℝ)) * (Real.exp (α * u) - P4)| ≤
      ((edivHi (qmSHi * a5ErrS * seedB) (seedS * seedS) : Int) : ℝ) / (seedB : ℝ) := by
    rw [abs_mul, abs_of_nonneg hmid_nn]
    have hhi := div_le_edivHi (qmSHi * a5ErrS * seedB) (seedS * seedS) (by positivity)
    calc ((qmMid : ℝ) / (seedS : ℝ)) * |Real.exp (α * u) - P4|
        ≤ ((qmSHi : ℝ) / (seedS : ℝ)) * ((a5ErrS : ℝ) / (seedS : ℝ)) :=
          mul_le_mul hmid_le_hi hexp5 (abs_nonneg _) (hmid_nn.trans hmid_le_hi)
      _ = (((qmSHi * a5ErrS * seedB : Int) : ℝ) / ((seedS * seedS : Int) : ℝ)) / (seedB : ℝ) := by
          push_cast; field_simp [ne_of_gt hSR, ne_of_gt hBR]
      _ ≤ ((edivHi (qmSHi * a5ErrS * seedB) (seedS * seedS) : Int) : ℝ) / (seedB : ℝ) :=
          div_le_div_of_nonneg_right hhi (le_of_lt hBR)
  -- Combine all 3 pieces!
  have hexp_split : (3969 / 100 : ℝ) * Real.exp (zm + α * u) - pqVal =
      (Q - (qmMid : ℝ) / (seedS : ℝ)) * Real.exp (α * u) +
      (((qmMid : ℝ) / (seedS : ℝ)) * (Real.exp (α * u) - P4) +
        (((qmMid : ℝ) / (seedS : ℝ)) * P4 - pqVal)) := by
    dsimp only [Q]; rw [Real.exp_add]; ring
  rw [hexp_split]
  have hpqDiff' : |((qmMid : ℝ) / (seedS : ℝ)) * P4 - pqVal| ≤ (pqDiffB : ℝ) / (seedB : ℝ) := by
    rw [abs_sub_comm]; exact hpqDiff
  have h1 := abs_add_le ((Q - (qmMid : ℝ) / (seedS : ℝ)) * Real.exp (α * u))
    (((qmMid : ℝ) / (seedS : ℝ)) * (Real.exp (α * u) - P4) +
      (((qmMid : ℝ) / (seedS : ℝ)) * P4 - pqVal))
  have h2 := abs_add_le (((qmMid : ℝ) / (seedS : ℝ)) * (Real.exp (α * u) - P4))
    (((qmMid : ℝ) / (seedS : ℝ)) * P4 - pqVal)
  have hdqR : ((pqDiffB + edivHi (qmRad * 17 * seedB) (16 * seedS) +
      edivHi (qmSHi * a5ErrS * seedB) (seedS * seedS) : Int) : ℝ) ≤ (dqBCert : ℝ) := by
    exact_mod_cast hdqCert
  have hdq_div := div_le_div_of_nonneg_right hdqR (le_of_lt hBR)
  push_cast at hdq_div
  rw [add_div, add_div] at hdq_div
  linarith

private lemma seedDVec_add (u v : Vec3) : seedDVec (u + v) = seedDVec u + seedDVec v := by
  ext i; fin_cases i <;> simp [seedDVec] <;> ring

private lemma seedDVec_sub (u v : Vec3) : seedDVec (u - v) = seedDVec u - seedDVec v := by
  ext i; fin_cases i <;> simp [seedDVec] <;> ring

private lemma hasDerivAt_seedDVec {f : ℝ → Vec3} {f' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => seedDVec (f s)) (seedDVec f') t := by
  have h0 := (hasDerivAt_vec3_apply hf 0).div_const (8 : ℝ)
  have h1 := hasDerivAt_vec3_apply hf 1
  have h2 := (hasDerivAt_vec3_apply hf 2).const_mul (2 : ℝ)
  exact hasDerivAt_vec3Mk h0 h1 h2

private lemma norm_seedDVec_seedY_sub_le {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ (4 / 5 : ℝ)) :
    ‖seedDVec (seedY b - seedY a)‖ ≤ 4000 * (b - a) := by
  set v : Vec3 := seedDVec (seedY b - seedY a)
  by_cases hv : ‖v‖ = 0
  · rw [hv]; positivity
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    set φ : ℝ → ℝ := fun t => inner ℝ (seedDVec (seedY t) - seedDVec (seedY a)) v -
      4000 * ‖v‖ * (t - a)
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
        (inner ℝ (seedDVec (seedVecField t (seedY t))) v - 4000 * ‖v‖) t := by
      intro t
      have h1 : HasDerivAt (fun s => seedDVec (seedY s) - seedDVec (seedY a))
          (seedDVec (seedVecField t (seedY t))) t :=
        (hasDerivAt_seedDVec (hasDerivAt_seedY t)).sub_const (seedDVec (seedY a))
      have h2 : HasDerivAt (fun s => inner ℝ (seedDVec (seedY s) - seedDVec (seedY a)) v)
          (inner ℝ (seedDVec (seedY t) - seedDVec (seedY a)) 0 +
            inner ℝ (seedDVec (seedVecField t (seedY t))) v) t :=
        h1.inner ℝ (hasDerivAt_const t v)
      simp only [inner_zero_right, zero_add] at h2
      have h3 : HasDerivAt (fun s : ℝ => 4000 * ‖v‖ * (s - a)) (4000 * ‖v‖) t := by
        simpa using ((hasDerivAt_id t).sub_const a).const_mul (4000 * ‖v‖)
      exact h2.sub h3
    have hanti : AntitoneOn φ (Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
      · exact (show Differentiable ℝ φ from fun t => (hφ_deriv t).differentiableAt).continuous.continuousOn
      · exact (show Differentiable ℝ φ from fun t => (hφ_deriv t).differentiableAt).differentiableOn
      · intro t ht
        have hmem : t ∈ Icc (0 : ℝ) (4 / 5) :=
          ⟨ha.trans (interior_subset ht).1, (interior_subset ht).2.trans hb⟩
        rw [(hφ_deriv t).deriv]
        have hcs : inner ℝ (seedDVec (seedVecField t (seedY t))) v ≤
            ‖seedDVec (seedVecField t (seedY t))‖ * ‖v‖ := real_inner_le_norm _ _
        have h4000 := norm_seedDVec_seedVecField_le_4000 hmem (seedY t)
        nlinarith
    have hle := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    have hφa : φ a = 0 := by simp [φ]
    rw [hφa] at hle
    dsimp only [φ] at hle
    rw [← seedDVec_sub, real_inner_self_eq_norm_sq] at hle
    nlinarith

/-- Escape-time regularized Grönwall enclosure on `[t0, t1]` via `N_δ(t) = √(‖E t‖² + δ²)`. -/
private lemma gronwall_seedDVec_tube
    {E E' : ℝ → Vec3} {t0 t1 rStart epsD mu rNext rCap : ℝ}
    (ht : t0 < t1)
    (hrStart_nn : 0 ≤ rStart) (heps_nn : 0 ≤ epsD) (hmu_nn : 0 ≤ mu)
    (hrNext_lt : rNext < rCap)
    (hE0 : ‖E t0‖ ≤ rStart)
    (hOut : (rStart + epsD * (t1 - t0)) * Real.exp (mu * (t1 - t0)) ≤ rNext)
    (hderiv : ∀ t ∈ Icc t0 t1, HasDerivAt E (E' t) t)
    (hdiff : ∀ t ∈ Icc t0 t1, ‖E t‖ ≤ rCap →
      inner ℝ (E t) (E' t) ≤ mu * ‖E t‖ ^ 2 + epsD * ‖E t‖) :
    (∀ t ∈ Icc t0 t1, ‖E t‖ ≤ rCap) ∧ ‖E t1‖ ≤ rNext := by
  have hE_cont : ContinuousOn E (Icc t0 t1) := fun t ht_mem =>
    (hderiv t ht_mem).continuousAt.continuousWithinAt
  -- Core step for any `δ > 0` small enough that `(rStart + δ + epsD * dt) * exp(mu * dt) < rCap`
  have hdelta : ∀ δ : ℝ, 0 < δ →
      (rStart + δ + epsD * (t1 - t0)) * Real.exp (mu * (t1 - t0)) < rCap →
      ∀ t ∈ Icc t0 t1,
        Real.sqrt (‖E t‖ ^ 2 + δ ^ 2) ≤
          (rStart + δ + epsD * (t - t0)) * Real.exp (mu * (t - t0)) ∧
        Real.sqrt (‖E t‖ ^ 2 + δ ^ 2) < rCap := by
    intro δ hδ hδ_cap
    set N : ℝ → ℝ := fun t => Real.sqrt (‖E t‖ ^ 2 + δ ^ 2)
    have hN_pos : ∀ t : ℝ, 0 < N t := fun t => by
      dsimp only [N]; exact Real.sqrt_pos.mpr (by positivity)
    have hE_le_N : ∀ t : ℝ, ‖E t‖ ≤ N t := fun t => by
      dsimp only [N]
      conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (E t))]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
    have hN0 : N t0 ≤ rStart + δ := by
      dsimp only [N]
      have hnn : 0 ≤ rStart + δ := by linarith
      rw [← Real.sqrt_sq hnn]
      apply Real.sqrt_le_sqrt
      have := sq_le_sq' (by linarith [norm_nonneg (E t0)]) hE0
      nlinarith [norm_nonneg (E t0)]
    have hN_cont : ContinuousOn N (Icc t0 t1) :=
      Continuous.comp_continuousOn Real.continuous_sqrt
        ((continuous_norm.comp_continuousOn hE_cont).pow 2 |>.add continuousOn_const)
    have hN_deriv : ∀ t ∈ Icc t0 t1, HasDerivAt N (inner ℝ (E t) (E' t) / N t) t := by
      intro t htm
      have hsq : HasDerivAt (fun s => ‖E s‖ ^ 2 + δ ^ 2) (2 * inner ℝ (E t) (E' t)) t := by
        have h1 : HasDerivAt (fun s => inner ℝ (E s) (E s))
            (inner ℝ (E t) (E' t) + inner ℝ (E' t) (E t)) t :=
          (hderiv t htm).inner ℝ (hderiv t htm)
        have h2 : (fun s => ‖E s‖ ^ 2 + δ ^ 2) = (fun s => inner ℝ (E s) (E s) + δ ^ 2) :=
          funext fun s => by rw [real_inner_self_eq_norm_sq]
        rw [h2]
        convert h1.add_const (δ ^ 2) using 1
        rw [real_inner_comm (E' t) (E t)]; ring
      have hrt := hsq.sqrt (by positivity : ‖E t‖ ^ 2 + δ ^ 2 ≠ 0)
      change HasDerivAt (fun s => Real.sqrt (‖E s‖ ^ 2 + δ ^ 2)) (inner ℝ (E t) (E' t) / N t) t
      convert hrt using 1
      dsimp only [N]; field_simp [ne_of_gt (hN_pos t)]
    set ψ : ℝ → ℝ := fun t => Real.exp (-mu * (t - t0)) * N t - (N t0 + epsD * (t - t0))
    have hψ_cont : ContinuousOn ψ (Icc t0 t1) := by
      have hexp_c : Continuous (fun t : ℝ => Real.exp (-mu * (t - t0))) := by continuity
      have hlin_c : Continuous (fun t : ℝ => N t0 + epsD * (t - t0)) := by continuity
      exact (hexp_c.continuousOn.mul hN_cont).sub hlin_c.continuousOn
    have hψ_bound_on : ∀ τ ∈ Icc t0 t1, (∀ s ∈ Icc t0 τ, ‖E s‖ ≤ rCap) →
        N τ ≤ (rStart + δ + epsD * (τ - t0)) * Real.exp (mu * (τ - t0)) := by
      intro τ hτ htube
      have hsub : Icc t0 τ ⊆ Icc t0 t1 := fun s hs => ⟨hs.1, hs.2.trans hτ.2⟩
      have hψ_deriv : ∀ s ∈ Icc t0 τ, HasDerivAt ψ
          (Real.exp (-mu * (s - t0)) * (inner ℝ (E s) (E' s) / N s - mu * N s) - epsD) s := by
        intro s hs
        have h1 : HasDerivAt (fun x : ℝ => Real.exp (-mu * (x - t0)))
            (Real.exp (-mu * (s - t0)) * (-mu)) s := by
          have hl : HasDerivAt (fun x : ℝ => -mu * (x - t0)) (-mu) s := by
            simpa using ((hasDerivAt_id s).sub_const t0).const_mul (-mu)
          exact hl.exp
        have h2 := h1.mul (hN_deriv s (hsub hs))
        have h3 : HasDerivAt (fun x : ℝ => N t0 + epsD * (x - t0)) epsD s := by
          simpa using (((hasDerivAt_id s).sub_const t0).const_mul epsD).const_add (N t0)
        convert h2.sub h3 using 1; ring
      have hanti : AntitoneOn ψ (Icc t0 τ) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t0 τ)
        · exact hψ_cont.mono hsub
        · intro s hs; exact (hψ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hsm : s ∈ Icc t0 τ := interior_subset hs
          rw [(hψ_deriv s hsm).deriv]
          have hd_in := hdiff s (hsub hsm) (htube s hsm)
          have hN_sq : (N s) ^ 2 = ‖E s‖ ^ 2 + δ ^ 2 :=
            Real.sq_sqrt (by positivity)
          have hnum : inner ℝ (E s) (E' s) ≤ mu * (N s) ^ 2 + epsD * N s := by
            have h1 : ‖E s‖ ^ 2 ≤ (N s) ^ 2 := by rw [hN_sq]; linarith [sq_nonneg δ]
            have h2 : ‖E s‖ ≤ N s := hE_le_N s
            nlinarith
          have hdiv_le : inner ℝ (E s) (E' s) / N s - mu * N s ≤ epsD := by
            have hNp := hN_pos s
            rw [sub_le_iff_le_add, div_le_iff₀ hNp]
            nlinarith
          have hexp_le1 : Real.exp (-mu * (s - t0)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have : 0 ≤ s - t0 := sub_nonneg.mpr hsm.1
            nlinarith
          have hexp_pos : 0 < Real.exp (-mu * (s - t0)) := Real.exp_pos _
          calc Real.exp (-mu * (s - t0)) * (inner ℝ (E s) (E' s) / N s - mu * N s) - epsD
              ≤ Real.exp (-mu * (s - t0)) * epsD - epsD := by nlinarith
            _ ≤ 1 * epsD - epsD := by nlinarith
            _ = 0 := by ring
      have hle := hanti (left_mem_Icc.mpr hτ.1) (right_mem_Icc.mpr hτ.1) hτ.1
      have hψ0 : ψ t0 = 0 := by simp [ψ]
      rw [hψ0] at hle
      dsimp only [ψ] at hle
      have h1 : Real.exp (-mu * (τ - t0)) * N τ ≤ rStart + δ + epsD * (τ - t0) := by linarith
      calc N τ = Real.exp (mu * (τ - t0)) * (Real.exp (-mu * (τ - t0)) * N τ) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp (mu * (τ - t0)) * (rStart + δ + epsD * (τ - t0)) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
        _ = (rStart + δ + epsD * (τ - t0)) * Real.exp (mu * (τ - t0)) := mul_comm _ _
    have hall_lt : ∀ s ∈ Icc t0 t1, N s < rCap := by
      by_contra hbad_ex
      push Not at hbad_ex
      rcases hbad_ex with ⟨s_bad, hs_bad_mem, hs_bad_ge⟩
      set S_bad : Set ℝ := {s ∈ Icc t0 t1 | rCap ≤ N s}
      have hS_ne : S_bad.Nonempty := ⟨s_bad, hs_bad_mem, hs_bad_ge⟩
      have hS_bdd : BddBelow S_bad := ⟨t0, fun s hs => hs.1.1⟩
      have hS_closed : IsClosed S_bad :=
        hN_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have htStar_mem : sInf S_bad ∈ S_bad := hS_closed.csInf_mem hS_ne hS_bdd
      set tStar : ℝ := sInf S_bad
      have htStar_Icc : tStar ∈ Icc t0 t1 := htStar_mem.1
      have htStar_ge : rCap ≤ N tStar := htStar_mem.2
      have htube_star : ∀ s ∈ Icc t0 tStar, ‖E s‖ ≤ rCap := by
        intro s hs
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        ·-- At `s = tStar`, check `t0 < tStar` and take limit from `< tStar`!
          have ht0_lt : t0 < tStar := by
            rcases eq_or_lt_of_le htStar_Icc.1 with heq0 | hgt0
            · exfalso
              rw [← heq0] at htStar_ge
              have hle_cap : rStart + δ < rCap := by
                have h1 : (rStart + δ) * 1 ≤
                    (rStart + δ + epsD * (t1 - t0)) * Real.exp (mu * (t1 - t0)) := by
                  apply mul_le_mul
                  · have : 0 ≤ epsD * (t1 - t0) := mul_nonneg heps_nn (by linarith)
                    linarith
                  · rw [Real.one_le_exp_iff]
                    exact mul_nonneg hmu_nn (by linarith)
                  · norm_num
                  · have : 0 ≤ epsD * (t1 - t0) := mul_nonneg heps_nn (by linarith)
                    linarith
                linarith
              linarith
            · exact hgt0
          -- By continuity of `‖E ·‖` on `Icc t0 t1`, since `‖E u‖ < rCap` for all `u ∈ Ico t0 tStar`:
          have hlt_left : ∀ u ∈ Ico t0 tStar, ‖E u‖ ≤ rCap := by
            intro u hu
            have hu_not : u ∉ S_bad := notMem_of_lt_csInf hu.2 hS_bdd
            have hu_Icc : u ∈ Icc t0 t1 := ⟨hu.1, (le_of_lt hu.2).trans htStar_Icc.2⟩
            have hNu : N u < rCap := by
              by_contra hge; exact hu_not ⟨hu_Icc, le_of_not_gt hge⟩
            exact (hE_le_N u).trans (le_of_lt hNu)
          by_contra hgt_cap
          rw [not_le] at hgt_cap
          have hcont_at : ContinuousWithinAt (fun u => ‖E u‖) (Icc t0 t1) tStar :=
            continuous_norm.continuousAt.comp_continuousWithinAt (hE_cont tStar htStar_Icc)
          rw [Metric.continuousWithinAt_iff] at hcont_at
          obtain ⟨η, hη_pos, hη⟩ := hcont_at (‖E tStar‖ - rCap) (by linarith)
          set u : ℝ := max t0 (tStar - η / 2)
          have hu_Ico : u ∈ Ico t0 tStar := ⟨le_max_left _ _, max_lt ht0_lt (by linarith)⟩
          have hu_Icc : u ∈ Icc t0 t1 := ⟨hu_Ico.1, (le_of_lt hu_Ico.2).trans htStar_Icc.2⟩
          have hdist : dist u tStar < η := by
            rw [Real.dist_eq, abs_of_neg (by linarith [hu_Ico.2])]
            have : tStar - η / 2 ≤ u := le_max_right _ _
            linarith
          have hd_val := hη hu_Icc hdist
          rw [Real.dist_eq] at hd_val
          have hle_u := hlt_left u hu_Ico
          linarith [(abs_lt.mp hd_val).1]
        · have hs_not : s ∉ S_bad := notMem_of_lt_csInf hlt hS_bdd
          have hs_Icc : s ∈ Icc t0 t1 := ⟨hs.1, (le_of_lt hlt).trans htStar_Icc.2⟩
          have hNs : N s < rCap := by
            by_contra hge; exact hs_not ⟨hs_Icc, le_of_not_gt hge⟩
          exact (hE_le_N s).trans (le_of_lt hNs)
      have hb_star := hψ_bound_on tStar htStar_Icc htube_star
      have hmono_rhs :
          (rStart + δ + epsD * (tStar - t0)) * Real.exp (mu * (tStar - t0)) ≤
          (rStart + δ + epsD * (t1 - t0)) * Real.exp (mu * (t1 - t0)) := by
        apply mul_le_mul
        · nlinarith [htStar_Icc.2]
        · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [htStar_Icc.2]) hmu_nn)
        · exact le_of_lt (Real.exp_pos _)
        · have : 0 ≤ epsD * (t1 - t0) := mul_nonneg heps_nn (by linarith)
          linarith
      linarith
    intro t htm
    exact ⟨hψ_bound_on t htm (fun s hs =>
        (hE_le_N s).trans (le_of_lt (hall_lt s ⟨hs.1, hs.2.trans htm.2⟩))),
      hall_lt t htm⟩
  set δ0 : ℝ := (rCap - rNext) / (2 * Real.exp (mu * (t1 - t0)))
  have hδ0_pos : 0 < δ0 := div_pos (by linarith) (by positivity)
  have hδ_ok : ∀ δ : ℝ, 0 < δ → δ ≤ δ0 →
      (rStart + δ + epsD * (t1 - t0)) * Real.exp (mu * (t1 - t0)) < rCap := by
    intro δ _ hle
    have hmul : δ * Real.exp (mu * (t1 - t0)) ≤ (rCap - rNext) / 2 := by
      calc δ * Real.exp (mu * (t1 - t0))
          ≤ δ0 * Real.exp (mu * (t1 - t0)) :=
            mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos _))
        _ = (rCap - rNext) / 2 := by
            dsimp only [δ0]; field_simp [ne_of_gt (Real.exp_pos (mu * (t1 - t0)))]
    have hsplit : (rStart + δ + epsD * (t1 - t0)) * Real.exp (mu * (t1 - t0)) =
        (rStart + epsD * (t1 - t0)) * Real.exp (mu * (t1 - t0)) +
          δ * Real.exp (mu * (t1 - t0)) := by ring
    linarith
  constructor
  · intro t htm
    have h1 := (hdelta δ0 hδ0_pos (hδ_ok δ0 hδ0_pos le_rfl) t htm).2
    have h2 : ‖E t‖ ≤ Real.sqrt (‖E t‖ ^ 2 + δ0 ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (E t))]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ0])
    exact h2.trans (le_of_lt h1)
  · by_contra hgt
    rw [not_le] at hgt
    set ε : ℝ := ‖E t1‖ - rNext
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    set δ : ℝ := min δ0 (ε / (2 * Real.exp (mu * (t1 - t0))))
    have hδ_pos : 0 < δ := lt_min hδ0_pos (div_pos hε_pos (by positivity))
    have h1 := (hdelta δ hδ_pos (hδ_ok δ hδ_pos (min_le_left _ _)) t1 ⟨le_of_lt ht, le_rfl⟩).1
    have h2 : ‖E t1‖ ≤ Real.sqrt (‖E t1‖ ^ 2 + δ ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (E t1))]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
    have h3 : δ * Real.exp (mu * (t1 - t0)) ≤ ε / 2 := by
      calc δ * Real.exp (mu * (t1 - t0))
          ≤ (ε / (2 * Real.exp (mu * (t1 - t0)))) * Real.exp (mu * (t1 - t0)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt (Real.exp_pos _))
        _ = ε / 2 := by field_simp [ne_of_gt (Real.exp_pos (mu * (t1 - t0)))]
    have hsplit : (rStart + δ + epsD * (t1 - t0)) * Real.exp (mu * (t1 - t0)) =
        (rStart + epsD * (t1 - t0)) * Real.exp (mu * (t1 - t0)) +
          δ * Real.exp (mu * (t1 - t0)) := by ring
    dsimp only [ε] at h3
    linarith

private lemma inv_sqrt_approx_bound {W psVal wsErr : ℝ}
    (hW : (9 / 16 : ℝ) ≤ W) (hps : 0 < psVal) (herr : |W * psVal ^ 2 - 1| ≤ wsErr) :
    |(Real.sqrt W)⁻¹ - psVal| ≤ (4 / 3 : ℝ) * wsErr := by
  have hsqrt : (3 / 4 : ℝ) ≤ Real.sqrt W := by
    have : (3 / 4 : ℝ) = Real.sqrt (9 / 16 : ℝ) := by
      rw [show (9 / 16 : ℝ) = (3 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]; exact Real.sqrt_le_sqrt hW
  have hsqrt_pos : 0 < Real.sqrt W := by linarith
  have hWs2 : W * ((Real.sqrt W)⁻¹) ^ 2 = 1 := by
    have hsq : (Real.sqrt W) ^ 2 = W := Real.sq_sqrt (by linarith)
    field_simp [ne_of_gt hsqrt_pos]; linarith
  have hfac : W * psVal ^ 2 - 1 =
      (W * (psVal + (Real.sqrt W)⁻¹)) * (psVal - (Real.sqrt W)⁻¹) := by
    calc W * psVal ^ 2 - 1 = W * psVal ^ 2 - W * ((Real.sqrt W)⁻¹) ^ 2 := by rw [hWs2]
      _ = (W * (psVal + (Real.sqrt W)⁻¹)) * (psVal - (Real.sqrt W)⁻¹) := by ring
  have hden_ge : (3 / 4 : ℝ) ≤ W * (psVal + (Real.sqrt W)⁻¹) := by
    have hWs : W * (Real.sqrt W)⁻¹ = Real.sqrt W := by
      have hsq : (Real.sqrt W) ^ 2 = W := Real.sq_sqrt (by linarith)
      field_simp [ne_of_gt hsqrt_pos]; linarith
    have hW_nn : 0 ≤ W := by linarith
    nlinarith
  have habs_fac : |W * psVal ^ 2 - 1| =
      (W * (psVal + (Real.sqrt W)⁻¹)) * |(Real.sqrt W)⁻¹ - psVal| := by
    rw [hfac, abs_mul, abs_of_pos (by linarith), abs_sub_comm]
  nlinarith [abs_nonneg ((Real.sqrt W)⁻¹ - psVal)]

private lemma disc_sqrt_approx_bound {prhoLo prhoVal R drhNum : ℝ}
    (hdrh : 0 ≤ drhNum)
    (hlb : (1 / 8 : ℝ) ≤ prhoLo - 4 * drhNum)
    (hprho : prhoLo ≤ prhoVal)
    (herr : |prhoVal ^ 2 - R| ≤ drhNum) :
    (prhoLo - 4 * drhNum) ^ 2 ≤ R ∧
    prhoLo - 4 * drhNum ≤ Real.sqrt R ∧
    |Real.sqrt R - prhoVal| ≤ drhNum / (prhoLo - 4 * drhNum) := by
  set rhoLb : ℝ := prhoLo - 4 * drhNum
  have hlb_pos : 0 < rhoLb := by dsimp only [rhoLb] at hlb ⊢; linarith
  have hprhoLo_nn : 0 ≤ prhoLo := by dsimp only [rhoLb] at hlb; linarith
  have hsq_ge : prhoLo ^ 2 ≤ prhoVal ^ 2 := sq_le_sq' (by linarith) hprho
  have hR_ge1 : prhoVal ^ 2 - drhNum ≤ R := by linarith [(abs_le.mp herr).2]
  have halg : rhoLb ^ 2 ≤ prhoLo ^ 2 - drhNum := by
    have : (prhoLo ^ 2 - drhNum) - rhoLb ^ 2 = drhNum * (8 * rhoLb - 1 + 16 * drhNum) := by
      dsimp only [rhoLb]; ring
    nlinarith
  have hR_ge : rhoLb ^ 2 ≤ R := by linarith
  have hsqrt_ge : rhoLb ≤ Real.sqrt R := by
    rw [← Real.sqrt_sq (le_of_lt hlb_pos)]
    exact Real.sqrt_le_sqrt hR_ge
  refine ⟨hR_ge, hsqrt_ge, ?_⟩
  rw [le_div_iff₀ hlb_pos]
  have hR_nn : 0 ≤ R := le_trans (sq_nonneg _) hR_ge
  have hfac : R - prhoVal ^ 2 = (Real.sqrt R + prhoVal) * (Real.sqrt R - prhoVal) := by
    have hsq : (Real.sqrt R) ^ 2 = R := Real.sq_sqrt hR_nn
    nlinarith
  have habs : (Real.sqrt R + prhoVal) * |Real.sqrt R - prhoVal| ≤ drhNum := by
    have hsum_pos : 0 < Real.sqrt R + prhoVal := by dsimp only [rhoLb] at hsqrt_ge hlb; linarith
    calc (Real.sqrt R + prhoVal) * |Real.sqrt R - prhoVal|
        = |(Real.sqrt R + prhoVal) * (Real.sqrt R - prhoVal)| := by
          rw [abs_mul, abs_of_pos hsum_pos]
      _ = |prhoVal ^ 2 - R| := by rw [← hfac, abs_sub_comm]
      _ ≤ drhNum := herr
  have hsum_ge : rhoLb ≤ Real.sqrt R + prhoVal := by dsimp only [rhoLb] at hlb; linarith
  nlinarith [abs_nonneg (Real.sqrt R - prhoVal)]

private lemma tube_inv_sqrt_move_bound {wSqrt W1 W2 sTube dW : ℝ}
    (hw_pos : 0 < wSqrt)
    (hW1 : wSqrt ^ 2 ≤ W1) (hW2 : wSqrt ^ 2 ≤ W2)
    (hsTube : wSqrt⁻¹ ≤ sTube) (hdW : |W1 - W2| ≤ dW) :
    (Real.sqrt W1)⁻¹ ≤ sTube ∧ (Real.sqrt W2)⁻¹ ≤ sTube ∧
    |(Real.sqrt W1)⁻¹ - (Real.sqrt W2)⁻¹| ≤ (1 / 2 : ℝ) * sTube ^ 3 * dW := by
  set a : ℝ := Real.sqrt W1
  set b : ℝ := Real.sqrt W2
  have ha_ge : wSqrt ≤ a := by
    dsimp only [a]; rw [← Real.sqrt_sq (le_of_lt hw_pos)]; exact Real.sqrt_le_sqrt hW1
  have hb_ge : wSqrt ≤ b := by
    dsimp only [b]; rw [← Real.sqrt_sq (le_of_lt hw_pos)]; exact Real.sqrt_le_sqrt hW2
  have ha_pos : 0 < a := lt_of_lt_of_le hw_pos ha_ge
  have hb_pos : 0 < b := lt_of_lt_of_le hw_pos hb_ge
  have ha_inv : a⁻¹ ≤ sTube := (inv_anti₀ hw_pos ha_ge).trans hsTube
  have hb_inv : b⁻¹ ≤ sTube := (inv_anti₀ hw_pos hb_ge).trans hsTube
  have hsTube_nn : 0 ≤ sTube := le_trans (inv_nonneg.mpr (le_of_lt hw_pos)) hsTube
  refine ⟨ha_inv, hb_inv, ?_⟩
  have hws1 : 1 ≤ wSqrt * sTube := by
    have := mul_le_mul_of_nonneg_left hsTube (le_of_lt hw_pos)
    rwa [mul_inv_cancel₀ (ne_of_gt hw_pos)] at this
  have hprod_ge : 2 ≤ (a * b * (a + b)) * sTube ^ 3 := by
    have hab_ge : 2 * wSqrt ^ 3 ≤ a * b * (a + b) := by
      have h1 : wSqrt * wSqrt ≤ a * b := mul_le_mul ha_ge hb_ge (le_of_lt hw_pos) (le_of_lt ha_pos)
      have h2 : 2 * wSqrt ≤ a + b := by linarith
      nlinarith [sq_nonneg wSqrt]
    have hws3 : 1 ≤ (wSqrt * sTube) ^ 3 := by
      have := pow_le_pow_left₀ zero_le_one hws1 3; simpa using this
    calc (2 : ℝ) ≤ 2 * (wSqrt * sTube) ^ 3 := by linarith
      _ = (2 * wSqrt ^ 3) * sTube ^ 3 := by ring
      _ ≤ (a * b * (a + b)) * sTube ^ 3 :=
          mul_le_mul_of_nonneg_right hab_ge (pow_nonneg hsTube_nn 3)
  have hfac : (a⁻¹ - b⁻¹) * (a * b * (a + b)) = W2 - W1 := by
    have ha2 : a ^ 2 = W1 := Real.sq_sqrt (le_trans (sq_nonneg _) hW1)
    have hb2 : b ^ 2 = W2 := Real.sq_sqrt (le_trans (sq_nonneg _) hW2)
    field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]
    linarith
  have habs : |a⁻¹ - b⁻¹| * (a * b * (a + b)) ≤ dW := by
    have hpos : 0 < a * b * (a + b) := by positivity
    calc |a⁻¹ - b⁻¹| * (a * b * (a + b))
        = |(a⁻¹ - b⁻¹) * (a * b * (a + b))| := by rw [abs_mul, abs_of_pos hpos]
      _ = |W1 - W2| := by rw [hfac, abs_sub_comm]
      _ ≤ dW := hdW
  have hmul_s3 := mul_le_mul_of_nonneg_right habs (pow_nonneg hsTube_nn 3)
  have h2le : 2 * |a⁻¹ - b⁻¹| ≤ |a⁻¹ - b⁻¹| * ((a * b * (a + b)) * sTube ^ 3) :=
    mul_le_mul_of_nonneg_right hprod_ge (abs_nonneg _) |>.trans_eq (mul_comm _ _)
  linarith

private lemma mulHi_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ mulHi a b := by
  unfold mulHi edivHi
  have hB : (0 : Int) < seedB := by decide
  have hnum : 0 ≤ a * b + seedB - 1 := by
    have : 0 ≤ a * b := mul_nonneg ha hb
    linarith
  exact Int.ediv_nonneg hnum (le_of_lt hB)

private lemma nonneg_of_div_seedB_nonneg {a : Int} (h : 0 ≤ (a : ℝ) / (seedB : ℝ)) : 0 ≤ a := by
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have haR : (0 : ℝ) ≤ (a : ℝ) := by
    have := mul_nonneg h (le_of_lt hBR)
    rwa [div_mul_cancel₀ _ (ne_of_gt hBR)] at this
  exact_mod_cast haR

private lemma exp_eight_bound {x : ℝ} {xB : Int}
    (hx_le : x ≤ (xB : ℝ) / (seedB : ℝ))
    (hden : 0 < seedB - edivHi xB 8) :
    Real.exp x ≤
      ((mulHi (mulHi (mulHi (divHi seedB (seedB - edivHi xB 8))
                            (divHi seedB (seedB - edivHi xB 8)))
                     (mulHi (divHi seedB (seedB - edivHi xB 8))
                            (divHi seedB (seedB - edivHi xB 8))))
              (mulHi (mulHi (divHi seedB (seedB - edivHi xB 8))
                            (divHi seedB (seedB - edivHi xB 8)))
                     (mulHi (divHi seedB (seedB - edivHi xB 8))
                            (divHi seedB (seedB - edivHi xB 8)))) : Int) : ℝ) /
        (seedB : ℝ) := by
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  set den8B : Int := seedB - edivHi xB 8
  set e1 : Int := divHi seedB den8B
  set e2 : Int := mulHi e1 e1
  set e4 : Int := mulHi e2 e2
  have hdenR : (0 : ℝ) < (den8B : ℝ) / (seedB : ℝ) :=
    div_pos (by exact_mod_cast hden) hBR
  have hx8_le : x / 8 ≤ ((edivHi xB 8 : Int) : ℝ) / (seedB : ℝ) := by
    have h1 : x / 8 ≤ ((xB : ℝ) / 8) / (seedB : ℝ) :=
      (div_le_div_of_nonneg_right hx_le (by norm_num : (0 : ℝ) ≤ 8)).trans_eq (by ring)
    have h2 := div_le_div_of_nonneg_right (div_le_edivHi xB 8 (by decide)) (le_of_lt hBR)
    exact h1.trans (by simpa using h2)
  have h1mx : (den8B : ℝ) / (seedB : ℝ) ≤ 1 - x / 8 := by
    have : (den8B : ℝ) / (seedB : ℝ) = 1 - ((edivHi xB 8 : Int) : ℝ) / (seedB : ℝ) := by
      dsimp only [den8B]; push_cast; field_simp [ne_of_gt hBR]
    linarith
  have he1 : Real.exp (x / 8) ≤ (e1 : ℝ) / (seedB : ℝ) := by
    have hexp_pos : 0 < Real.exp (x / 8) := Real.exp_pos _
    have hprod : (1 - x / 8) * Real.exp (x / 8) ≤ 1 := by
      calc (1 - x / 8) * Real.exp (x / 8)
          = (-(x / 8) + 1) * Real.exp (x / 8) := by ring
        _ ≤ Real.exp (-(x / 8)) * Real.exp (x / 8) :=
            mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (le_of_lt hexp_pos)
        _ = 1 := by rw [← Real.exp_add]; simp
    have hprod2 : ((den8B : ℝ) / (seedB : ℝ)) * Real.exp (x / 8) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right h1mx (le_of_lt hexp_pos)) hprod
    have hdiv1 : Real.exp (x / 8) ≤
        ((seedB : ℝ) / (seedB : ℝ)) / ((den8B : ℝ) / (seedB : ℝ)) := by
      rw [div_self (ne_of_gt hBR), le_div_iff₀ hdenR, mul_comm]
      exact hprod2
    exact hdiv1.trans (divHi_ge seedB den8B hden)
  have he2 : (Real.exp (x / 8)) ^ 2 ≤ (e2 : ℝ) / (seedB : ℝ) :=
    (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he1 2).trans (by
      simpa [sq] using mulHi_ge e1 e1)
  have he4 : ((Real.exp (x / 8)) ^ 2) ^ 2 ≤ (e4 : ℝ) / (seedB : ℝ) :=
    (pow_le_pow_left₀ (sq_nonneg _) he2 2).trans (by
      simpa [sq] using mulHi_ge e2 e2)
  have he8 : (((Real.exp (x / 8)) ^ 2) ^ 2) ^ 2 ≤ ((mulHi e4 e4 : Int) : ℝ) / (seedB : ℝ) :=
    (pow_le_pow_left₀ (sq_nonneg _) he4 2).trans (by
      simpa [sq] using mulHi_ge e4 e4)
  have hexp8 : Real.exp x = (((Real.exp (x / 8)) ^ 2) ^ 2) ^ 2 := by
    have : x = (2 : ℕ) * ((2 : ℕ) * ((2 : ℕ) * (x / 8))) := by push_cast; ring
    conv_lhs => rw [this, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul]
  rw [hexp8]; exact he8

/-- Pointwise polynomial ODE defect bound `‖D (Y_hat'(t) - F_raw(q, σ, Y_hat(u)))‖₂ ≤ epsDB / B`
for a certified segment at any `u ∈ [-1, 1]`. -/
private lemma raw_defect_at_yhat_bound
    {seg : SeedSeg} {u qVal : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 1)
    (hdt_pos : (0 : Int) < seg.t1Ns - seg.t0Ns)
    (hpspT : seg.pspTCert = polyMul seg.ps seg.pT)
    (hpT2 : seg.pT2Cert = polyMul seg.pT seg.pT)
    (hpqpPi : seg.pqpPiCert = polyMul seg.pq seg.pPi)
    (hbrkW : seg.brkWS3Cert =
      polySub (polyMul seg.pPi (polyAdd [(2 * seg.sig16 - 48) * (seedS ^ 2)]
        (polyScale 96 seg.pspTCert))) (polyScale (64 * seedS) seg.pT2Cert))
    (hresW : seg.resWPolyCert =
      polySub (polyScale (128 * seedTDen * (seedS ^ 4)) (polyDeriv seg.pW))
        (polyScale (seg.t1Ns - seg.t0Ns)
          (polyAdd (polyScale (64 * (seedS ^ 4)) (polySub [seedS] seg.pW))
            (polyMul seg.pqpPiCert seg.brkWS3Cert))))
    (hPiMax : |evalIntPoly seg.pPi u / (seedS : ℝ)| ≤ (seg.pPiHiBCert : ℝ) / (seedB : ℝ))
    (hTMax : |evalIntPoly seg.pT u / (seedS : ℝ)| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ))
    (hsHat : |evalIntPoly seg.ps u / (seedS : ℝ)| ≤ (seg.sHatBCert : ℝ) / (seedB : ℝ))
    (herrS : |((Real.sqrt (evalIntPoly seg.pW u / (seedS : ℝ)))⁻¹) -
        evalIntPoly seg.ps u / (seedS : ℝ)| ≤ (seg.errSBCert : ℝ) / (seedB : ℝ))
    (hqMax : |qVal| ≤ ((seg.qHatBCert + seg.dqBCert : Int) : ℝ) / (seedB : ℝ))
    (hdq : |qVal - evalIntPoly seg.pq u / (seedS : ℝ)| ≤ (seg.dqBCert : ℝ) / (seedB : ℝ))
    (hrhoMax : |evalIntPoly seg.prho u / (seedS : ℝ)| ≤ (seg.rhoMaxBCert : ℝ) / (seedB : ℝ))
    (herrRho : ∀ sHat : ℝ, sHat = (Real.sqrt (evalIntPoly seg.pW u / (seedS : ℝ)))⁻¹ →
      |Real.sqrt (seedDiscRRaw ((seg.sig16 : ℝ) / 16) sHat (evalIntPoly seg.pT u / (seedS : ℝ))) -
        evalIntPoly seg.prho u / (seedS : ℝ)| ≤
        ((divHi (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2)
          (polyLoB 1 1 seg.prho -
            4 * (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2)) : Int) : ℝ) /
          (seedB : ℝ)) :
    let dtNs : Int := seg.t1Ns - seg.t0Ns
    let dt : ℝ := (dtNs : ℝ) / (seedTDen : ℝ)
    let sig : ℝ := (seg.sig16 : ℝ) / 16
    let What : ℝ := evalIntPoly seg.pW u / (seedS : ℝ)
    let Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
    let That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
    let sHat : ℝ := (Real.sqrt What)⁻¹
    let rhoHat : ℝ := Real.sqrt (seedDiscRRaw sig sHat That)
    let YhatDeriv : Vec3 :=
      vec3Mk ((2 / dt) * (evalIntPoly (polyDeriv seg.pW) u / (seedS : ℝ)))
             ((2 / dt) * (evalIntPoly (polyDeriv seg.pPi) u / (seedS : ℝ)))
             ((2 / dt) * (evalIntPoly (polyDeriv seg.pT) u / (seedS : ℝ)))
    let eWPolyB : Int := polyHiB 5 (64 * dtNs) seg.resWPolyCert
    let brMaxB : Int :=
      polyHiB 4 16 (polyMul seg.pPi seg.brkWS3Cert) +
        6 * mulHi (mulHi seg.pPiHiBCert seg.pPiHiBCert) (mulHi seg.pTHiBCert seg.errSBCert)
    let qMaxB : Int := seg.qHatBCert + seg.dqBCert
    let eWB : Int :=
      eWPolyB +
        edivHi (3 * mulHi qMaxB
          (mulHi (mulHi seg.pPiHiBCert seg.pPiHiBCert) (mulHi seg.pTHiBCert seg.errSBCert))) 2 +
        edivHi (mulHi seg.dqBCert brMaxB) 4
    let innerPiS2 : List Int :=
      polyAdd [(seg.sig16 - 24) * (seedS ^ 2)] (polyScale 24 seg.pspTCert)
    let fPi8S3 : List Int :=
      polyAdd (polyMul seg.pPi innerPiS2)
        (polyScale (16 * seedS) (polySub seg.pspTCert seg.pT2Cert))
    let resPiPoly : List Int :=
      polySub (polyScale (16 * seedTDen * (seedS ^ 2)) (polyDeriv seg.pPi))
        (polyScale dtNs fPi8S3)
    let ePiB : Int :=
      polyHiB 3 (8 * dtNs) resPiPoly +
        mulHi (3 * seg.pPiHiBCert + 2 * seedB) (mulHi seg.pTHiBCert seg.errSBCert)
    let innerTS2 : List Int :=
      polyAdd [(seg.sig16 - 32) * (seedS ^ 2)]
        (polyAdd (polyScale 48 seg.pspTCert) (polyScale (64 * seedS) seg.prho))
    let fT16S3 : List Int :=
      polyAdd (polyScale ((seg.sig16 - 48) * (seedS ^ 2)) seg.pT) (polyMul seg.ps innerTS2)
    let resTPoly : List Int :=
      polySub (polyScale (32 * seedTDen * (seedS ^ 2)) (polyDeriv seg.pT))
        (polyScale dtNs fT16S3)
    let sMaxB : Int := seg.sHatBCert + seg.errSBCert
    let absSigM2B : Int := edivHi (|seg.sig16 - 32| * seedB) 16
    let errRhoB : Int :=
      divHi (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2)
        (polyLoB 1 1 seg.prho -
          4 * (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2))
    let eTB : Int :=
      polyHiB 3 (16 * dtNs) resTPoly +
        mulHi (6 * mulHi sMaxB seg.pTHiBCert + absSigM2B + 4 * seg.rhoMaxBCert) seg.errSBCert +
        4 * mulHi sMaxB errRhoB
    let epsDB : Int := edivHi eWB 8 + ePiB + 2 * eTB
    ‖seedDVec (YhatDeriv - seedRawFWith qVal sig What Pihat That sHat rhoHat)‖ ≤
      (epsDB : ℝ) / (seedB : ℝ) := by
  dsimp only
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hTDR : (0 : ℝ) < (seedTDen : ℝ) := seedTDen_pos
  set dtNs : Int := seg.t1Ns - seg.t0Ns
  have hdtR : (0 : ℝ) < (dtNs : ℝ) := by exact_mod_cast hdt_pos
  set dt : ℝ := (dtNs : ℝ) / (seedTDen : ℝ)
  have hdt_posR : 0 < dt := div_pos hdtR hTDR
  set sig : ℝ := (seg.sig16 : ℝ) / 16
  set What : ℝ := evalIntPoly seg.pW u / (seedS : ℝ)
  set Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
  set That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
  set psVal : ℝ := evalIntPoly seg.ps u / (seedS : ℝ)
  set prhoVal : ℝ := evalIntPoly seg.prho u / (seedS : ℝ)
  set pqVal : ℝ := evalIntPoly seg.pq u / (seedS : ℝ)
  set sHat : ℝ := (Real.sqrt What)⁻¹
  set rhoHat : ℝ := Real.sqrt (seedDiscRRaw sig sHat That)
  have hsMax : |sHat| ≤ (((seg.sHatBCert + seg.errSBCert : Int) : ℝ) / (seedB : ℝ)) := by
    have h1 : |sHat| ≤ |psVal| + |sHat - psVal| := by
      calc |sHat| = |psVal + (sHat - psVal)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    push_cast; rw [add_div]; linarith
  -- 1) Component 0 (`W`) defect bound `eWB / B`
  set eWPolyB : Int := polyHiB 5 (64 * dtNs) seg.resWPolyCert
  set brMaxB : Int :=
    polyHiB 4 16 (polyMul seg.pPi seg.brkWS3Cert) +
      6 * mulHi (mulHi seg.pPiHiBCert seg.pPiHiBCert) (mulHi seg.pTHiBCert seg.errSBCert)
  set qMaxB : Int := seg.qHatBCert + seg.dqBCert
  set eWB : Int :=
    eWPolyB +
      edivHi (3 * mulHi qMaxB
        (mulHi (mulHi seg.pPiHiBCert seg.pPiHiBCert) (mulHi seg.pTHiBCert seg.errSBCert))) 2 +
      edivHi (mulHi seg.dqBCert brMaxB) 4
  have hcomp0 :
      |(2 / dt) * (evalIntPoly (polyDeriv seg.pW) u / (seedS : ℝ)) -
        ((1 - What) + (1 / 4 : ℝ) * qVal * Pihat *
          ((2 * sig - 3 + 6 * sHat * That) * Pihat - 4 * That ^ 2))| ≤
      (eWB : ℝ) / (seedB : ℝ) := by
    set FW_poly : ℝ := (1 - What) + (1 / 4 : ℝ) * pqVal * Pihat *
      ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)
    have hpoly0 : |(2 / dt) * (evalIntPoly (polyDeriv seg.pW) u / (seedS : ℝ)) - FW_poly| ≤
        (eWPolyB : ℝ) / (seedB : ℝ) := by
      have hid : (2 / dt) * (evalIntPoly (polyDeriv seg.pW) u / (seedS : ℝ)) - FW_poly =
          evalIntPoly seg.resWPolyCert u / (((seedS : ℝ) ^ 5) * ((64 * dtNs : Int) : ℝ)) := by
        rw [hresW, hbrkW, hpqpPi, hpspT, hpT2]
        simp only [evalIntPoly_polySub, evalIntPoly_polyAdd, evalIntPoly_polyMul,
          evalIntPoly_polyScale, evalIntPoly, mul_zero, add_zero]
        dsimp only [FW_poly, dt, sig, What, Pihat, That, psVal, pqVal]
        push_cast
        field_simp [ne_of_gt hSR, ne_of_gt hdtR, ne_of_gt hTDR]
        ring
      rw [hid, abs_div, abs_of_pos (mul_pos (pow_pos hSR 5) (by exact_mod_cast mul_pos (by decide : (0 : Int) < 64) hdt_pos))]
      exact abs_evalIntPoly_le_polyHiB hu 5 (64 * dtNs) (mul_pos (by decide) hdt_pos) seg.resWPolyCert
    have hbr_poly : |Pihat * ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)| ≤
        (brMaxB : ℝ) / (seedB : ℝ) := by
      have hid : Pihat * ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2) =
          evalIntPoly (polyMul seg.pPi seg.brkWS3Cert) u / (((seedS : ℝ) ^ 4) * ((16 : Int) : ℝ)) := by
        rw [hbrkW, hpspT, hpT2]
        simp only [evalIntPoly_polySub, evalIntPoly_polyAdd, evalIntPoly_polyMul,
          evalIntPoly_polyScale, evalIntPoly, mul_zero, add_zero]
        dsimp only [sig, Pihat, That, psVal]
        push_cast
        field_simp [ne_of_gt hSR]
        ring
      rw [hid, abs_div, abs_of_pos (mul_pos (pow_pos hSR 4) (by norm_num))]
      have h1 := abs_evalIntPoly_le_polyHiB hu 4 16 (by decide) (polyMul seg.pPi seg.brkWS3Cert)
      have hextra_nn : (0 : Int) ≤
          6 * mulHi (mulHi seg.pPiHiBCert seg.pPiHiBCert) (mulHi seg.pTHiBCert seg.errSBCert) := by
        have hpPi_nn := nonneg_of_div_seedB_nonneg (le_trans (abs_nonneg _) hPiMax)
        have hpT_nn := nonneg_of_div_seedB_nonneg (le_trans (abs_nonneg _) hTMax)
        have herrS_nn := nonneg_of_div_seedB_nonneg (le_trans (abs_nonneg _) herrS)
        have hm := mulHi_nonneg (mulHi_nonneg hpPi_nn hpPi_nn) (mulHi_nonneg hpT_nn herrS_nn)
        linarith
      have hextraR : (0 : ℝ) ≤
          ((6 * mulHi (mulHi seg.pPiHiBCert seg.pPiHiBCert) (mulHi seg.pTHiBCert seg.errSBCert) : Int) : ℝ) /
            (seedB : ℝ) := div_nonneg (by exact_mod_cast hextra_nn) (le_of_lt hBR)
      dsimp only [brMaxB]; push_cast at hextraR ⊢; rw [add_div]; linarith
    have hdiff_s :
        |(3 / 2 : ℝ) * qVal * Pihat ^ 2 * That * (sHat - psVal)| ≤
        ((edivHi (3 * mulHi qMaxB
          (mulHi (mulHi seg.pPiHiBCert seg.pPiHiBCert) (mulHi seg.pTHiBCert seg.errSBCert))) 2 : Int) : ℝ) /
          (seedB : ℝ) := by
      have hPi2 : |Pihat ^ 2| ≤ ((mulHi seg.pPiHiBCert seg.pPiHiBCert : Int) : ℝ) / (seedB : ℝ) := by
        rw [abs_pow, sq]
        exact (mul_le_mul hPiMax hPiMax (abs_nonneg _) (le_trans (abs_nonneg _) hPiMax)).trans
          (mulHi_ge _ _)
      have hTs : |That * (sHat - psVal)| ≤ ((mulHi seg.pTHiBCert seg.errSBCert : Int) : ℝ) / (seedB : ℝ) := by
        rw [abs_mul]
        exact (mul_le_mul hTMax herrS (abs_nonneg _) (le_trans (abs_nonneg _) hTMax)).trans
          (mulHi_ge _ _)
      have hPi2Ts : |Pihat ^ 2 * (That * (sHat - psVal))| ≤
          ((mulHi (mulHi seg.pPiHiBCert seg.pPiHiBCert) (mulHi seg.pTHiBCert seg.errSBCert) : Int) : ℝ) /
            (seedB : ℝ) := by
        rw [abs_mul]
        exact (mul_le_mul hPi2 hTs (abs_nonneg _) (le_trans (abs_nonneg _) hPi2)).trans (mulHi_ge _ _)
      have hqall : |qVal * (Pihat ^ 2 * (That * (sHat - psVal)))| ≤
          ((mulHi qMaxB (mulHi (mulHi seg.pPiHiBCert seg.pPiHiBCert)
            (mulHi seg.pTHiBCert seg.errSBCert)) : Int) : ℝ) / (seedB : ℝ) := by
        rw [abs_mul]
        exact (mul_le_mul hqMax hPi2Ts (abs_nonneg _) (le_trans (abs_nonneg _) hqMax)).trans
          (mulHi_ge _ _)
      have hrew : |(3 / 2 : ℝ) * qVal * Pihat ^ 2 * That * (sHat - psVal)| =
          (3 / 2 : ℝ) * |qVal * (Pihat ^ 2 * (That * (sHat - psVal)))| := by
        have : (3 / 2 : ℝ) * qVal * Pihat ^ 2 * That * (sHat - psVal) =
            (3 / 2 : ℝ) * (qVal * (Pihat ^ 2 * (That * (sHat - psVal)))) := by ring
        rw [this, abs_mul, abs_of_pos (by norm_num)]
      rw [hrew]
      set M : Int := mulHi qMaxB (mulHi (mulHi seg.pPiHiBCert seg.pPiHiBCert)
        (mulHi seg.pTHiBCert seg.errSBCert))
      have hhi := div_le_div_of_nonneg_right (div_le_edivHi (3 * M) 2 (by decide)) (le_of_lt hBR)
      calc (3 / 2 : ℝ) * |qVal * (Pihat ^ 2 * (That * (sHat - psVal)))|
          ≤ (3 / 2 : ℝ) * ((M : ℝ) / (seedB : ℝ)) :=
            mul_le_mul_of_nonneg_left hqall (by norm_num)
        _ = (((3 * M : Int) : ℝ) / ((2 : Int) : ℝ)) / (seedB : ℝ) := by push_cast; ring
        _ ≤ ((edivHi (3 * M) 2 : Int) : ℝ) / (seedB : ℝ) := hhi
    have hdiff_q :
        |(1 / 4 : ℝ) * (qVal - pqVal) *
          (Pihat * ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2))| ≤
        ((edivHi (mulHi seg.dqBCert brMaxB) 4 : Int) : ℝ) / (seedB : ℝ) := by
      have h1 : |(qVal - pqVal) *
          (Pihat * ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2))| ≤
          ((mulHi seg.dqBCert brMaxB : Int) : ℝ) / (seedB : ℝ) := by
        rw [abs_mul]
        exact (mul_le_mul hdq hbr_poly (abs_nonneg _) (le_trans (abs_nonneg _) hdq)).trans
          (mulHi_ge _ _)
      have hrew : |(1 / 4 : ℝ) * (qVal - pqVal) *
          (Pihat * ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2))| =
          (1 / 4 : ℝ) * |(qVal - pqVal) *
            (Pihat * ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2))| := by
        have : (1 / 4 : ℝ) * (qVal - pqVal) *
            (Pihat * ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)) =
            (1 / 4 : ℝ) * ((qVal - pqVal) *
              (Pihat * ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2))) := by ring
        rw [this, abs_mul, abs_of_pos (by norm_num)]
      rw [hrew]
      have hhi := div_le_div_of_nonneg_right
        (div_le_edivHi (mulHi seg.dqBCert brMaxB) 4 (by decide)) (le_of_lt hBR)
      calc (1 / 4 : ℝ) * _ ≤ (1 / 4 : ℝ) * (((mulHi seg.dqBCert brMaxB : Int) : ℝ) / (seedB : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = (((mulHi seg.dqBCert brMaxB : Int) : ℝ) / ((4 : Int) : ℝ)) / (seedB : ℝ) := by
            push_cast; ring
        _ ≤ _ := hhi
    have hsplit0 :
        (2 / dt) * (evalIntPoly (polyDeriv seg.pW) u / (seedS : ℝ)) -
          ((1 - What) + (1 / 4 : ℝ) * qVal * Pihat *
            ((2 * sig - 3 + 6 * sHat * That) * Pihat - 4 * That ^ 2)) =
        ((2 / dt) * (evalIntPoly (polyDeriv seg.pW) u / (seedS : ℝ)) - FW_poly) -
          ((3 / 2 : ℝ) * qVal * Pihat ^ 2 * That * (sHat - psVal) +
            (1 / 4 : ℝ) * (qVal - pqVal) *
              (Pihat * ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2))) := by
      dsimp only [FW_poly]; ring
    rw [hsplit0]
    have ha := abs_sub ((2 / dt) * (evalIntPoly (polyDeriv seg.pW) u / (seedS : ℝ)) - FW_poly)
      ((3 / 2 : ℝ) * qVal * Pihat ^ 2 * That * (sHat - psVal) +
        (1 / 4 : ℝ) * (qVal - pqVal) *
          (Pihat * ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)))
    have hb := abs_add_le ((3 / 2 : ℝ) * qVal * Pihat ^ 2 * That * (sHat - psVal))
      ((1 / 4 : ℝ) * (qVal - pqVal) *
        (Pihat * ((2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)))
    dsimp only [eWB]; push_cast; rw [add_div, add_div]; linarith
  -- 2) Component 1 (`Π`) defect bound `ePiB / B`
  set innerPiS2 : List Int :=
    polyAdd [(seg.sig16 - 24) * (seedS ^ 2)] (polyScale 24 seg.pspTCert)
  set fPi8S3 : List Int :=
    polyAdd (polyMul seg.pPi innerPiS2)
      (polyScale (16 * seedS) (polySub seg.pspTCert seg.pT2Cert))
  set resPiPoly : List Int :=
    polySub (polyScale (16 * seedTDen * (seedS ^ 2)) (polyDeriv seg.pPi))
      (polyScale dtNs fPi8S3)
  set ePiB : Int :=
    polyHiB 3 (8 * dtNs) resPiPoly +
      mulHi (3 * seg.pPiHiBCert + 2 * seedB) (mulHi seg.pTHiBCert seg.errSBCert)
  have hcomp1 :
      |(2 / dt) * (evalIntPoly (polyDeriv seg.pPi) u / (seedS : ℝ)) -
        ((2 * sig - 3 + 3 * sHat * That) * Pihat + 2 * sHat * That - 2 * That ^ 2)| ≤
      (ePiB : ℝ) / (seedB : ℝ) := by
    set FPi_poly : ℝ := (2 * sig - 3 + 3 * psVal * That) * Pihat + 2 * psVal * That - 2 * That ^ 2
    have hpoly1 : |(2 / dt) * (evalIntPoly (polyDeriv seg.pPi) u / (seedS : ℝ)) - FPi_poly| ≤
        ((polyHiB 3 (8 * dtNs) resPiPoly : Int) : ℝ) / (seedB : ℝ) := by
      have hid : (2 / dt) * (evalIntPoly (polyDeriv seg.pPi) u / (seedS : ℝ)) - FPi_poly =
          evalIntPoly resPiPoly u / (((seedS : ℝ) ^ 3) * ((8 * dtNs : Int) : ℝ)) := by
        dsimp only [resPiPoly, fPi8S3, innerPiS2, FPi_poly, dt, sig, Pihat, That, psVal]
        rw [hpspT, hpT2]
        simp only [evalIntPoly_polySub, evalIntPoly_polyAdd, evalIntPoly_polyMul,
          evalIntPoly_polyScale, evalIntPoly, mul_zero, add_zero]
        push_cast
        field_simp [ne_of_gt hSR, ne_of_gt hdtR, ne_of_gt hTDR]
        ring
      rw [hid, abs_div, abs_of_pos (mul_pos (pow_pos hSR 3) (by exact_mod_cast mul_pos (by decide : (0 : Int) < 8) hdt_pos))]
      exact abs_evalIntPoly_le_polyHiB hu 3 (8 * dtNs) (mul_pos (by decide) hdt_pos) resPiPoly
    have hdiff1 : |(3 * Pihat + 2) * (That * (sHat - psVal))| ≤
        ((mulHi (3 * seg.pPiHiBCert + 2 * seedB) (mulHi seg.pTHiBCert seg.errSBCert) : Int) : ℝ) /
          (seedB : ℝ) := by
      have h3Pi2 : |3 * Pihat + 2| ≤ (((3 * seg.pPiHiBCert + 2 * seedB : Int) : ℝ) / (seedB : ℝ)) := by
        have htri := abs_add_le (3 * Pihat) 2
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
        have heq_rhs : (((3 * seg.pPiHiBCert + 2 * seedB : Int) : ℝ) / (seedB : ℝ)) =
            3 * ((seg.pPiHiBCert : ℝ) / (seedB : ℝ)) + 2 := by
          push_cast; field_simp [ne_of_gt hBR]
        rw [heq_rhs]; linarith
      have hTs : |That * (sHat - psVal)| ≤ ((mulHi seg.pTHiBCert seg.errSBCert : Int) : ℝ) / (seedB : ℝ) := by
        rw [abs_mul]
        exact (mul_le_mul hTMax herrS (abs_nonneg _) (le_trans (abs_nonneg _) hTMax)).trans
          (mulHi_ge _ _)
      rw [abs_mul]
      exact (mul_le_mul h3Pi2 hTs (abs_nonneg _) (le_trans (abs_nonneg _) h3Pi2)).trans (mulHi_ge _ _)
    have hsplit1 :
        (2 / dt) * (evalIntPoly (polyDeriv seg.pPi) u / (seedS : ℝ)) -
          ((2 * sig - 3 + 3 * sHat * That) * Pihat + 2 * sHat * That - 2 * That ^ 2) =
        ((2 / dt) * (evalIntPoly (polyDeriv seg.pPi) u / (seedS : ℝ)) - FPi_poly) -
          (3 * Pihat + 2) * (That * (sHat - psVal)) := by
      dsimp only [FPi_poly]; ring
    rw [hsplit1]
    have ha := abs_sub ((2 / dt) * (evalIntPoly (polyDeriv seg.pPi) u / (seedS : ℝ)) - FPi_poly)
      ((3 * Pihat + 2) * (That * (sHat - psVal)))
    dsimp only [ePiB]; push_cast; rw [add_div]; linarith
  -- 3) Component 2 (`T`) defect bound `eTB / B`
  set innerTS2 : List Int :=
    polyAdd [(seg.sig16 - 32) * (seedS ^ 2)]
      (polyAdd (polyScale 48 seg.pspTCert) (polyScale (64 * seedS) seg.prho))
  set fT16S3 : List Int :=
    polyAdd (polyScale ((seg.sig16 - 48) * (seedS ^ 2)) seg.pT) (polyMul seg.ps innerTS2)
  set resTPoly : List Int :=
    polySub (polyScale (32 * seedTDen * (seedS ^ 2)) (polyDeriv seg.pT))
      (polyScale dtNs fT16S3)
  set sMaxB : Int := seg.sHatBCert + seg.errSBCert
  set absSigM2B : Int := edivHi (|seg.sig16 - 32| * seedB) 16
  set errRhoB : Int :=
    divHi (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2)
      (polyLoB 1 1 seg.prho -
        4 * (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2))
  set eTB : Int :=
    polyHiB 3 (16 * dtNs) resTPoly +
      mulHi (6 * mulHi sMaxB seg.pTHiBCert + absSigM2B + 4 * seg.rhoMaxBCert) seg.errSBCert +
      4 * mulHi sMaxB errRhoB
  have hcomp2 :
      |(2 / dt) * (evalIntPoly (polyDeriv seg.pT) u / (seedS : ℝ)) -
        ((sig - 3) * That + sHat * (3 * sHat * That + sig - 2 + 4 * rhoHat))| ≤
      (eTB : ℝ) / (seedB : ℝ) := by
    set FT_poly : ℝ := (sig - 3) * That + psVal * (3 * psVal * That + sig - 2 + 4 * prhoVal)
    have hpoly2 : |(2 / dt) * (evalIntPoly (polyDeriv seg.pT) u / (seedS : ℝ)) - FT_poly| ≤
        ((polyHiB 3 (16 * dtNs) resTPoly : Int) : ℝ) / (seedB : ℝ) := by
      have hid : (2 / dt) * (evalIntPoly (polyDeriv seg.pT) u / (seedS : ℝ)) - FT_poly =
          evalIntPoly resTPoly u / (((seedS : ℝ) ^ 3) * ((16 * dtNs : Int) : ℝ)) := by
        dsimp only [resTPoly, fT16S3, innerTS2, FT_poly, dt, sig, That, psVal, prhoVal]
        rw [hpspT]
        simp only [evalIntPoly_polySub, evalIntPoly_polyAdd, evalIntPoly_polyMul,
          evalIntPoly_polyScale, evalIntPoly, mul_zero, add_zero]
        push_cast
        field_simp [ne_of_gt hSR, ne_of_gt hdtR, ne_of_gt hTDR]
        ring
      rw [hid, abs_div, abs_of_pos (mul_pos (pow_pos hSR 3) (by exact_mod_cast mul_pos (by decide : (0 : Int) < 16) hdt_pos))]
      exact abs_evalIntPoly_le_polyHiB hu 3 (16 * dtNs) (mul_pos (by decide) hdt_pos) resTPoly
    have hsig2 : |sig - 2| ≤ (absSigM2B : ℝ) / (seedB : ℝ) := by
      have heq : |sig - 2| = ((((|seg.sig16 - 32| * seedB : Int) : ℝ) / ((16 : Int) : ℝ)) / (seedB : ℝ)) := by
        dsimp only [sig]
        have : (seg.sig16 : ℝ) / 16 - 2 = ((seg.sig16 - 32 : Int) : ℝ) / 16 := by push_cast; ring
        rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
        push_cast; field_simp [ne_of_gt hBR]
      rw [heq]
      exact div_le_div_of_nonneg_right
        (div_le_edivHi (|seg.sig16 - 32| * seedB) 16 (by decide)) (le_of_lt hBR)
    have hcoef_s : |3 * (sHat + psVal) * That + (sig - 2) + 4 * prhoVal| ≤
        (((6 * mulHi sMaxB seg.pTHiBCert + absSigM2B + 4 * seg.rhoMaxBCert : Int)) : ℝ) / (seedB : ℝ) := by
      have hsp : |sHat + psVal| ≤ 2 * ((sMaxB : ℝ) / (seedB : ℝ)) := by
        have htri := abs_add_le sHat psVal
        have hps_le : |psVal| ≤ (sMaxB : ℝ) / (seedB : ℝ) := by
          have herr_nn : 0 ≤ (seg.errSBCert : ℝ) / (seedB : ℝ) := le_trans (abs_nonneg _) herrS
          dsimp only [sMaxB]; push_cast; rw [add_div]; linarith
        linarith
      have h3spT : |3 * (sHat + psVal) * That| ≤
          6 * (((mulHi sMaxB seg.pTHiBCert : Int) : ℝ) / (seedB : ℝ)) := by
        have : 3 * (sHat + psVal) * That = 3 * ((sHat + psVal) * That) := by ring
        rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul]
        have hm : |(sHat + psVal)| * |That| ≤
            (2 * ((sMaxB : ℝ) / (seedB : ℝ))) * ((seg.pTHiBCert : ℝ) / (seedB : ℝ)) :=
          mul_le_mul hsp hTMax (abs_nonneg _) (le_trans (abs_nonneg _) hsp)
        have hhi := mulHi_ge sMaxB seg.pTHiBCert
        linarith
      have h1 := abs_add_le (3 * (sHat + psVal) * That + (sig - 2)) (4 * prhoVal)
      have h2 := abs_add_le (3 * (sHat + psVal) * That) (sig - 2)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
      have heq_rhs : (((6 * mulHi sMaxB seg.pTHiBCert + absSigM2B + 4 * seg.rhoMaxBCert : Int)) : ℝ) /
          (seedB : ℝ) =
          6 * (((mulHi sMaxB seg.pTHiBCert : Int) : ℝ) / (seedB : ℝ)) +
          (absSigM2B : ℝ) / (seedB : ℝ) +
          4 * ((seg.rhoMaxBCert : ℝ) / (seedB : ℝ)) := by
        push_cast; ring
      rw [heq_rhs]; linarith
    have hdiff2_a : |(3 * (sHat + psVal) * That + (sig - 2) + 4 * prhoVal) * (sHat - psVal)| ≤
        ((mulHi (6 * mulHi sMaxB seg.pTHiBCert + absSigM2B + 4 * seg.rhoMaxBCert) seg.errSBCert : Int) : ℝ) /
          (seedB : ℝ) := by
      rw [abs_mul]
      exact (mul_le_mul hcoef_s herrS (abs_nonneg _) (le_trans (abs_nonneg _) hcoef_s)).trans
        (mulHi_ge _ _)
    have hdiff2_b : |4 * sHat * (rhoHat - prhoVal)| ≤
        (4 * ((mulHi sMaxB errRhoB : Int) : ℝ)) / (seedB : ℝ) := by
      have : 4 * sHat * (rhoHat - prhoVal) = 4 * (sHat * (rhoHat - prhoVal)) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul]
      have hm : |sHat| * |rhoHat - prhoVal| ≤ ((mulHi sMaxB errRhoB : Int) : ℝ) / (seedB : ℝ) :=
        (mul_le_mul hsMax (herrRho sHat rfl) (abs_nonneg _)
          (le_trans (abs_nonneg _) hsMax)).trans (mulHi_ge sMaxB errRhoB)
      rw [mul_div_assoc]; linarith
    have hsplit2 :
        (2 / dt) * (evalIntPoly (polyDeriv seg.pT) u / (seedS : ℝ)) -
          ((sig - 3) * That + sHat * (3 * sHat * That + sig - 2 + 4 * rhoHat)) =
        ((2 / dt) * (evalIntPoly (polyDeriv seg.pT) u / (seedS : ℝ)) - FT_poly) -
          ((3 * (sHat + psVal) * That + (sig - 2) + 4 * prhoVal) * (sHat - psVal) +
            4 * sHat * (rhoHat - prhoVal)) := by
      dsimp only [FT_poly]; ring
    rw [hsplit2]
    have ha := abs_sub ((2 / dt) * (evalIntPoly (polyDeriv seg.pT) u / (seedS : ℝ)) - FT_poly)
      ((3 * (sHat + psVal) * That + (sig - 2) + 4 * prhoVal) * (sHat - psVal) +
        4 * sHat * (rhoHat - prhoVal))
    have hb := abs_add_le ((3 * (sHat + psVal) * That + (sig - 2) + 4 * prhoVal) * (sHat - psVal))
      (4 * sHat * (rhoHat - prhoVal))
    have heq_eTB : (eTB : ℝ) / (seedB : ℝ) =
        ((polyHiB 3 (16 * dtNs) resTPoly : Int) : ℝ) / (seedB : ℝ) +
        ((mulHi (6 * mulHi sMaxB seg.pTHiBCert + absSigM2B + 4 * seg.rhoMaxBCert) seg.errSBCert : Int) : ℝ) /
          (seedB : ℝ) +
        (4 * ((mulHi sMaxB errRhoB : Int) : ℝ)) / (seedB : ℝ) := by
      dsimp only [eTB]; push_cast; ring
    rw [heq_eTB]; linarith
  -- Combine via `norm_seedDVec_le_l1`
  apply (norm_seedDVec_le_l1 _).trans
  simp only [seedRawFWith, PiLp.sub_apply, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
  have heW8 : |(2 / dt) * (evalIntPoly (polyDeriv seg.pW) u / (seedS : ℝ)) -
      ((1 - What) + (1 / 4 : ℝ) * qVal * Pihat *
        ((2 * sig - 3 + 6 * sHat * That) * Pihat - 4 * That ^ 2))| / 8 ≤
      ((edivHi eWB 8 : Int) : ℝ) / (seedB : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hcomp0 (by norm_num : (0 : ℝ) ≤ 8)
    have h2 := div_le_div_of_nonneg_right (div_le_edivHi eWB 8 (by decide)) (le_of_lt hBR)
    calc _ ≤ ((eWB : ℝ) / (seedB : ℝ)) / 8 := h1
      _ = ((eWB : ℝ) / ((8 : Int) : ℝ)) / (seedB : ℝ) := by push_cast; ring
      _ ≤ _ := h2
  have heq_eps : (((edivHi eWB 8 + ePiB + 2 * eTB : Int)) : ℝ) / (seedB : ℝ) =
      ((edivHi eWB 8 : Int) : ℝ) / (seedB : ℝ) + (ePiB : ℝ) / (seedB : ℝ) +
      2 * ((eTB : ℝ) / (seedB : ℝ)) := by
    push_cast; ring
  rw [heq_eps]; linarith

private lemma inner_vec3_eq (u v : Vec3) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm]

private lemma norm_sq_vec3_eq (u : Vec3) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec3_eq]
  ring

private lemma hasDerivAt_rawF_along_line
    {qVal sig What Pihat That e0 e1 e2 θ : ℝ}
    (hW_pos : 0 < What + θ * (8 * e0))
    (hR_pos : 0 < seedDiscRRaw sig
      ((Real.sqrt (What + θ * (8 * e0)))⁻¹) (That + θ * (e2 / 2))) :
    let W := What + θ * (8 * e0)
    let Pi := Pihat + θ * e1
    let T := That + θ * (e2 / 2)
    let s := (Real.sqrt W)⁻¹
    let rho := Real.sqrt (seedDiscRRaw sig s T)
    HasDerivAt
      (fun x : ℝ =>
        let Wx := What + x * (8 * e0)
        let Pix := Pihat + x * e1
        let Tx := That + x * (e2 / 2)
        let sx := (Real.sqrt Wx)⁻¹
        let rhox := Real.sqrt (seedDiscRRaw sig sx Tx)
        let Fx := seedRawFWith qVal sig Wx Pix Tx sx rhox
        e0 * (Fx 0 / 8) + e1 * (Fx 1) + e2 * (2 * Fx 2))
      ((-1 - (3 / 4 : ℝ) * qVal * Pi ^ 2 * T * s ^ 3) * e0 ^ 2 +
       (2 * sig - 3 + 3 * s * T) * e1 ^ 2 +
       ((sig - 3) + 3 * s ^ 2 + s * (rho⁻¹) * (4 * T - 3 * s)) * e2 ^ 2 +
       ((1 / 8 : ℝ) * ((1 / 4 : ℝ) * qVal * (2 * (2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2)) +
         8 * (-(1 / 2 : ℝ) * s ^ 3 * T * (3 * Pi + 2))) * e0 * e1 +
       ((1 / 16 : ℝ) * ((1 / 4 : ℝ) * qVal * Pi * (6 * s * Pi - 8 * T)) +
         16 * (-(1 / 2 : ℝ) * s ^ 3 * (3 * s * T + sig - 2 + 4 * rho) +
           s * (-(3 / 2 : ℝ) * s ^ 3 * T + (3 / 2 : ℝ) * s ^ 3 * T * (rho⁻¹)))) * e0 * e2 +
       ((1 / 2 : ℝ) * (3 * s * Pi + 2 * s - 4 * T)) * e1 * e2) θ := by
  dsimp only
  set W : ℝ := What + θ * (8 * e0)
  set PiZ : ℝ := Pihat + θ * e1
  set T : ℝ := That + θ * (e2 / 2)
  set s : ℝ := (Real.sqrt W)⁻¹
  set rho : ℝ := Real.sqrt (seedDiscRRaw sig s T)
  have hsqrtW_pos : 0 < Real.sqrt W := Real.sqrt_pos.mpr hW_pos
  have hrho_pos : 0 < rho := Real.sqrt_pos.mpr hR_pos
  have hw : HasDerivAt (fun x : ℝ => What + x * (8 * e0)) (8 * e0) θ := by
    simpa using ((hasDerivAt_id θ).mul_const (8 * e0)).const_add What
  have hpi : HasDerivAt (fun x : ℝ => Pihat + x * e1) e1 θ := by
    simpa using ((hasDerivAt_id θ).mul_const e1).const_add Pihat
  have ht : HasDerivAt (fun x : ℝ => That + x * (e2 / 2)) (e2 / 2) θ := by
    simpa using ((hasDerivAt_id θ).mul_const (e2 / 2)).const_add That
  have hs : HasDerivAt (fun x : ℝ => (Real.sqrt (What + x * (8 * e0)))⁻¹)
      (-(1 / 2 : ℝ) * s ^ 3 * (8 * e0)) θ := by
    have hrt := (hw.sqrt (ne_of_gt hW_pos)).inv (ne_of_gt hsqrtW_pos)
    convert hrt using 1
    have hsq : (Real.sqrt W) ^ 2 = W := Real.sq_sqrt (le_of_lt hW_pos)
    have hpos' : 0 < Real.sqrt (What + θ * (8 * e0)) := hsqrtW_pos
    dsimp only [s, W] at hsq ⊢
    field_simp [ne_of_gt hpos']
  have hst : HasDerivAt
      (fun x : ℝ => (Real.sqrt (What + x * (8 * e0)))⁻¹ * (That + x * (e2 / 2)))
      ((-(1 / 2 : ℝ) * s ^ 3 * (8 * e0)) * T + s * (e2 / 2)) θ := by
    convert hs.mul ht using 1
  have ht2 : HasDerivAt (fun x : ℝ => (That + x * (e2 / 2)) ^ 2)
      (2 * T * (e2 / 2)) θ := by
    convert ht.pow 2 using 1
    dsimp only [T]; push_cast; ring
  have hR : HasDerivAt
      (fun x : ℝ => seedDiscRRaw sig ((Real.sqrt (What + x * (8 * e0)))⁻¹) (That + x * (e2 / 2)))
      (2 * T * (e2 / 2) + (1 / 2 : ℝ) * (-3 * (((-(1 / 2 : ℝ) * s ^ 3 * (8 * e0)) * T + s * (e2 / 2))))) θ := by
    unfold seedDiscRRaw
    have h1 := ((hasDerivAt_const θ ((3 / 2 : ℝ) - sig)).sub (hst.const_mul (3 : ℝ))).const_mul (1 / 2 : ℝ)
    convert ht2.add h1 using 1
    · funext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
    · ring
  have hrho : HasDerivAt
      (fun x : ℝ => Real.sqrt (seedDiscRRaw sig ((Real.sqrt (What + x * (8 * e0)))⁻¹) (That + x * (e2 / 2))))
      ((2 * T * (e2 / 2) + (1 / 2 : ℝ) * (-3 * (((-(1 / 2 : ℝ) * s ^ 3 * (8 * e0)) * T + s * (e2 / 2))))) /
        (2 * rho)) θ := hR.sqrt (ne_of_gt hR_pos)
  have hFW : HasDerivAt
      (fun x : ℝ =>
        (1 - (What + x * (8 * e0))) + (1 / 4 : ℝ) * qVal * (Pihat + x * e1) *
          ((2 * sig - 3 + 6 * (Real.sqrt (What + x * (8 * e0)))⁻¹ * (That + x * (e2 / 2))) *
            (Pihat + x * e1) - 4 * (That + x * (e2 / 2)) ^ 2))
      (-(8 * e0) + (1 / 4 : ℝ) * qVal *
        (e1 * ((2 * sig - 3 + 6 * s * T) * PiZ - 4 * T ^ 2) +
          PiZ * (((6 * (((-(1 / 2 : ℝ) * s ^ 3 * (8 * e0)) * T + s * (e2 / 2)))) * PiZ +
            (2 * sig - 3 + 6 * s * T) * e1) - 4 * (2 * T * (e2 / 2))))) θ := by
    have h1mW := (hasDerivAt_const θ (1 : ℝ)).sub hw
    have hin := (hst.const_mul (6 : ℝ)).const_add (2 * sig - 3)
    have hbrk := (hin.mul hpi).sub (ht2.const_mul (4 : ℝ))
    have hprod := (hpi.mul hbrk).const_mul ((1 / 4 : ℝ) * qVal)
    convert h1mW.add hprod using 1
    · funext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring
    · simp only [Pi.sub_apply, Pi.mul_apply]; dsimp only [W, PiZ, T, s]; ring
  have hFPi : HasDerivAt
      (fun x : ℝ =>
        (2 * sig - 3 + 3 * (Real.sqrt (What + x * (8 * e0)))⁻¹ * (That + x * (e2 / 2))) *
          (Pihat + x * e1) + 2 * (Real.sqrt (What + x * (8 * e0)))⁻¹ * (That + x * (e2 / 2)) -
          2 * (That + x * (e2 / 2)) ^ 2)
      (((3 * (((-(1 / 2 : ℝ) * s ^ 3 * (8 * e0)) * T + s * (e2 / 2)))) * PiZ +
        (2 * sig - 3 + 3 * s * T) * e1) +
        2 * (((-(1 / 2 : ℝ) * s ^ 3 * (8 * e0)) * T + s * (e2 / 2))) -
        2 * (2 * T * (e2 / 2))) θ := by
    have hin := (hst.const_mul (3 : ℝ)).const_add (2 * sig - 3)
    have hp1 := hin.mul hpi
    have hp2 := hst.const_mul (2 : ℝ)
    have hp3 := ht2.const_mul (2 : ℝ)
    convert (hp1.add hp2).sub hp3 using 1
    · funext x; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring
    · dsimp only [W, PiZ, T, s]; ring
  have hFT : HasDerivAt
      (fun x : ℝ =>
        (sig - 3) * (That + x * (e2 / 2)) +
          (Real.sqrt (What + x * (8 * e0)))⁻¹ *
            (3 * (Real.sqrt (What + x * (8 * e0)))⁻¹ * (That + x * (e2 / 2)) + sig - 2 +
              4 * Real.sqrt (seedDiscRRaw sig ((Real.sqrt (What + x * (8 * e0)))⁻¹) (That + x * (e2 / 2)))))
      ((sig - 3) * (e2 / 2) +
        ((-(1 / 2 : ℝ) * s ^ 3 * (8 * e0)) * (3 * s * T + sig - 2 + 4 * rho) +
          s * (3 * (((-(1 / 2 : ℝ) * s ^ 3 * (8 * e0)) * T + s * (e2 / 2))) +
            4 * ((2 * T * (e2 / 2) +
              (1 / 2 : ℝ) * (-3 * (((-(1 / 2 : ℝ) * s ^ 3 * (8 * e0)) * T + s * (e2 / 2))))) /
              (2 * rho))))) θ := by
    have hp1 := ht.const_mul (sig - 3)
    have hin := ((hst.const_mul (3 : ℝ)).add_const (sig - 2)).add (hrho.const_mul (4 : ℝ))
    have hp2 := hs.mul hin
    convert hp1.add hp2 using 1
    · funext x; simp only [Pi.add_apply, Pi.mul_apply]; ring
    · simp only [Pi.add_apply]; dsimp only [W, PiZ, T, s, rho]; ring
  have htot := ((hFW.div_const (8 : ℝ)).const_mul e0).add
    ((hFPi.const_mul e1).add ((hFT.const_mul (2 : ℝ)).const_mul e2))
  convert htot using 1
  · funext x; simp only [seedRawFWith, Pi.add_apply, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]; ring
  · dsimp only [PiZ]; field_simp [ne_of_gt hrho_pos]; ring

private lemma quad_pert_asymm_bound
    {d00 d11 d22 d01 d02 d12 a00 a11 a22 a01 a02 a12 : ℝ}
    (h00 : |d00| ≤ a00) (h11 : |d11| ≤ a11) (h22 : |d22| ≤ a22)
    (h01 : |d01| ≤ a01) (h02 : |d02| ≤ a02) (h12 : |d12| ≤ a12)
    (e0 e1 e2 : ℝ) :
    d00 * e0 ^ 2 + d11 * e1 ^ 2 + d22 * e2 ^ 2 +
      d01 * e0 * e1 + d02 * e0 * e2 + d12 * e1 * e2 ≤
      (a00 + a11 + a22 + a01 + a02 + a12) * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) := by
  set S : ℝ := e0 ^ 2 + e1 ^ 2 + e2 ^ 2
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hp00 : d00 * e0 ^ 2 ≤ a00 * S := by
    calc d00 * e0 ^ 2 ≤ |d00| * e0 ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ a00 * S := mul_le_mul h00 (by dsimp only [S]; nlinarith [sq_nonneg e1, sq_nonneg e2])
          (sq_nonneg _) (le_trans (abs_nonneg _) h00)
  have hp11 : d11 * e1 ^ 2 ≤ a11 * S := by
    calc d11 * e1 ^ 2 ≤ |d11| * e1 ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ a11 * S := mul_le_mul h11 (by dsimp only [S]; nlinarith [sq_nonneg e0, sq_nonneg e2])
          (sq_nonneg _) (le_trans (abs_nonneg _) h11)
  have hp22 : d22 * e2 ^ 2 ≤ a22 * S := by
    calc d22 * e2 ^ 2 ≤ |d22| * e2 ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ a22 * S := mul_le_mul h22 (by dsimp only [S]; nlinarith [sq_nonneg e0, sq_nonneg e1])
          (sq_nonneg _) (le_trans (abs_nonneg _) h22)
  have he01 : |e0 * e1| ≤ S := by
    rw [abs_mul]; dsimp only [S]
    nlinarith [sq_nonneg (|e0| - |e1|), sq_abs e0, sq_abs e1, sq_nonneg e2, abs_nonneg e0, abs_nonneg e1]
  have he02 : |e0 * e2| ≤ S := by
    rw [abs_mul]; dsimp only [S]
    nlinarith [sq_nonneg (|e0| - |e2|), sq_abs e0, sq_abs e2, sq_nonneg e1, abs_nonneg e0, abs_nonneg e2]
  have he12 : |e1 * e2| ≤ S := by
    rw [abs_mul]; dsimp only [S]
    nlinarith [sq_nonneg (|e1| - |e2|), sq_abs e1, sq_abs e2, sq_nonneg e0, abs_nonneg e1, abs_nonneg e2]
  have hp01 : d01 * e0 * e1 ≤ a01 * S := by
    calc d01 * e0 * e1 ≤ |d01 * (e0 * e1)| := by
          have : d01 * e0 * e1 = d01 * (e0 * e1) := by ring
          rw [this]; exact le_abs_self _
      _ = |d01| * |e0 * e1| := abs_mul _ _
      _ ≤ a01 * S := mul_le_mul h01 he01 (abs_nonneg _) (le_trans (abs_nonneg _) h01)
  have hp02 : d02 * e0 * e2 ≤ a02 * S := by
    calc d02 * e0 * e2 ≤ |d02 * (e0 * e2)| := by
          have : d02 * e0 * e2 = d02 * (e0 * e2) := by ring
          rw [this]; exact le_abs_self _
      _ = |d02| * |e0 * e2| := abs_mul _ _
      _ ≤ a02 * S := mul_le_mul h02 he02 (abs_nonneg _) (le_trans (abs_nonneg _) h02)
  have hp12 : d12 * e1 * e2 ≤ a12 * S := by
    calc d12 * e1 * e2 ≤ |d12 * (e1 * e2)| := by
          have : d12 * e1 * e2 = d12 * (e1 * e2) := by ring
          rw [this]; exact le_abs_self _
      _ = |d12| * |e1 * e2| := abs_mul _ _
      _ ≤ a12 * S := mul_le_mul h12 he12 (abs_nonneg _) (le_trans (abs_nonneg _) h12)
  linarith

private lemma quad_pert_gershgorin_bound
    {d00 d11 d22 d01 d02 d12 a00 a11 a22 a01 a02 a12 M : ℝ}
    (h00 : |d00| ≤ a00) (h11 : |d11| ≤ a11) (h22 : |d22| ≤ a22)
    (h01 : |d01| ≤ a01) (h02 : |d02| ≤ a02) (h12 : |d12| ≤ a12)
    (hM0 : a00 + a01 + a02 ≤ M) (hM1 : a11 + a01 + a12 ≤ M) (hM2 : a22 + a02 + a12 ≤ M)
    (e0 e1 e2 : ℝ) :
    d00 * e0 ^ 2 + d11 * e1 ^ 2 + d22 * e2 ^ 2 +
      2 * d01 * e0 * e1 + 2 * d02 * e0 * e2 + 2 * d12 * e1 * e2 ≤
      M * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) := by
  have hp00 : d00 * e0 ^ 2 ≤ a00 * e0 ^ 2 :=
    (le_abs_self d00 |>.trans h00 |> fun h => mul_le_mul_of_nonneg_right h (sq_nonneg e0))
  have hp11 : d11 * e1 ^ 2 ≤ a11 * e1 ^ 2 :=
    (le_abs_self d11 |>.trans h11 |> fun h => mul_le_mul_of_nonneg_right h (sq_nonneg e1))
  have hp22 : d22 * e2 ^ 2 ≤ a22 * e2 ^ 2 :=
    (le_abs_self d22 |>.trans h22 |> fun h => mul_le_mul_of_nonneg_right h (sq_nonneg e2))
  have he01 : 2 * |e0 * e1| ≤ e0 ^ 2 + e1 ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|e0| - |e1|), sq_abs e0, sq_abs e1]
  have he02 : 2 * |e0 * e2| ≤ e0 ^ 2 + e2 ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|e0| - |e2|), sq_abs e0, sq_abs e2]
  have he12 : 2 * |e1 * e2| ≤ e1 ^ 2 + e2 ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|e1| - |e2|), sq_abs e1, sq_abs e2]
  have hp01 : 2 * d01 * e0 * e1 ≤ a01 * (e0 ^ 2 + e1 ^ 2) := by
    have h1 : 2 * d01 * e0 * e1 ≤ |d01| * (2 * |e0 * e1|) := by
      have : 2 * d01 * e0 * e1 = d01 * (2 * (e0 * e1)) := by ring
      rw [this]
      calc d01 * (2 * (e0 * e1)) ≤ |d01 * (2 * (e0 * e1))| := le_abs_self _
        _ = |d01| * (2 * |e0 * e1|) := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact h1.trans (mul_le_mul h01 he01 (by positivity) (le_trans (abs_nonneg _) h01))
  have hp02 : 2 * d02 * e0 * e2 ≤ a02 * (e0 ^ 2 + e2 ^ 2) := by
    have h1 : 2 * d02 * e0 * e2 ≤ |d02| * (2 * |e0 * e2|) := by
      have : 2 * d02 * e0 * e2 = d02 * (2 * (e0 * e2)) := by ring
      rw [this]
      calc d02 * (2 * (e0 * e2)) ≤ |d02 * (2 * (e0 * e2))| := le_abs_self _
        _ = |d02| * (2 * |e0 * e2|) := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact h1.trans (mul_le_mul h02 he02 (by positivity) (le_trans (abs_nonneg _) h02))
  have hp12 : 2 * d12 * e1 * e2 ≤ a12 * (e1 ^ 2 + e2 ^ 2) := by
    have h1 : 2 * d12 * e1 * e2 ≤ |d12| * (2 * |e1 * e2|) := by
      have : 2 * d12 * e1 * e2 = d12 * (2 * (e1 * e2)) := by ring
      rw [this]
      calc d12 * (2 * (e1 * e2)) ≤ |d12 * (2 * (e1 * e2))| := le_abs_self _
        _ = |d12| * (2 * |e1 * e2|) := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact h1.trans (mul_le_mul h12 he12 (by positivity) (le_trans (abs_nonneg _) h12))
  nlinarith [sq_nonneg e0, sq_nonneg e1, sq_nonneg e2]

/-- Componentwise integer MVT Jacobian perturbation helpers (each depth ≤ 3 so `whnf` is `O(1)`). -/
private def calcDJ00B (seg : SeedSeg) (ds3B : Int) : Int :=
  let dPiB : Int := seg.rCapB
  let dTB : Int := edivHi seg.rCapB 2
  let (mPi2, dPi2) := pmulInt seg.pPiHiBCert dPiB seg.pPiHiBCert dPiB
  let (mPi2T, dPi2T) := pmulInt mPi2 dPi2 seg.pTHiBCert dTB
  let (mPi2Ts3, dPi2Ts3) := pmulInt mPi2T dPi2T seg.s3MaxBCert ds3B
  (pmulInt seg.qHatBCert seg.dqBCert (edivHi (3 * mPi2Ts3) 4) (edivHi (3 * dPi2Ts3) 4)).2

private def calcDJ01_10B (seg : SeedSeg) (dsB ds3B : Int) : Int :=
  let dPiB : Int := seg.rCapB
  let dTB : Int := edivHi seg.rCapB 2
  let dsTB : Int := (pmulInt seg.sHatBCert dsB seg.pTHiBCert dTB).2
  let dT2B : Int := (pmulInt seg.pTHiBCert dTB seg.pTHiBCert dTB).2
  let abs2SigM3B : Int := edivHi (|2 * seg.sig16 - 48| * seedB) 16
  let mIn01 : Int := abs2SigM3B + 6 * mulHi seg.sHatBCert seg.pTHiBCert
  let (mT01, dT01) := pmulInt (2 * mIn01) (12 * dsTB) seg.pPiHiBCert dPiB
  let dJ01B : Int :=
    (pmulInt (edivHi seg.qHatBCert 4) (edivHi seg.dqBCert 4)
      (mT01 + 4 * mulHi seg.pTHiBCert seg.pTHiBCert) (dT01 + 4 * dT2B)).2
  let (ms3T, ds3T) := pmulInt seg.s3MaxBCert ds3B seg.pTHiBCert dTB
  let dJ10B : Int :=
    (pmulInt (edivHi ms3T 2) (edivHi ds3T 2) (3 * seg.pPiHiBCert + 2 * seedB) (3 * dPiB)).2
  edivHi dJ01B 8 + 8 * dJ10B

private def calcDJ02_20B (seg : SeedSeg) (dsB ds3B drhoB driB : Int) : Int :=
  let dPiB : Int := seg.rCapB
  let dTB : Int := edivHi seg.rCapB 2
  let dsTB : Int := (pmulInt seg.sHatBCert dsB seg.pTHiBCert dTB).2
  let (msPi, dsPi) := pmulInt seg.sHatBCert dsB seg.pPiHiBCert dPiB
  let (mT02, dT02) := pmulInt seg.pPiHiBCert dPiB (6 * msPi + 8 * seg.pTHiBCert) (6 * dsPi + 8 * dTB)
  let dJ02B : Int := (pmulInt (edivHi seg.qHatBCert 4) (edivHi seg.dqBCert 4) mT02 dT02).2
  let (ms3T, ds3T) := pmulInt seg.s3MaxBCert ds3B seg.pTHiBCert dTB
  let absSigM2B : Int := edivHi (|seg.sig16 - 32| * seedB) 16
  let mBrk20 : Int := 3 * mulHi seg.sHatBCert seg.pTHiBCert + absSigM2B + 4 * seg.rhoMaxBCert
  let dJ20A : Int := (pmulInt (edivHi seg.s3MaxBCert 2) (edivHi ds3B 2) mBrk20 (3 * dsTB + 4 * drhoB)).2
  let (ms3Tri, ds3Tri) := pmulInt (edivHi (3 * ms3T) 2) (edivHi (3 * ds3T) 2) seg.riMaxBCert driB
  let dJ20B_part : Int :=
    (pmulInt seg.sHatBCert dsB (edivHi (3 * ms3T) 2 + ms3Tri) (edivHi (3 * ds3T) 2 + ds3Tri)).2
  edivHi dJ02B 16 + 16 * (dJ20A + dJ20B_part)

private def calcDJ11B (seg : SeedSeg) (dsB : Int) : Int :=
  3 * (pmulInt seg.sHatBCert dsB seg.pTHiBCert (edivHi seg.rCapB 2)).2

private def calcDJ12B (seg : SeedSeg) (dsB : Int) : Int :=
  edivHi (3 * (pmulInt seg.sHatBCert dsB seg.pPiHiBCert seg.rCapB).2 + 2 * dsB + 4 * edivHi seg.rCapB 2) 2

private def calcDJ22B (seg : SeedSeg) (dsB driB : Int) : Int :=
  let dTB : Int := edivHi seg.rCapB 2
  let mdRdT : Int := 2 * seg.pTHiBCert + edivHi (3 * seg.sHatBCert) 2
  let ddRdT : Int := 2 * dTB + edivHi (3 * dsB) 2
  let (m22In, d22In) := pmulInt (2 * mdRdT) (2 * ddRdT) seg.riMaxBCert driB
  let ds2 : Int := (pmulInt seg.sHatBCert dsB seg.sHatBCert dsB).2
  let dJ22B_part : Int := (pmulInt seg.sHatBCert dsB m22In d22In).2
  3 * ds2 + dJ22B_part

private def calcEtaMvtB (seg : SeedSeg) (dsB ds3B drhoB driB : Int) : Int :=
  calcDJ00B seg ds3B + calcDJ11B seg dsB + calcDJ22B seg dsB driB +
    calcDJ01_10B seg dsB ds3B + calcDJ02_20B seg dsB ds3B drhoB driB + calcDJ12B seg dsB

private lemma scale_seedB_edivHi {a : ℝ} {M c d : Int}
    (hc : 0 ≤ c) (hd : 0 < d) (ha : |a| ≤ (M : ℝ) / (seedB : ℝ)) :
    |((c : ℝ) / (d : ℝ)) * a| ≤ ((edivHi (c * M) d : Int) : ℝ) / (seedB : ℝ) := by
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hcd : (0 : ℝ) ≤ (c : ℝ) / (d : ℝ) :=
    div_nonneg (by exact_mod_cast hc) (le_of_lt (by exact_mod_cast hd))
  rw [abs_mul, abs_of_nonneg hcd]
  have hhi := div_le_div_of_nonneg_right (div_le_edivHi (c * M) d hd) (le_of_lt hBR)
  calc ((c : ℝ) / (d : ℝ)) * |a|
      ≤ ((c : ℝ) / (d : ℝ)) * ((M : ℝ) / (seedB : ℝ)) := mul_le_mul_of_nonneg_left ha hcd
    _ = (((c * M : Int) : ℝ) / (d : ℝ)) / (seedB : ℝ) := by push_cast; ring
    _ ≤ ((edivHi (c * M) d : Int) : ℝ) / (seedB : ℝ) := hhi

/-- Exact polynomial symmetrized Jacobian identities at scale `256 * S^5`. -/
private lemma symm_jacobian_poly_identities
    {seg : SeedSeg} (u : ℝ)
    (hcerts :
      seg.ps2Cert = polyMul seg.ps seg.ps ∧
      seg.pspTCert = polyMul seg.ps seg.pT ∧
      seg.pT2Cert = polyMul seg.pT seg.pT ∧
      seg.pPi2Cert = polyMul seg.pPi seg.pPi ∧
      seg.pspPiCert = polyMul seg.ps seg.pPi ∧
      seg.ps3pTCert = polyMul seg.ps3 seg.pT ∧
      seg.pqpPiCert = polyMul seg.pq seg.pPi ∧
      seg.pPi2ps3pTCert = polyMul seg.pPi2Cert seg.ps3pTCert ∧
      seg.psps3pTCert = polyMul seg.ps seg.ps3pTCert ∧
      seg.brkWS3Cert =
        polySub (polyMul seg.pPi (polyAdd [(2 * seg.sig16 - 48) * (seedS ^ 2)]
          (polyScale 96 seg.pspTCert))) (polyScale (64 * seedS) seg.pT2Cert))
    (hsK :
      seg.s00KCert =
        polySub [-(256 * (seedS ^ 5))] (polyScale 192 (polyMul seg.pq seg.pPi2ps3pTCert)) ∧
      seg.s01KCert =
        polyAdd
          (polyScale (seedS / 2) (polyMul seg.pq (polyAdd seg.brkWS3Cert (polyScale (32 * seedS) seg.pT2Cert))))
          (polyScale (-(512 * (seedS ^ 2)))
            (polyMul seg.ps3pTCert (polyAdd (polyScale 3 seg.pPi) [2 * seedS]))) ∧
      seg.s02KCert =
        polyAdd
          (polyScale (2 * seedS)
            (polyMul seg.pqpPiCert (polySub (polyScale 6 seg.pspPiCert) (polyScale (8 * seedS) seg.pT))))
          (polyAdd
            (polyScale (-(64 * (seedS ^ 2)))
              (polyMul seg.ps3 (polyAdd [(seg.sig16 - 32) * (seedS ^ 2)]
                (polyAdd (polyScale 48 seg.pspTCert) (polyScale (64 * seedS) seg.prho)))))
            (polyScale (3072 * seedS) (polyMul seg.psps3pTCert (polySub seg.prhoInv [seedS])))) ∧
      seg.s22KCert =
        polyAdd [(16 * seg.sig16 - 768) * (seedS ^ 5)]
          (polyScale (256 * (seedS ^ 2))
            (polyAdd (polyScale (3 * seedS) seg.ps2Cert)
              (polyMul seg.ps
                (polyMul seg.prhoInv (polySub (polyScale 4 seg.pT) (polyScale 3 seg.ps)))))))
    (e0 e1 e2 : ℝ) :
    let sig : ℝ := (seg.sig16 : ℝ) / 16
    let Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
    let That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
    let psVal : ℝ := evalIntPoly seg.ps u / (seedS : ℝ)
    let ps3Val : ℝ := evalIntPoly seg.ps3 u / (seedS : ℝ)
    let prhoVal : ℝ := evalIntPoly seg.prho u / (seedS : ℝ)
    let prhoInvVal : ℝ := evalIntPoly seg.prhoInv u / (seedS : ℝ)
    let pqVal : ℝ := evalIntPoly seg.pq u / (seedS : ℝ)
    let s11K : List Int :=
      polyAdd [(32 * seg.sig16 - 768) * (seedS ^ 5)] (polyScale (768 * (seedS ^ 3)) seg.pspTCert)
    let s12K : List Int :=
      polyScale (64 * (seedS ^ 3))
        (polySub (polyAdd (polyScale 3 seg.pspPiCert) (polyScale (2 * seedS) seg.ps))
          (polyScale (4 * seedS) seg.pT))
    (-1 - (3 / 4 : ℝ) * pqVal * Pihat ^ 2 * That * ps3Val) * e0 ^ 2 +
    (2 * sig - 3 + 3 * psVal * That) * e1 ^ 2 +
    ((sig - 3) + 3 * psVal ^ 2 + psVal * prhoInvVal * (4 * That - 3 * psVal)) * e2 ^ 2 +
    ((1 / 8 : ℝ) * ((1 / 4 : ℝ) * pqVal * (2 * (2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)) +
      8 * (-(1 / 2 : ℝ) * ps3Val * That * (3 * Pihat + 2))) * e0 * e1 +
    ((1 / 16 : ℝ) * ((1 / 4 : ℝ) * pqVal * Pihat * (6 * psVal * Pihat - 8 * That)) +
      16 * (-(1 / 2 : ℝ) * ps3Val * (3 * psVal * That + sig - 2 + 4 * prhoVal) +
        psVal * (-(3 / 2 : ℝ) * ps3Val * That + (3 / 2 : ℝ) * ps3Val * That * prhoInvVal))) * e0 * e2 +
    ((1 / 2 : ℝ) * (3 * psVal * Pihat + 2 * psVal - 4 * That)) * e1 * e2 =
    (evalIntPoly seg.s00KCert u / (256 * ((seedS : ℝ) ^ 5))) * e0 ^ 2 +
    (evalIntPoly s11K u / (256 * ((seedS : ℝ) ^ 5))) * e1 ^ 2 +
    (evalIntPoly seg.s22KCert u / (256 * ((seedS : ℝ) ^ 5))) * e2 ^ 2 +
    2 * (evalIntPoly seg.s01KCert u / (256 * ((seedS : ℝ) ^ 5))) * e0 * e1 +
    2 * (evalIntPoly seg.s02KCert u / (256 * ((seedS : ℝ) ^ 5))) * e0 * e2 +
    2 * (evalIntPoly s12K u / (256 * ((seedS : ℝ) ^ 5))) * e1 * e2 := by
  dsimp only
  have hSR : (seedS : ℝ) ≠ 0 := ne_of_gt seedS_pos
  rcases hcerts with ⟨hps2, hpspT, hpT2, hpPi2, hpspPi, hps3pT, hpqpPi, hpPi2ps3pT, hpsps3pT, hbrkW⟩
  rcases hsK with ⟨hs00K, hs01K, hs02K, hs22K⟩
  have hS00_eq :
      -1 - (3 / 4 : ℝ) * (evalIntPoly seg.pq u / (seedS : ℝ)) *
        (evalIntPoly seg.pPi u / (seedS : ℝ)) ^ 2 *
        (evalIntPoly seg.pT u / (seedS : ℝ)) *
        (evalIntPoly seg.ps3 u / (seedS : ℝ)) =
      evalIntPoly seg.s00KCert u / (256 * ((seedS : ℝ) ^ 5)) := by
    rw [hs00K, hpPi2ps3pT, hpPi2, hps3pT]
    simp only [evalIntPoly_polySub, evalIntPoly_polyScale, evalIntPoly_polyMul, evalIntPoly, mul_zero, add_zero]
    push_cast; field_simp [hSR]; ring
  have hS11_eq :
      2 * ((seg.sig16 : ℝ) / 16) - 3 + 3 * (evalIntPoly seg.ps u / (seedS : ℝ)) *
        (evalIntPoly seg.pT u / (seedS : ℝ)) =
      evalIntPoly (polyAdd [(32 * seg.sig16 - 768) * (seedS ^ 5)]
        (polyScale (768 * (seedS ^ 3)) seg.pspTCert)) u / (256 * ((seedS : ℝ) ^ 5)) := by
    rw [hpspT]
    simp only [evalIntPoly_polyAdd, evalIntPoly_polyScale, evalIntPoly_polyMul, evalIntPoly, mul_zero, add_zero]
    push_cast; field_simp [hSR]; ring
  have hS22_eq :
      ((seg.sig16 : ℝ) / 16 - 3) + 3 * (evalIntPoly seg.ps u / (seedS : ℝ)) ^ 2 +
        (evalIntPoly seg.ps u / (seedS : ℝ)) * (evalIntPoly seg.prhoInv u / (seedS : ℝ)) *
          (4 * (evalIntPoly seg.pT u / (seedS : ℝ)) - 3 * (evalIntPoly seg.ps u / (seedS : ℝ))) =
      evalIntPoly seg.s22KCert u / (256 * ((seedS : ℝ) ^ 5)) := by
    rw [hs22K, hps2]
    simp only [evalIntPoly_polyAdd, evalIntPoly_polySub, evalIntPoly_polyScale, evalIntPoly_polyMul,
      evalIntPoly, mul_zero, add_zero]
    push_cast; field_simp [hSR]; ring
  have hS01_eq :
      (1 / 8 : ℝ) * ((1 / 4 : ℝ) * (evalIntPoly seg.pq u / (seedS : ℝ)) *
        (2 * (2 * ((seg.sig16 : ℝ) / 16) - 3 + 6 * (evalIntPoly seg.ps u / (seedS : ℝ)) *
          (evalIntPoly seg.pT u / (seedS : ℝ))) * (evalIntPoly seg.pPi u / (seedS : ℝ)) -
          4 * (evalIntPoly seg.pT u / (seedS : ℝ)) ^ 2)) +
        8 * (-(1 / 2 : ℝ) * (evalIntPoly seg.ps3 u / (seedS : ℝ)) *
          (evalIntPoly seg.pT u / (seedS : ℝ)) * (3 * (evalIntPoly seg.pPi u / (seedS : ℝ)) + 2)) =
      2 * (evalIntPoly seg.s01KCert u / (256 * ((seedS : ℝ) ^ 5))) := by
    rw [hs01K, hbrkW, hpspT, hpT2, hps3pT]
    simp only [evalIntPoly_polyAdd, evalIntPoly_polySub, evalIntPoly_polyScale, evalIntPoly_polyMul,
      evalIntPoly, mul_zero, add_zero]
    have hS2 : (((seedS / 2 : Int)) : ℝ) = (seedS : ℝ) / 2 := by norm_num [seedS]
    push_cast; rw [hS2]; field_simp [hSR]; ring
  have hS02_eq :
      (1 / 16 : ℝ) * ((1 / 4 : ℝ) * (evalIntPoly seg.pq u / (seedS : ℝ)) *
        (evalIntPoly seg.pPi u / (seedS : ℝ)) *
        (6 * (evalIntPoly seg.ps u / (seedS : ℝ)) * (evalIntPoly seg.pPi u / (seedS : ℝ)) -
          8 * (evalIntPoly seg.pT u / (seedS : ℝ)))) +
        16 * (-(1 / 2 : ℝ) * (evalIntPoly seg.ps3 u / (seedS : ℝ)) *
          (3 * (evalIntPoly seg.ps u / (seedS : ℝ)) * (evalIntPoly seg.pT u / (seedS : ℝ)) +
            (seg.sig16 : ℝ) / 16 - 2 + 4 * (evalIntPoly seg.prho u / (seedS : ℝ))) +
          (evalIntPoly seg.ps u / (seedS : ℝ)) *
            (-(3 / 2 : ℝ) * (evalIntPoly seg.ps3 u / (seedS : ℝ)) * (evalIntPoly seg.pT u / (seedS : ℝ)) +
              (3 / 2 : ℝ) * (evalIntPoly seg.ps3 u / (seedS : ℝ)) * (evalIntPoly seg.pT u / (seedS : ℝ)) *
                (evalIntPoly seg.prhoInv u / (seedS : ℝ)))) =
      2 * (evalIntPoly seg.s02KCert u / (256 * ((seedS : ℝ) ^ 5))) := by
    rw [hs02K, hpqpPi, hpspPi, hpspT, hpsps3pT, hps3pT]
    simp only [evalIntPoly_polyAdd, evalIntPoly_polySub, evalIntPoly_polyScale, evalIntPoly_polyMul,
      evalIntPoly, mul_zero, add_zero]
    push_cast; field_simp [hSR]; ring
  have hS12_eq :
      (1 / 2 : ℝ) * (3 * (evalIntPoly seg.ps u / (seedS : ℝ)) * (evalIntPoly seg.pPi u / (seedS : ℝ)) +
        2 * (evalIntPoly seg.ps u / (seedS : ℝ)) - 4 * (evalIntPoly seg.pT u / (seedS : ℝ))) =
      2 * (evalIntPoly (polyScale (64 * (seedS ^ 3))
        (polySub (polyAdd (polyScale 3 seg.pspPiCert) (polyScale (2 * seedS) seg.ps))
          (polyScale (4 * seedS) seg.pT))) u / (256 * ((seedS : ℝ) ^ 5))) := by
    rw [hpspPi]
    simp only [evalIntPoly_polyAdd, evalIntPoly_polySub, evalIntPoly_polyScale, evalIntPoly_polyMul]
    push_cast; field_simp [hSR]; ring
  rw [hS00_eq, hS11_eq, hS22_eq, hS01_eq, hS02_eq, hS12_eq]

private lemma inv_scale_seedB_edivHi {a : ℝ} {M d : Int}
    (hd : 0 < d) (ha : |a| ≤ (M : ℝ) / (seedB : ℝ)) :
    |(1 / (d : ℝ)) * a| ≤ ((edivHi M d : Int) : ℝ) / (seedB : ℝ) := by
  simpa [one_mul] using scale_seedB_edivHi (c := 1) (d := d) (by decide) hd ha

private lemma three_halves_seedB_edivHi {a : ℝ} {M : Int}
    (ha : |a| ≤ (M : ℝ) / (seedB : ℝ)) :
    |(3 / 2 : ℝ) * a| ≤ ((edivHi (3 * M) 2 : Int) : ℝ) / (seedB : ℝ) := by
  simpa using scale_seedB_edivHi (c := 3) (d := 2) (by decide) (by decide) ha

private lemma pert_hd00
    {seg : SeedSeg} {qVal pqVal Pi Pihat T That s ps3Val : ℝ} {ds3B : Int}
    (hdPi : |Pi - Pihat| ≤ (seg.rCapB : ℝ) / (seedB : ℝ))
    (hdT : |T - That| ≤ ((edivHi seg.rCapB 2 : Int) : ℝ) / (seedB : ℝ))
    (hPiMax : |Pihat| ≤ (seg.pPiHiBCert : ℝ) / (seedB : ℝ))
    (hTMax : |That| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ))
    (hs3Max : |ps3Val| ≤ (seg.s3MaxBCert : ℝ) / (seedB : ℝ))
    (hds3 : |s ^ 3 - ps3Val| ≤ (ds3B : ℝ) / (seedB : ℝ))
    (hqHat : |pqVal| ≤ (seg.qHatBCert : ℝ) / (seedB : ℝ))
    (hdq : |qVal - pqVal| ≤ (seg.dqBCert : ℝ) / (seedB : ℝ)) :
    |(-1 - (3 / 4 : ℝ) * qVal * Pi ^ 2 * T * s ^ 3) -
      (-1 - (3 / 4 : ℝ) * pqVal * Pihat ^ 2 * That * ps3Val)| ≤
    ((calcDJ00B seg ds3B : Int) : ℝ) / (seedB : ℝ) := by
  unfold calcDJ00B
  dsimp only
  have hPi2 := pmulInt_spec hPiMax hdPi hPiMax hdPi
  have hPi2_1 : |Pihat ^ 2| ≤ ((pmulInt seg.pPiHiBCert seg.rCapB seg.pPiHiBCert seg.rCapB).1 : ℝ) / (seedB : ℝ) := by
    rw [sq]; exact hPi2.1
  have hPi2_2 : |Pi ^ 2 - Pihat ^ 2| ≤ ((pmulInt seg.pPiHiBCert seg.rCapB seg.pPiHiBCert seg.rCapB).2 : ℝ) / (seedB : ℝ) := by
    rw [sq, sq]; exact hPi2.2
  have hPi2T := pmulInt_spec hPi2_1 hPi2_2 hTMax hdT
  have hPi2Ts3 := pmulInt_spec hPi2T.1 hPi2T.2 hs3Max hds3
  have h34_1 : |(3 / 4 : ℝ) * ((Pihat ^ 2 * That) * ps3Val)| ≤
      ((edivHi (3 * (pmulInt (pmulInt (pmulInt seg.pPiHiBCert seg.rCapB seg.pPiHiBCert seg.rCapB).1
        (pmulInt seg.pPiHiBCert seg.rCapB seg.pPiHiBCert seg.rCapB).2 seg.pTHiBCert (edivHi seg.rCapB 2)).1
        (pmulInt (pmulInt seg.pPiHiBCert seg.rCapB seg.pPiHiBCert seg.rCapB).1
          (pmulInt seg.pPiHiBCert seg.rCapB seg.pPiHiBCert seg.rCapB).2 seg.pTHiBCert (edivHi seg.rCapB 2)).2
        seg.s3MaxBCert ds3B).1) 4 : Int) : ℝ) / (seedB : ℝ) := by
    simpa using scale_seedB_edivHi (c := 3) (d := 4) (by decide) (by decide) hPi2Ts3.1
  have h34_2 : |(3 / 4 : ℝ) * ((Pi ^ 2 * T) * s ^ 3) - (3 / 4 : ℝ) * ((Pihat ^ 2 * That) * ps3Val)| ≤
      ((edivHi (3 * (pmulInt (pmulInt (pmulInt seg.pPiHiBCert seg.rCapB seg.pPiHiBCert seg.rCapB).1
        (pmulInt seg.pPiHiBCert seg.rCapB seg.pPiHiBCert seg.rCapB).2 seg.pTHiBCert (edivHi seg.rCapB 2)).1
        (pmulInt (pmulInt seg.pPiHiBCert seg.rCapB seg.pPiHiBCert seg.rCapB).1
          (pmulInt seg.pPiHiBCert seg.rCapB seg.pPiHiBCert seg.rCapB).2 seg.pTHiBCert (edivHi seg.rCapB 2)).2
        seg.s3MaxBCert ds3B).2) 4 : Int) : ℝ) / (seedB : ℝ) := by
    have hsub : (3 / 4 : ℝ) * ((Pi ^ 2 * T) * s ^ 3) - (3 / 4 : ℝ) * ((Pihat ^ 2 * That) * ps3Val) =
        ((3 : ℝ) / (4 : ℝ)) * ((Pi ^ 2 * T) * s ^ 3 - (Pihat ^ 2 * That) * ps3Val) := by norm_num; ring
    rw [hsub]
    exact scale_seedB_edivHi (c := 3) (d := 4) (by decide) (by decide) hPi2Ts3.2
  have hJ00_pm := pmulInt_spec hqHat hdq h34_1 h34_2
  have hrew : (-1 - (3 / 4 : ℝ) * qVal * Pi ^ 2 * T * s ^ 3) -
      (-1 - (3 / 4 : ℝ) * pqVal * Pihat ^ 2 * That * ps3Val) =
      -(qVal * ((3 / 4 : ℝ) * ((Pi ^ 2 * T) * s ^ 3)) -
        pqVal * ((3 / 4 : ℝ) * ((Pihat ^ 2 * That) * ps3Val))) := by ring
  rw [hrew, abs_neg]
  exact hJ00_pm.2

private lemma pert_hd01
    {seg : SeedSeg} {qVal pqVal Pi Pihat T That s psVal ps3Val : ℝ} {dsB ds3B : Int}
    (hdPi : |Pi - Pihat| ≤ (seg.rCapB : ℝ) / (seedB : ℝ))
    (hdT : |T - That| ≤ ((edivHi seg.rCapB 2 : Int) : ℝ) / (seedB : ℝ))
    (hPiMax : |Pihat| ≤ (seg.pPiHiBCert : ℝ) / (seedB : ℝ))
    (hTMax : |That| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ))
    (hsHat : |psVal| ≤ (seg.sHatBCert : ℝ) / (seedB : ℝ))
    (hds : |s - psVal| ≤ (dsB : ℝ) / (seedB : ℝ))
    (hs3Max : |ps3Val| ≤ (seg.s3MaxBCert : ℝ) / (seedB : ℝ))
    (hds3 : |s ^ 3 - ps3Val| ≤ (ds3B : ℝ) / (seedB : ℝ))
    (hqHat : |pqVal| ≤ (seg.qHatBCert : ℝ) / (seedB : ℝ))
    (hdq : |qVal - pqVal| ≤ (seg.dqBCert : ℝ) / (seedB : ℝ)) :
    |((1 / 8 : ℝ) * ((1 / 4 : ℝ) * qVal * (2 * (2 * ((seg.sig16 : ℝ) / 16) - 3 + 6 * s * T) * Pi - 4 * T ^ 2)) +
       8 * (-(1 / 2 : ℝ) * s ^ 3 * T * (3 * Pi + 2))) -
     ((1 / 8 : ℝ) * ((1 / 4 : ℝ) * pqVal * (2 * (2 * ((seg.sig16 : ℝ) / 16) - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)) +
       8 * (-(1 / 2 : ℝ) * ps3Val * That * (3 * Pihat + 2)))| ≤
    ((calcDJ01_10B seg dsB ds3B : Int) : ℝ) / (seedB : ℝ) := by
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  set sig : ℝ := (seg.sig16 : ℝ) / 16
  set dTB : Int := edivHi seg.rCapB 2
  have hsT := pmulInt_spec hsHat hds hTMax hdT
  have hT2 := pmulInt_spec hTMax hdT hTMax hdT
  set dsTB : Int := (pmulInt seg.sHatBCert dsB seg.pTHiBCert dTB).2
  set dT2B : Int := (pmulInt seg.pTHiBCert dTB seg.pTHiBCert dTB).2
  have hT2_1 : |That ^ 2| ≤ ((mulHi seg.pTHiBCert seg.pTHiBCert : Int) : ℝ) / (seedB : ℝ) := by
    rw [sq]; exact hT2.1
  have hT2_2 : |T ^ 2 - That ^ 2| ≤ (dT2B : ℝ) / (seedB : ℝ) := by rw [sq, sq]; exact hT2.2
  set abs2SigM3B : Int := edivHi (|2 * seg.sig16 - 48| * seedB) 16
  set mIn01 : Int := abs2SigM3B + 6 * mulHi seg.sHatBCert seg.pTHiBCert
  have hmIn01_b : |2 * (2 * sig - 3 + 6 * psVal * That)| ≤ ((2 * mIn01 : Int) : ℝ) / (seedB : ℝ) := by
    have h2s3 : |2 * sig - 3| ≤ (abs2SigM3B : ℝ) / (seedB : ℝ) := by
      have h1 : |2 * sig - 3| = ((((|2 * seg.sig16 - 48| * seedB : Int) : ℝ) / ((16 : Int) : ℝ)) / (seedB : ℝ)) := by
        dsimp only [sig]
        have hsub : 2 * ((seg.sig16 : ℝ) / 16) - 3 = ((2 * seg.sig16 - 48 : Int) : ℝ) / 16 := by push_cast; ring
        rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
        push_cast; field_simp [ne_of_gt hBR]
      rw [h1]
      exact div_le_div_of_nonneg_right
        (div_le_edivHi (|2 * seg.sig16 - 48| * seedB) 16 (by decide)) (le_of_lt hBR)
    have h6sT : |6 * psVal * That| ≤ 6 * (((mulHi seg.sHatBCert seg.pTHiBCert : Int) : ℝ) / (seedB : ℝ)) := by
      have : 6 * psVal * That = 6 * (psVal * That) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      exact mul_le_mul_of_nonneg_left hsT.1 (by norm_num)
    have htri := abs_add_le (2 * sig - 3) (6 * psVal * That)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have heq_rhs : ((2 * mIn01 : Int) : ℝ) / (seedB : ℝ) =
        2 * ((abs2SigM3B : ℝ) / (seedB : ℝ) +
          6 * (((mulHi seg.sHatBCert seg.pTHiBCert : Int) : ℝ) / (seedB : ℝ))) := by
      dsimp only [mIn01]; push_cast; ring
    rw [heq_rhs]; linarith
  have hdIn01_b : |2 * (2 * sig - 3 + 6 * s * T) - 2 * (2 * sig - 3 + 6 * psVal * That)| ≤
      ((12 * dsTB : Int) : ℝ) / (seedB : ℝ) := by
    have : 2 * (2 * sig - 3 + 6 * s * T) - 2 * (2 * sig - 3 + 6 * psVal * That) =
        12 * (s * T - psVal * That) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12), Int.cast_mul, Int.cast_ofNat, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hsT.2 (by norm_num)
  have hT01_pm := pmulInt_spec hmIn01_b hdIn01_b hPiMax hdPi
  set mT01 : Int := (pmulInt (2 * mIn01) (12 * dsTB) seg.pPiHiBCert seg.rCapB).1
  set dT01 : Int := (pmulInt (2 * mIn01) (12 * dsTB) seg.pPiHiBCert seg.rCapB).2
  have hq4_1 : |(1 / 4 : ℝ) * pqVal| ≤ ((edivHi seg.qHatBCert 4 : Int) : ℝ) / (seedB : ℝ) := by
    simpa using inv_scale_seedB_edivHi (d := 4) (by decide) hqHat
  have hq4_2 : |(1 / 4 : ℝ) * qVal - (1 / 4 : ℝ) * pqVal| ≤ ((edivHi seg.dqBCert 4 : Int) : ℝ) / (seedB : ℝ) := by
    have : (1 / 4 : ℝ) * qVal - (1 / 4 : ℝ) * pqVal = (1 / (4 : ℝ)) * (qVal - pqVal) := by ring
    rw [this]; exact inv_scale_seedB_edivHi (d := 4) (by decide) hdq
  have hb01_1 : |2 * (2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2| ≤
      (((mT01 + 4 * mulHi seg.pTHiBCert seg.pTHiBCert : Int)) : ℝ) / (seedB : ℝ) := by
    have htri := abs_sub (2 * (2 * sig - 3 + 6 * psVal * That) * Pihat) (4 * That ^ 2)
    have h4 : |4 * That ^ 2| ≤ 4 * (((mulHi seg.pTHiBCert seg.pTHiBCert : Int) : ℝ) / (seedB : ℝ)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact mul_le_mul_of_nonneg_left hT2_1 (by norm_num)
    have heq_rhs : (((mT01 + 4 * mulHi seg.pTHiBCert seg.pTHiBCert : Int)) : ℝ) / (seedB : ℝ) =
        (mT01 : ℝ) / (seedB : ℝ) + 4 * (((mulHi seg.pTHiBCert seg.pTHiBCert : Int) : ℝ) / (seedB : ℝ)) := by
      push_cast; ring
    rw [heq_rhs]; linarith [hT01_pm.1]
  have hb01_2 : |(2 * (2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2) -
      (2 * (2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)| ≤
      (((dT01 + 4 * dT2B : Int)) : ℝ) / (seedB : ℝ) := by
    have hrew : (2 * (2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2) -
        (2 * (2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2) =
        (2 * (2 * sig - 3 + 6 * s * T) * Pi - 2 * (2 * sig - 3 + 6 * psVal * That) * Pihat) -
          4 * (T ^ 2 - That ^ 2) := by ring
    rw [hrew]
    have htri := abs_sub (2 * (2 * sig - 3 + 6 * s * T) * Pi - 2 * (2 * sig - 3 + 6 * psVal * That) * Pihat)
      (4 * (T ^ 2 - That ^ 2))
    have h4 : |4 * (T ^ 2 - That ^ 2)| ≤ 4 * ((dT2B : ℝ) / (seedB : ℝ)) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact mul_le_mul_of_nonneg_left hT2_2 (by norm_num)
    have heq_rhs : (((dT01 + 4 * dT2B : Int)) : ℝ) / (seedB : ℝ) =
        (dT01 : ℝ) / (seedB : ℝ) + 4 * ((dT2B : ℝ) / (seedB : ℝ)) := by push_cast; ring
    rw [heq_rhs]; linarith [hT01_pm.2]
  have hJ01_pm := pmulInt_spec hq4_1 hq4_2 hb01_1 hb01_2
  set dJ01B : Int :=
    (pmulInt (edivHi seg.qHatBCert 4) (edivHi seg.dqBCert 4)
      (mT01 + 4 * mulHi seg.pTHiBCert seg.pTHiBCert) (dT01 + 4 * dT2B)).2
  have hs3T := pmulInt_spec hs3Max hds3 hTMax hdT
  set ms3T : Int := (pmulInt seg.s3MaxBCert ds3B seg.pTHiBCert dTB).1
  set ds3T : Int := (pmulInt seg.s3MaxBCert ds3B seg.pTHiBCert dTB).2
  have ha10_1 : |-(1 / 2 : ℝ) * (ps3Val * That)| ≤ ((edivHi ms3T 2 : Int) : ℝ) / (seedB : ℝ) := by
    have : -(1 / 2 : ℝ) * (ps3Val * That) = -((1 / (2 : ℝ)) * (ps3Val * That)) := by ring
    rw [this, abs_neg]; exact inv_scale_seedB_edivHi (d := 2) (by decide) hs3T.1
  have ha10_2 : |(-(1 / 2 : ℝ) * (s ^ 3 * T)) - (-(1 / 2 : ℝ) * (ps3Val * That))| ≤
      ((edivHi ds3T 2 : Int) : ℝ) / (seedB : ℝ) := by
    have : (-(1 / 2 : ℝ) * (s ^ 3 * T)) - (-(1 / 2 : ℝ) * (ps3Val * That)) =
        -((1 / (2 : ℝ)) * (s ^ 3 * T - ps3Val * That)) := by ring
    rw [this, abs_neg]; exact inv_scale_seedB_edivHi (d := 2) (by decide) hs3T.2
  have hb10_1 : |3 * Pihat + 2| ≤ (((3 * seg.pPiHiBCert + 2 * seedB : Int)) : ℝ) / (seedB : ℝ) := by
    have htri := abs_add_le (3 * Pihat) 2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
    have heq_rhs : (((3 * seg.pPiHiBCert + 2 * seedB : Int)) : ℝ) / (seedB : ℝ) =
        3 * ((seg.pPiHiBCert : ℝ) / (seedB : ℝ)) + 2 := by
      push_cast; field_simp [ne_of_gt hBR]
    rw [heq_rhs]; linarith
  have hb10_2 : |(3 * Pi + 2) - (3 * Pihat + 2)| ≤ (((3 * seg.rCapB : Int)) : ℝ) / (seedB : ℝ) := by
    have : (3 * Pi + 2) - (3 * Pihat + 2) = 3 * (Pi - Pihat) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), Int.cast_mul, Int.cast_ofNat, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hdPi (by norm_num)
  have hJ10_pm := pmulInt_spec ha10_1 ha10_2 hb10_1 hb10_2
  set dJ10B : Int :=
    (pmulInt (edivHi ms3T 2) (edivHi ds3T 2) (3 * seg.pPiHiBCert + 2 * seedB) (3 * seg.rCapB)).2
  have hrew :
    ((1 / 8 : ℝ) * ((1 / 4 : ℝ) * qVal * (2 * (2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2)) +
       8 * (-(1 / 2 : ℝ) * s ^ 3 * T * (3 * Pi + 2))) -
     ((1 / 8 : ℝ) * ((1 / 4 : ℝ) * pqVal * (2 * (2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)) +
       8 * (-(1 / 2 : ℝ) * ps3Val * That * (3 * Pihat + 2))) =
    (1 / (8 : ℝ)) * (((1 / 4 : ℝ) * qVal) * (2 * (2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2) -
      ((1 / 4 : ℝ) * pqVal) * (2 * (2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)) +
    8 * ((-(1 / 2 : ℝ) * (s ^ 3 * T)) * (3 * Pi + 2) -
      (-(1 / 2 : ℝ) * (ps3Val * That)) * (3 * Pihat + 2)) := by ring
  change |((1 / 8 : ℝ) * ((1 / 4 : ℝ) * qVal * (2 * (2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2)) +
       8 * (-(1 / 2 : ℝ) * s ^ 3 * T * (3 * Pi + 2))) -
     ((1 / 8 : ℝ) * ((1 / 4 : ℝ) * pqVal * (2 * (2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)) +
       8 * (-(1 / 2 : ℝ) * ps3Val * That * (3 * Pihat + 2)))| ≤
    (((edivHi dJ01B 8 + 8 * dJ10B : Int)) : ℝ) / (seedB : ℝ)
  rw [hrew]
  have h1 := abs_add_le
    ((1 / (8 : ℝ)) * (((1 / 4 : ℝ) * qVal) * (2 * (2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2) -
      ((1 / 4 : ℝ) * pqVal) * (2 * (2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)))
    (8 * ((-(1 / 2 : ℝ) * (s ^ 3 * T)) * (3 * Pi + 2) -
      (-(1 / 2 : ℝ) * (ps3Val * That)) * (3 * Pihat + 2)))
  have hpart1 := inv_scale_seedB_edivHi (d := 8) (by decide) hJ01_pm.2
  rw [abs_mul 8 _, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1
  have heq_rhs : (((edivHi dJ01B 8 + 8 * dJ10B : Int)) : ℝ) / (seedB : ℝ) =
      ((edivHi dJ01B 8 : Int) : ℝ) / (seedB : ℝ) + 8 * ((dJ10B : ℝ) / (seedB : ℝ)) := by
    push_cast; ring
  rw [heq_rhs]; linarith [hJ10_pm.2]

private lemma pert_hd02
    {seg : SeedSeg} {qVal pqVal Pi Pihat T That s psVal ps3Val rho prhoVal prhoInvVal : ℝ}
    {dsB ds3B drhoB driB : Int}
    (hdPi : |Pi - Pihat| ≤ (seg.rCapB : ℝ) / (seedB : ℝ))
    (hdT : |T - That| ≤ ((edivHi seg.rCapB 2 : Int) : ℝ) / (seedB : ℝ))
    (hPiMax : |Pihat| ≤ (seg.pPiHiBCert : ℝ) / (seedB : ℝ))
    (hTMax : |That| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ))
    (hsHat : |psVal| ≤ (seg.sHatBCert : ℝ) / (seedB : ℝ))
    (hds : |s - psVal| ≤ (dsB : ℝ) / (seedB : ℝ))
    (hs3Max : |ps3Val| ≤ (seg.s3MaxBCert : ℝ) / (seedB : ℝ))
    (hds3 : |s ^ 3 - ps3Val| ≤ (ds3B : ℝ) / (seedB : ℝ))
    (hqHat : |pqVal| ≤ (seg.qHatBCert : ℝ) / (seedB : ℝ))
    (hdq : |qVal - pqVal| ≤ (seg.dqBCert : ℝ) / (seedB : ℝ))
    (hrhoMax : |prhoVal| ≤ (seg.rhoMaxBCert : ℝ) / (seedB : ℝ))
    (hdrho : |rho - prhoVal| ≤ (drhoB : ℝ) / (seedB : ℝ))
    (hriMax : |prhoInvVal| ≤ (seg.riMaxBCert : ℝ) / (seedB : ℝ))
    (hdri : |rho⁻¹ - prhoInvVal| ≤ (driB : ℝ) / (seedB : ℝ)) :
    |((1 / 16 : ℝ) * ((1 / 4 : ℝ) * qVal * Pi * (6 * s * Pi - 8 * T)) +
       16 * (-(1 / 2 : ℝ) * s ^ 3 * (3 * s * T + (seg.sig16 : ℝ) / 16 - 2 + 4 * rho) +
         s * (-(3 / 2 : ℝ) * s ^ 3 * T + (3 / 2 : ℝ) * s ^ 3 * T * (rho⁻¹)))) -
     ((1 / 16 : ℝ) * ((1 / 4 : ℝ) * pqVal * Pihat * (6 * psVal * Pihat - 8 * That)) +
       16 * (-(1 / 2 : ℝ) * ps3Val * (3 * psVal * That + (seg.sig16 : ℝ) / 16 - 2 + 4 * prhoVal) +
         psVal * (-(3 / 2 : ℝ) * ps3Val * That + (3 / 2 : ℝ) * ps3Val * That * prhoInvVal)))| ≤
    ((calcDJ02_20B seg dsB ds3B drhoB driB : Int) : ℝ) / (seedB : ℝ) := by
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  set sig : ℝ := (seg.sig16 : ℝ) / 16
  set dTB : Int := edivHi seg.rCapB 2
  have hsT := pmulInt_spec hsHat hds hTMax hdT
  set dsTB : Int := (pmulInt seg.sHatBCert dsB seg.pTHiBCert dTB).2
  have hsPi := pmulInt_spec hsHat hds hPiMax hdPi
  set msPi : Int := (pmulInt seg.sHatBCert dsB seg.pPiHiBCert seg.rCapB).1
  set dsPi : Int := (pmulInt seg.sHatBCert dsB seg.pPiHiBCert seg.rCapB).2
  have hb02_1 : |6 * (psVal * Pihat) - 8 * That| ≤ (((6 * msPi + 8 * seg.pTHiBCert : Int)) : ℝ) / (seedB : ℝ) := by
    have htri := abs_sub (6 * (psVal * Pihat)) (8 * That)
    rw [abs_mul 6 _, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_mul 8 _, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at htri
    have heq_rhs : (((6 * msPi + 8 * seg.pTHiBCert : Int)) : ℝ) / (seedB : ℝ) =
        6 * ((msPi : ℝ) / (seedB : ℝ)) + 8 * ((seg.pTHiBCert : ℝ) / (seedB : ℝ)) := by push_cast; ring
    rw [heq_rhs]; linarith [hsPi.1]
  have hb02_2 : |(6 * (s * Pi) - 8 * T) - (6 * (psVal * Pihat) - 8 * That)| ≤
      (((6 * dsPi + 8 * dTB : Int)) : ℝ) / (seedB : ℝ) := by
    have hrew : (6 * (s * Pi) - 8 * T) - (6 * (psVal * Pihat) - 8 * That) =
        6 * (s * Pi - psVal * Pihat) - 8 * (T - That) := by ring
    rw [hrew]
    have htri := abs_sub (6 * (s * Pi - psVal * Pihat)) (8 * (T - That))
    rw [abs_mul 6 _, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_mul 8 _, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at htri
    have heq_rhs : (((6 * dsPi + 8 * dTB : Int)) : ℝ) / (seedB : ℝ) =
        6 * ((dsPi : ℝ) / (seedB : ℝ)) + 8 * ((dTB : ℝ) / (seedB : ℝ)) := by push_cast; ring
    rw [heq_rhs]; linarith [hsPi.2]
  have hT02_pm := pmulInt_spec hPiMax hdPi hb02_1 hb02_2
  set mT02 : Int := (pmulInt seg.pPiHiBCert seg.rCapB (6 * msPi + 8 * seg.pTHiBCert) (6 * dsPi + 8 * dTB)).1
  set dT02 : Int := (pmulInt seg.pPiHiBCert seg.rCapB (6 * msPi + 8 * seg.pTHiBCert) (6 * dsPi + 8 * dTB)).2
  have hq4_1 : |(1 / 4 : ℝ) * pqVal| ≤ ((edivHi seg.qHatBCert 4 : Int) : ℝ) / (seedB : ℝ) := by
    simpa using inv_scale_seedB_edivHi (d := 4) (by decide) hqHat
  have hq4_2 : |(1 / 4 : ℝ) * qVal - (1 / 4 : ℝ) * pqVal| ≤ ((edivHi seg.dqBCert 4 : Int) : ℝ) / (seedB : ℝ) := by
    have : (1 / 4 : ℝ) * qVal - (1 / 4 : ℝ) * pqVal = (1 / (4 : ℝ)) * (qVal - pqVal) := by ring
    rw [this]; exact inv_scale_seedB_edivHi (d := 4) (by decide) hdq
  have hJ02_pm := pmulInt_spec hq4_1 hq4_2 hT02_pm.1 hT02_pm.2
  set dJ02B : Int := (pmulInt (edivHi seg.qHatBCert 4) (edivHi seg.dqBCert 4) mT02 dT02).2
  have hs3T := pmulInt_spec hs3Max hds3 hTMax hdT
  set ms3T : Int := (pmulInt seg.s3MaxBCert ds3B seg.pTHiBCert dTB).1
  set ds3T : Int := (pmulInt seg.s3MaxBCert ds3B seg.pTHiBCert dTB).2
  set absSigM2B : Int := edivHi (|seg.sig16 - 32| * seedB) 16
  set mBrk20 : Int := 3 * mulHi seg.sHatBCert seg.pTHiBCert + absSigM2B + 4 * seg.rhoMaxBCert
  have ha20A_1 : |-(1 / 2 : ℝ) * ps3Val| ≤ ((edivHi seg.s3MaxBCert 2 : Int) : ℝ) / (seedB : ℝ) := by
    have : -(1 / 2 : ℝ) * ps3Val = -((1 / (2 : ℝ)) * ps3Val) := by ring
    rw [this, abs_neg]; exact inv_scale_seedB_edivHi (d := 2) (by decide) hs3Max
  have ha20A_2 : |-(1 / 2 : ℝ) * s ^ 3 - (-(1 / 2 : ℝ) * ps3Val)| ≤ ((edivHi ds3B 2 : Int) : ℝ) / (seedB : ℝ) := by
    have : -(1 / 2 : ℝ) * s ^ 3 - (-(1 / 2 : ℝ) * ps3Val) = -((1 / (2 : ℝ)) * (s ^ 3 - ps3Val)) := by ring
    rw [this, abs_neg]; exact inv_scale_seedB_edivHi (d := 2) (by decide) hds3
  have hb20A_1 : |3 * psVal * That + (sig - 2) + 4 * prhoVal| ≤ (mBrk20 : ℝ) / (seedB : ℝ) := by
    have hsig2 : |sig - 2| ≤ (absSigM2B : ℝ) / (seedB : ℝ) := by
      have h1 : |sig - 2| = ((((|seg.sig16 - 32| * seedB : Int) : ℝ) / ((16 : Int) : ℝ)) / (seedB : ℝ)) := by
        dsimp only [sig]
        have hsub : (seg.sig16 : ℝ) / 16 - 2 = ((seg.sig16 - 32 : Int) : ℝ) / 16 := by push_cast; ring
        rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
        push_cast; field_simp [ne_of_gt hBR]
      rw [h1]
      exact div_le_div_of_nonneg_right
        (div_le_edivHi (|seg.sig16 - 32| * seedB) 16 (by decide)) (le_of_lt hBR)
    have h1 := abs_add_le (3 * psVal * That + (sig - 2)) (4 * prhoVal)
    have h2 := abs_add_le (3 * psVal * That) (sig - 2)
    have h3 : |3 * psVal * That| ≤ 3 * (((mulHi seg.sHatBCert seg.pTHiBCert : Int) : ℝ) / (seedB : ℝ)) := by
      have : 3 * psVal * That = 3 * (psVal * That) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      exact mul_le_mul_of_nonneg_left hsT.1 (by norm_num)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
    have heq_rhs : (mBrk20 : ℝ) / (seedB : ℝ) =
        3 * (((mulHi seg.sHatBCert seg.pTHiBCert : Int) : ℝ) / (seedB : ℝ)) +
        (absSigM2B : ℝ) / (seedB : ℝ) +
        4 * ((seg.rhoMaxBCert : ℝ) / (seedB : ℝ)) := by dsimp only [mBrk20]; push_cast; ring
    rw [heq_rhs]; linarith
  have hb20A_2 : |(3 * s * T + (sig - 2) + 4 * rho) - (3 * psVal * That + (sig - 2) + 4 * prhoVal)| ≤
      (((3 * dsTB + 4 * drhoB : Int)) : ℝ) / (seedB : ℝ) := by
    have hrew : (3 * s * T + (sig - 2) + 4 * rho) - (3 * psVal * That + (sig - 2) + 4 * prhoVal) =
        3 * (s * T - psVal * That) + 4 * (rho - prhoVal) := by ring
    rw [hrew]
    have h1 := abs_add_le (3 * (s * T - psVal * That)) (4 * (rho - prhoVal))
    rw [abs_mul 3 _, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_mul 4 _, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
    have heq_rhs : (((3 * dsTB + 4 * drhoB : Int)) : ℝ) / (seedB : ℝ) =
        3 * ((dsTB : ℝ) / (seedB : ℝ)) + 4 * ((drhoB : ℝ) / (seedB : ℝ)) := by push_cast; ring
    rw [heq_rhs]; linarith [hsT.2]
  have hJ20A_pm := pmulInt_spec ha20A_1 ha20A_2 hb20A_1 hb20A_2
  set dJ20A : Int := (pmulInt (edivHi seg.s3MaxBCert 2) (edivHi ds3B 2) mBrk20 (3 * dsTB + 4 * drhoB)).2
  have h32_s3T1 : |(3 / 2 : ℝ) * (ps3Val * That)| ≤ ((edivHi (3 * ms3T) 2 : Int) : ℝ) / (seedB : ℝ) := by
    exact three_halves_seedB_edivHi hs3T.1
  have h32_s3T2 : |(3 / 2 : ℝ) * (s ^ 3 * T) - (3 / 2 : ℝ) * (ps3Val * That)| ≤
      ((edivHi (3 * ds3T) 2 : Int) : ℝ) / (seedB : ℝ) := by
    have : (3 / 2 : ℝ) * (s ^ 3 * T) - (3 / 2 : ℝ) * (ps3Val * That) =
        (3 / 2 : ℝ) * (s ^ 3 * T - ps3Val * That) := by ring
    rw [this]; exact three_halves_seedB_edivHi hs3T.2
  have hs3Tri_pm := pmulInt_spec h32_s3T1 h32_s3T2 hriMax hdri
  set ms3Tri : Int := (pmulInt (edivHi (3 * ms3T) 2) (edivHi (3 * ds3T) 2) seg.riMaxBCert driB).1
  set ds3Tri : Int := (pmulInt (edivHi (3 * ms3T) 2) (edivHi (3 * ds3T) 2) seg.riMaxBCert driB).2
  have hb20B_1 : |-(3 / 2 : ℝ) * (ps3Val * That) + ((3 / 2 : ℝ) * (ps3Val * That)) * prhoInvVal| ≤
      (((edivHi (3 * ms3T) 2 + ms3Tri : Int)) : ℝ) / (seedB : ℝ) := by
    have h1 := abs_add_le (-(3 / 2 : ℝ) * (ps3Val * That)) (((3 / 2 : ℝ) * (ps3Val * That)) * prhoInvVal)
    have hneg : |-(3 / 2 : ℝ) * (ps3Val * That)| ≤ ((edivHi (3 * ms3T) 2 : Int) : ℝ) / (seedB : ℝ) := by
      have : -(3 / 2 : ℝ) * (ps3Val * That) = -((3 / 2 : ℝ) * (ps3Val * That)) := by ring
      rw [this, abs_neg]; exact h32_s3T1
    push_cast; rw [add_div]; linarith [hs3Tri_pm.1]
  have hb20B_2 : |(-(3 / 2 : ℝ) * (s ^ 3 * T) + ((3 / 2 : ℝ) * (s ^ 3 * T)) * (rho⁻¹)) -
      (-(3 / 2 : ℝ) * (ps3Val * That) + ((3 / 2 : ℝ) * (ps3Val * That)) * prhoInvVal)| ≤
      (((edivHi (3 * ds3T) 2 + ds3Tri : Int)) : ℝ) / (seedB : ℝ) := by
    have hrew : (-(3 / 2 : ℝ) * (s ^ 3 * T) + ((3 / 2 : ℝ) * (s ^ 3 * T)) * (rho⁻¹)) -
        (-(3 / 2 : ℝ) * (ps3Val * That) + ((3 / 2 : ℝ) * (ps3Val * That)) * prhoInvVal) =
        -(((3 / 2 : ℝ) * (s ^ 3 * T) - (3 / 2 : ℝ) * (ps3Val * That))) +
          (((3 / 2 : ℝ) * (s ^ 3 * T)) * (rho⁻¹) - ((3 / 2 : ℝ) * (ps3Val * That)) * prhoInvVal) := by ring
    rw [hrew]
    have h1 := abs_add_le (-(((3 / 2 : ℝ) * (s ^ 3 * T) - (3 / 2 : ℝ) * (ps3Val * That))))
      ((((3 / 2 : ℝ) * (s ^ 3 * T)) * (rho⁻¹) - ((3 / 2 : ℝ) * (ps3Val * That)) * prhoInvVal))
    rw [abs_neg] at h1
    push_cast; rw [add_div]; linarith [h32_s3T2, hs3Tri_pm.2]
  have hJ20B_pm := pmulInt_spec hsHat hds hb20B_1 hb20B_2
  set dJ20B_part : Int :=
    (pmulInt seg.sHatBCert dsB (edivHi (3 * ms3T) 2 + ms3Tri) (edivHi (3 * ds3T) 2 + ds3Tri)).2
  have hrew :
    ((1 / 16 : ℝ) * ((1 / 4 : ℝ) * qVal * Pi * (6 * s * Pi - 8 * T)) +
       16 * (-(1 / 2 : ℝ) * s ^ 3 * (3 * s * T + sig - 2 + 4 * rho) +
         s * (-(3 / 2 : ℝ) * s ^ 3 * T + (3 / 2 : ℝ) * s ^ 3 * T * (rho⁻¹)))) -
     ((1 / 16 : ℝ) * ((1 / 4 : ℝ) * pqVal * Pihat * (6 * psVal * Pihat - 8 * That)) +
       16 * (-(1 / 2 : ℝ) * ps3Val * (3 * psVal * That + sig - 2 + 4 * prhoVal) +
         psVal * (-(3 / 2 : ℝ) * ps3Val * That + (3 / 2 : ℝ) * ps3Val * That * prhoInvVal))) =
    (1 / (16 : ℝ)) * (((1 / 4 : ℝ) * qVal) * (Pi * (6 * (s * Pi) - 8 * T)) -
      ((1 / 4 : ℝ) * pqVal) * (Pihat * (6 * (psVal * Pihat) - 8 * That))) +
    16 * (((-(1 / 2 : ℝ) * s ^ 3) * (3 * s * T + (sig - 2) + 4 * rho) -
            (-(1 / 2 : ℝ) * ps3Val) * (3 * psVal * That + (sig - 2) + 4 * prhoVal)) +
          (s * (-(3 / 2 : ℝ) * (s ^ 3 * T) + ((3 / 2 : ℝ) * (s ^ 3 * T)) * (rho⁻¹)) -
            psVal * (-(3 / 2 : ℝ) * (ps3Val * That) + ((3 / 2 : ℝ) * (ps3Val * That)) * prhoInvVal))) := by ring
  change |((1 / 16 : ℝ) * ((1 / 4 : ℝ) * qVal * Pi * (6 * s * Pi - 8 * T)) +
       16 * (-(1 / 2 : ℝ) * s ^ 3 * (3 * s * T + sig - 2 + 4 * rho) +
         s * (-(3 / 2 : ℝ) * s ^ 3 * T + (3 / 2 : ℝ) * s ^ 3 * T * (rho⁻¹)))) -
     ((1 / 16 : ℝ) * ((1 / 4 : ℝ) * pqVal * Pihat * (6 * psVal * Pihat - 8 * That)) +
       16 * (-(1 / 2 : ℝ) * ps3Val * (3 * psVal * That + sig - 2 + 4 * prhoVal) +
         psVal * (-(3 / 2 : ℝ) * ps3Val * That + (3 / 2 : ℝ) * ps3Val * That * prhoInvVal)))| ≤
    (((edivHi dJ02B 16 + 16 * (dJ20A + dJ20B_part) : Int)) : ℝ) / (seedB : ℝ)
  rw [hrew]
  have h1 := abs_add_le
    ((1 / (16 : ℝ)) * (((1 / 4 : ℝ) * qVal) * (Pi * (6 * (s * Pi) - 8 * T)) -
      ((1 / 4 : ℝ) * pqVal) * (Pihat * (6 * (psVal * Pihat) - 8 * That))))
    (16 * (((-(1 / 2 : ℝ) * s ^ 3) * (3 * s * T + (sig - 2) + 4 * rho) -
            (-(1 / 2 : ℝ) * ps3Val) * (3 * psVal * That + (sig - 2) + 4 * prhoVal)) +
          (s * (-(3 / 2 : ℝ) * (s ^ 3 * T) + ((3 / 2 : ℝ) * (s ^ 3 * T)) * (rho⁻¹)) -
            psVal * (-(3 / 2 : ℝ) * (ps3Val * That) + ((3 / 2 : ℝ) * (ps3Val * That)) * prhoInvVal))))
  have h2 := abs_add_le
    ((-(1 / 2 : ℝ) * s ^ 3) * (3 * s * T + (sig - 2) + 4 * rho) -
      (-(1 / 2 : ℝ) * ps3Val) * (3 * psVal * That + (sig - 2) + 4 * prhoVal))
    (s * (-(3 / 2 : ℝ) * (s ^ 3 * T) + ((3 / 2 : ℝ) * (s ^ 3 * T)) * (rho⁻¹)) -
      psVal * (-(3 / 2 : ℝ) * (ps3Val * That) + ((3 / 2 : ℝ) * (ps3Val * That)) * prhoInvVal))
  have hpart1 := inv_scale_seedB_edivHi (d := 16) (by decide) hJ02_pm.2
  rw [abs_mul 16 _, abs_of_pos (by norm_num : (0 : ℝ) < 16)] at h1
  have heq_rhs : (((edivHi dJ02B 16 + 16 * (dJ20A + dJ20B_part) : Int)) : ℝ) / (seedB : ℝ) =
      ((edivHi dJ02B 16 : Int) : ℝ) / (seedB : ℝ) +
      16 * ((dJ20A : ℝ) / (seedB : ℝ) + (dJ20B_part : ℝ) / (seedB : ℝ)) := by
    push_cast; ring
  rw [heq_rhs]; linarith [hJ20A_pm.2, hJ20B_pm.2]

private lemma pert_hd11_12_22
    {seg : SeedSeg} {Pi Pihat T That s psVal rho prhoInvVal : ℝ} {dsB driB : Int}
    (hdPi : |Pi - Pihat| ≤ (seg.rCapB : ℝ) / (seedB : ℝ))
    (hdT : |T - That| ≤ ((edivHi seg.rCapB 2 : Int) : ℝ) / (seedB : ℝ))
    (hPiMax : |Pihat| ≤ (seg.pPiHiBCert : ℝ) / (seedB : ℝ))
    (hTMax : |That| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ))
    (hsHat : |psVal| ≤ (seg.sHatBCert : ℝ) / (seedB : ℝ))
    (hds : |s - psVal| ≤ (dsB : ℝ) / (seedB : ℝ))
    (hriMax : |prhoInvVal| ≤ (seg.riMaxBCert : ℝ) / (seedB : ℝ))
    (hdri : |rho⁻¹ - prhoInvVal| ≤ (driB : ℝ) / (seedB : ℝ)) :
    |(2 * ((seg.sig16 : ℝ) / 16) - 3 + 3 * s * T) -
      (2 * ((seg.sig16 : ℝ) / 16) - 3 + 3 * psVal * That)| ≤
      ((calcDJ11B seg dsB : Int) : ℝ) / (seedB : ℝ) ∧
    |((1 / 2 : ℝ) * (3 * s * Pi + 2 * s - 4 * T)) -
      ((1 / 2 : ℝ) * (3 * psVal * Pihat + 2 * psVal - 4 * That))| ≤
      ((calcDJ12B seg dsB : Int) : ℝ) / (seedB : ℝ) ∧
    |(((seg.sig16 : ℝ) / 16 - 3) + 3 * s ^ 2 + s * (rho⁻¹) * (4 * T - 3 * s)) -
      (((seg.sig16 : ℝ) / 16 - 3) + 3 * psVal ^ 2 + psVal * prhoInvVal * (4 * That - 3 * psVal))| ≤
      ((calcDJ22B seg dsB driB : Int) : ℝ) / (seedB : ℝ) := by
  set dTB : Int := edivHi seg.rCapB 2
  have hsT := pmulInt_spec hsHat hds hTMax hdT
  have hsPi := pmulInt_spec hsHat hds hPiMax hdPi
  refine ⟨?_, ?_, ?_⟩
  · unfold calcDJ11B
    have : (2 * ((seg.sig16 : ℝ) / 16) - 3 + 3 * s * T) -
        (2 * ((seg.sig16 : ℝ) / 16) - 3 + 3 * psVal * That) =
        3 * (s * T - psVal * That) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), Int.cast_mul, Int.cast_ofNat, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hsT.2 (by norm_num)
  · unfold calcDJ12B
    have hraw : |(3 * s * Pi + 2 * s - 4 * T) - (3 * psVal * Pihat + 2 * psVal - 4 * That)| ≤
        (((3 * (pmulInt seg.sHatBCert dsB seg.pPiHiBCert seg.rCapB).2 + 2 * dsB + 4 * dTB : Int)) : ℝ) /
          (seedB : ℝ) := by
      have hrew : (3 * s * Pi + 2 * s - 4 * T) - (3 * psVal * Pihat + 2 * psVal - 4 * That) =
          (3 * (s * Pi - psVal * Pihat) + 2 * (s - psVal)) - 4 * (T - That) := by ring
      rw [hrew]
      have h1 := abs_sub (3 * (s * Pi - psVal * Pihat) + 2 * (s - psVal)) (4 * (T - That))
      have h2 := abs_add_le (3 * (s * Pi - psVal * Pihat)) (2 * (s - psVal))
      rw [abs_mul 4 _, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
      rw [abs_mul 3 _, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_mul 2 _, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      push_cast; simp only [add_div, mul_div_assoc]; linarith [hsPi.2]
    have hsub : ((1 / 2 : ℝ) * (3 * s * Pi + 2 * s - 4 * T)) -
        ((1 / 2 : ℝ) * (3 * psVal * Pihat + 2 * psVal - 4 * That)) =
        (1 / (2 : ℝ)) * ((3 * s * Pi + 2 * s - 4 * T) - (3 * psVal * Pihat + 2 * psVal - 4 * That)) := by ring
    rw [hsub]
    exact inv_scale_seedB_edivHi (d := 2) (by decide) hraw
  · unfold calcDJ22B
    dsimp only
    set mdRdT : Int := 2 * seg.pTHiBCert + edivHi (3 * seg.sHatBCert) 2
    set ddRdT : Int := 2 * dTB + edivHi (3 * dsB) 2
    have h32p := three_halves_seedB_edivHi hsHat
    have h32d := three_halves_seedB_edivHi hds
    have ha22_1 : |4 * That - 3 * psVal| ≤ ((2 * mdRdT : Int) : ℝ) / (seedB : ℝ) := by
      have : 4 * That - 3 * psVal = 2 * (2 * That - (3 / 2 : ℝ) * psVal) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := abs_sub (2 * That) ((3 / 2 : ℝ) * psVal)
      rw [abs_mul 2 _, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      have heq_rhs : ((2 * mdRdT : Int) : ℝ) / (seedB : ℝ) =
          2 * (2 * ((seg.pTHiBCert : ℝ) / (seedB : ℝ)) + ((edivHi (3 * seg.sHatBCert) 2 : Int) : ℝ) / (seedB : ℝ)) := by
        dsimp only [mdRdT]; push_cast; ring
      rw [heq_rhs]; linarith
    have ha22_2 : |(4 * T - 3 * s) - (4 * That - 3 * psVal)| ≤ ((2 * ddRdT : Int) : ℝ) / (seedB : ℝ) := by
      have : (4 * T - 3 * s) - (4 * That - 3 * psVal) =
          2 * (2 * (T - That) - (3 / 2 : ℝ) * (s - psVal)) := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := abs_sub (2 * (T - That)) ((3 / 2 : ℝ) * (s - psVal))
      rw [abs_mul 2 _, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      have heq_rhs : ((2 * ddRdT : Int) : ℝ) / (seedB : ℝ) =
          2 * (2 * ((dTB : ℝ) / (seedB : ℝ)) + ((edivHi (3 * dsB) 2 : Int) : ℝ) / (seedB : ℝ)) := by
        dsimp only [ddRdT]; push_cast; ring
      rw [heq_rhs]; linarith
    have h22In_pm := pmulInt_spec ha22_1 ha22_2 hriMax hdri
    have hs2_pm := pmulInt_spec hsHat hds hsHat hds
    have hJ22_pm := pmulInt_spec hsHat hds h22In_pm.1 h22In_pm.2
    have hrew : (((seg.sig16 : ℝ) / 16 - 3) + 3 * s ^ 2 + s * (rho⁻¹) * (4 * T - 3 * s)) -
        (((seg.sig16 : ℝ) / 16 - 3) + 3 * psVal ^ 2 + psVal * prhoInvVal * (4 * That - 3 * psVal)) =
        3 * (s * s - psVal * psVal) +
          (s * ((4 * T - 3 * s) * (rho⁻¹)) - psVal * ((4 * That - 3 * psVal) * prhoInvVal)) := by ring
    rw [hrew]
    have h1 := abs_add_le (3 * (s * s - psVal * psVal))
      (s * ((4 * T - 3 * s) * (rho⁻¹)) - psVal * ((4 * That - 3 * psVal) * prhoInvVal))
    rw [abs_mul 3 _, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h1
    push_cast; simp only [add_div, mul_div_assoc]
    linarith [hs2_pm.2, hJ22_pm.2]

/-- Tube perturbation bound `etaMvtB` between the 1D MVT Jacobian at `(W, Pi, T)` and the
polynomial center Jacobian at `(What, Pihat, That)`. -/
private lemma jacobian_mvt_pert_bound
    {seg : SeedSeg} {qVal pqVal Pi Pihat T That s psVal ps3Val rho prhoVal prhoInvVal : ℝ}
    {dsB ds3B drhoB driB : Int}
    (hdPi : |Pi - Pihat| ≤ (seg.rCapB : ℝ) / (seedB : ℝ))
    (hdT : |T - That| ≤ ((edivHi seg.rCapB 2 : Int) : ℝ) / (seedB : ℝ))
    (hPiMax : |Pihat| ≤ (seg.pPiHiBCert : ℝ) / (seedB : ℝ))
    (hTMax : |That| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ))
    (hsHat : |psVal| ≤ (seg.sHatBCert : ℝ) / (seedB : ℝ))
    (hds : |s - psVal| ≤ (dsB : ℝ) / (seedB : ℝ))
    (hs3Max : |ps3Val| ≤ (seg.s3MaxBCert : ℝ) / (seedB : ℝ))
    (hds3 : |s ^ 3 - ps3Val| ≤ (ds3B : ℝ) / (seedB : ℝ))
    (hqHat : |pqVal| ≤ (seg.qHatBCert : ℝ) / (seedB : ℝ))
    (hdq : |qVal - pqVal| ≤ (seg.dqBCert : ℝ) / (seedB : ℝ))
    (hrhoMax : |prhoVal| ≤ (seg.rhoMaxBCert : ℝ) / (seedB : ℝ))
    (hdrho : |rho - prhoVal| ≤ (drhoB : ℝ) / (seedB : ℝ))
    (hriMax : |prhoInvVal| ≤ (seg.riMaxBCert : ℝ) / (seedB : ℝ))
    (hdri : |rho⁻¹ - prhoInvVal| ≤ (driB : ℝ) / (seedB : ℝ))
    (e0 e1 e2 : ℝ) :
    ((-1 - (3 / 4 : ℝ) * qVal * Pi ^ 2 * T * s ^ 3) -
      (-1 - (3 / 4 : ℝ) * pqVal * Pihat ^ 2 * That * ps3Val)) * e0 ^ 2 +
    ((2 * ((seg.sig16 : ℝ) / 16) - 3 + 3 * s * T) -
      (2 * ((seg.sig16 : ℝ) / 16) - 3 + 3 * psVal * That)) * e1 ^ 2 +
    ((((seg.sig16 : ℝ) / 16 - 3) + 3 * s ^ 2 + s * (rho⁻¹) * (4 * T - 3 * s)) -
      (((seg.sig16 : ℝ) / 16 - 3) + 3 * psVal ^ 2 + psVal * prhoInvVal * (4 * That - 3 * psVal))) * e2 ^ 2 +
    (((1 / 8 : ℝ) * ((1 / 4 : ℝ) * qVal * (2 * (2 * ((seg.sig16 : ℝ) / 16) - 3 + 6 * s * T) * Pi - 4 * T ^ 2)) +
       8 * (-(1 / 2 : ℝ) * s ^ 3 * T * (3 * Pi + 2))) -
     ((1 / 8 : ℝ) * ((1 / 4 : ℝ) * pqVal * (2 * (2 * ((seg.sig16 : ℝ) / 16) - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)) +
       8 * (-(1 / 2 : ℝ) * ps3Val * That * (3 * Pihat + 2)))) * e0 * e1 +
    (((1 / 16 : ℝ) * ((1 / 4 : ℝ) * qVal * Pi * (6 * s * Pi - 8 * T)) +
       16 * (-(1 / 2 : ℝ) * s ^ 3 * (3 * s * T + (seg.sig16 : ℝ) / 16 - 2 + 4 * rho) +
         s * (-(3 / 2 : ℝ) * s ^ 3 * T + (3 / 2 : ℝ) * s ^ 3 * T * (rho⁻¹)))) -
     ((1 / 16 : ℝ) * ((1 / 4 : ℝ) * pqVal * Pihat * (6 * psVal * Pihat - 8 * That)) +
       16 * (-(1 / 2 : ℝ) * ps3Val * (3 * psVal * That + (seg.sig16 : ℝ) / 16 - 2 + 4 * prhoVal) +
         psVal * (-(3 / 2 : ℝ) * ps3Val * That + (3 / 2 : ℝ) * ps3Val * That * prhoInvVal)))) * e0 * e2 +
    (((1 / 2 : ℝ) * (3 * s * Pi + 2 * s - 4 * T)) -
      ((1 / 2 : ℝ) * (3 * psVal * Pihat + 2 * psVal - 4 * That))) * e1 * e2 ≤
    (((calcEtaMvtB seg dsB ds3B drhoB driB : Int) : ℝ) / (seedB : ℝ)) * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) := by
  have hd00 := pert_hd00 hdPi hdT hPiMax hTMax hs3Max hds3 hqHat hdq
  have hd01 := pert_hd01 hdPi hdT hPiMax hTMax hsHat hds hs3Max hds3 hqHat hdq
  have hd02 := pert_hd02 hdPi hdT hPiMax hTMax hsHat hds hs3Max hds3 hqHat hdq hrhoMax hdrho hriMax hdri
  obtain ⟨hd11, hd12, hd22⟩ := pert_hd11_12_22 hdPi hdT hPiMax hTMax hsHat hds hriMax hdri
  have hq := quad_pert_asymm_bound hd00 hd11 hd22 hd01 hd02 hd12 e0 e1 e2
  have heq :
      ((calcDJ00B seg ds3B : Int) : ℝ) / (seedB : ℝ) +
      ((calcDJ11B seg dsB : Int) : ℝ) / (seedB : ℝ) +
      ((calcDJ22B seg dsB driB : Int) : ℝ) / (seedB : ℝ) +
      ((calcDJ01_10B seg dsB ds3B : Int) : ℝ) / (seedB : ℝ) +
      ((calcDJ02_20B seg dsB ds3B drhoB driB : Int) : ℝ) / (seedB : ℝ) +
      ((calcDJ12B seg dsB : Int) : ℝ) / (seedB : ℝ) =
      ((calcEtaMvtB seg dsB ds3B drhoB driB : Int) : ℝ) / (seedB : ℝ) := by
    unfold calcEtaMvtB; push_cast; ring
  rwa [heq] at hq

/-- One-sided `seedDVec`-inner-product Lipschitz/monotonicity bound on a tube point `Y`:
`⟪D(Y - Yhat), D(F_raw(Y) - F_raw(Yhat))⟫ ≤ ((muB + etaMvtB + etaTruncB) / B) ‖D(Y - Yhat)‖²`. -/
private lemma raw_jacobian_one_sided_bound
    {seg : SeedSeg} {u qVal : ℝ} {Y : Vec3}
    {dsB ds3B drhoB driB : Int}
    (hu : u ∈ Icc (-1 : ℝ) 1)
    (hcerts :
      seg.ps2Cert = polyMul seg.ps seg.ps ∧
      seg.pspTCert = polyMul seg.ps seg.pT ∧
      seg.pT2Cert = polyMul seg.pT seg.pT ∧
      seg.pPi2Cert = polyMul seg.pPi seg.pPi ∧
      seg.pspPiCert = polyMul seg.ps seg.pPi ∧
      seg.ps3pTCert = polyMul seg.ps3 seg.pT ∧
      seg.pqpPiCert = polyMul seg.pq seg.pPi ∧
      seg.pPi2ps3pTCert = polyMul seg.pPi2Cert seg.ps3pTCert ∧
      seg.psps3pTCert = polyMul seg.ps seg.ps3pTCert ∧
      seg.brkWS3Cert =
        polySub (polyMul seg.pPi (polyAdd [(2 * seg.sig16 - 48) * (seedS ^ 2)]
          (polyScale 96 seg.pspTCert))) (polyScale (64 * seedS) seg.pT2Cert))
    (hsK :
      seg.s00KCert =
        polySub [-(256 * (seedS ^ 5))] (polyScale 192 (polyMul seg.pq seg.pPi2ps3pTCert)) ∧
      seg.s01KCert =
        polyAdd
          (polyScale (seedS / 2) (polyMul seg.pq (polyAdd seg.brkWS3Cert (polyScale (32 * seedS) seg.pT2Cert))))
          (polyScale (-(512 * (seedS ^ 2)))
            (polyMul seg.ps3pTCert (polyAdd (polyScale 3 seg.pPi) [2 * seedS]))) ∧
      seg.s02KCert =
        polyAdd
          (polyScale (2 * seedS)
            (polyMul seg.pqpPiCert (polySub (polyScale 6 seg.pspPiCert) (polyScale (8 * seedS) seg.pT))))
          (polyAdd
            (polyScale (-(64 * (seedS ^ 2)))
              (polyMul seg.ps3 (polyAdd [(seg.sig16 - 32) * (seedS ^ 2)]
                (polyAdd (polyScale 48 seg.pspTCert) (polyScale (64 * seedS) seg.prho)))))
            (polyScale (3072 * seedS) (polyMul seg.psps3pTCert (polySub seg.prhoInv [seedS])))) ∧
      seg.s22KCert =
        polyAdd [(16 * seg.sig16 - 768) * (seedS ^ 5)]
          (polyScale (256 * (seedS ^ 2))
            (polyAdd (polyScale (3 * seedS) seg.ps2Cert)
              (polyMul seg.ps
                (polyMul seg.prhoInv (polySub (polyScale 4 seg.pT) (polyScale 3 seg.ps)))))))
    (hqt :
      quadTruncSB seg.s00KCert = (seg.qS00Cert, seg.dS00Cert) ∧
      quadTruncSB seg.s01KCert = (seg.qS01Cert, seg.dS01Cert) ∧
      quadTruncSB seg.s02KCert = (seg.qS02Cert, seg.dS02Cert) ∧
      quadTruncSB
        (polyAdd [(32 * seg.sig16 - 768) * (seedS ^ 5)] (polyScale (768 * (seedS ^ 3)) seg.pspTCert)) =
          (seg.qS11Cert, seg.dS11Cert) ∧
      quadTruncSB
        (polyScale (64 * (seedS ^ 3))
          (polySub (polyAdd (polyScale 3 seg.pspPiCert) (polyScale (2 * seedS) seg.ps))
            (polyScale (4 * seedS) seg.pT))) =
          (seg.qS12Cert, seg.dS12Cert) ∧
      quadTruncSB seg.s22KCert = (seg.qS22Cert, seg.dS22Cert))
    (hsylv1 : polyPos (polySub [seg.muB] seg.qS00Cert) = true)
    (hsylv2 : polyPos (polySub (polyMul (polySub [seg.muB] seg.qS00Cert) (polySub [seg.muB] seg.qS11Cert))
        (polyMul seg.qS01Cert seg.qS01Cert)) = true)
    (hsylv3 : polyPos
        (polySub
          (polyMul (polySub [seg.muB] seg.qS00Cert)
            (polySub (polyMul (polySub [seg.muB] seg.qS11Cert) (polySub [seg.muB] seg.qS22Cert))
              (polyMul seg.qS12Cert seg.qS12Cert)))
          (polyAdd (polyMul (polyMul seg.qS01Cert seg.qS01Cert) (polySub [seg.muB] seg.qS22Cert))
            (polyAdd (polyMul (polyMul seg.qS02Cert seg.qS02Cert) (polySub [seg.muB] seg.qS11Cert))
              (polyScale 2 (polyMul seg.qS01Cert (polyMul seg.qS02Cert seg.qS12Cert)))))) = true)
    (hPiMax : |evalIntPoly seg.pPi u / (seedS : ℝ)| ≤ (seg.pPiHiBCert : ℝ) / (seedB : ℝ))
    (hTMax : |evalIntPoly seg.pT u / (seedS : ℝ)| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ))
    (hsHat : |evalIntPoly seg.ps u / (seedS : ℝ)| ≤ (seg.sHatBCert : ℝ) / (seedB : ℝ))
    (hs3Max : |evalIntPoly seg.ps3 u / (seedS : ℝ)| ≤ (seg.s3MaxBCert : ℝ) / (seedB : ℝ))
    (hqHat : |evalIntPoly seg.pq u / (seedS : ℝ)| ≤ (seg.qHatBCert : ℝ) / (seedB : ℝ))
    (hdq : |qVal - evalIntPoly seg.pq u / (seedS : ℝ)| ≤ (seg.dqBCert : ℝ) / (seedB : ℝ))
    (hrhoMax : |evalIntPoly seg.prho u / (seedS : ℝ)| ≤ (seg.rhoMaxBCert : ℝ) / (seedB : ℝ))
    (hriMax : |evalIntPoly seg.prhoInv u / (seedS : ℝ)| ≤ (seg.riMaxBCert : ℝ) / (seedB : ℝ))
    (hY_tube :
      ‖seedDVec (Y - vec3Mk (evalIntPoly seg.pW u / (seedS : ℝ))
                            (evalIntPoly seg.pPi u / (seedS : ℝ))
                            (evalIntPoly seg.pT u / (seedS : ℝ)))‖ ≤
        (seg.rCapB : ℝ) / (seedB : ℝ))
    (htube_point :
      ∀ Z : Vec3,
        |Z 0 - evalIntPoly seg.pW u / (seedS : ℝ)| ≤ ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ) →
        |Z 1 - evalIntPoly seg.pPi u / (seedS : ℝ)| ≤ (seg.rCapB : ℝ) / (seedB : ℝ) →
        |Z 2 - evalIntPoly seg.pT u / (seedS : ℝ)| ≤ ((edivHi seg.rCapB 2 : Int) : ℝ) / (seedB : ℝ) →
        0 < Z 0 ∧
        0 < seedDiscRRaw ((seg.sig16 : ℝ) / 16) ((Real.sqrt (Z 0))⁻¹) (Z 2) ∧
        |(Real.sqrt (Z 0))⁻¹ - evalIntPoly seg.ps u / (seedS : ℝ)| ≤ (dsB : ℝ) / (seedB : ℝ) ∧
        |((Real.sqrt (Z 0))⁻¹) ^ 3 - evalIntPoly seg.ps3 u / (seedS : ℝ)| ≤ (ds3B : ℝ) / (seedB : ℝ) ∧
        |Real.sqrt (seedDiscRRaw ((seg.sig16 : ℝ) / 16) ((Real.sqrt (Z 0))⁻¹) (Z 2)) -
          evalIntPoly seg.prho u / (seedS : ℝ)| ≤ (drhoB : ℝ) / (seedB : ℝ) ∧
        |(Real.sqrt (seedDiscRRaw ((seg.sig16 : ℝ) / 16) ((Real.sqrt (Z 0))⁻¹) (Z 2)))⁻¹ -
          evalIntPoly seg.prhoInv u / (seedS : ℝ)| ≤ (driB : ℝ) / (seedB : ℝ)) :
    let sig : ℝ := (seg.sig16 : ℝ) / 16
    let What : ℝ := evalIntPoly seg.pW u / (seedS : ℝ)
    let Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
    let That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
    let Yhat : Vec3 := vec3Mk What Pihat That
    let etaMvtB : Int := calcEtaMvtB seg dsB ds3B drhoB driB
    let etaTruncB : Int :=
      max (seg.dS00Cert + seg.dS01Cert + seg.dS02Cert)
        (max (seg.dS11Cert + seg.dS01Cert + seg.dS12Cert)
          (seg.dS22Cert + seg.dS02Cert + seg.dS12Cert))
    let muTotB : Int := max 0 (seg.muB + etaMvtB + etaTruncB)
    inner ℝ (seedDVec (Y - Yhat))
      (seedDVec (seedRawFWith qVal sig (Y 0) (Y 1) (Y 2) ((Real.sqrt (Y 0))⁻¹)
        (Real.sqrt (seedDiscRRaw sig ((Real.sqrt (Y 0))⁻¹) (Y 2))) -
       seedRawFWith qVal sig What Pihat That ((Real.sqrt What)⁻¹)
        (Real.sqrt (seedDiscRRaw sig ((Real.sqrt What)⁻¹) That)))) ≤
      ((muTotB : ℝ) / (seedB : ℝ)) * ‖seedDVec (Y - Yhat)‖ ^ 2 := by
  dsimp only
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  set sig : ℝ := (seg.sig16 : ℝ) / 16
  set What : ℝ := evalIntPoly seg.pW u / (seedS : ℝ)
  set Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
  set That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
  set psVal : ℝ := evalIntPoly seg.ps u / (seedS : ℝ)
  set ps3Val : ℝ := evalIntPoly seg.ps3 u / (seedS : ℝ)
  set prhoVal : ℝ := evalIntPoly seg.prho u / (seedS : ℝ)
  set prhoInvVal : ℝ := evalIntPoly seg.prhoInv u / (seedS : ℝ)
  set pqVal : ℝ := evalIntPoly seg.pq u / (seedS : ℝ)
  set Yhat : Vec3 := vec3Mk What Pihat That
  set e : Vec3 := seedDVec (Y - Yhat)
  set e0 : ℝ := e 0
  set e1 : ℝ := e 1
  set e2 : ℝ := e 2
  have he_comp : Y 0 = What + 1 * (8 * e0) ∧ Y 1 = Pihat + 1 * e1 ∧ Y 2 = That + 1 * (e2 / 2) := by
    dsimp only [e0, e1, e2, e, seedDVec, Yhat]
    simp only [PiLp.sub_apply, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
    exact ⟨by ring, by ring, by ring⟩
  have hnorm_e : ‖e‖ ^ 2 = e0 ^ 2 + e1 ^ 2 + e2 ^ 2 := norm_sq_vec3_eq e
  -- Every point `γ θ` (`θ ∈ [0, 1]`) lies in the componentwise tube around `Yhat`
  have hγ_tube : ∀ θ ∈ Icc (0 : ℝ) 1,
      let Z := vec3Mk (What + θ * (8 * e0)) (Pihat + θ * e1) (That + θ * (e2 / 2))
      |Z 0 - What| ≤ ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ) ∧
      |Z 1 - Pihat| ≤ (seg.rCapB : ℝ) / (seedB : ℝ) ∧
      |Z 2 - That| ≤ ((edivHi seg.rCapB 2 : Int) : ℝ) / (seedB : ℝ) := by
    intro θ hθ
    dsimp only
    have he_comp_le := abs_comp_le_of_norm_seedDVec_le hY_tube
    simp only [PiLp.sub_apply, Yhat, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two] at he_comp_le
    have hθ_abs : |θ| ≤ 1 := by rw [abs_of_nonneg hθ.1]; exact hθ.2
    have h8e0 : |8 * e0| = |Y 0 - What| := by
      have : 8 * e0 = Y 0 - What := by linarith [he_comp.1]
      rw [this]
    have he1_eq : |e1| = |Y 1 - Pihat| := by
      have : e1 = Y 1 - Pihat := by linarith [he_comp.2.1]
      rw [this]
    have he2_eq : |e2 / 2| = |Y 2 - That| := by
      have : e2 / 2 = Y 2 - That := by linarith [he_comp.2.2]
      rw [this]
    refine ⟨?_, ?_, ?_⟩
    · simp only [vec3Mk_apply_zero, add_sub_cancel_left, abs_mul, h8e0]
      calc |θ| * |Y 0 - What| ≤ 1 * (8 * ((seg.rCapB : ℝ) / (seedB : ℝ))) :=
            mul_le_mul hθ_abs he_comp_le.1 (abs_nonneg _) zero_le_one
        _ = ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ) := by push_cast; ring
    · simp only [vec3Mk_apply_one, add_sub_cancel_left, abs_mul, he1_eq]
      calc |θ| * |Y 1 - Pihat| ≤ 1 * ((seg.rCapB : ℝ) / (seedB : ℝ)) :=
            mul_le_mul hθ_abs he_comp_le.2.1 (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    · simp only [vec3Mk_apply_two, add_sub_cancel_left, abs_mul, he2_eq]
      have hhi2 := div_le_div_of_nonneg_right
        (div_le_edivHi seg.rCapB 2 (by decide)) (le_of_lt hBR)
      calc |θ| * |Y 2 - That| ≤ 1 * (((seg.rCapB : ℝ) / (seedB : ℝ)) / 2) :=
            mul_le_mul hθ_abs he_comp_le.2.2 (abs_nonneg _) zero_le_one
        _ = ((seg.rCapB : ℝ) / ((2 : Int) : ℝ)) / (seedB : ℝ) := by push_cast; ring
        _ ≤ ((edivHi seg.rCapB 2 : Int) : ℝ) / (seedB : ℝ) := hhi2
  -- Define the 1D segment function `φ` and apply `exists_hasDerivAt_eq_slope` on `[0, 1]`
  set φ : ℝ → ℝ := fun x =>
    let Wx := What + x * (8 * e0)
    let Pix := Pihat + x * e1
    let Tx := That + x * (e2 / 2)
    let sx := (Real.sqrt Wx)⁻¹
    let rhox := Real.sqrt (seedDiscRRaw sig sx Tx)
    let Fx := seedRawFWith qVal sig Wx Pix Tx sx rhox
    e0 * (Fx 0 / 8) + e1 * (Fx 1) + e2 * (2 * Fx 2)
  have hφ_deriv : ∀ θ ∈ Icc (0 : ℝ) 1,
      let W := What + θ * (8 * e0)
      let Pi := Pihat + θ * e1
      let T := That + θ * (e2 / 2)
      let s := (Real.sqrt W)⁻¹
      let rho := Real.sqrt (seedDiscRRaw sig s T)
      HasDerivAt φ
        ((-1 - (3 / 4 : ℝ) * qVal * Pi ^ 2 * T * s ^ 3) * e0 ^ 2 +
         (2 * sig - 3 + 3 * s * T) * e1 ^ 2 +
         ((sig - 3) + 3 * s ^ 2 + s * (rho⁻¹) * (4 * T - 3 * s)) * e2 ^ 2 +
         ((1 / 8 : ℝ) * ((1 / 4 : ℝ) * qVal * (2 * (2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2)) +
           8 * (-(1 / 2 : ℝ) * s ^ 3 * T * (3 * Pi + 2))) * e0 * e1 +
         ((1 / 16 : ℝ) * ((1 / 4 : ℝ) * qVal * Pi * (6 * s * Pi - 8 * T)) +
           16 * (-(1 / 2 : ℝ) * s ^ 3 * (3 * s * T + sig - 2 + 4 * rho) +
             s * (-(3 / 2 : ℝ) * s ^ 3 * T + (3 / 2 : ℝ) * s ^ 3 * T * (rho⁻¹)))) * e0 * e2 +
         ((1 / 2 : ℝ) * (3 * s * Pi + 2 * s - 4 * T)) * e1 * e2) θ := by
    intro θ hθ
    obtain ⟨ht0, ht1, ht2⟩ := hγ_tube θ hθ
    obtain ⟨hW_pos, hR_pos, _⟩ := htube_point _ ht0 ht1 ht2
    simp only [vec3Mk_apply_zero, vec3Mk_apply_two] at hW_pos hR_pos
    exact hasDerivAt_rawF_along_line hW_pos hR_pos
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) :=
    fun θ hθ => (hφ_deriv θ hθ).continuousAt.continuousWithinAt
  obtain ⟨θ, hθ_Ioo, hθ_mvt⟩ := exists_hasDerivAt_eq_slope φ _ zero_lt_one hφ_cont
    (fun x hx => hφ_deriv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  have hθ_Icc : θ ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hθ_Ioo.1, le_of_lt hθ_Ioo.2⟩
  rw [sub_zero, div_one] at hθ_mvt
  have hφ10 :
      inner ℝ e
        (seedDVec (seedRawFWith qVal sig (Y 0) (Y 1) (Y 2) ((Real.sqrt (Y 0))⁻¹)
          (Real.sqrt (seedDiscRRaw sig ((Real.sqrt (Y 0))⁻¹) (Y 2))) -
         seedRawFWith qVal sig What Pihat That ((Real.sqrt What)⁻¹)
          (Real.sqrt (seedDiscRRaw sig ((Real.sqrt What)⁻¹) That)))) =
      φ 1 - φ 0 := by
    rw [seedDVec_sub, inner_sub_right, inner_vec3_eq, inner_vec3_eq]
    dsimp only [φ]
    rw [← he_comp.1, ← he_comp.2.1, ← he_comp.2.2]
    simp only [zero_mul, add_zero, seedDVec, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
    ring
  rw [hφ10, ← hθ_mvt]
  -- Now bound `φ'(θ)` at `Z = γ θ`!
  set W : ℝ := What + θ * (8 * e0)
  set Pi : ℝ := Pihat + θ * e1
  set T : ℝ := That + θ * (e2 / 2)
  set s : ℝ := (Real.sqrt W)⁻¹
  set rho : ℝ := Real.sqrt (seedDiscRRaw sig s T)
  obtain ⟨hdW, hdPi, hdT⟩ := hγ_tube θ hθ_Icc
  obtain ⟨_, _, hds, hds3, hdrho, hdri⟩ := htube_point _ hdW hdPi hdT
  simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two] at hdW hdPi hdT hds hds3 hdrho hdri
  change |(W - What)| ≤ _ at hdW
  change |(Pi - Pihat)| ≤ _ at hdPi
  change |(T - That)| ≤ _ at hdT
  change |s - psVal| ≤ _ at hds
  change |s ^ 3 - ps3Val| ≤ _ at hds3
  change |rho - prhoVal| ≤ _ at hdrho
  change |rho⁻¹ - prhoInvVal| ≤ _ at hdri
  -- Match the exact polynomial entries `(s00KCert, s01KCert, s02KCert, s11K, s12K, s22KCert) / (256 * S^5)`
  set s11K : List Int :=
    polyAdd [(32 * seg.sig16 - 768) * (seedS ^ 5)] (polyScale (768 * (seedS ^ 3)) seg.pspTCert)
  set s12K : List Int :=
    polyScale (64 * (seedS ^ 3))
      (polySub (polyAdd (polyScale 3 seg.pspPiCert) (polyScale (2 * seedS) seg.ps))
        (polyScale (4 * seedS) seg.pT))
  have hpoly_sum := symm_jacobian_poly_identities u hcerts hsK e0 e1 e2
  set etaMvtB : Int := calcEtaMvtB seg dsB ds3B drhoB driB
  have hmvt_quad := jacobian_mvt_pert_bound hdPi hdT hPiMax hTMax hsHat hds hs3Max hds3 hqHat hdq hrhoMax hdrho hriMax hdri e0 e1 e2
  have hqt00 : |evalIntPoly seg.s00KCert u / (256 * ((seedS : ℝ) ^ 5)) -
      evalIntPoly seg.qS00Cert u / (seedB : ℝ)| ≤ (seg.dS00Cert : ℝ) / (seedB : ℝ) := by
    have h := quadTruncSB_spec hu seg.s00KCert; rwa [hqt.1] at h
  have hqt01 : |evalIntPoly seg.s01KCert u / (256 * ((seedS : ℝ) ^ 5)) -
      evalIntPoly seg.qS01Cert u / (seedB : ℝ)| ≤ (seg.dS01Cert : ℝ) / (seedB : ℝ) := by
    have h := quadTruncSB_spec hu seg.s01KCert; rwa [hqt.2.1] at h
  have hqt02 : |evalIntPoly seg.s02KCert u / (256 * ((seedS : ℝ) ^ 5)) -
      evalIntPoly seg.qS02Cert u / (seedB : ℝ)| ≤ (seg.dS02Cert : ℝ) / (seedB : ℝ) := by
    have h := quadTruncSB_spec hu seg.s02KCert; rwa [hqt.2.2.1] at h
  have hqt11 : |evalIntPoly s11K u / (256 * ((seedS : ℝ) ^ 5)) -
      evalIntPoly seg.qS11Cert u / (seedB : ℝ)| ≤ (seg.dS11Cert : ℝ) / (seedB : ℝ) := by
    have h := quadTruncSB_spec hu s11K; rwa [hqt.2.2.2.1] at h
  have hqt12 : |evalIntPoly s12K u / (256 * ((seedS : ℝ) ^ 5)) -
      evalIntPoly seg.qS12Cert u / (seedB : ℝ)| ≤ (seg.dS12Cert : ℝ) / (seedB : ℝ) := by
    have h := quadTruncSB_spec hu s12K; rwa [hqt.2.2.2.2.1] at h
  have hqt22 : |evalIntPoly seg.s22KCert u / (256 * ((seedS : ℝ) ^ 5)) -
      evalIntPoly seg.qS22Cert u / (seedB : ℝ)| ≤ (seg.dS22Cert : ℝ) / (seedB : ℝ) := by
    have h := quadTruncSB_spec hu seg.s22KCert; rwa [hqt.2.2.2.2.2] at h
  set etaTruncB : Int :=
    max (seg.dS00Cert + seg.dS01Cert + seg.dS02Cert)
      (max (seg.dS11Cert + seg.dS01Cert + seg.dS12Cert)
        (seg.dS22Cert + seg.dS02Cert + seg.dS12Cert))
  have htrunc_quad :
      (evalIntPoly seg.s00KCert u / (256 * ((seedS : ℝ) ^ 5)) - evalIntPoly seg.qS00Cert u / (seedB : ℝ)) * e0 ^ 2 +
      (evalIntPoly s11K u / (256 * ((seedS : ℝ) ^ 5)) - evalIntPoly seg.qS11Cert u / (seedB : ℝ)) * e1 ^ 2 +
      (evalIntPoly seg.s22KCert u / (256 * ((seedS : ℝ) ^ 5)) - evalIntPoly seg.qS22Cert u / (seedB : ℝ)) * e2 ^ 2 +
      2 * (evalIntPoly seg.s01KCert u / (256 * ((seedS : ℝ) ^ 5)) - evalIntPoly seg.qS01Cert u / (seedB : ℝ)) * e0 * e1 +
      2 * (evalIntPoly seg.s02KCert u / (256 * ((seedS : ℝ) ^ 5)) - evalIntPoly seg.qS02Cert u / (seedB : ℝ)) * e0 * e2 +
      2 * (evalIntPoly s12K u / (256 * ((seedS : ℝ) ^ 5)) - evalIntPoly seg.qS12Cert u / (seedB : ℝ)) * e1 * e2 ≤
      ((etaTruncB : ℝ) / (seedB : ℝ)) * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) := by
    apply quad_pert_gershgorin_bound hqt00 hqt11 hqt22 hqt01 hqt02 hqt12
    · have hm : seg.dS00Cert + seg.dS01Cert + seg.dS02Cert ≤ etaTruncB := le_max_left _ _
      have hmR : ((seg.dS00Cert + seg.dS01Cert + seg.dS02Cert : Int) : ℝ) ≤ (etaTruncB : ℝ) := by exact_mod_cast hm
      have hd := div_le_div_of_nonneg_right hmR (le_of_lt hBR)
      push_cast at hd; rw [add_div, add_div] at hd; exact hd
    · have hm : seg.dS11Cert + seg.dS01Cert + seg.dS12Cert ≤ etaTruncB :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hmR : ((seg.dS11Cert + seg.dS01Cert + seg.dS12Cert : Int) : ℝ) ≤ (etaTruncB : ℝ) := by exact_mod_cast hm
      have hd := div_le_div_of_nonneg_right hmR (le_of_lt hBR)
      push_cast at hd; rw [add_div, add_div] at hd; exact hd
    · have hm : seg.dS22Cert + seg.dS02Cert + seg.dS12Cert ≤ etaTruncB :=
        (le_max_right _ _).trans (le_max_right _ _)
      have hmR : ((seg.dS22Cert + seg.dS02Cert + seg.dS12Cert : Int) : ℝ) ≤ (etaTruncB : ℝ) := by exact_mod_cast hm
      have hd := div_le_div_of_nonneg_right hmR (le_of_lt hBR)
      push_cast at hd; rw [add_div, add_div] at hd; exact hd
  have hsylv_quad := sylvester3_quad_bound hu hsylv1 hsylv2 hsylv3 e0 e1 e2
  have hmu_le :
      (((seg.muB + etaMvtB + etaTruncB : Int)) : ℝ) / (seedB : ℝ) ≤
        (((max (0 : Int) (seg.muB + etaMvtB + etaTruncB) : Int)) : ℝ) / (seedB : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hBR)
    exact_mod_cast le_max_right (0 : Int) (seg.muB + etaMvtB + etaTruncB)
  have hmu_mul := mul_le_mul_of_nonneg_right hmu_le (by positivity : 0 ≤ e0 ^ 2 + e1 ^ 2 + e2 ^ 2)
  have hmu_split :
      (((seg.muB + etaMvtB + etaTruncB : Int)) : ℝ) / (seedB : ℝ) * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) =
      ((seg.muB : ℝ) / (seedB : ℝ)) * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) +
      ((etaMvtB : ℝ) / (seedB : ℝ)) * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) +
      ((etaTruncB : ℝ) / (seedB : ℝ)) * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) := by
    push_cast; ring
  dsimp only at hpoly_sum
  change ((-1 - (3 / 4 : ℝ) * pqVal * Pihat ^ 2 * That * ps3Val) * e0 ^ 2 +
    (2 * sig - 3 + 3 * psVal * That) * e1 ^ 2 +
    ((sig - 3) + 3 * psVal ^ 2 + psVal * prhoInvVal * (4 * That - 3 * psVal)) * e2 ^ 2 +
    ((1 / 8 : ℝ) * ((1 / 4 : ℝ) * pqVal * (2 * (2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)) +
      8 * (-(1 / 2 : ℝ) * ps3Val * That * (3 * Pihat + 2))) * e0 * e1 +
    ((1 / 16 : ℝ) * ((1 / 4 : ℝ) * pqVal * Pihat * (6 * psVal * Pihat - 8 * That)) +
      16 * (-(1 / 2 : ℝ) * ps3Val * (3 * psVal * That + sig - 2 + 4 * prhoVal) +
        psVal * (-(3 / 2 : ℝ) * ps3Val * That + (3 / 2 : ℝ) * ps3Val * That * prhoInvVal))) * e0 * e2 +
    ((1 / 2 : ℝ) * (3 * psVal * Pihat + 2 * psVal - 4 * That)) * e1 * e2) =
    (evalIntPoly seg.s00KCert u / (256 * ((seedS : ℝ) ^ 5))) * e0 ^ 2 +
    (evalIntPoly s11K u / (256 * ((seedS : ℝ) ^ 5))) * e1 ^ 2 +
    (evalIntPoly seg.s22KCert u / (256 * ((seedS : ℝ) ^ 5))) * e2 ^ 2 +
    2 * (evalIntPoly seg.s01KCert u / (256 * ((seedS : ℝ) ^ 5))) * e0 * e1 +
    2 * (evalIntPoly seg.s02KCert u / (256 * ((seedS : ℝ) ^ 5))) * e0 * e2 +
    2 * (evalIntPoly s12K u / (256 * ((seedS : ℝ) ^ 5))) * e1 * e2 at hpoly_sum
  change (((-1 - (3 / 4 : ℝ) * qVal * Pi ^ 2 * T * s ^ 3) -
      (-1 - (3 / 4 : ℝ) * pqVal * Pihat ^ 2 * That * ps3Val)) * e0 ^ 2 +
    ((2 * sig - 3 + 3 * s * T) -
      (2 * sig - 3 + 3 * psVal * That)) * e1 ^ 2 +
    (((sig - 3) + 3 * s ^ 2 + s * (rho⁻¹) * (4 * T - 3 * s)) -
      ((sig - 3) + 3 * psVal ^ 2 + psVal * prhoInvVal * (4 * That - 3 * psVal))) * e2 ^ 2 +
    (((1 / 8 : ℝ) * ((1 / 4 : ℝ) * qVal * (2 * (2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2)) +
       8 * (-(1 / 2 : ℝ) * s ^ 3 * T * (3 * Pi + 2))) -
     ((1 / 8 : ℝ) * ((1 / 4 : ℝ) * pqVal * (2 * (2 * sig - 3 + 6 * psVal * That) * Pihat - 4 * That ^ 2)) +
       8 * (-(1 / 2 : ℝ) * ps3Val * That * (3 * Pihat + 2)))) * e0 * e1 +
    (((1 / 16 : ℝ) * ((1 / 4 : ℝ) * qVal * Pi * (6 * s * Pi - 8 * T)) +
       16 * (-(1 / 2 : ℝ) * s ^ 3 * (3 * s * T + sig - 2 + 4 * rho) +
         s * (-(3 / 2 : ℝ) * s ^ 3 * T + (3 / 2 : ℝ) * s ^ 3 * T * (rho⁻¹)))) -
     ((1 / 16 : ℝ) * ((1 / 4 : ℝ) * pqVal * Pihat * (6 * psVal * Pihat - 8 * That)) +
       16 * (-(1 / 2 : ℝ) * ps3Val * (3 * psVal * That + sig - 2 + 4 * prhoVal) +
         psVal * (-(3 / 2 : ℝ) * ps3Val * That + (3 / 2 : ℝ) * ps3Val * That * prhoInvVal)))) * e0 * e2 +
    (((1 / 2 : ℝ) * (3 * s * Pi + 2 * s - 4 * T)) -
      ((1 / 2 : ℝ) * (3 * psVal * Pihat + 2 * psVal - 4 * That))) * e1 * e2) ≤
    ((etaMvtB : ℝ) / (seedB : ℝ)) * (e0 ^ 2 + e1 ^ 2 + e2 ^ 2) at hmvt_quad
  rw [hnorm_e]
  linarith


private lemma ite_not_false_true {c r : Bool} (h : (if !c then false else r) = true) :
    c = true ∧ r = true := by
  cases c <;> simp_all



private lemma int_div_seedB_le {a b : Int} (h : a ≤ b) :
    (a : ℝ) / (seedB : ℝ) ≤ (b : ℝ) / (seedB : ℝ) :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) (le_of_lt seedB_pos)

private lemma edivHi_nonneg {a d : Int} (ha : 0 ≤ a) (hd : 0 < d) : 0 ≤ edivHi a d := by
  unfold edivHi
  exact Int.ediv_nonneg (by linarith) (le_of_lt hd)

private lemma abs_evalIntPoly_div_seedS_le {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    {p : List Int} {M : Int} (hM : polyHiB 1 1 p ≤ M) :
    |evalIntPoly p u / (seedS : ℝ)| ≤ (M : ℝ) / (seedB : ℝ) := by
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have h1 := abs_evalIntPoly_le_polyHiB hu 1 1 (by decide) p
  simp only [pow_one, Int.cast_one, mul_one] at h1
  rw [abs_div, abs_of_pos hSR]
  exact h1.trans (int_div_seedB_le hM)

private lemma polyLoB_div_seedB_le_eval {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) (p : List Int) :
    ((polyLoB 1 1 p : Int) : ℝ) / (seedB : ℝ) ≤ evalIntPoly p u / (seedS : ℝ) := by
  have h1 := polyLoB_le_evalIntPoly hu 1 1 (by decide) p
  simpa only [pow_one, Int.cast_one, mul_one] using h1

private lemma cube_diff_seedB_bound {a b : ℝ} {mB dB : Int}
    (ha : |a| ≤ (mB : ℝ) / (seedB : ℝ))
    (hb : |b| ≤ (mB : ℝ) / (seedB : ℝ))
    (hd : |a - b| ≤ (dB : ℝ) / (seedB : ℝ)) :
    |a ^ 3 - b ^ 3| ≤ ((3 * mulHi (mulHi mB mB) dB : Int) : ℝ) / (seedB : ℝ) := by
  have hfac : a ^ 3 - b ^ 3 = (a ^ 2 + a * b + b ^ 2) * (a - b) := by ring
  rw [hfac, abs_mul]
  have hm_nn : (0 : ℝ) ≤ (mB : ℝ) / (seedB : ℝ) := le_trans (abs_nonneg _) ha
  have hm2 : ((mB : ℝ) / (seedB : ℝ)) * ((mB : ℝ) / (seedB : ℝ)) ≤
      ((mulHi mB mB : Int) : ℝ) / (seedB : ℝ) := mulHi_ge mB mB
  have ha2 : |a ^ 2| ≤ ((mulHi mB mB : Int) : ℝ) / (seedB : ℝ) := by
    rw [abs_pow, sq]; exact (mul_le_mul ha ha (abs_nonneg _) hm_nn).trans hm2
  have hb2 : |b ^ 2| ≤ ((mulHi mB mB : Int) : ℝ) / (seedB : ℝ) := by
    rw [abs_pow, sq]; exact (mul_le_mul hb hb (abs_nonneg _) hm_nn).trans hm2
  have hab : |a * b| ≤ ((mulHi mB mB : Int) : ℝ) / (seedB : ℝ) := by
    rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) hm_nn).trans hm2
  have hsum : |a ^ 2 + a * b + b ^ 2| ≤ 3 * (((mulHi mB mB : Int) : ℝ) / (seedB : ℝ)) := by
    have t1 := abs_add_le (a ^ 2 + a * b) (b ^ 2)
    have t2 := abs_add_le (a ^ 2) (a * b)
    linarith
  have hprod : (((mulHi mB mB : Int) : ℝ) / (seedB : ℝ)) * |a - b| ≤
      ((mulHi (mulHi mB mB) dB : Int) : ℝ) / (seedB : ℝ) :=
    (mul_le_mul_of_nonneg_left hd (le_trans (abs_nonneg _) ha2)).trans (mulHi_ge _ _)
  have hrhs : ((3 * mulHi (mulHi mB mB) dB : Int) : ℝ) / (seedB : ℝ) =
      3 * (((mulHi (mulHi mB mB) dB : Int) : ℝ) / (seedB : ℝ)) := by push_cast; ring
  rw [hrhs]
  nlinarith [abs_nonneg (a - b)]

/-- Center polynomial approximation bounds for a certified segment `seg` at `u ∈ [-1, 1]`. -/
private lemma center_bounds_of_seg
    {seg : SeedSeg} {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (hrCap_pos : 0 < seg.rCapB)
    (hpPiHi : polyHiB 1 1 seg.pPi ≤ seg.pPiHiBCert)
    (hpTHi : polyHiB 1 1 seg.pT ≤ seg.pTHiBCert)
    (hwTubeLo : edivHi (9 * seedB) 16 ≤ polyLoB 1 1 seg.pW - 8 * seg.rCapB)
    (hpsPos : polyPos seg.ps = true)
    (hps2 : seg.ps2Cert = polyMul seg.ps seg.ps)
    (hpspT : seg.pspTCert = polyMul seg.ps seg.pT)
    (hpT2 : seg.pT2Cert = polyMul seg.pT seg.pT)
    (herrS_cert :
      edivHi (4 * polyHiB 3 1 (polySub (polyMul seg.pW seg.ps2Cert) [seedS ^ 3])) 3 ≤ seg.errSBCert ∧
      polyHiB 1 1 seg.ps ≤ seg.sHatBCert)
    (herrS3_cert :
      polyHiB 3 1 (polySub (polyScale (seedS ^ 2) seg.ps3) (polyMul seg.ps seg.ps2Cert)) +
        3 * mulHi (mulHi (seg.sHatBCert + seg.errSBCert) (seg.sHatBCert + seg.errSBCert))
          seg.errSBCert ≤ seg.errS3BCert)
    (hmax_certs :
      polyHiB 1 1 seg.pq ≤ seg.qHatBCert ∧
      polyHiB 1 1 seg.prho ≤ seg.rhoMaxBCert ∧
      polyHiB 1 1 seg.prhoInv ≤ seg.riMaxBCert ∧
      polyHiB 1 1 seg.ps3 ≤ seg.s3MaxBCert)
    (herrRh2_cert :
      polyHiB 2 32
        (polySub (polyScale 32 (polyMul seg.prho seg.prho))
          (polyAdd (polyScale 32 seg.pT2Cert)
            (polySub [(24 - seg.sig16) * (seedS ^ 2)] (polyScale 48 seg.pspTCert)))) ≤
        seg.errRh2BCert)
    (hrhoLb_cert :
      seedB / 8 < polyLoB 1 1 seg.prho -
        4 * (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2)) :
    let sig : ℝ := (seg.sig16 : ℝ) / 16
    let What : ℝ := evalIntPoly seg.pW u / (seedS : ℝ)
    let Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
    let That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
    let psVal : ℝ := evalIntPoly seg.ps u / (seedS : ℝ)
    let ps3Val : ℝ := evalIntPoly seg.ps3 u / (seedS : ℝ)
    let prhoVal : ℝ := evalIntPoly seg.prho u / (seedS : ℝ)
    let prhoInvVal : ℝ := evalIntPoly seg.prhoInv u / (seedS : ℝ)
    let pqVal : ℝ := evalIntPoly seg.pq u / (seedS : ℝ)
    let drhNumB : Int := seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2
    let rhoHatLbB : Int := polyLoB 1 1 seg.prho - 4 * drhNumB
    |Pihat| ≤ (seg.pPiHiBCert : ℝ) / (seedB : ℝ) ∧
    |That| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ) ∧
    |psVal| ≤ (seg.sHatBCert : ℝ) / (seedB : ℝ) ∧
    |ps3Val| ≤ (seg.s3MaxBCert : ℝ) / (seedB : ℝ) ∧
    |pqVal| ≤ (seg.qHatBCert : ℝ) / (seedB : ℝ) ∧
    |prhoVal| ≤ (seg.rhoMaxBCert : ℝ) / (seedB : ℝ) ∧
    |prhoInvVal| ≤ (seg.riMaxBCert : ℝ) / (seedB : ℝ) ∧
    |(Real.sqrt What)⁻¹ - psVal| ≤ (seg.errSBCert : ℝ) / (seedB : ℝ) ∧
    |Real.sqrt (seedDiscRRaw sig ((Real.sqrt What)⁻¹) That) - prhoVal| ≤
      ((divHi drhNumB rhoHatLbB : Int) : ℝ) / (seedB : ℝ) ∧
    |((Real.sqrt What)⁻¹) ^ 3 - ps3Val| ≤ (seg.errS3BCert : ℝ) / (seedB : ℝ) ∧
    |prhoVal ^ 2 - seedDiscRRaw sig psVal That| ≤ (seg.errRh2BCert : ℝ) / (seedB : ℝ) ∧
    0 ≤ (drhNumB : ℝ) / (seedB : ℝ) ∧
    ((rhoHatLbB : ℝ) / (seedB : ℝ)) ^ 2 ≤ seedDiscRRaw sig ((Real.sqrt What)⁻¹) That := by
  dsimp only
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  set sig : ℝ := (seg.sig16 : ℝ) / 16
  set What : ℝ := evalIntPoly seg.pW u / (seedS : ℝ)
  set Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
  set That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
  set psVal : ℝ := evalIntPoly seg.ps u / (seedS : ℝ)
  set ps3Val : ℝ := evalIntPoly seg.ps3 u / (seedS : ℝ)
  set prhoVal : ℝ := evalIntPoly seg.prho u / (seedS : ℝ)
  set prhoInvVal : ℝ := evalIntPoly seg.prhoInv u / (seedS : ℝ)
  set pqVal : ℝ := evalIntPoly seg.pq u / (seedS : ℝ)
  have hPiMax : |Pihat| ≤ (seg.pPiHiBCert : ℝ) / (seedB : ℝ) := abs_evalIntPoly_div_seedS_le hu hpPiHi
  have hTMax : |That| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ) := abs_evalIntPoly_div_seedS_le hu hpTHi
  have hsHat : |psVal| ≤ (seg.sHatBCert : ℝ) / (seedB : ℝ) := abs_evalIntPoly_div_seedS_le hu herrS_cert.2
  have hs3Max : |ps3Val| ≤ (seg.s3MaxBCert : ℝ) / (seedB : ℝ) := abs_evalIntPoly_div_seedS_le hu hmax_certs.2.2.2
  have hqHat : |pqVal| ≤ (seg.qHatBCert : ℝ) / (seedB : ℝ) := abs_evalIntPoly_div_seedS_le hu hmax_certs.1
  have hrhoMax : |prhoVal| ≤ (seg.rhoMaxBCert : ℝ) / (seedB : ℝ) := abs_evalIntPoly_div_seedS_le hu hmax_certs.2.1
  have hriMax : |prhoInvVal| ≤ (seg.riMaxBCert : ℝ) / (seedB : ℝ) := abs_evalIntPoly_div_seedS_le hu hmax_certs.2.2.1
  have hpW_lo := polyLoB_div_seedB_le_eval hu seg.pW
  have hwTubeLo_ge : (9 / 16 : ℝ) ≤ (((polyLoB 1 1 seg.pW - 8 * seg.rCapB : Int)) : ℝ) / (seedB : ℝ) := by
    have h1 : (9 / 16 : ℝ) ≤ ((edivHi (9 * seedB) 16 : Int) : ℝ) / (seedB : ℝ) := by
      norm_num [edivHi, seedB]
    exact h1.trans (int_div_seedB_le hwTubeLo)
  have hrCapR_pos : (0 : ℝ) < (seg.rCapB : ℝ) / (seedB : ℝ) :=
    div_pos (Int.cast_pos.mpr hrCap_pos) hBR
  have hWhat_ge : (9 / 16 : ℝ) ≤ What := by
    have : (((polyLoB 1 1 seg.pW - 8 * seg.rCapB : Int)) : ℝ) / (seedB : ℝ) =
        ((polyLoB 1 1 seg.pW : Int) : ℝ) / (seedB : ℝ) - 8 * ((seg.rCapB : ℝ) / (seedB : ℝ)) := by
      push_cast; ring
    linarith
  have hps_pos : 0 < psVal := div_pos (evalIntPoly_pos_of_polyPos hu hpsPos) hSR
  have herrS : |(Real.sqrt What)⁻¹ - psVal| ≤ (seg.errSBCert : ℝ) / (seedB : ℝ) := by
    set wsErrB : Int := polyHiB 3 1 (polySub (polyMul seg.pW seg.ps2Cert) [seedS ^ 3])
    have hws : |What * psVal ^ 2 - 1| ≤ (wsErrB : ℝ) / (seedB : ℝ) := by
      have hid : What * psVal ^ 2 - 1 =
          evalIntPoly (polySub (polyMul seg.pW seg.ps2Cert) [seedS ^ 3]) u /
            (((seedS : ℝ) ^ 3) * ((1 : Int) : ℝ)) := by
        rw [hps2]
        simp only [evalIntPoly_polySub, evalIntPoly_polyMul, evalIntPoly, mul_zero, add_zero]
        dsimp only [What, psVal]; push_cast; field_simp [ne_of_gt hSR]
      rw [hid, abs_div, abs_of_pos (mul_pos (pow_pos hSR 3) (by norm_num))]
      exact abs_evalIntPoly_le_polyHiB hu 3 1 (by decide) _
    have h1 := inv_sqrt_approx_bound hWhat_ge hps_pos hws
    have hhi := div_le_div_of_nonneg_right (div_le_edivHi (4 * wsErrB) 3 (by decide)) (le_of_lt hBR)
    have h1' : |(Real.sqrt What)⁻¹ - psVal| ≤ ((edivHi (4 * wsErrB) 3 : Int) : ℝ) / (seedB : ℝ) := by
      calc |(Real.sqrt What)⁻¹ - psVal| ≤ (4 / 3 : ℝ) * ((wsErrB : ℝ) / (seedB : ℝ)) := h1
        _ = (((4 * wsErrB : Int) : ℝ) / ((3 : Int) : ℝ)) / (seedB : ℝ) := by push_cast; ring
        _ ≤ _ := hhi
    exact h1'.trans (int_div_seedB_le herrS_cert.1)
  set sHat : ℝ := (Real.sqrt What)⁻¹
  have hsHat_max : |sHat| ≤ (((seg.sHatBCert + seg.errSBCert : Int)) : ℝ) / (seedB : ℝ) := by
    have : |sHat| ≤ |psVal| + |sHat - psVal| := by
      calc |sHat| = |psVal + (sHat - psVal)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    push_cast; rw [add_div]; linarith
  have hps_max : |psVal| ≤ (((seg.sHatBCert + seg.errSBCert : Int)) : ℝ) / (seedB : ℝ) := by
    have herr_nn : 0 ≤ (seg.errSBCert : ℝ) / (seedB : ℝ) := le_trans (abs_nonneg _) herrS
    push_cast; rw [add_div]; linarith
  have herrS3 : |sHat ^ 3 - ps3Val| ≤ (seg.errS3BCert : ℝ) / (seedB : ℝ) := by
    set s3DiffB : Int := polyHiB 3 1 (polySub (polyScale (seedS ^ 2) seg.ps3) (polyMul seg.ps seg.ps2Cert))
    have hps3_diff : |ps3Val - psVal ^ 3| ≤ (s3DiffB : ℝ) / (seedB : ℝ) := by
      have hid : ps3Val - psVal ^ 3 =
          evalIntPoly (polySub (polyScale (seedS ^ 2) seg.ps3) (polyMul seg.ps seg.ps2Cert)) u /
            (((seedS : ℝ) ^ 3) * ((1 : Int) : ℝ)) := by
        rw [hps2]
        simp only [evalIntPoly_polySub, evalIntPoly_polyScale, evalIntPoly_polyMul]
        dsimp only [ps3Val, psVal]; push_cast; field_simp [ne_of_gt hSR]
      rw [hid, abs_div, abs_of_pos (mul_pos (pow_pos hSR 3) (by norm_num))]
      exact abs_evalIntPoly_le_polyHiB hu 3 1 (by decide) _
    have hcube := cube_diff_seedB_bound hsHat_max hps_max herrS
    have htri : |sHat ^ 3 - ps3Val| ≤ |sHat ^ 3 - psVal ^ 3| + |ps3Val - psVal ^ 3| := by
      calc |sHat ^ 3 - ps3Val| = |(sHat ^ 3 - psVal ^ 3) - (ps3Val - psVal ^ 3)| := by ring_nf
        _ ≤ _ := abs_sub _ _
    have hle := int_div_seedB_le herrS3_cert
    change ((s3DiffB + 3 * mulHi (mulHi (seg.sHatBCert + seg.errSBCert) (seg.sHatBCert + seg.errSBCert))
      seg.errSBCert : Int) : ℝ) / (seedB : ℝ) ≤ (seg.errS3BCert : ℝ) / (seedB : ℝ) at hle
    push_cast at hcube hle; simp only [add_div, mul_div_assoc] at hcube hle
    linarith
  set drhNumB : Int := seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2
  set rhoHatLbB : Int := polyLoB 1 1 seg.prho - 4 * drhNumB
  have hrh2_poly : |prhoVal ^ 2 - seedDiscRRaw sig psVal That| ≤ (seg.errRh2BCert : ℝ) / (seedB : ℝ) := by
    set rh2P : List Int :=
      polySub (polyScale 32 (polyMul seg.prho seg.prho))
        (polyAdd (polyScale 32 seg.pT2Cert)
          (polySub [(24 - seg.sig16) * (seedS ^ 2)] (polyScale 48 seg.pspTCert)))
    have hid : prhoVal ^ 2 - seedDiscRRaw sig psVal That =
        evalIntPoly rh2P u / (((seedS : ℝ) ^ 2) * ((32 : Int) : ℝ)) := by
      dsimp only [rh2P, seedDiscRRaw, sig, prhoVal, psVal, That]
      rw [hpT2, hpspT]
      simp only [evalIntPoly_polySub, evalIntPoly_polyAdd, evalIntPoly_polyScale,
        evalIntPoly_polyMul, evalIntPoly, mul_zero, add_zero]
      push_cast; field_simp [ne_of_gt hSR]; ring
    rw [hid, abs_div, abs_of_pos (mul_pos (pow_pos hSR 2) (by norm_num))]
    exact (abs_evalIntPoly_le_polyHiB hu 2 32 (by decide) rh2P).trans (int_div_seedB_le herrRh2_cert)
  have hdrh_center : |prhoVal ^ 2 - seedDiscRRaw sig sHat That| ≤ (drhNumB : ℝ) / (seedB : ℝ) := by
    have hdiff : seedDiscRRaw sig psVal That - seedDiscRRaw sig sHat That =
        (3 / 2 : ℝ) * (That * (sHat - psVal)) := by unfold seedDiscRRaw; ring
    have hTs : |That * (sHat - psVal)| ≤ ((mulHi seg.pTHiBCert seg.errSBCert : Int) : ℝ) / (seedB : ℝ) := by
      rw [abs_mul]
      exact (mul_le_mul hTMax herrS (abs_nonneg _) (le_trans (abs_nonneg _) hTMax)).trans (mulHi_ge _ _)
    have h32Ts := three_halves_seedB_edivHi hTs
    have htri : |prhoVal ^ 2 - seedDiscRRaw sig sHat That| ≤
        |prhoVal ^ 2 - seedDiscRRaw sig psVal That| +
          |(3 / 2 : ℝ) * (That * (sHat - psVal))| := by
      calc |prhoVal ^ 2 - seedDiscRRaw sig sHat That|
          = |(prhoVal ^ 2 - seedDiscRRaw sig psVal That) +
              (seedDiscRRaw sig psVal That - seedDiscRRaw sig sHat That)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ = _ := by rw [hdiff]
    dsimp only [drhNumB]; push_cast; rw [add_div]; linarith
  have hprho_lo := polyLoB_div_seedB_le_eval hu seg.prho
  have heq_lb : ((polyLoB 1 1 seg.prho : Int) : ℝ) / (seedB : ℝ) - 4 * ((drhNumB : ℝ) / (seedB : ℝ)) =
      (rhoHatLbB : ℝ) / (seedB : ℝ) := by dsimp only [rhoHatLbB]; push_cast; ring
  have hrhoLb_ge : (1 / 8 : ℝ) ≤ ((polyLoB 1 1 seg.prho : Int) : ℝ) / (seedB : ℝ) -
      4 * ((drhNumB : ℝ) / (seedB : ℝ)) := by
    have h1 : (1 / 8 : ℝ) < (rhoHatLbB : ℝ) / (seedB : ℝ) := by
      have hb8 : ((seedB / 8 : Int) : ℝ) / (seedB : ℝ) = (1 / 8 : ℝ) := by norm_num [seedB]
      rw [← hb8]
      exact div_lt_div_of_pos_right (Int.cast_lt.mpr hrhoLb_cert) hBR
    linarith
  have hdrh_nn : 0 ≤ (drhNumB : ℝ) / (seedB : ℝ) := le_trans (abs_nonneg _) hdrh_center
  have hdisc_center := disc_sqrt_approx_bound hdrh_nn hrhoLb_ge hprho_lo hdrh_center
  rw [heq_lb] at hdisc_center
  have hlb_pos : 0 < rhoHatLbB := lt_trans (by decide : (0 : Int) < seedB / 8) hrhoLb_cert
  have hrhoHat_err : |Real.sqrt (seedDiscRRaw sig sHat That) - prhoVal| ≤
      ((divHi drhNumB rhoHatLbB : Int) : ℝ) / (seedB : ℝ) :=
    hdisc_center.2.2.trans (divHi_ge drhNumB rhoHatLbB hlb_pos)
  exact ⟨hPiMax, hTMax, hsHat, hs3Max, hqHat, hrhoMax, hriMax, herrS, hrhoHat_err,
    herrS3, hrh2_poly, hdrh_nn, hdisc_center.1⟩

/-- Helper bounding `|ρ(Z) - prho(u)|` and `|ρ(Z)⁻¹ - prhoInv(u)|` on a certified tube. -/
private lemma tube_rho_inv_bounds_of_seg
    {seg : SeedSeg} {u sZ Z2 : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    {dsB dTB dT2B drhNumB : Int}
    (hrhoLb_cert : seedB / 8 < polyLoB 1 1 seg.prho - 4 * drhNumB)
    (hrhoTube_posI : 0 < seg.rhoTubeB)
    (hrhoTube_ge_18 : (1 / 8 : ℝ) ≤ (seg.rhoTubeB : ℝ) / (seedB : ℝ))
    (hRZ_pos : 0 < seedDiscRRaw ((seg.sig16 : ℝ) / 16) sZ Z2)
    (hrhoZ_ge : (seg.rhoTubeB : ℝ) / (seedB : ℝ) ≤
      Real.sqrt (seedDiscRRaw ((seg.sig16 : ℝ) / 16) sZ Z2))
    (hrt_sq : ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 ≤
      (((polyLoB 1 1 seg.prho - 4 * drhNumB : Int)) : ℝ) / (seedB : ℝ) *
        ((((polyLoB 1 1 seg.prho - 4 * drhNumB : Int)) : ℝ) / (seedB : ℝ)))
    (hdrh_nn : 0 ≤ (drhNumB : ℝ) / (seedB : ℝ))
    (hrh2_poly : |(evalIntPoly seg.prho u / (seedS : ℝ)) ^ 2 -
      seedDiscRRaw ((seg.sig16 : ℝ) / 16) (evalIntPoly seg.ps u / (seedS : ℝ))
        (evalIntPoly seg.pT u / (seedS : ℝ))| ≤ (seg.errRh2BCert : ℝ) / (seedB : ℝ))
    (hsHat : |evalIntPoly seg.ps u / (seedS : ℝ)| ≤ (seg.sHatBCert : ℝ) / (seedB : ℝ))
    (hds : |sZ - evalIntPoly seg.ps u / (seedS : ℝ)| ≤ (dsB : ℝ) / (seedB : ℝ))
    (hTMax : |evalIntPoly seg.pT u / (seedS : ℝ)| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ))
    (hdT : |Z2 - evalIntPoly seg.pT u / (seedS : ℝ)| ≤ (dTB : ℝ) / (seedB : ℝ))
    (hZ2_sq_diff : |Z2 ^ 2 - (evalIntPoly seg.pT u / (seedS : ℝ)) ^ 2| ≤
      (dT2B : ℝ) / (seedB : ℝ))
    (hriMax : |evalIntPoly seg.prhoInv u / (seedS : ℝ)| ≤ (seg.riMaxBCert : ℝ) / (seedB : ℝ)) :
    |Real.sqrt (seedDiscRRaw ((seg.sig16 : ℝ) / 16) sZ Z2) -
      evalIntPoly seg.prho u / (seedS : ℝ)| ≤
      ((divHi (seg.errRh2BCert + dT2B +
          edivHi (3 * (pmulInt seg.sHatBCert dsB seg.pTHiBCert dTB).2) 2)
        (2 * seg.rhoTubeB) : Int) : ℝ) / (seedB : ℝ) ∧
    |(Real.sqrt (seedDiscRRaw ((seg.sig16 : ℝ) / 16) sZ Z2))⁻¹ -
      evalIntPoly seg.prhoInv u / (seedS : ℝ)| ≤
      ((divHi (polyHiB 2 1 (polySub (polyMul seg.prho seg.prhoInv) [seedS ^ 2]) +
          mulHi seg.riMaxBCert
            (divHi (seg.errRh2BCert + dT2B +
                edivHi (3 * (pmulInt seg.sHatBCert dsB seg.pTHiBCert dTB).2) 2)
              (2 * seg.rhoTubeB)))
        seg.rhoTubeB : Int) : ℝ) / (seedB : ℝ) := by
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  set sig : ℝ := (seg.sig16 : ℝ) / 16
  set That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
  set psVal : ℝ := evalIntPoly seg.ps u / (seedS : ℝ)
  set prhoVal : ℝ := evalIntPoly seg.prho u / (seedS : ℝ)
  set prhoInvVal : ℝ := evalIntPoly seg.prhoInv u / (seedS : ℝ)
  set rhoHatLbB : Int := polyLoB 1 1 seg.prho - 4 * drhNumB
  set RZ : ℝ := seedDiscRRaw sig sZ Z2
  set rhoZ : ℝ := Real.sqrt RZ
  set dsTB : Int := (pmulInt seg.sHatBCert dsB seg.pTHiBCert dTB).2
  set dRPrho2B : Int := seg.errRh2BCert + dT2B + edivHi (3 * dsTB) 2
  set drhoB : Int := divHi dRPrho2B (2 * seg.rhoTubeB)
  have hdrho : |rhoZ - prhoVal| ≤ (drhoB : ℝ) / (seedB : ℝ) := by
    have hsT_pm := pmulInt_spec hsHat hds hTMax hdT
    have h32sT := three_halves_seedB_edivHi hsT_pm.2
    have hRZ_prho2 : |RZ - prhoVal ^ 2| ≤ (dRPrho2B : ℝ) / (seedB : ℝ) := by
      have hid : RZ - prhoVal ^ 2 =
          -(prhoVal ^ 2 - seedDiscRRaw sig psVal That) +
          (Z2 ^ 2 - That ^ 2) -
          (3 / 2 : ℝ) * (sZ * Z2 - psVal * That) := by
        dsimp only [RZ, seedDiscRRaw]; ring
      rw [hid]
      have t1 := abs_sub (-(prhoVal ^ 2 - seedDiscRRaw sig psVal That) + (Z2 ^ 2 - That ^ 2))
        ((3 / 2 : ℝ) * (sZ * Z2 - psVal * That))
      have t2 := abs_add_le (-(prhoVal ^ 2 - seedDiscRRaw sig psVal That)) (Z2 ^ 2 - That ^ 2)
      rw [abs_neg] at t2
      dsimp only [dRPrho2B]; push_cast; rw [add_div, add_div]; linarith
    have hprho_lo := polyLoB_div_seedB_le_eval hu seg.prho
    have hprho_ge_tube : (seg.rhoTubeB : ℝ) / (seedB : ℝ) ≤ prhoVal := by
      have hrt_sq' : ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 ≤ ((rhoHatLbB : ℝ) / (seedB : ℝ)) ^ 2 := by
        rwa [sq ((rhoHatLbB : ℝ) / (seedB : ℝ))]
      have hlb_nn : 0 ≤ (rhoHatLbB : ℝ) / (seedB : ℝ) := by
        have h1 : 0 < rhoHatLbB := lt_trans (by decide : (0 : Int) < seedB / 8) hrhoLb_cert
        exact div_nonneg (Int.cast_nonneg (le_of_lt h1)) (le_of_lt hBR)
      have hle_lb : (seg.rhoTubeB : ℝ) / (seedB : ℝ) ≤ (rhoHatLbB : ℝ) / (seedB : ℝ) := by
        have := sq_le_sq.mp hrt_sq'
        rwa [abs_of_nonneg (by linarith), abs_of_nonneg hlb_nn] at this
      have hlb_eq : (rhoHatLbB : ℝ) / (seedB : ℝ) =
          ((polyLoB 1 1 seg.prho : Int) : ℝ) / (seedB : ℝ) - 4 * ((drhNumB : ℝ) / (seedB : ℝ)) := by
        dsimp only [rhoHatLbB]; push_cast; ring
      linarith
    have hsum_ge : ((2 * seg.rhoTubeB : Int) : ℝ) / (seedB : ℝ) ≤ rhoZ + prhoVal := by
      push_cast; rw [mul_div_assoc]; linarith
    have hsum_pos : (0 : ℝ) < ((2 * seg.rhoTubeB : Int) : ℝ) / (seedB : ℝ) :=
      div_pos (Int.cast_pos.mpr (mul_pos (by decide) hrhoTube_posI)) hBR
    have hsum_r_pos : 0 < rhoZ + prhoVal := lt_of_lt_of_le hsum_pos hsum_ge
    have hfac : (rhoZ + prhoVal) * (rhoZ - prhoVal) = RZ - prhoVal ^ 2 := by
      have : rhoZ ^ 2 = RZ := Real.sq_sqrt (le_of_lt hRZ_pos)
      nlinarith
    have habs : (rhoZ + prhoVal) * |rhoZ - prhoVal| ≤ (dRPrho2B : ℝ) / (seedB : ℝ) := by
      calc (rhoZ + prhoVal) * |rhoZ - prhoVal|
          = |rhoZ + prhoVal| * |rhoZ - prhoVal| := by rw [abs_of_pos hsum_r_pos]
        _ = |(rhoZ + prhoVal) * (rhoZ - prhoVal)| := (abs_mul _ _).symm
        _ = |RZ - prhoVal ^ 2| := by rw [hfac]
        _ ≤ _ := hRZ_prho2
    have hdiv : |rhoZ - prhoVal| ≤
        ((dRPrho2B : ℝ) / (seedB : ℝ)) / (((2 * seg.rhoTubeB : Int) : ℝ) / (seedB : ℝ)) := by
      rw [le_div_iff₀ hsum_pos]
      have := mul_le_mul_of_nonneg_right hsum_ge (abs_nonneg (rhoZ - prhoVal))
      linarith
    exact hdiv.trans (divHi_ge dRPrho2B (2 * seg.rhoTubeB) (mul_pos (by decide) hrhoTube_posI))
  set riDiffB : Int := polyHiB 2 1 (polySub (polyMul seg.prho seg.prhoInv) [seedS ^ 2])
  set driB : Int := divHi (riDiffB + mulHi seg.riMaxBCert drhoB) seg.rhoTubeB
  have hdri : |rhoZ⁻¹ - prhoInvVal| ≤ (driB : ℝ) / (seedB : ℝ) := by
    have hri_poly : |prhoVal * prhoInvVal - 1| ≤ (riDiffB : ℝ) / (seedB : ℝ) := by
      have hid : prhoVal * prhoInvVal - 1 =
          evalIntPoly (polySub (polyMul seg.prho seg.prhoInv) [seedS ^ 2]) u /
            (((seedS : ℝ) ^ 2) * ((1 : Int) : ℝ)) := by
        simp only [evalIntPoly_polySub, evalIntPoly_polyMul, evalIntPoly, mul_zero, add_zero]
        dsimp only [prhoVal, prhoInvVal]; push_cast; field_simp [ne_of_gt hSR]
      rw [hid, abs_div, abs_of_pos (mul_pos (pow_pos hSR 2) (by norm_num))]
      exact abs_evalIntPoly_le_polyHiB hu 2 1 (by decide) _
    have hprod_err : |prhoInvVal * (rhoZ - prhoVal)| ≤
        ((mulHi seg.riMaxBCert drhoB : Int) : ℝ) / (seedB : ℝ) := by
      rw [abs_mul]
      exact (mul_le_mul hriMax hdrho (abs_nonneg _) (le_trans (abs_nonneg _) hriMax)).trans (mulHi_ge _ _)
    have hnum_err : |1 - rhoZ * prhoInvVal| ≤
        (((riDiffB + mulHi seg.riMaxBCert drhoB : Int)) : ℝ) / (seedB : ℝ) := by
      have hrew : 1 - rhoZ * prhoInvVal = -(prhoVal * prhoInvVal - 1) - prhoInvVal * (rhoZ - prhoVal) := by ring
      rw [hrew]
      have t1 := abs_sub (-(prhoVal * prhoInvVal - 1)) (prhoInvVal * (rhoZ - prhoVal))
      rw [abs_neg] at t1
      push_cast; rw [add_div]; linarith
    have hrhoZ_pos : 0 < rhoZ := lt_of_lt_of_le (by linarith) hrhoZ_ge
    have hfac : rhoZ * (rhoZ⁻¹ - prhoInvVal) = 1 - rhoZ * prhoInvVal := by
      field_simp [ne_of_gt hrhoZ_pos]
    have habs : rhoZ * |rhoZ⁻¹ - prhoInvVal| ≤
        (((riDiffB + mulHi seg.riMaxBCert drhoB : Int)) : ℝ) / (seedB : ℝ) := by
      calc rhoZ * |rhoZ⁻¹ - prhoInvVal|
          = |rhoZ * (rhoZ⁻¹ - prhoInvVal)| := by rw [abs_mul, abs_of_pos hrhoZ_pos]
        _ = |1 - rhoZ * prhoInvVal| := by rw [hfac]
        _ ≤ _ := hnum_err
    have hrt_pos : (0 : ℝ) < (seg.rhoTubeB : ℝ) / (seedB : ℝ) := by linarith
    have hdiv : |rhoZ⁻¹ - prhoInvVal| ≤
        ((((riDiffB + mulHi seg.riMaxBCert drhoB : Int)) : ℝ) / (seedB : ℝ)) /
          ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) := by
      rw [le_div_iff₀ hrt_pos]
      have := mul_le_mul_of_nonneg_right hrhoZ_ge (abs_nonneg (rhoZ⁻¹ - prhoInvVal))
      linarith
    exact hdiv.trans (divHi_ge (riDiffB + mulHi seg.riMaxBCert drhoB) seg.rhoTubeB hrhoTube_posI)
  exact ⟨hdrho, hdri⟩

/-- Helper bounding box membership, `s(Z) - ps(u)`, `s(Z)^3 - ps3(u)`, and `R(Z)` on the tube. -/
private lemma tube_box_and_s_bounds_of_seg
    {seg : SeedSeg} {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (hrCap_pos : 0 < seg.rCapB)
    (hwTube : edivHi (9 * seedB) 16 ≤ polyLoB 1 1 seg.pW - 8 * seg.rCapB ∧
      polyHiB 1 1 seg.pW + 8 * seg.rCapB ≤ 8 * seedB)
    (hpiTube : edivHi seedB 5 ≤ polyLoB 1 1 seg.pPi - seg.rCapB ∧
      seg.pPiHiBCert + seg.rCapB ≤ 3 * seedB)
    (htTube : edivHi seedB 25 ≤ polyLoB 1 1 seg.pT - edivHi seg.rCapB 2 ∧
      seg.pTHiBCert + edivHi seg.rCapB 2 ≤ edivLo (11 * seedB) 10)
    (hwSqrt : (3 * seedB) / 4 ≤ seg.wSqrtB ∧
      mulHi seg.wSqrtB seg.wSqrtB ≤ polyLoB 1 1 seg.pW - 8 * seg.rCapB)
    (hPiMax : |evalIntPoly seg.pPi u / (seedS : ℝ)| ≤ (seg.pPiHiBCert : ℝ) / (seedB : ℝ))
    (hTMax : |evalIntPoly seg.pT u / (seedS : ℝ)| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ))
    (herrS : |(Real.sqrt (evalIntPoly seg.pW u / (seedS : ℝ)))⁻¹ -
      evalIntPoly seg.ps u / (seedS : ℝ)| ≤ (seg.errSBCert : ℝ) / (seedB : ℝ))
    (herrS3 : |((Real.sqrt (evalIntPoly seg.pW u / (seedS : ℝ)))⁻¹) ^ 3 -
      evalIntPoly seg.ps3 u / (seedS : ℝ)| ≤ (seg.errS3BCert : ℝ) / (seedB : ℝ))
    {rhoHatLbB : Int}
    (hRhat_ge : ((rhoHatLbB : ℝ) / (seedB : ℝ)) ^ 2 ≤
      seedDiscRRaw ((seg.sig16 : ℝ) / 16)
        ((Real.sqrt (evalIntPoly seg.pW u / (seedS : ℝ)))⁻¹)
        (evalIntPoly seg.pT u / (seedS : ℝ)))
    (hrhoTube_cert :
      let sTubeB : Int := divHi seedB seg.wSqrtB
      let sTube3B : Int := mulHi sTubeB (mulHi sTubeB sTubeB)
      let dsMoveB : Int := edivHi (mulHi sTube3B (8 * seg.rCapB)) 2
      let dTB : Int := edivHi seg.rCapB 2
      let dT2B : Int := (pmulInt seg.pTHiBCert dTB seg.pTHiBCert dTB).2
      let rMoveB : Int :=
        dT2B + edivHi (3 * (mulHi seg.pTHiBCert dsMoveB + mulHi sTubeB dTB)) 2
      seedB / 8 ≤ seg.rhoTubeB ∧
      mulHi seg.rhoTubeB seg.rhoTubeB ≤ edivLo (rhoHatLbB * rhoHatLbB) seedB - rMoveB)
    (Z : Vec3)
    (hdW : |Z 0 - evalIntPoly seg.pW u / (seedS : ℝ)| ≤ ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ))
    (hdPi : |Z 1 - evalIntPoly seg.pPi u / (seedS : ℝ)| ≤ (seg.rCapB : ℝ) / (seedB : ℝ))
    (hdT : |Z 2 - evalIntPoly seg.pT u / (seedS : ℝ)| ≤ ((edivHi seg.rCapB 2 : Int) : ℝ) / (seedB : ℝ)) :
    let sig : ℝ := (seg.sig16 : ℝ) / 16
    let sTubeB : Int := divHi seedB seg.wSqrtB
    let sTube3B : Int := mulHi sTubeB (mulHi sTubeB sTubeB)
    let dsMoveB : Int := edivHi (mulHi sTube3B (8 * seg.rCapB)) 2
    let dsB : Int := seg.errSBCert + dsMoveB
    let ds3B : Int := seg.errS3BCert + 3 * mulHi (mulHi sTubeB sTubeB) dsMoveB
    let dTB : Int := edivHi seg.rCapB 2
    let dT2B : Int := (pmulInt seg.pTHiBCert dTB seg.pTHiBCert dTB).2
    (1 / 2 : ℝ) ≤ Z 0 ∧ Z 0 ≤ 8 ∧
    (1 / 5 : ℝ) ≤ Z 1 ∧ Z 1 ≤ 3 ∧
    (1 / 25 : ℝ) ≤ Z 2 ∧ Z 2 ≤ 11 / 10 ∧
    0 < Z 0 ∧
    (1 / 64 : ℝ) ≤ seedDiscRRaw sig ((Real.sqrt (Z 0))⁻¹) (Z 2) ∧
    0 < seedDiscRRaw sig ((Real.sqrt (Z 0))⁻¹) (Z 2) ∧
    |(Real.sqrt (Z 0))⁻¹ - evalIntPoly seg.ps u / (seedS : ℝ)| ≤ (dsB : ℝ) / (seedB : ℝ) ∧
    |((Real.sqrt (Z 0))⁻¹) ^ 3 - evalIntPoly seg.ps3 u / (seedS : ℝ)| ≤ (ds3B : ℝ) / (seedB : ℝ) ∧
    0 < seg.rhoTubeB ∧
    (1 / 8 : ℝ) ≤ (seg.rhoTubeB : ℝ) / (seedB : ℝ) ∧
    (seg.rhoTubeB : ℝ) / (seedB : ℝ) ≤
      Real.sqrt (seedDiscRRaw sig ((Real.sqrt (Z 0))⁻¹) (Z 2)) ∧
    ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 ≤
      ((rhoHatLbB : ℝ) / (seedB : ℝ)) * ((rhoHatLbB : ℝ) / (seedB : ℝ)) ∧
    |(Z 2) ^ 2 - (evalIntPoly seg.pT u / (seedS : ℝ)) ^ 2| ≤ (dT2B : ℝ) / (seedB : ℝ) := by
  dsimp only at hrhoTube_cert ⊢
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hB : (0 : Int) < seedB := by decide
  set sig : ℝ := (seg.sig16 : ℝ) / 16
  set What : ℝ := evalIntPoly seg.pW u / (seedS : ℝ)
  set Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
  set That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
  set psVal : ℝ := evalIntPoly seg.ps u / (seedS : ℝ)
  set ps3Val : ℝ := evalIntPoly seg.ps3 u / (seedS : ℝ)
  set sHat : ℝ := (Real.sqrt What)⁻¹
  set dTB : Int := edivHi seg.rCapB 2
  set sTubeB : Int := divHi seedB seg.wSqrtB
  set sTube3B : Int := mulHi sTubeB (mulHi sTubeB sTubeB)
  set dsMoveB : Int := edivHi (mulHi sTube3B (8 * seg.rCapB)) 2
  set dsB : Int := seg.errSBCert + dsMoveB
  set ds3B : Int := seg.errS3BCert + 3 * mulHi (mulHi sTubeB sTubeB) dsMoveB
  have hpW_lo := polyLoB_div_seedB_le_eval hu seg.pW
  have hpW_hi := (le_abs_self What).trans (abs_evalIntPoly_div_seedS_le hu (le_refl (polyHiB 1 1 seg.pW)))
  have hpPi_lo := polyLoB_div_seedB_le_eval hu seg.pPi
  have hpT_lo := polyLoB_div_seedB_le_eval hu seg.pT
  have hwTubeLo_ge : (9 / 16 : ℝ) ≤ (((polyLoB 1 1 seg.pW - 8 * seg.rCapB : Int)) : ℝ) / (seedB : ℝ) := by
    have h1 : (9 / 16 : ℝ) ≤ ((edivHi (9 * seedB) 16 : Int) : ℝ) / (seedB : ℝ) := by
      norm_num [edivHi, seedB]
    exact h1.trans (int_div_seedB_le hwTube.1)
  have hWhat_ge_tube : (((polyLoB 1 1 seg.pW - 8 * seg.rCapB : Int)) : ℝ) / (seedB : ℝ) ≤ What := by
    have hrCapR_pos : (0 : ℝ) < (seg.rCapB : ℝ) / (seedB : ℝ) :=
      div_pos (Int.cast_pos.mpr hrCap_pos) hBR
    have : (((polyLoB 1 1 seg.pW - 8 * seg.rCapB : Int)) : ℝ) / (seedB : ℝ) =
        ((polyLoB 1 1 seg.pW : Int) : ℝ) / (seedB : ℝ) - 8 * ((seg.rCapB : ℝ) / (seedB : ℝ)) := by
      push_cast; ring
    linarith
  have hZ0_lo_tube : (((polyLoB 1 1 seg.pW - 8 * seg.rCapB : Int)) : ℝ) / (seedB : ℝ) ≤ Z 0 := by
    have h1 := (abs_le.mp hdW).1
    have h2 : (((polyLoB 1 1 seg.pW - 8 * seg.rCapB : Int)) : ℝ) / (seedB : ℝ) =
        ((polyLoB 1 1 seg.pW : Int) : ℝ) / (seedB : ℝ) - ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ) := by
      push_cast; ring
    linarith
  have hZ0_916 : (9 / 16 : ℝ) ≤ Z 0 := hwTubeLo_ge.trans hZ0_lo_tube
  have hZ0_half : (1 / 2 : ℝ) ≤ Z 0 := by linarith
  have hZ0_pos : 0 < Z 0 := by linarith
  have hZ0_hi : Z 0 ≤ 8 := by
    have h1 := (abs_le.mp hdW).2
    have h2 := int_div_seedB_le hwTube.2
    have h3 : (((polyHiB 1 1 seg.pW + 8 * seg.rCapB : Int)) : ℝ) / (seedB : ℝ) =
        ((polyHiB 1 1 seg.pW : Int) : ℝ) / (seedB : ℝ) + ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ) := by
      push_cast; ring
    have h4 : ((8 * seedB : Int) : ℝ) / (seedB : ℝ) = 8 := by norm_num [seedB]
    rw [h3, h4] at h2; linarith
  have hZ1_lo : (1 / 5 : ℝ) ≤ Z 1 := by
    have h1 := (abs_le.mp hdPi).1
    have h2 := int_div_seedB_le hpiTube.1
    have h3 : (1 / 5 : ℝ) ≤ ((edivHi seedB 5 : Int) : ℝ) / (seedB : ℝ) := by
      norm_num [edivHi, seedB]
    push_cast at h2; rw [sub_div] at h2; linarith
  have hZ1_hi : Z 1 ≤ 3 := by
    have h1 := (abs_le.mp hdPi).2
    have h2 := int_div_seedB_le hpiTube.2
    have h3 : ((3 * seedB : Int) : ℝ) / (seedB : ℝ) = 3 := by norm_num [seedB]
    rw [h3] at h2; push_cast at h2; rw [add_div] at h2
    have hPi_le := (le_abs_self Pihat).trans hPiMax
    linarith
  have hZ2_lo : (1 / 25 : ℝ) ≤ Z 2 := by
    have h1 := (abs_le.mp hdT).1
    have h2 := int_div_seedB_le htTube.1
    have h3 : (1 / 25 : ℝ) ≤ ((edivHi seedB 25 : Int) : ℝ) / (seedB : ℝ) := by
      norm_num [edivHi, seedB]
    change ((edivHi seedB 25 : Int) : ℝ) / (seedB : ℝ) ≤
      ((polyLoB 1 1 seg.pT - dTB : Int) : ℝ) / (seedB : ℝ) at h2
    push_cast at h2; rw [sub_div] at h2; linarith
  have hZ2_hi : Z 2 ≤ (11 / 10 : ℝ) := by
    have h1 := (abs_le.mp hdT).2
    have h2 := int_div_seedB_le htTube.2
    have h3 : ((edivLo (11 * seedB) 10 : Int) : ℝ) / (seedB : ℝ) ≤ (11 / 10 : ℝ) := by
      norm_num [edivLo, seedB]
    change ((seg.pTHiBCert + dTB : Int) : ℝ) / (seedB : ℝ) ≤
      ((edivLo (11 * seedB) 10 : Int) : ℝ) / (seedB : ℝ) at h2
    push_cast at h2; rw [add_div] at h2
    have hT_le := (le_abs_self That).trans hTMax
    linarith
  have hwSqrt_posI : 0 < seg.wSqrtB := lt_of_lt_of_le (by decide : (0 : Int) < (3 * seedB) / 4) hwSqrt.1
  have hwSqrt_pos : (0 : ℝ) < (seg.wSqrtB : ℝ) / (seedB : ℝ) := div_pos (Int.cast_pos.mpr hwSqrt_posI) hBR
  have hwSqrt_sq_le : ((seg.wSqrtB : ℝ) / (seedB : ℝ)) ^ 2 ≤
      (((polyLoB 1 1 seg.pW - 8 * seg.rCapB : Int)) : ℝ) / (seedB : ℝ) := by
    rw [sq]; exact (mulHi_ge seg.wSqrtB seg.wSqrtB).trans (int_div_seedB_le hwSqrt.2)
  have hsTube_ge : ((seg.wSqrtB : ℝ) / (seedB : ℝ))⁻¹ ≤ (sTubeB : ℝ) / (seedB : ℝ) := by
    have heq : ((seg.wSqrtB : ℝ) / (seedB : ℝ))⁻¹ =
        ((seedB : ℝ) / (seedB : ℝ)) / ((seg.wSqrtB : ℝ) / (seedB : ℝ)) := by
      rw [div_self (ne_of_gt hBR), one_div]
    rw [heq]; exact divHi_ge seedB seg.wSqrtB hwSqrt_posI
  obtain ⟨hsZ_tube, hsHat_tube, hds_move_raw⟩ := tube_inv_sqrt_move_bound hwSqrt_pos
    (hwSqrt_sq_le.trans hZ0_lo_tube) (hwSqrt_sq_le.trans hWhat_ge_tube) hsTube_ge hdW
  set sZ : ℝ := (Real.sqrt (Z 0))⁻¹
  have hsZ_pos : 0 < sZ := inv_pos.mpr (Real.sqrt_pos.mpr hZ0_pos)
  have hsHat_pos : 0 < sHat := inv_pos.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (hwTubeLo_ge.trans hWhat_ge_tube)))
  have hds_move : |sZ - sHat| ≤ (dsMoveB : ℝ) / (seedB : ℝ) := by
    have hsTube_nn : (0 : ℝ) ≤ (sTubeB : ℝ) / (seedB : ℝ) := le_trans (le_of_lt hsZ_pos) hsZ_tube
    have hs3 : ((sTubeB : ℝ) / (seedB : ℝ)) ^ 3 ≤ (sTube3B : ℝ) / (seedB : ℝ) := by
      have h2 : ((sTubeB : ℝ) / (seedB : ℝ)) ^ 2 ≤ ((mulHi sTubeB sTubeB : Int) : ℝ) / (seedB : ℝ) := by
        rw [sq]; exact mulHi_ge _ _
      calc ((sTubeB : ℝ) / (seedB : ℝ)) ^ 3
          = ((sTubeB : ℝ) / (seedB : ℝ)) * ((sTubeB : ℝ) / (seedB : ℝ)) ^ 2 := by ring
        _ ≤ ((sTubeB : ℝ) / (seedB : ℝ)) * (((mulHi sTubeB sTubeB : Int) : ℝ) / (seedB : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 hsTube_nn
        _ ≤ (sTube3B : ℝ) / (seedB : ℝ) := mulHi_ge _ _
    have hm : ((sTubeB : ℝ) / (seedB : ℝ)) ^ 3 * (((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ)) ≤
        ((mulHi sTube3B (8 * seg.rCapB) : Int) : ℝ) / (seedB : ℝ) :=
      (mul_le_mul_of_nonneg_right hs3 (le_of_lt (div_pos (Int.cast_pos.mpr (mul_pos (by decide) hrCap_pos)) hBR))).trans
        (mulHi_ge _ _)
    have hnn_prod : 0 ≤ ((sTubeB : ℝ) / (seedB : ℝ)) ^ 3 * (((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ)) :=
      mul_nonneg (pow_nonneg hsTube_nn 3) (le_of_lt (div_pos (Int.cast_pos.mpr (mul_pos (by decide) hrCap_pos)) hBR))
    have hhalf := inv_scale_seedB_edivHi (d := 2) (by decide)
      (a := ((sTubeB : ℝ) / (seedB : ℝ)) ^ 3 * (((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ)))
      (by rw [abs_of_nonneg hnn_prod]; exact hm)
    rw [abs_of_nonneg (mul_nonneg (by norm_num) hnn_prod)] at hhalf
    calc |sZ - sHat| ≤ (1 / 2 : ℝ) * (((sTubeB : ℝ) / (seedB : ℝ)) ^ 3 *
            (((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ))) := by linarith
      _ ≤ (dsMoveB : ℝ) / (seedB : ℝ) := hhalf
  have hds : |sZ - psVal| ≤ (dsB : ℝ) / (seedB : ℝ) := by
    have htri : |sZ - psVal| ≤ |sHat - psVal| + |sZ - sHat| := by
      calc |sZ - psVal| = |(sHat - psVal) + (sZ - sHat)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    dsimp only [dsB]; push_cast; rw [add_div]; linarith
  have hds3 : |sZ ^ 3 - ps3Val| ≤ (ds3B : ℝ) / (seedB : ℝ) := by
    have hsZ_abs : |sZ| ≤ (sTubeB : ℝ) / (seedB : ℝ) := by rw [abs_of_pos hsZ_pos]; exact hsZ_tube
    have hsHat_abs : |sHat| ≤ (sTubeB : ℝ) / (seedB : ℝ) := by rw [abs_of_pos hsHat_pos]; exact hsHat_tube
    have hcube := cube_diff_seedB_bound hsZ_abs hsHat_abs hds_move
    have htri : |sZ ^ 3 - ps3Val| ≤ |sHat ^ 3 - ps3Val| + |sZ ^ 3 - sHat ^ 3| := by
      calc |sZ ^ 3 - ps3Val| = |(sHat ^ 3 - ps3Val) + (sZ ^ 3 - sHat ^ 3)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    dsimp only [ds3B]; push_cast at hcube ⊢; simp only [add_div, mul_div_assoc] at hcube ⊢; linarith
  set RZ : ℝ := seedDiscRRaw sig sZ (Z 2)
  set dT2B : Int := (pmulInt seg.pTHiBCert dTB seg.pTHiBCert dTB).2
  set rMoveB : Int := dT2B + edivHi (3 * (mulHi seg.pTHiBCert dsMoveB + mulHi sTubeB dTB)) 2
  have hT2_pm := pmulInt_spec hTMax hdT hTMax hdT
  have hZ2_sq_diff : |(Z 2) ^ 2 - That ^ 2| ≤ (dT2B : ℝ) / (seedB : ℝ) := by rw [sq, sq]; exact hT2_pm.2
  have hR_move : |RZ - seedDiscRRaw sig sHat That| ≤ (rMoveB : ℝ) / (seedB : ℝ) := by
    have hid : RZ - seedDiscRRaw sig sHat That =
        ((Z 2) ^ 2 - That ^ 2) - (3 / 2 : ℝ) * (That * (sZ - sHat) + sZ * (Z 2 - That)) := by
      dsimp only [RZ, seedDiscRRaw]; ring
    rw [hid]
    have hp1 : |That * (sZ - sHat)| ≤ ((mulHi seg.pTHiBCert dsMoveB : Int) : ℝ) / (seedB : ℝ) := by
      rw [abs_mul]
      exact (mul_le_mul hTMax hds_move (abs_nonneg _) (le_trans (abs_nonneg _) hTMax)).trans (mulHi_ge _ _)
    have hp2 : |sZ * (Z 2 - That)| ≤ ((mulHi sTubeB dTB : Int) : ℝ) / (seedB : ℝ) := by
      rw [abs_mul, abs_of_pos hsZ_pos]
      exact (mul_le_mul hsZ_tube hdT (abs_nonneg _) (le_trans (le_of_lt hsZ_pos) hsZ_tube)).trans (mulHi_ge _ _)
    have hsum12 : |That * (sZ - sHat) + sZ * (Z 2 - That)| ≤
        (((mulHi seg.pTHiBCert dsMoveB + mulHi sTubeB dTB : Int)) : ℝ) / (seedB : ℝ) := by
      have := abs_add_le (That * (sZ - sHat)) (sZ * (Z 2 - That))
      push_cast; rw [add_div]; linarith
    have h32 := three_halves_seedB_edivHi hsum12
    have htri := abs_sub ((Z 2) ^ 2 - That ^ 2) ((3 / 2 : ℝ) * (That * (sZ - sHat) + sZ * (Z 2 - That)))
    dsimp only [rMoveB]; push_cast; rw [add_div]; linarith
  have hlo_sq : ((edivLo (rhoHatLbB * rhoHatLbB) seedB : Int) : ℝ) / (seedB : ℝ) ≤
      ((rhoHatLbB : ℝ) / (seedB : ℝ)) ^ 2 := by
    have h1 := div_le_div_of_nonneg_right (edivLo_le_div (rhoHatLbB * rhoHatLbB) seedB hB) (le_of_lt hBR)
    have h2 : (((rhoHatLbB * rhoHatLbB : Int) : ℝ) / (seedB : ℝ)) / (seedB : ℝ) =
        ((rhoHatLbB : ℝ) / (seedB : ℝ)) ^ 2 := by push_cast; ring
    rwa [h2] at h1
  have hcert_le := int_div_seedB_le hrhoTube_cert.2
  change ((mulHi seg.rhoTubeB seg.rhoTubeB : Int) : ℝ) / (seedB : ℝ) ≤
    (((edivLo (rhoHatLbB * rhoHatLbB) seedB - rMoveB : Int)) : ℝ) / (seedB : ℝ) at hcert_le
  push_cast at hcert_le; rw [sub_div] at hcert_le
  have hrt_mul : ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 ≤
      ((mulHi seg.rhoTubeB seg.rhoTubeB : Int) : ℝ) / (seedB : ℝ) := by
    rw [sq]; exact mulHi_ge _ _
  have hRZ_ge_rhoTubeSq : ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 ≤ RZ := by
    have hm_abs := (abs_le.mp hR_move).1
    linarith
  have hrhoTube_ge_18 : (1 / 8 : ℝ) ≤ (seg.rhoTubeB : ℝ) / (seedB : ℝ) := by
    have hb8 : ((seedB / 8 : Int) : ℝ) / (seedB : ℝ) = (1 / 8 : ℝ) := by norm_num [seedB]
    rw [← hb8]; exact int_div_seedB_le hrhoTube_cert.1
  have hrhoTube_posI : 0 < seg.rhoTubeB :=
    lt_of_lt_of_le (by decide : (0 : Int) < seedB / 8) hrhoTube_cert.1
  have hRZ_164 : (1 / 64 : ℝ) ≤ RZ := by
    have hsq18 : (1 / 64 : ℝ) ≤ ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 := by
      calc (1 / 64 : ℝ) = (1 / 8 : ℝ) ^ 2 := by norm_num
        _ ≤ ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by norm_num) hrhoTube_ge_18 2
    exact hsq18.trans hRZ_ge_rhoTubeSq
  have hRZ_pos : 0 < RZ := lt_of_lt_of_le (by norm_num) hRZ_164
  have hrhoZ_ge : (seg.rhoTubeB : ℝ) / (seedB : ℝ) ≤ Real.sqrt RZ := by
    rw [← Real.sqrt_sq (le_trans (by norm_num) hrhoTube_ge_18)]
    exact Real.sqrt_le_sqrt hRZ_ge_rhoTubeSq
  have hrt_sq_mul : ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2 ≤
      ((rhoHatLbB : ℝ) / (seedB : ℝ)) * ((rhoHatLbB : ℝ) / (seedB : ℝ)) := by
    have hrMove_nn : (0 : ℝ) ≤ (rMoveB : ℝ) / (seedB : ℝ) := le_trans (abs_nonneg _) hR_move
    rw [← sq ((rhoHatLbB : ℝ) / (seedB : ℝ))]
    calc ((seg.rhoTubeB : ℝ) / (seedB : ℝ)) ^ 2
        ≤ ((mulHi seg.rhoTubeB seg.rhoTubeB : Int) : ℝ) / (seedB : ℝ) := hrt_mul
      _ ≤ ((edivLo (rhoHatLbB * rhoHatLbB) seedB : Int) : ℝ) / (seedB : ℝ) -
            (rMoveB : ℝ) / (seedB : ℝ) := hcert_le
      _ ≤ ((edivLo (rhoHatLbB * rhoHatLbB) seedB : Int) : ℝ) / (seedB : ℝ) := sub_le_self _ hrMove_nn
      _ ≤ ((rhoHatLbB : ℝ) / (seedB : ℝ)) ^ 2 := hlo_sq
  exact ⟨hZ0_half, hZ0_hi, hZ1_lo, hZ1_hi, hZ2_lo, hZ2_hi, hZ0_pos, hRZ_164, hRZ_pos,
    hds, hds3, hrhoTube_posI, hrhoTube_ge_18, hrhoZ_ge, hrt_sq_mul, hZ2_sq_diff⟩

/-- Tube-point bounds around `Yhat(u)` for a certified segment `seg` at any `u ∈ [-1, 1]`. -/
private lemma tube_point_bounds_of_seg
    {seg : SeedSeg} {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1)
    (hrCap_pos : 0 < seg.rCapB)
    (hpPiHi : polyHiB 1 1 seg.pPi ≤ seg.pPiHiBCert)
    (hpTHi : polyHiB 1 1 seg.pT ≤ seg.pTHiBCert)
    (hwTube : edivHi (9 * seedB) 16 ≤ polyLoB 1 1 seg.pW - 8 * seg.rCapB ∧
      polyHiB 1 1 seg.pW + 8 * seg.rCapB ≤ 8 * seedB)
    (hpiTube : edivHi seedB 5 ≤ polyLoB 1 1 seg.pPi - seg.rCapB ∧
      seg.pPiHiBCert + seg.rCapB ≤ 3 * seedB)
    (htTube : edivHi seedB 25 ≤ polyLoB 1 1 seg.pT - edivHi seg.rCapB 2 ∧
      seg.pTHiBCert + edivHi seg.rCapB 2 ≤ edivLo (11 * seedB) 10)
    (hwSqrt : (3 * seedB) / 4 ≤ seg.wSqrtB ∧
      mulHi seg.wSqrtB seg.wSqrtB ≤ polyLoB 1 1 seg.pW - 8 * seg.rCapB)
    (hpsPos : polyPos seg.ps = true)
    (hps2 : seg.ps2Cert = polyMul seg.ps seg.ps)
    (hpspT : seg.pspTCert = polyMul seg.ps seg.pT)
    (hpT2 : seg.pT2Cert = polyMul seg.pT seg.pT)
    (herrS_cert :
      edivHi (4 * polyHiB 3 1 (polySub (polyMul seg.pW seg.ps2Cert) [seedS ^ 3])) 3 ≤ seg.errSBCert ∧
      polyHiB 1 1 seg.ps ≤ seg.sHatBCert)
    (herrS3_cert :
      polyHiB 3 1 (polySub (polyScale (seedS ^ 2) seg.ps3) (polyMul seg.ps seg.ps2Cert)) +
        3 * mulHi (mulHi (seg.sHatBCert + seg.errSBCert) (seg.sHatBCert + seg.errSBCert))
          seg.errSBCert ≤ seg.errS3BCert)
    (hmax_certs :
      polyHiB 1 1 seg.pq ≤ seg.qHatBCert ∧
      polyHiB 1 1 seg.prho ≤ seg.rhoMaxBCert ∧
      polyHiB 1 1 seg.prhoInv ≤ seg.riMaxBCert ∧
      polyHiB 1 1 seg.ps3 ≤ seg.s3MaxBCert)
    (herrRh2_cert :
      polyHiB 2 32
        (polySub (polyScale 32 (polyMul seg.prho seg.prho))
          (polyAdd (polyScale 32 seg.pT2Cert)
            (polySub [(24 - seg.sig16) * (seedS ^ 2)] (polyScale 48 seg.pspTCert)))) ≤
        seg.errRh2BCert)
    (hrhoLb_cert :
      seedB / 8 < polyLoB 1 1 seg.prho -
        4 * (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2))
    (hrhoTube_cert :
      let sTubeB : Int := divHi seedB seg.wSqrtB
      let sTube3B : Int := mulHi sTubeB (mulHi sTubeB sTubeB)
      let dsMoveB : Int := edivHi (mulHi sTube3B (8 * seg.rCapB)) 2
      let dTB : Int := edivHi seg.rCapB 2
      let dT2B : Int := (pmulInt seg.pTHiBCert dTB seg.pTHiBCert dTB).2
      let rMoveB : Int :=
        dT2B + edivHi (3 * (mulHi seg.pTHiBCert dsMoveB + mulHi sTubeB dTB)) 2
      let rhoHatLbB : Int :=
        polyLoB 1 1 seg.prho -
          4 * (seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2)
      seedB / 8 ≤ seg.rhoTubeB ∧
      mulHi seg.rhoTubeB seg.rhoTubeB ≤ edivLo (rhoHatLbB * rhoHatLbB) seedB - rMoveB) :
    let sig : ℝ := (seg.sig16 : ℝ) / 16
    let What : ℝ := evalIntPoly seg.pW u / (seedS : ℝ)
    let Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
    let That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
    let psVal : ℝ := evalIntPoly seg.ps u / (seedS : ℝ)
    let ps3Val : ℝ := evalIntPoly seg.ps3 u / (seedS : ℝ)
    let prhoVal : ℝ := evalIntPoly seg.prho u / (seedS : ℝ)
    let prhoInvVal : ℝ := evalIntPoly seg.prhoInv u / (seedS : ℝ)
    let pqVal : ℝ := evalIntPoly seg.pq u / (seedS : ℝ)
    let drhNumB : Int := seg.errRh2BCert + edivHi (3 * mulHi seg.pTHiBCert seg.errSBCert) 2
    let rhoHatLbB : Int := polyLoB 1 1 seg.prho - 4 * drhNumB
    let sTubeB : Int := divHi seedB seg.wSqrtB
    let sTube3B : Int := mulHi sTubeB (mulHi sTubeB sTubeB)
    let dsMoveB : Int := edivHi (mulHi sTube3B (8 * seg.rCapB)) 2
    let dsB : Int := seg.errSBCert + dsMoveB
    let ds3B : Int := seg.errS3BCert + 3 * mulHi (mulHi sTubeB sTubeB) dsMoveB
    let dTB : Int := edivHi seg.rCapB 2
    let dsTB : Int := (pmulInt seg.sHatBCert dsB seg.pTHiBCert dTB).2
    let dT2B : Int := (pmulInt seg.pTHiBCert dTB seg.pTHiBCert dTB).2
    let dRPrho2B : Int := seg.errRh2BCert + dT2B + edivHi (3 * dsTB) 2
    let drhoB : Int := divHi dRPrho2B (2 * seg.rhoTubeB)
    let riDiffB : Int := polyHiB 2 1 (polySub (polyMul seg.prho seg.prhoInv) [seedS ^ 2])
    let driB : Int := divHi (riDiffB + mulHi seg.riMaxBCert drhoB) seg.rhoTubeB
    (|Pihat| ≤ (seg.pPiHiBCert : ℝ) / (seedB : ℝ) ∧
     |That| ≤ (seg.pTHiBCert : ℝ) / (seedB : ℝ) ∧
     |psVal| ≤ (seg.sHatBCert : ℝ) / (seedB : ℝ) ∧
     |ps3Val| ≤ (seg.s3MaxBCert : ℝ) / (seedB : ℝ) ∧
     |pqVal| ≤ (seg.qHatBCert : ℝ) / (seedB : ℝ) ∧
     |prhoVal| ≤ (seg.rhoMaxBCert : ℝ) / (seedB : ℝ) ∧
     |prhoInvVal| ≤ (seg.riMaxBCert : ℝ) / (seedB : ℝ) ∧
     |(Real.sqrt What)⁻¹ - psVal| ≤ (seg.errSBCert : ℝ) / (seedB : ℝ) ∧
     |Real.sqrt (seedDiscRRaw sig ((Real.sqrt What)⁻¹) That) - prhoVal| ≤
       ((divHi drhNumB rhoHatLbB : Int) : ℝ) / (seedB : ℝ)) ∧
    (∀ Z : Vec3,
      |Z 0 - What| ≤ ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ) →
      |Z 1 - Pihat| ≤ (seg.rCapB : ℝ) / (seedB : ℝ) →
      |Z 2 - That| ≤ (dTB : ℝ) / (seedB : ℝ) →
      (1 / 2 : ℝ) ≤ Z 0 ∧ Z 0 ≤ 8 ∧
      (1 / 5 : ℝ) ≤ Z 1 ∧ Z 1 ≤ 3 ∧
      (1 / 25 : ℝ) ≤ Z 2 ∧ Z 2 ≤ 11 / 10 ∧
      0 < Z 0 ∧
      (1 / 64 : ℝ) ≤ seedDiscRRaw sig ((Real.sqrt (Z 0))⁻¹) (Z 2) ∧
      0 < seedDiscRRaw sig ((Real.sqrt (Z 0))⁻¹) (Z 2) ∧
      |(Real.sqrt (Z 0))⁻¹ - psVal| ≤ (dsB : ℝ) / (seedB : ℝ) ∧
      |((Real.sqrt (Z 0))⁻¹) ^ 3 - ps3Val| ≤ (ds3B : ℝ) / (seedB : ℝ) ∧
      |Real.sqrt (seedDiscRRaw sig ((Real.sqrt (Z 0))⁻¹) (Z 2)) - prhoVal| ≤
        (drhoB : ℝ) / (seedB : ℝ) ∧
      |(Real.sqrt (seedDiscRRaw sig ((Real.sqrt (Z 0))⁻¹) (Z 2)))⁻¹ - prhoInvVal| ≤
        (driB : ℝ) / (seedB : ℝ)) := by
  obtain ⟨hPiMax, hTMax, hsHat, hs3Max, hqHat, hrhoMax, hriMax, herrS, hrhoHat_err,
    herrS3, hrh2_poly, hdrh_nn, hRhat_ge⟩ :=
    center_bounds_of_seg hu hrCap_pos hpPiHi hpTHi hwTube.1 hpsPos hps2 hpspT hpT2
      herrS_cert herrS3_cert hmax_certs herrRh2_cert hrhoLb_cert
  refine ⟨⟨hPiMax, hTMax, hsHat, hs3Max, hqHat, hrhoMax, hriMax, herrS, hrhoHat_err⟩, ?_⟩
  intro Z hdW hdPi hdT
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, hds, hds3,
    hrhoTube_posI, hrhoTube_ge_18, hrhoZ_ge, hrt_sq_mul, hZ2_sq_diff⟩ :=
    tube_box_and_s_bounds_of_seg hu hrCap_pos hwTube hpiTube htTube hwSqrt
      hPiMax hTMax herrS herrS3 hRhat_ge hrhoTube_cert Z hdW hdPi hdT
  obtain ⟨hdrho, hdri⟩ :=
    tube_rho_inv_bounds_of_seg hu hrhoLb_cert hrhoTube_posI hrhoTube_ge_18
      b8 hrhoZ_ge hrt_sq_mul hdrh_nn hrh2_poly hsHat hds hTMax hdT hZ2_sq_diff hriMax
  exact ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, hds, hds3, hdrho, hdri⟩

private lemma unpack_linkSeedSeg {st : SeedState} {seg : SeedSeg}
    (hok : (linkSeedSeg st seg).ok = true) :
    st.ok = true ∧
    seg.tPrevNs = st.tPrevNs ∧
    seg.is16LoIn = st.is16Lo ∧
    seg.is16HiIn = st.is16Hi ∧
    seg.prevW3S = st.w3S ∧
    seg.prevPi3S = st.pi3S ∧
    seg.prevT3S = st.t3S ∧
    seg.rPrevB = st.rB ∧
    linkSeedSeg st seg =
      { ok := true
        tPrevNs := seg.t1Ns
        is16Lo := seg.is16LoOut
        is16Hi := seg.is16HiOut
        w3S := seg.nextW3S
        pi3S := seg.nextPi3S
        t3S := seg.nextT3S
        rB := seg.rNextB } := by
  rcases st with ⟨ok, tP, iL, iH, w3, p3, t3, rB⟩
  unfold linkSeedSeg at hok ⊢
  dsimp only at hok ⊢
  cases ok
  · simp [failedSeedState] at hok
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases hc : seg.tPrevNs = tP ∧ seg.is16LoIn = iL ∧ seg.is16HiIn = iH ∧
        seg.prevW3S = w3 ∧ seg.prevPi3S = p3 ∧ seg.prevT3S = t3 ∧ seg.rPrevB = rB
    · have hcond : (!decide (seg.tPrevNs = tP ∧ seg.is16LoIn = iL ∧ seg.is16HiIn = iH ∧
          seg.prevW3S = w3 ∧ seg.prevPi3S = p3 ∧ seg.prevT3S = t3 ∧ seg.rPrevB = rB)) = false := by
        rw [decide_eq_true hc]; rfl
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
        hc.2.2.2.2.2.2, trivial⟩
    · simp [decide_eq_false hc, failedSeedState] at hok

private lemma jump_start_and_q_bounds
    {st : SeedState} {seg : SeedSeg}
    (hinv : SeedStateInv st)
    (hex : checkSegExtra seg = true)
    (hlink : seg.tPrevNs = st.tPrevNs ∧ seg.is16LoIn = st.is16Lo ∧ seg.is16HiIn = st.is16Hi ∧
      seg.prevW3S = st.w3S ∧ seg.prevPi3S = st.pi3S ∧ seg.prevT3S = st.t3S ∧ seg.rPrevB = st.rB)
    (hjump : (if seg.hasJump then decide (seg.t0Ns = seg.tPrevNs + 1)
              else decide (seg.t0Ns = seg.tPrevNs)) = true)
    (hdt : 0 < seg.t1Ns - seg.t0Ns)
    (hzm_abs :
      let dtNs := seg.t1Ns - seg.t0Ns
      let is16Hi := if seg.hasJump then seg.is16HiIn + 20 else seg.is16HiIn
      |16 * (seg.t0Ns + seg.t1Ns) - (2 * is16Hi + seg.sig16 * dtNs)| ≤ 32 * seedTDen ∧
      |16 * (seg.t0Ns + seg.t1Ns) - (2 * seg.is16LoIn + seg.sig16 * dtNs)| ≤ 32 * seedTDen)
    (hisOut :
      let dtNs := seg.t1Ns - seg.t0Ns
      let is16Hi := if seg.hasJump then seg.is16HiIn + 20 else seg.is16HiIn
      seg.is16LoOut = seg.is16LoIn + seg.sig16 * dtNs ∧
      seg.is16HiOut = is16Hi + seg.sig16 * dtNs)
    (hexp4 :
      let dtNs := seg.t1Ns - seg.t0Ns
      let is16Hi := if seg.hasJump then seg.is16HiIn + 20 else seg.is16HiIn
      exp4SBounds (16 * (seg.t0Ns + seg.t1Ns) - (2 * is16Hi + seg.sig16 * dtNs))
        (16 * (seg.t0Ns + seg.t1Ns) - (2 * seg.is16LoIn + seg.sig16 * dtNs)) =
        (seg.qmSLoCert, seg.qmSHiCert))
    (hqmPos : 0 < seg.qmSLoCert)
    (hanum_abs : |(16 - seg.sig16) * (seg.t1Ns - seg.t0Ns)| ≤ (16 * seedTDen) / 16)
    (hdqCert :
      let dtNs := seg.t1Ns - seg.t0Ns
      let qmSMid := (seg.qmSLoCert + seg.qmSHiCert) / 2
      let qmSRad := seg.qmSHiCert - seg.qmSLoCert
      let aS := edivLo (((16 - seg.sig16) * dtNs) * seedS) (16 * seedTDen)
      let a2S := edivLo (aS * aS) (2 * seedS)
      let a3S := edivLo (a2S * aS) (3 * seedS)
      let a4S := edivLo (a3S * aS) (4 * seedS)
      let pqDiffB := polyHiB 2 1 (polySub (polyScale seedS seg.pq)
        (polyScale qmSMid [seedS, aS, a2S, a3S, a4S]))
      let a5ErrS := edivHi ((|aS| + 1) ^ 5) (100 * (seedS ^ 4)) + 7
      pqDiffB + edivHi (qmSRad * 17 * seedB) (16 * seedS) +
        edivHi (seg.qmSHiCert * a5ErrS * seedB) (seedS * seedS) ≤ seg.dqBCert)
    (hrStartCap :
      let rInB := if seg.hasJump then seg.rPrevB + edivHi (4000 * seedB) seedTDen else seg.rPrevB
      let jumpNum := |eval3SEndpoint seg.pW (-1) - seg.prevW3S| +
        8 * |eval3SEndpoint seg.pPi (-1) - seg.prevPi3S| +
        16 * |eval3SEndpoint seg.pT (-1) - seg.prevT3S|
      rInB + edivHi (jumpNum * seedB) (24 * seedS) + edivHi (4000 * seedB) seedTDen ≤ seg.rCapB)
    (htube_neg1 :
      ∀ Z : Vec3,
        ‖seedDVec (Z - vec3Mk (evalIntPoly seg.pW (-1) / (seedS : ℝ))
                              (evalIntPoly seg.pPi (-1) / (seedS : ℝ))
                              (evalIntPoly seg.pT (-1) / (seedS : ℝ)))‖ ≤
          (seg.rCapB : ℝ) / (seedB : ℝ) →
        (1 / 2 : ℝ) ≤ Z 0 ∧ Z 0 ≤ 8 ∧
        (1 / 5 : ℝ) ≤ Z 1 ∧ Z 1 ≤ 3 ∧
        (1 / 25 : ℝ) ≤ Z 2 ∧ Z 2 ≤ 11 / 10 ∧
        (1 / 64 : ℝ) ≤ seedDiscRRaw ((seg.sig16 : ℝ) / 16) ((Real.sqrt (Z 0))⁻¹) (Z 2)) :
    let t0 : ℝ := (seg.t0Ns : ℝ) / (seedTDen : ℝ)
    let t1 : ℝ := (seg.t1Ns : ℝ) / (seedTDen : ℝ)
    let dt : ℝ := ((seg.t1Ns - seg.t0Ns : Int) : ℝ) / (seedTDen : ℝ)
    let rInB : Int := if seg.hasJump then seg.rPrevB + edivHi (4000 * seedB) seedTDen else seg.rPrevB
    let jumpNum : Int := |eval3SEndpoint seg.pW (-1) - seg.prevW3S| +
      8 * |eval3SEndpoint seg.pPi (-1) - seg.prevPi3S| +
      16 * |eval3SEndpoint seg.pT (-1) - seg.prevT3S|
    let rStartB : Int := rInB + edivHi (jumpNum * seedB) (24 * seedS)
    0 ≤ seg.t0Ns ∧
    0 ≤ rStartB ∧
    (∀ τ ∈ Set.Icc (0 : ℝ) t0, SeedK1 τ (seedY τ)) ∧
    ‖seedDVec (seedY t0 - vec3Mk (evalIntPoly seg.pW (-1) / (seedS : ℝ))
                                 (evalIntPoly seg.pPi (-1) / (seedS : ℝ))
                                 (evalIntPoly seg.pT (-1) / (seedS : ℝ)))‖ ≤
      (rStartB : ℝ) / (seedB : ℝ) ∧
    (seg.is16LoOut : ℝ) / (16 * (seedTDen : ℝ)) ≤ seedIsig t1 ∧
    seedIsig t1 ≤ (seg.is16HiOut : ℝ) / (16 * (seedTDen : ℝ)) ∧
    (∀ t ∈ Set.Icc t0 t1,
      |seedQS1Sq t - evalIntPoly seg.pq ((2 * t - (t0 + t1)) / dt) / (seedS : ℝ)| ≤
        (seg.dqBCert : ℝ) / (seedB : ℝ)) := by
  dsimp only at hzm_abs hisOut hexp4 hdqCert hrStartCap ⊢
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hTDR : (0 : ℝ) < (seedTDen : ℝ) := seedTDen_pos
  rcases hinv with ⟨htPrev_nn, hrB_nn, hK1_prev, hisLo_prev, hisHi_prev, hnorm_prev⟩
  rcases hlink with ⟨htP_eq, hiL_eq, hiH_eq, hw3_eq, hp3_eq, ht3_eq, hrP_eq⟩
  rw [← htP_eq] at htPrev_nn hK1_prev hisLo_prev hisHi_prev hnorm_prev
  rw [← hiL_eq] at hisLo_prev
  rw [← hiH_eq] at hisHi_prev
  rw [← hw3_eq, ← hp3_eq, ← ht3_eq, ← hrP_eq] at hnorm_prev
  rw [← hrP_eq] at hrB_nn
  set tPrev : ℝ := (seg.tPrevNs : ℝ) / (seedTDen : ℝ)
  set t0 : ℝ := (seg.t0Ns : ℝ) / (seedTDen : ℝ)
  set t1 : ℝ := (seg.t1Ns : ℝ) / (seedTDen : ℝ)
  set dtNs : Int := seg.t1Ns - seg.t0Ns
  set dt : ℝ := (dtNs : ℝ) / (seedTDen : ℝ)
  set sig : ℝ := (seg.sig16 : ℝ) / 16
  set Yprev : Vec3 :=
    vec3Mk ((seg.prevW3S : ℝ) / (3 * (seedS : ℝ)))
           ((seg.prevPi3S : ℝ) / (3 * (seedS : ℝ)))
           ((seg.prevT3S : ℝ) / (3 * (seedS : ℝ)))
  set YhatM1 : Vec3 :=
    vec3Mk (evalIntPoly seg.pW (-1) / (seedS : ℝ))
           (evalIntPoly seg.pPi (-1) / (seedS : ℝ))
           (evalIntPoly seg.pT (-1) / (seedS : ℝ))
  set jumpNum : Int := |eval3SEndpoint seg.pW (-1) - seg.prevW3S| +
    8 * |eval3SEndpoint seg.pPi (-1) - seg.prevPi3S| +
    16 * |eval3SEndpoint seg.pT (-1) - seg.prevT3S|
  have hcenter_jump :
      ‖seedDVec (Yprev - YhatM1)‖ ≤
        ((edivHi (jumpNum * seedB) (24 * seedS) : Int) : ℝ) / (seedB : ℝ) := by
    have hl1 := norm_seedDVec_le_l1 (Yprev - YhatM1)
    simp only [Yprev, YhatM1, PiLp.sub_apply, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two] at hl1
    have hw_ep := eval3SEndpoint_spec seg.pW (-1)
    have hpi_ep := eval3SEndpoint_spec seg.pPi (-1)
    have ht_ep := eval3SEndpoint_spec seg.pT (-1)
    simp only [Int.cast_neg, Int.cast_one] at hw_ep hpi_ep ht_ep
    have hw_d : |(seg.prevW3S : ℝ) / (3 * (seedS : ℝ)) - evalIntPoly seg.pW (-1) / (seedS : ℝ)| / 8 =
        (|(eval3SEndpoint seg.pW (-1) - seg.prevW3S : Int)| : ℝ) / (24 * (seedS : ℝ)) := by
      have : (seg.prevW3S : ℝ) / (3 * (seedS : ℝ)) - evalIntPoly seg.pW (-1) / (seedS : ℝ) =
          -(((((eval3SEndpoint seg.pW (-1) : Int) : ℝ) - (seg.prevW3S : ℝ)) / (3 * (seedS : ℝ)))) := by
        rw [hw_ep]; field_simp [ne_of_gt hSR]; ring
      rw [this, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * (seedS : ℝ))]
      push_cast; ring
    have hpi_d : |(seg.prevPi3S : ℝ) / (3 * (seedS : ℝ)) - evalIntPoly seg.pPi (-1) / (seedS : ℝ)| =
        8 * (|(eval3SEndpoint seg.pPi (-1) - seg.prevPi3S : Int)| : ℝ) / (24 * (seedS : ℝ)) := by
      have : (seg.prevPi3S : ℝ) / (3 * (seedS : ℝ)) - evalIntPoly seg.pPi (-1) / (seedS : ℝ) =
          -(((((eval3SEndpoint seg.pPi (-1) : Int) : ℝ) - (seg.prevPi3S : ℝ)) / (3 * (seedS : ℝ)))) := by
        rw [hpi_ep]; field_simp [ne_of_gt hSR]; ring
      rw [this, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * (seedS : ℝ))]
      push_cast; ring
    have ht_d : 2 * |(seg.prevT3S : ℝ) / (3 * (seedS : ℝ)) - evalIntPoly seg.pT (-1) / (seedS : ℝ)| =
        16 * (|(eval3SEndpoint seg.pT (-1) - seg.prevT3S : Int)| : ℝ) / (24 * (seedS : ℝ)) := by
      have : (seg.prevT3S : ℝ) / (3 * (seedS : ℝ)) - evalIntPoly seg.pT (-1) / (seedS : ℝ) =
          -(((((eval3SEndpoint seg.pT (-1) : Int) : ℝ) - (seg.prevT3S : ℝ)) / (3 * (seedS : ℝ)))) := by
        rw [ht_ep]; field_simp [ne_of_gt hSR]; ring
      rw [this, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * (seedS : ℝ))]
      push_cast; ring
    have hsum_eq : (|(eval3SEndpoint seg.pW (-1) - seg.prevW3S : Int)| : ℝ) / (24 * (seedS : ℝ)) +
        8 * (|(eval3SEndpoint seg.pPi (-1) - seg.prevPi3S : Int)| : ℝ) / (24 * (seedS : ℝ)) +
        16 * (|(eval3SEndpoint seg.pT (-1) - seg.prevT3S : Int)| : ℝ) / (24 * (seedS : ℝ)) =
        (((jumpNum * seedB : Int) : ℝ) / ((24 * seedS : Int) : ℝ)) / (seedB : ℝ) := by
      dsimp only [jumpNum]; push_cast; field_simp [ne_of_gt hSR, ne_of_gt hBR]
    have hhi := div_le_div_of_nonneg_right
      (div_le_edivHi (jumpNum * seedB) (24 * seedS) (by decide)) (le_of_lt hBR)
    linarith
  have hplat := seedSigma_on_seg_of_extra hex
  have hex_unp :
      (!seg.hasJump || decide (0 ≤ seg.tPrevNs ∧ seg.t0Ns ≤ 3 * (seedTDen / 4) + 1)) = true ∧
      2 ≤ seg.qmSHiCert - seg.qmSLoCert := by
    unfold checkSegExtra at hex
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hex
    exact ⟨hex.1.1, hex.1.2.1⟩
  set is16Hi : Int := if seg.hasJump then seg.is16HiIn + 20 else seg.is16HiIn
  set rInB : Int := if seg.hasJump then seg.rPrevB + edivHi (4000 * seedB) seedTDen else seg.rPrevB
  set rStartB : Int := rInB + edivHi (jumpNum * seedB) (24 * seedS)
  have ht0_props :
      0 ≤ seg.t0Ns ∧
      0 ≤ rStartB ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) t0, SeedK1 τ (seedY τ)) ∧
      (seg.is16LoIn : ℝ) / (16 * (seedTDen : ℝ)) ≤ seedIsig t0 ∧
      seedIsig t0 ≤ (is16Hi : ℝ) / (16 * (seedTDen : ℝ)) ∧
      ‖seedDVec (seedY t0 - YhatM1)‖ ≤ (rStartB : ℝ) / (seedB : ℝ) := by
    have hj_nn : 0 ≤ edivHi (jumpNum * seedB) (24 * seedS) :=
      edivHi_nonneg (mul_nonneg (by dsimp only [jumpNum]; positivity) (by decide)) (by decide)
    cases hhj : seg.hasJump
    · simp only [hhj, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hjump
      have ht0_eq : t0 = tPrev := by dsimp only [t0, tPrev]; rw [hjump]
      have hisHi_eq : is16Hi = seg.is16HiIn := by dsimp only [is16Hi]; simp [hhj]
      have hrStart_eq : rStartB = seg.rPrevB + edivHi (jumpNum * seedB) (24 * seedS) := by
        dsimp only [rStartB, rInB]; simp [hhj]
      refine ⟨by linarith, by rw [hrStart_eq]; linarith,
        by rw [ht0_eq]; exact hK1_prev, by rw [ht0_eq]; exact hisLo_prev,
        by rw [ht0_eq, hisHi_eq]; exact hisHi_prev, ?_⟩
      rw [ht0_eq, hrStart_eq]
      have hsplit : seedDVec (seedY tPrev - YhatM1) =
          seedDVec (seedY tPrev - Yprev) + seedDVec (Yprev - YhatM1) := by
        rw [← seedDVec_add]; congr 1; abel
      rw [hsplit]
      have htri := norm_add_le (seedDVec (seedY tPrev - Yprev)) (seedDVec (Yprev - YhatM1))
      push_cast; rw [add_div]; linarith
    · simp only [hhj, ↓reduceIte, decide_eq_true_eq] at hjump
      have hjump_ex : 0 ≤ seg.tPrevNs ∧ seg.t0Ns ≤ 3 * (seedTDen / 4) + 1 := by
        have h1 := hex_unp.1
        simp only [hhj, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
        exact h1
      have htPrev_R_nn : 0 ≤ tPrev := div_nonneg (Int.cast_nonneg htPrev_nn) (le_of_lt hTDR)
      have htPrev_le_t0 : tPrev ≤ t0 :=
        div_le_div_of_nonneg_right (Int.cast_le.mpr (by omega : seg.tPrevNs ≤ seg.t0Ns)) (le_of_lt hTDR)
      have ht0_le_45 : t0 ≤ (4 / 5 : ℝ) := by
        dsimp only [t0]
        rw [div_le_iff₀ hTDR]
        have h1 : (seg.t0Ns : ℝ) ≤ ((3 * (seedTDen / 4) + 1 : Int) : ℝ) := Int.cast_le.mpr hjump_ex.2
        norm_num [seedTDen] at h1 ⊢; linarith
      have ht0_sub : t0 - tPrev = 1 / (seedTDen : ℝ) := by
        dsimp only [t0, tPrev]; rw [hjump]; push_cast; field_simp [ne_of_gt hTDR]; ring
      have his_sub := seedIsig_sub_bounds htPrev_le_t0
      have his_lo0 : (seg.is16LoIn : ℝ) / (16 * (seedTDen : ℝ)) ≤ seedIsig t0 := by linarith [his_sub.1]
      have hisHi_eq : is16Hi = seg.is16HiIn + 20 := by dsimp only [is16Hi]; simp [hhj]
      have hrStart_eq : rStartB = seg.rPrevB + edivHi (4000 * seedB) seedTDen +
          edivHi (jumpNum * seedB) (24 * seedS) := by
        dsimp only [rStartB, rInB]; simp [hhj]
      have his_hi0 : seedIsig t0 ≤ (is16Hi : ℝ) / (16 * (seedTDen : ℝ)) := by
        rw [hisHi_eq]
        rw [ht0_sub] at his_sub
        have : ((seg.is16HiIn + 20 : Int) : ℝ) / (16 * (seedTDen : ℝ)) =
            (seg.is16HiIn : ℝ) / (16 * (seedTDen : ℝ)) + (5 / 4 : ℝ) * (1 / (seedTDen : ℝ)) := by
          push_cast; field_simp [ne_of_gt hTDR]; ring
        rw [this]; linarith [his_sub.2]
      have h4000_nn : 0 ≤ edivHi (4000 * seedB) seedTDen := edivHi_nonneg (by decide) (by decide)
      have hrStart_nn : 0 ≤ rStartB := by rw [hrStart_eq]; linarith
      have htau_dist : ∀ τ ∈ Set.Icc tPrev t0,
          ‖seedDVec (seedY τ - YhatM1)‖ ≤ (rStartB : ℝ) / (seedB : ℝ) := by
        intro τ hτ
        have hmvt := norm_seedDVec_seedY_sub_le htPrev_R_nn hτ.1 (hτ.2.trans ht0_le_45)
        have hdtau : τ - tPrev ≤ 1 / (seedTDen : ℝ) := by linarith [hτ.2]
        have h4000 : 4000 * (τ - tPrev) ≤ ((edivHi (4000 * seedB) seedTDen : Int) : ℝ) / (seedB : ℝ) := by
          have hhi := div_le_div_of_nonneg_right
            (div_le_edivHi (4000 * seedB) seedTDen (by decide)) (le_of_lt hBR)
          calc 4000 * (τ - tPrev) ≤ 4000 * (1 / (seedTDen : ℝ)) :=
                mul_le_mul_of_nonneg_left hdtau (by norm_num)
            _ = (((4000 * seedB : Int) : ℝ) / (seedTDen : ℝ)) / (seedB : ℝ) := by
                push_cast; field_simp [ne_of_gt hBR, ne_of_gt hTDR]
            _ ≤ _ := hhi
        have hsplit1 : seedDVec (seedY τ - YhatM1) =
            seedDVec (seedY τ - seedY tPrev) +
              (seedDVec (seedY tPrev - Yprev) + seedDVec (Yprev - YhatM1)) := by
          rw [← seedDVec_add, ← seedDVec_add]; congr 1; abel
        rw [hsplit1, hrStart_eq]
        have t1_tr := norm_add_le (seedDVec (seedY τ - seedY tPrev))
          (seedDVec (seedY tPrev - Yprev) + seedDVec (Yprev - YhatM1))
        have t2_tr := norm_add_le (seedDVec (seedY tPrev - Yprev)) (seedDVec (Yprev - YhatM1))
        push_cast; rw [add_div, add_div]; linarith
      have hK1_t0 : ∀ τ ∈ Set.Icc (0 : ℝ) t0, SeedK1 τ (seedY τ) := by
        intro τ hτ
        rcases le_total τ tPrev with hleP | hgeP
        · exact hK1_prev τ ⟨hτ.1, hleP⟩
        · have hdist_cap : ‖seedDVec (seedY τ - YhatM1)‖ ≤ (seg.rCapB : ℝ) / (seedB : ℝ) := by
            have h1 := htau_dist τ ⟨hgeP, hτ.2⟩
            have hcap_le : rStartB ≤ seg.rCapB := by linarith
            exact h1.trans (int_div_seedB_le hcap_le)
          obtain ⟨hW0, hW1, hPi0, hPi1, hT0, hT1, hR_sig⟩ := htube_neg1 (seedY τ) hdist_cap
          have ht0_lt_t1 : t0 ≤ t1 :=
            div_le_div_of_nonneg_right (Int.cast_le.mpr (by omega : seg.t0Ns ≤ seg.t1Ns)) (le_of_lt hTDR)
          have hsig_t0 : seedSigma t0 = sig := hplat t0 ⟨le_rfl, ht0_lt_t1⟩
          have hsig_mono : seedSigma τ ≤ sig := by rw [← hsig_t0]; exact seedSigma_monotone hτ.2
          have hR_tau : (1 / 100 : ℝ) ≤
              seedDiscRRaw (seedSigma τ) ((Real.sqrt (seedY τ 0))⁻¹) (seedY τ 2) := by
            unfold seedDiscRRaw at hR_sig ⊢
            linarith
          exact ⟨hW0, hW1, hPi0, hPi1, hT0, hT1, hR_tau⟩
      exact ⟨by omega, hrStart_nn, hK1_t0, his_lo0, his_hi0,
        htau_dist t0 ⟨htPrev_le_t0, le_rfl⟩⟩
  rcases ht0_props with ⟨ht0_nn, hrStart_nn, hK1_0, his_lo0, his_hi0, hE_t0⟩
  have ht0_lt_t1 : t0 < t1 := div_lt_div_of_pos_right (Int.cast_lt.mpr (by omega : seg.t0Ns < seg.t1Ns)) hTDR
  have hdt_posR : 0 < dt := div_pos (Int.cast_pos.mpr hdt) hTDR
  have his_lin := seedIsig_linear_on_plateau hplat
  have his_t1 : seedIsig t1 = seedIsig t0 + sig * dt := by
    have h := his_lin t1 ⟨le_of_lt ht0_lt_t1, le_rfl⟩
    have hsub : t1 - t0 = dt := by dsimp only [t1, t0, dt, dtNs]; push_cast; ring
    change seedIsig t1 = seedIsig t0 + sig * (t1 - t0) at h
    rwa [hsub] at h
  have hisOut_lo : (seg.is16LoOut : ℝ) / (16 * (seedTDen : ℝ)) ≤ seedIsig t1 := by
    rw [his_t1, hisOut.1]
    have : (((seg.is16LoIn + seg.sig16 * dtNs : Int)) : ℝ) / (16 * (seedTDen : ℝ)) =
        (seg.is16LoIn : ℝ) / (16 * (seedTDen : ℝ)) + sig * dt := by
      dsimp only [sig, dt]; push_cast; field_simp [ne_of_gt hTDR]
    rw [this]; linarith
  have hisOut_hi : seedIsig t1 ≤ (seg.is16HiOut : ℝ) / (16 * (seedTDen : ℝ)) := by
    rw [his_t1, hisOut.2]
    have : (((is16Hi + seg.sig16 * dtNs : Int)) : ℝ) / (16 * (seedTDen : ℝ)) =
        (is16Hi : ℝ) / (16 * (seedTDen : ℝ)) + sig * dt := by
      dsimp only [sig, dt]; push_cast; field_simp [ne_of_gt hTDR]
    rw [this]; linarith
  set zm : ℝ := (t0 + t1) - 2 * seedIsig t0 - sig * dt
  set α : ℝ := (1 - sig) * dt
  set zm16Lo : Int := 16 * (seg.t0Ns + seg.t1Ns) - (2 * is16Hi + seg.sig16 * dtNs)
  set zm16Hi : Int := 16 * (seg.t0Ns + seg.t1Ns) - (2 * seg.is16LoIn + seg.sig16 * dtNs)
  have hzm_lo : (zm16Lo : ℝ) / (16 * (seedTDen : ℝ)) ≤ zm := by
    have : (zm16Lo : ℝ) / (16 * (seedTDen : ℝ)) =
        (t0 + t1) - 2 * ((is16Hi : ℝ) / (16 * (seedTDen : ℝ))) - sig * dt := by
      dsimp only [zm16Lo, t0, t1, sig, dt]; push_cast; field_simp [ne_of_gt hTDR]; ring
    rw [this]; linarith
  have hzm_hi : zm ≤ (zm16Hi : ℝ) / (16 * (seedTDen : ℝ)) := by
    have : (zm16Hi : ℝ) / (16 * (seedTDen : ℝ)) =
        (t0 + t1) - 2 * ((seg.is16LoIn : ℝ) / (16 * (seedTDen : ℝ))) - sig * dt := by
      dsimp only [zm16Hi, t0, t1, sig, dt]; push_cast; field_simp [ne_of_gt hTDR]; ring
    rw [this]; linarith
  have hexp4_pos : 0 < (exp4SBounds zm16Lo zm16Hi).1 := by rw [hexp4]; exact hqmPos
  have hqBounds := exp4SBounds_spec hzm_abs.1 hzm_abs.2 hzm_lo hzm_hi hexp4_pos
  rw [hexp4] at hqBounds
  set anum : Int := (16 - seg.sig16) * dtNs
  set aden : Int := 16 * seedTDen
  have hα_eq : α = (anum : ℝ) / (aden : ℝ) := by
    dsimp only [α, sig, dt, anum, aden]; push_cast; field_simp [ne_of_gt hTDR]
  have hα_abs : |α| ≤ (1 / 16 : ℝ) := by
    have haden_pos : (0 : ℝ) < (aden : ℝ) := by dsimp only [aden]; norm_num [seedTDen]
    rw [hα_eq, abs_div, abs_of_pos haden_pos, div_le_iff₀ haden_pos]
    have h1 : ((|anum| : Int) : ℝ) ≤ (((16 * seedTDen) / 16 : Int) : ℝ) := Int.cast_le.mpr hanum_abs
    rw [Int.cast_abs] at h1
    dsimp only [aden] at h1 ⊢
    norm_num [seedTDen] at h1 ⊢; linarith
  set aS : Int := edivLo (anum * seedS) aden
  have haS_lo : (aS : ℝ) / (seedS : ℝ) ≤ α := by
    rw [hα_eq]
    have h1 := div_le_div_of_nonneg_right
      (edivLo_le_div (anum * seedS) aden (by decide)) (le_of_lt hSR)
    have h2 : (((anum * seedS : Int) : ℝ) / (aden : ℝ)) / (seedS : ℝ) = (anum : ℝ) / (aden : ℝ) := by
      push_cast; field_simp [ne_of_gt hSR, show (aden : ℝ) ≠ 0 by norm_num [aden, seedTDen]]
    rwa [h2] at h1
  have haS_hi : α ≤ ((aS : ℝ) + 1) / (seedS : ℝ) := by
    rw [hα_eq]
    have haden : (0 : Int) < aden := by decide
    have hm := Int.emod_lt_of_pos (anum * seedS) haden
    have hdiv := Int.mul_ediv_add_emod (anum * seedS) aden
    have hle : anum * seedS ≤ (aS + 1) * aden := by dsimp only [aS, edivLo]; linarith
    have hleR : ((anum * seedS : Int) : ℝ) ≤ (((aS + 1) * aden : Int) : ℝ) := Int.cast_le.mpr hle
    have hadenR : (0 : ℝ) < (aden : ℝ) := Int.cast_pos.mpr haden
    rw [div_le_div_iff₀ hadenR hSR]
    push_cast at hleR; linarith
  refine ⟨ht0_nn, hrStart_nn, hK1_0, hE_t0, hisOut_lo, hisOut_hi, ?_⟩
  intro t ht
  set u : ℝ := (2 * t - (t0 + t1)) / dt
  have hdt_eq : t1 - t0 = dt := by dsimp only [t1, t0, dt, dtNs]; push_cast; ring
  have hu_mem : u ∈ Set.Icc (-1 : ℝ) 1 := by
    dsimp only [u]
    rw [Set.mem_Icc, le_div_iff₀ hdt_posR, div_le_iff₀ hdt_posR]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hz_eq : 2 * t - 2 * seedIsig t = zm + α * u := by
    have hlin_t : seedIsig t = seedIsig t0 + sig * (t - t0) := his_lin t ht
    rw [hlin_t]
    dsimp only [zm, α, u]
    rw [← hdt_eq]
    have hne : t1 - t0 ≠ 0 := ne_of_gt (sub_pos.mpr ht0_lt_t1)
    field_simp [hne]; ring
  set qmSMid : Int := (seg.qmSLoCert + seg.qmSHiCert) / 2
  set a2S : Int := edivLo (aS * aS) (2 * seedS)
  set a3S : Int := edivLo (a2S * aS) (3 * seedS)
  set a4S : Int := edivLo (a3S * aS) (4 * seedS)
  set pqDiffB : Int := polyHiB 2 1 (polySub (polyScale seedS seg.pq)
    (polyScale qmSMid [seedS, aS, a2S, a3S, a4S]))
  have hpqDiff :
      |evalIntPoly seg.pq u / (seedS : ℝ) -
        ((qmSMid : ℝ) / (seedS : ℝ)) *
          (1 + ((aS : ℝ) / (seedS : ℝ)) * u + ((a2S : ℝ) / (seedS : ℝ)) * u ^ 2 +
            ((a3S : ℝ) / (seedS : ℝ)) * u ^ 3 + ((a4S : ℝ) / (seedS : ℝ)) * u ^ 4)| ≤
      (pqDiffB : ℝ) / (seedB : ℝ) := by
    have hid : evalIntPoly seg.pq u / (seedS : ℝ) -
        ((qmSMid : ℝ) / (seedS : ℝ)) *
          (1 + ((aS : ℝ) / (seedS : ℝ)) * u + ((a2S : ℝ) / (seedS : ℝ)) * u ^ 2 +
            ((a3S : ℝ) / (seedS : ℝ)) * u ^ 3 + ((a4S : ℝ) / (seedS : ℝ)) * u ^ 4) =
        evalIntPoly (polySub (polyScale seedS seg.pq)
          (polyScale qmSMid [seedS, aS, a2S, a3S, a4S])) u /
          (((seedS : ℝ) ^ 2) * ((1 : Int) : ℝ)) := by
      simp only [evalIntPoly_polySub, evalIntPoly_polyScale, evalIntPoly, mul_zero, add_zero]
      push_cast; field_simp [ne_of_gt hSR]; ring
    rw [hid, abs_div, abs_of_pos (mul_pos (pow_pos hSR 2) (by norm_num))]
    exact abs_evalIntPoly_le_polyHiB hu_mem 2 1 (by decide) _
  have hpq_app := pq_approx_bound hu_mem hqmPos hex_unp.2 hqBounds.1 hqBounds.2
    hα_abs haS_lo haS_hi hpqDiff hdqCert
  unfold seedQS1Sq
  rwa [hz_eq]

/-- Soundness of a single segment verification step `checkOneSeedSeg` + `checkSegExtra`. -/
private lemma stepSeedSeg_sound
    {st : SeedState} {seg : SeedSeg}
    (hinv : SeedStateInv st)
    (hchk : checkOneSeedSeg seg = true)
    (hex : checkSegExtra seg = true)
    (hok : (linkSeedSeg st seg).ok = true) :
    SeedStateInv (linkSeedSeg st seg) := by
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hTDR : (0 : ℝ) < (seedTDen : ℝ) := seedTDen_pos
  obtain ⟨_, htP, hiL, hiH, hw3, hp3, ht3, hrP, hlink_eq⟩ := unpack_linkSeedSeg hok
  unfold checkOneSeedSeg at hchk
  extract_lets jumpCheckOk is16Lo is16Hi rInB dtNs zm16Lo zm16Hi qmSLo qmSHi qmSMid qmSRad anum aden aS a2S a3S a4S pqRefS2 pqDiffB aAbs a5ErrS dqBRaw dqB stW3S stPi3S stT3S jumpNum rStartB pWLoB pWHiB pPiLoB pPiHiB pTLoB pTHiB wTubeLoB wsErrB errSB sHatB sMaxB s3DiffB errS3B tMaxB piMaxB qHatB qMaxB rhoMaxB riMaxB s3MaxB rh2Poly errRh2B prhoLoB drhNumB rhoHatLbB errRhoB innerWS2 fW64S5 eWPolyB brMaxB eWB innerPiS2 fPi8S3 resPiPoly ePiB innerTS2 fT16S3 resTPoly absSigM2B eTB epsDB sTubeB sTube3B dWB dPiB dTB dsMoveB dsB ds3B riDiffB abs2SigM3B mIn01 mBrk20 mdRdT ddRdT s00KRaw j01Part j10Part s01KRaw j02Part j20A j20B s02KRaw s11K s12K s22KRaw qS00 dS00 qS01 dS01 qS02 dS02 qS11 dS11 qS12 dS12 qS22 dS22 etaTruncB a00 a11 a22 m2 m3 epsDtB at hchk
  rcases ite_not_false_true hchk with ⟨hc_jump, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_dt, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_zm, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_isOut, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_exp4, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_qmPos, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_anum, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_dq, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_rStartCap, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_next3S, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_pHi, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_wTube, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_piTube, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_tTube, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_wSqrt, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_psPos, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_pcerts, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_errS, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_errS3, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_maxCerts, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_errRh2, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_rhoLb, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_brkW, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_resW, hchk⟩
  simp (config := { zeta := false, zetaDelta := false }) only at hchk
  extract_lets rMoveB rTubeLbB dRPrho2B drhoB driB dJ11B dJ12B dJ20B dJ22B etaMvtB muTotB xB den8B e1 e2 e4 eHiB rOutB at hchk
  rcases ite_not_false_true hchk with ⟨hc_rhoTube, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_sK, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_qt, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_sylv1, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_sylv2, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_sylv3, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_xB, hchk⟩
  rcases ite_not_false_true hchk with ⟨hc_den8, hchk⟩
  have hd_dt := of_decide_eq_true hc_dt
  have hd_zm := of_decide_eq_true hc_zm
  have hd_isOut := of_decide_eq_true hc_isOut
  have hd_exp4 := of_decide_eq_true hc_exp4
  have hd_qmPos := of_decide_eq_true hc_qmPos
  have hd_anum := of_decide_eq_true hc_anum
  have hd_dq := of_decide_eq_true hc_dq
  have hd_rStartCap := of_decide_eq_true hc_rStartCap
  have hd_next3S := of_decide_eq_true hc_next3S
  have hd_pHi := of_decide_eq_true hc_pHi
  have hd_wTube := of_decide_eq_true hc_wTube
  have hd_piTube := of_decide_eq_true hc_piTube
  have hd_tTube := of_decide_eq_true hc_tTube
  have hd_wSqrt := of_decide_eq_true hc_wSqrt
  have hd_pcerts := of_decide_eq_true hc_pcerts
  have hd_errS := of_decide_eq_true hc_errS
  have hd_errS3 := of_decide_eq_true hc_errS3
  have hd_maxCerts := of_decide_eq_true hc_maxCerts
  have hd_errRh2 := of_decide_eq_true hc_errRh2
  have hd_rhoLb := of_decide_eq_true hc_rhoLb
  have hd_brkW := of_decide_eq_true hc_brkW
  have hd_resW := of_decide_eq_true hc_resW
  have hd_rhoTube := of_decide_eq_true hc_rhoTube
  have hd_sK := of_decide_eq_true hc_sK
  have hd_qt := of_decide_eq_true hc_qt
  have hd_den8 := of_decide_eq_true hc_den8
  have hd_out := of_decide_eq_true hchk
  have hrhoTube_cert' :
      seedB / 8 ≤ seg.rhoTubeB ∧
      mulHi seg.rhoTubeB seg.rhoTubeB ≤
        edivLo (rhoHatLbB * rhoHatLbB) seedB -
          ((pmulInt seg.pTHiBCert dTB seg.pTHiBCert dTB).2 +
            edivHi (3 * (mulHi seg.pTHiBCert dsMoveB + mulHi sTubeB dTB)) 2) :=
    hd_rhoTube
  have htube_all := fun (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) =>
    tube_point_bounds_of_seg hu hd_dt.2.1 hd_pHi.1 hd_pHi.2 hd_wTube hd_piTube hd_tTube
      hd_wSqrt hc_psPos hd_pcerts.1 hd_pcerts.2.1 hd_pcerts.2.2.1 hd_errS hd_errS3
      hd_maxCerts hd_errRh2 hd_rhoLb hrhoTube_cert'
  have htube_neg1 :
      ∀ Z : Vec3,
        ‖seedDVec (Z - vec3Mk (evalIntPoly seg.pW (-1) / (seedS : ℝ))
                              (evalIntPoly seg.pPi (-1) / (seedS : ℝ))
                              (evalIntPoly seg.pT (-1) / (seedS : ℝ)))‖ ≤
          (seg.rCapB : ℝ) / (seedB : ℝ) →
        (1 / 2 : ℝ) ≤ Z 0 ∧ Z 0 ≤ 8 ∧
        (1 / 5 : ℝ) ≤ Z 1 ∧ Z 1 ≤ 3 ∧
        (1 / 25 : ℝ) ≤ Z 2 ∧ Z 2 ≤ 11 / 10 ∧
        (1 / 64 : ℝ) ≤ seedDiscRRaw ((seg.sig16 : ℝ) / 16) ((Real.sqrt (Z 0))⁻¹) (Z 2) := by
    intro Z hZ
    have hc := abs_comp_le_of_norm_seedDVec_le hZ
    simp only [PiLp.sub_apply, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two] at hc
    have hc0 : |Z 0 - evalIntPoly seg.pW (-1) / (seedS : ℝ)| ≤ ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ) := by
      calc _ ≤ 8 * ((seg.rCapB : ℝ) / (seedB : ℝ)) := hc.1
        _ = _ := by push_cast; ring
    have hc2 : |Z 2 - evalIntPoly seg.pT (-1) / (seedS : ℝ)| ≤ (dTB : ℝ) / (seedB : ℝ) := by
      have hhi2 := div_le_div_of_nonneg_right (div_le_edivHi seg.rCapB 2 (by decide)) (le_of_lt hBR)
      calc _ ≤ ((seg.rCapB : ℝ) / (seedB : ℝ)) / 2 := hc.2.2
        _ = ((seg.rCapB : ℝ) / ((2 : Int) : ℝ)) / (seedB : ℝ) := by push_cast; ring
        _ ≤ _ := hhi2
    have htb := (htube_all (-1) (by norm_num)).2 Z hc0 hc.2.1 hc2
    exact ⟨htb.1, htb.2.1, htb.2.2.1, htb.2.2.2.1, htb.2.2.2.2.1, htb.2.2.2.2.2.1,
      htb.2.2.2.2.2.2.2.1⟩
  obtain ⟨ht0_nn, hrStart_nn, hK1_0, hE_t0, hisOut_lo, hisOut_hi, hq_approx⟩ :=
    jump_start_and_q_bounds hinv hex ⟨htP, hiL, hiH, hw3, hp3, ht3, hrP⟩
      hc_jump hd_dt.1 hd_zm hd_isOut hd_exp4 hd_qmPos hd_anum hd_dq hd_rStartCap htube_neg1
  set t0 : ℝ := (seg.t0Ns : ℝ) / (seedTDen : ℝ)
  set t1 : ℝ := (seg.t1Ns : ℝ) / (seedTDen : ℝ)
  set dt : ℝ := (dtNs : ℝ) / (seedTDen : ℝ)
  have ht0_lt_t1 : t0 < t1 :=
    div_lt_div_of_pos_right (Int.cast_lt.mpr (by omega : seg.t0Ns < seg.t1Ns)) hTDR
  have hdt_posR : 0 < dt := div_pos (Int.cast_pos.mpr hd_dt.1) hTDR
  have hdt_eq : t1 - t0 = dt := by dsimp only [t1, t0, dt, dtNs]; push_cast; ring
  set uOf : ℝ → ℝ := fun t => (2 * t - (t0 + t1)) / dt
  set YhatOf : ℝ → Vec3 := fun t =>
    vec3Mk (evalIntPoly seg.pW (uOf t) / (seedS : ℝ))
           (evalIntPoly seg.pPi (uOf t) / (seedS : ℝ))
           (evalIntPoly seg.pT (uOf t) / (seedS : ℝ))
  set YhatDerivOf : ℝ → Vec3 := fun t =>
    vec3Mk ((2 / dt) * (evalIntPoly (polyDeriv seg.pW) (uOf t) / (seedS : ℝ)))
           ((2 / dt) * (evalIntPoly (polyDeriv seg.pPi) (uOf t) / (seedS : ℝ)))
           ((2 / dt) * (evalIntPoly (polyDeriv seg.pT) (uOf t) / (seedS : ℝ)))
  set E : ℝ → Vec3 := fun t => seedDVec (seedY t - YhatOf t)
  set E' : ℝ → Vec3 := fun t => seedDVec (seedVecField t (seedY t) - YhatDerivOf t)
  have hu_mem_of : ∀ t ∈ Set.Icc t0 t1, uOf t ∈ Set.Icc (-1 : ℝ) 1 := by
    intro t ht
    dsimp only [uOf]
    rw [Set.mem_Icc, le_div_iff₀ hdt_posR, div_le_iff₀ hdt_posR]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hE_deriv : ∀ t ∈ Set.Icc t0 t1, HasDerivAt E (E' t) t := by
    intro t _
    have hu_d : HasDerivAt uOf (2 / dt) t := by
      dsimp only [uOf]
      exact ((((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (t0 + t1)).div_const dt).congr_deriv
        (by ring)
    have hp_d : ∀ p : List Int,
        HasDerivAt (fun s => evalIntPoly p (uOf s) / (seedS : ℝ))
          ((2 / dt) * (evalIntPoly (polyDeriv p) (uOf t) / (seedS : ℝ))) t := by
      intro p
      exact (((hasDerivAt_evalIntPoly p (uOf t)).comp t hu_d).div_const (seedS : ℝ)).congr_deriv
        (by ring)
    have hYh_d : HasDerivAt YhatOf (YhatDerivOf t) t :=
      hasDerivAt_vec3Mk (hp_d seg.pW) (hp_d seg.pPi) (hp_d seg.pT)
    exact hasDerivAt_seedDVec ((hasDerivAt_seedY t).sub hYh_d)
  have hdefect_at : ∀ t ∈ Set.Icc t0 t1,
      let u := uOf t
      let sig := (seg.sig16 : ℝ) / 16
      let What := evalIntPoly seg.pW u / (seedS : ℝ)
      let Pihat := evalIntPoly seg.pPi u / (seedS : ℝ)
      let That := evalIntPoly seg.pT u / (seedS : ℝ)
      ‖seedDVec (YhatDerivOf t - seedRawFWith (seedQS1Sq t) sig What Pihat That
        ((Real.sqrt What)⁻¹) (Real.sqrt (seedDiscRRaw sig ((Real.sqrt What)⁻¹) That)))‖ ≤
        (epsDB : ℝ) / (seedB : ℝ) := by
    intro t ht
    have hu := hu_mem_of t ht
    have htb_c := (htube_all (uOf t) hu).1
    have hdq_t := hq_approx t ht
    have hqMax_t : |seedQS1Sq t| ≤ ((seg.qHatBCert + seg.dqBCert : Int) : ℝ) / (seedB : ℝ) := by
      have : |seedQS1Sq t| ≤ |evalIntPoly seg.pq (uOf t) / (seedS : ℝ)| +
          |seedQS1Sq t - evalIntPoly seg.pq (uOf t) / (seedS : ℝ)| := by
        calc |seedQS1Sq t| = |(evalIntPoly seg.pq (uOf t) / (seedS : ℝ)) +
              (seedQS1Sq t - evalIntPoly seg.pq (uOf t) / (seedS : ℝ))| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      push_cast; rw [add_div]; linarith [htb_c.2.2.2.2.1]
    exact raw_defect_at_yhat_bound hu hd_dt.1 hd_pcerts.2.1 hd_pcerts.2.2.1 hd_pcerts.2.2.2.2.2.2.1
      hd_brkW hd_resW htb_c.1 htb_c.2.1 htb_c.2.2.1 htb_c.2.2.2.2.2.2.2.1
      hqMax_t hdq_t htb_c.2.2.2.2.2.1 (fun _ hs => hs ▸ htb_c.2.2.2.2.2.2.2.2)
  have heps_nn : (0 : ℝ) ≤ (epsDB : ℝ) / (seedB : ℝ) :=
    le_trans (norm_nonneg _) (hdefect_at t0 ⟨le_rfl, le_of_lt ht0_lt_t1⟩)
  have hmu_nn : (0 : ℝ) ≤ (muTotB : ℝ) / (seedB : ℝ) :=
    div_nonneg (Int.cast_nonneg (le_max_left (0 : Int) _)) (le_of_lt hBR)
  have hetaMvt_eq : etaMvtB = calcEtaMvtB seg dsB ds3B drhoB driB := by
    simp only [calcEtaMvtB, calcDJ00B, calcDJ01_10B, calcDJ02_20B, calcDJ11B, calcDJ12B, calcDJ22B,
      etaMvtB, dJ11B, dJ12B, dJ20B, dJ22B, sHatB, tMaxB, piMaxB, pTHiB, pPiHiB, dPiB, dTB,
      qHatB, dqB, s3MaxB, riMaxB, mIn01, abs2SigM3B, mBrk20, absSigM2B, rhoMaxB, mdRdT, ddRdT]
    ring
  have hrNext_lt : (seg.rNextB : ℝ) / (seedB : ℝ) < (seg.rCapB : ℝ) / (seedB : ℝ) := by
    have hrn : seg.rNextB < seg.rCapB := by
      unfold checkSegExtra at hex
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hex
      exact hex.1.2.2
    exact div_lt_div_of_pos_right (Int.cast_lt.mpr hrn) hBR
  have hu_t0 : uOf t0 = -1 := by
    dsimp only [uOf]; rw [← hdt_eq]; field_simp [ne_of_gt (sub_pos.mpr ht0_lt_t1)]; ring
  have hu_t1 : uOf t1 = 1 := by
    dsimp only [uOf]; rw [← hdt_eq]; field_simp [ne_of_gt (sub_pos.mpr ht0_lt_t1)]; ring
  have hE0_bound : ‖E t0‖ ≤ (rStartB : ℝ) / (seedB : ℝ) := by
    dsimp only [E, YhatOf]; rw [hu_t0]; exact hE_t0
  have hOut_bound :
      ((rStartB : ℝ) / (seedB : ℝ) + ((epsDB : ℝ) / (seedB : ℝ)) * (t1 - t0)) *
        Real.exp (((muTotB : ℝ) / (seedB : ℝ)) * (t1 - t0)) ≤
      (seg.rNextB : ℝ) / (seedB : ℝ) := by
    rw [hdt_eq]
    have heps_dt : ((epsDB : ℝ) / (seedB : ℝ)) * dt ≤ (epsDtB : ℝ) / (seedB : ℝ) := by
      have hhi := div_le_div_of_nonneg_right
        (div_le_edivHi (epsDB * dtNs) seedTDen (by decide)) (le_of_lt hBR)
      calc ((epsDB : ℝ) / (seedB : ℝ)) * dt
          = (((epsDB * dtNs : Int) : ℝ) / (seedTDen : ℝ)) / (seedB : ℝ) := by
            dsimp only [dt]; push_cast; ring
        _ ≤ (epsDtB : ℝ) / (seedB : ℝ) := hhi
    have hmu_dt : ((muTotB : ℝ) / (seedB : ℝ)) * dt ≤ (xB : ℝ) / (seedB : ℝ) := by
      have hhi := div_le_div_of_nonneg_right
        (div_le_edivHi (muTotB * dtNs) seedTDen (by decide)) (le_of_lt hBR)
      calc ((muTotB : ℝ) / (seedB : ℝ)) * dt
          = (((muTotB * dtNs : Int) : ℝ) / (seedTDen : ℝ)) / (seedB : ℝ) := by
            dsimp only [dt]; push_cast; ring
        _ ≤ (xB : ℝ) / (seedB : ℝ) := hhi
    have hexp_le : Real.exp (((muTotB : ℝ) / (seedB : ℝ)) * dt) ≤ (eHiB : ℝ) / (seedB : ℝ) :=
      exp_eight_bound hmu_dt hd_den8
    have hsum_le : (rStartB : ℝ) / (seedB : ℝ) + ((epsDB : ℝ) / (seedB : ℝ)) * dt ≤
        ((rStartB + epsDtB : Int) : ℝ) / (seedB : ℝ) := by
      push_cast; rw [add_div]; linarith
    have hsum_nn : 0 ≤ (rStartB : ℝ) / (seedB : ℝ) + ((epsDB : ℝ) / (seedB : ℝ)) * dt :=
      add_nonneg (div_nonneg (Int.cast_nonneg hrStart_nn) (le_of_lt hBR))
        (mul_nonneg heps_nn (le_of_lt hdt_posR))
    calc ((rStartB : ℝ) / (seedB : ℝ) + ((epsDB : ℝ) / (seedB : ℝ)) * dt) *
          Real.exp (((muTotB : ℝ) / (seedB : ℝ)) * dt)
        ≤ (((rStartB + epsDtB : Int) : ℝ) / (seedB : ℝ)) * ((eHiB : ℝ) / (seedB : ℝ)) :=
          mul_le_mul hsum_le hexp_le (le_of_lt (Real.exp_pos _)) (hsum_nn.trans hsum_le)
      _ ≤ (rOutB : ℝ) / (seedB : ℝ) := mulHi_ge (rStartB + epsDtB) eHiB
      _ ≤ (seg.rNextB : ℝ) / (seedB : ℝ) := int_div_seedB_le hd_out.1
  have hplat := seedSigma_on_seg_of_extra hex
  have hK1_of_tube : ∀ t ∈ Set.Icc t0 t1, ‖E t‖ ≤ (seg.rCapB : ℝ) / (seedB : ℝ) → SeedK1 t (seedY t) := by
    intro t ht hEt
    have hu := hu_mem_of t ht
    have hc := abs_comp_le_of_norm_seedDVec_le hEt
    simp only [YhatOf, PiLp.sub_apply, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two] at hc
    have hc0 : |seedY t 0 - evalIntPoly seg.pW (uOf t) / (seedS : ℝ)| ≤
        ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ) := by
      calc _ ≤ 8 * ((seg.rCapB : ℝ) / (seedB : ℝ)) := hc.1
        _ = _ := by push_cast; ring
    have hc2 : |seedY t 2 - evalIntPoly seg.pT (uOf t) / (seedS : ℝ)| ≤ (dTB : ℝ) / (seedB : ℝ) := by
      have hhi2 := div_le_div_of_nonneg_right (div_le_edivHi seg.rCapB 2 (by decide)) (le_of_lt hBR)
      calc _ ≤ ((seg.rCapB : ℝ) / (seedB : ℝ)) / 2 := hc.2.2
        _ = ((seg.rCapB : ℝ) / ((2 : Int) : ℝ)) / (seedB : ℝ) := by push_cast; ring
        _ ≤ _ := hhi2
    have htb := (htube_all (uOf t) hu).2 (seedY t) hc0 hc.2.1 hc2
    have hR100 : (1 / 100 : ℝ) ≤
        seedDiscRRaw (seedSigma t) ((Real.sqrt (seedY t 0))⁻¹) (seedY t 2) := by
      rw [hplat t ht]; linarith [htb.2.2.2.2.2.2.2.1]
    exact ⟨htb.1, htb.2.1, htb.2.2.1, htb.2.2.2.1, htb.2.2.2.2.1, htb.2.2.2.2.2.1, hR100⟩
  have hdiff_gronwall : ∀ t ∈ Set.Icc t0 t1, ‖E t‖ ≤ (seg.rCapB : ℝ) / (seedB : ℝ) →
      inner ℝ (E t) (E' t) ≤
        ((muTotB : ℝ) / (seedB : ℝ)) * ‖E t‖ ^ 2 +
          ((epsDB : ℝ) / (seedB : ℝ)) * ‖E t‖ := by
    intro t ht hEt
    have hu := hu_mem_of t ht
    have hK1_t := hK1_of_tube t ht hEt
    have hraw_eq := seedVecField_eq_raw_of_SeedK1 hK1_t
    rw [hplat t ht] at hraw_eq
    set u := uOf t
    set sig : ℝ := (seg.sig16 : ℝ) / 16
    set What : ℝ := evalIntPoly seg.pW u / (seedS : ℝ)
    set Pihat : ℝ := evalIntPoly seg.pPi u / (seedS : ℝ)
    set That : ℝ := evalIntPoly seg.pT u / (seedS : ℝ)
    set FrawY := seedRawFWith (seedQS1Sq t) sig (seedY t 0) (seedY t 1) (seedY t 2)
      ((Real.sqrt (seedY t 0))⁻¹) (Real.sqrt (seedDiscRRaw sig ((Real.sqrt (seedY t 0))⁻¹) (seedY t 2)))
    set FrawHat := seedRawFWith (seedQS1Sq t) sig What Pihat That
      ((Real.sqrt What)⁻¹) (Real.sqrt (seedDiscRRaw sig ((Real.sqrt What)⁻¹) That))
    have hE'_split : E' t = seedDVec (FrawY - FrawHat) - seedDVec (YhatDerivOf t - FrawHat) := by
      dsimp only [E']
      rw [hraw_eq, ← seedDVec_sub]
      congr 1; abel
    rw [hE'_split, inner_sub_right]
    have htb_c := (htube_all u hu).1
    have hdrho_def : drhoB =
        divHi (seg.errRh2BCert + (pmulInt seg.pTHiBCert dTB seg.pTHiBCert dTB).2 +
          edivHi (3 * (pmulInt seg.sHatBCert dsB seg.pTHiBCert dTB).2) 2) (2 * seg.rhoTubeB) := rfl
    have htube_pt : ∀ Z : Vec3,
        |Z 0 - What| ≤ ((8 * seg.rCapB : Int) : ℝ) / (seedB : ℝ) →
        |Z 1 - Pihat| ≤ (seg.rCapB : ℝ) / (seedB : ℝ) →
        |Z 2 - That| ≤ ((edivHi seg.rCapB 2 : Int) : ℝ) / (seedB : ℝ) →
        0 < Z 0 ∧
        0 < seedDiscRRaw sig ((Real.sqrt (Z 0))⁻¹) (Z 2) ∧
        |(Real.sqrt (Z 0))⁻¹ - evalIntPoly seg.ps u / (seedS : ℝ)| ≤ (dsB : ℝ) / (seedB : ℝ) ∧
        |((Real.sqrt (Z 0))⁻¹) ^ 3 - evalIntPoly seg.ps3 u / (seedS : ℝ)| ≤ (ds3B : ℝ) / (seedB : ℝ) ∧
        |Real.sqrt (seedDiscRRaw sig ((Real.sqrt (Z 0))⁻¹) (Z 2)) -
          evalIntPoly seg.prho u / (seedS : ℝ)| ≤ (drhoB : ℝ) / (seedB : ℝ) ∧
        |(Real.sqrt (seedDiscRRaw sig ((Real.sqrt (Z 0))⁻¹) (Z 2)))⁻¹ -
          evalIntPoly seg.prhoInv u / (seedS : ℝ)| ≤ (driB : ℝ) / (seedB : ℝ) := by
      intro Z hz0 hz1 hz2
      have htb := (htube_all u hu).2 Z hz0 hz1 hz2
      refine ⟨htb.2.2.2.2.2.2.1, htb.2.2.2.2.2.2.2.2.1, htb.2.2.2.2.2.2.2.2.2.1,
        htb.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
      · rw [hdrho_def]; exact htb.2.2.2.2.2.2.2.2.2.2.2.1
      · dsimp only [driB]; rw [hdrho_def]; exact htb.2.2.2.2.2.2.2.2.2.2.2.2
    have hjac := raw_jacobian_one_sided_bound hu ⟨hd_pcerts.1, hd_pcerts.2.1, hd_pcerts.2.2.1,
        hd_pcerts.2.2.2.1, hd_pcerts.2.2.2.2.1, hd_pcerts.2.2.2.2.2.1, hd_pcerts.2.2.2.2.2.2.1,
        hd_pcerts.2.2.2.2.2.2.2.1, hd_pcerts.2.2.2.2.2.2.2.2, hd_brkW⟩
      hd_sK hd_qt hc_sylv1 hc_sylv2 hc_sylv3
      htb_c.1 htb_c.2.1 htb_c.2.2.1 htb_c.2.2.2.1 htb_c.2.2.2.2.1 (hq_approx t ht)
      htb_c.2.2.2.2.2.1 htb_c.2.2.2.2.2.2.1 hEt htube_pt
    dsimp only at hjac
    have hmuTot_eq : max 0 (seg.muB + calcEtaMvtB seg dsB ds3B drhoB driB + etaTruncB) = muTotB := by
      dsimp only [muTotB]; rw [← hetaMvt_eq]
    rw [hmuTot_eq] at hjac
    have hdef_cs : -inner ℝ (E t) (seedDVec (YhatDerivOf t - FrawHat)) ≤
        ((epsDB : ℝ) / (seedB : ℝ)) * ‖E t‖ := by
      have h1 : -inner ℝ (E t) (seedDVec (YhatDerivOf t - FrawHat)) =
          inner ℝ (E t) (-seedDVec (YhatDerivOf t - FrawHat)) := (inner_neg_right _ _).symm
      rw [h1]
      calc inner ℝ (E t) (-seedDVec (YhatDerivOf t - FrawHat))
          ≤ ‖E t‖ * ‖-seedDVec (YhatDerivOf t - FrawHat)‖ := real_inner_le_norm _ _
        _ = ‖seedDVec (YhatDerivOf t - FrawHat)‖ * ‖E t‖ := by rw [norm_neg, mul_comm]
        _ ≤ ((epsDB : ℝ) / (seedB : ℝ)) * ‖E t‖ :=
            mul_le_mul_of_nonneg_right (hdefect_at t ht) (norm_nonneg _)
    linarith
  obtain ⟨htube_on_seg, hEt1⟩ := gronwall_seedDVec_tube ht0_lt_t1
    (div_nonneg (Int.cast_nonneg hrStart_nn) (le_of_lt hBR))
    heps_nn hmu_nn hrNext_lt hE0_bound hOut_bound hE_deriv hdiff_gronwall
  rw [hlink_eq]
  have hYhat_t1 : YhatOf t1 =
      vec3Mk ((seg.nextW3S : ℝ) / (3 * (seedS : ℝ)))
             ((seg.nextPi3S : ℝ) / (3 * (seedS : ℝ)))
             ((seg.nextT3S : ℝ) / (3 * (seedS : ℝ))) := by
    dsimp only [YhatOf]
    rw [hu_t1, hd_next3S.1, hd_next3S.2.1, hd_next3S.2.2,
      eval3SEndpoint_spec seg.pW 1, eval3SEndpoint_spec seg.pPi 1, eval3SEndpoint_spec seg.pT 1]
    simp only [Int.cast_one]
    congr 1 <;> (field_simp [ne_of_gt hSR])
  unfold SeedStateInv
  dsimp only
  dsimp only [E] at hEt1
  rw [hYhat_t1] at hEt1
  have hrNext_nn : 0 ≤ seg.rNextB :=
    nonneg_of_div_seedB_nonneg (le_trans (norm_nonneg _) hEt1)
  refine ⟨by omega, hrNext_nn, ?_, hisOut_lo, hisOut_hi, hEt1⟩
  intro τ hτ
  rcases le_total τ t0 with hle0 | hge0
  · exact hK1_0 τ ⟨hτ.1, hle0⟩
  · exact hK1_of_tube τ ⟨hge0, hτ.2⟩ (htube_on_seg τ ⟨hge0, hτ.2⟩)

private lemma stepSeedSeg_ok_false (st : SeedState) (seg : SeedSeg) (h : st.ok = false) :
    (stepSeedSeg st seg).ok = false := by
  unfold stepSeedSeg
  by_cases hc : checkOneSeedSeg seg = true
  · simp only [hc, ↓reduceIte]
    rcases st with ⟨ok, _⟩
    dsimp only at h
    subst h
    simp [linkSeedSeg, failedSeedState]
  · simp [hc, failedSeedState]

private lemma foldl_stepSeedSeg_ok_false (l : List SeedSeg) :
    ∀ st : SeedState, st.ok = false → (l.foldl stepSeedSeg st).ok = false := by
  induction l with
  | nil => intro st h; exact h
  | cons seg rest ih =>
    intro st h
    exact ih (stepSeedSeg st seg) (stepSeedSeg_ok_false st seg h)

private lemma foldl_stepSeedSeg_sound (l : List SeedSeg) (hex : l.all checkSegExtra = true) :
    ∀ st : SeedState, SeedStateInv st → (l.foldl stepSeedSeg st).ok = true →
      SeedStateInv (l.foldl stepSeedSeg st) := by
  induction l with
  | nil => intro st hinv _; exact hinv
  | cons seg rest ih =>
    intro st hinv hok_all
    simp only [List.all_cons, Bool.and_eq_true] at hex
    simp only [List.foldl_cons] at hok_all ⊢
    have hstep_ok : (stepSeedSeg st seg).ok = true := by
      cases hs : (stepSeedSeg st seg).ok
      · exfalso
        have hf := foldl_stepSeedSeg_ok_false rest (stepSeedSeg st seg) hs
        rw [hf] at hok_all
        exact Bool.false_ne_true hok_all
      · rfl
    unfold stepSeedSeg at hstep_ok hok_all ⊢
    have hchk : checkOneSeedSeg seg = true := by
      cases hc : checkOneSeedSeg seg
      · simp [hc, failedSeedState] at hstep_ok
      · rfl
    simp only [hchk, ↓reduceIte] at hstep_ok hok_all ⊢
    exact ih hex.2 (linkSeedSeg st seg) (stepSeedSeg_sound hinv hchk hex.1 hstep_ok) hok_all

private lemma checkSeedTerminal_ok_imp {st : SeedState} (hall : checkSeedTerminal st = true) :
    st.ok = true := by
  unfold checkSeedTerminal at hall
  extract_lets tEnd zmEndLo zmEndHi wLo3S wHi3S piLo3S piHi3S tLo3S tHi3S at hall
  generalize hexp : exp4SBounds zmEndLo zmEndHi = p_exp at hall
  rcases p_exp with ⟨qEndLo, qEndHi⟩
  simp (config := { zeta := false, zetaDelta := false }) only at hall
  simp (config := { zeta := false, zetaDelta := false }) only [Bool.and_eq_true] at hall
  exact hall.1.1.1.1.1.1.1.1

private lemma finalSeedState_inv : SeedStateInv finalSeedState :=
  foldl_stepSeedSeg_sound seedSegs seedSegs_extra_ok initSeedState initSeedState_inv
    (checkSeedTerminal_ok_imp checkAllSeedSegs_eq_true)

private lemma seed_terminal_of_state {st : SeedState}
    (hinv : SeedStateInv st) (hall : checkSeedTerminal st = true) :
    (∀ τ ∈ Set.Icc (0 : ℝ) (11 / 2 : ℝ), SeedK1 τ (seedY τ)) ∧
    0 < seedQS1Sq (11 / 2 : ℝ) ∧
    seedQS1Sq (11 / 2 : ℝ) < 7 ∧
    (1 / 2 : ℝ) < seedY (11 / 2 : ℝ) 0 ∧ seedY (11 / 2 : ℝ) 0 < (3 / 2 : ℝ) ∧
    (1 / 5 : ℝ) < seedY (11 / 2 : ℝ) 1 ∧ seedY (11 / 2 : ℝ) 1 < (7 / 5 : ℝ) ∧
    0 < seedY (11 / 2 : ℝ) 2 ∧
    (63 / 1000 : ℝ) ^ 2 * seedY (11 / 2 : ℝ) 0 < (seedY (11 / 2 : ℝ) 2) ^ 2 ∧
    (seedY (11 / 2 : ℝ) 2) ^ 2 < (19 / 250 : ℝ) ^ 2 * seedY (11 / 2 : ℝ) 0 ∧
    ((3 / 4 : ℝ) ≤ seedY (11 / 2 : ℝ) 0 ∧ seedY (11 / 2 : ℝ) 0 ≤ (4 / 5 : ℝ) ∧
      (1 : ℝ) ≤ seedY (11 / 2 : ℝ) 1 ∧ seedY (11 / 2 : ℝ) 1 ≤ (11 / 10 : ℝ)) := by
  have hSR : (0 : ℝ) < (seedS : ℝ) := seedS_pos
  have hBR : (0 : ℝ) < (seedB : ℝ) := seedB_pos
  have hTDR : (0 : ℝ) < (seedTDen : ℝ) := seedTDen_pos
  unfold checkSeedTerminal at hall
  extract_lets tEnd zmEndLo zmEndHi wLo3S wHi3S piLo3S piHi3S tLo3S tHi3S at hall
  generalize hexp : exp4SBounds zmEndLo zmEndHi = p_exp at hall
  rcases p_exp with ⟨qEndLo, qEndHi⟩
  simp (config := { zeta := false, zetaDelta := false }) only at hall
  simp (config := { zeta := false, zetaDelta := false }) only [Bool.and_eq_true, decide_eq_true_eq] at hall
  rcases hall with ⟨⟨⟨⟨⟨⟨⟨⟨_, htEnd⟩, hzm_abs⟩, hqEnd⟩, hwEnd⟩, hpiEnd⟩, htLo_pos⟩, hXLo⟩, hXHi⟩
  rcases hinv with ⟨_, _, hK1_end, hisLo_end, hisHi_end, hnorm_end⟩
  have htEnd_R : (st.tPrevNs : ℝ) / (seedTDen : ℝ) = (11 / 2 : ℝ) := by
    rw [htEnd]; dsimp only [tEnd]; norm_num [seedTDen]
  rw [htEnd_R] at hK1_end hisLo_end hisHi_end hnorm_end
  have hzm_lo : (zmEndLo : ℝ) / (16 * (seedTDen : ℝ)) ≤ 2 * (11 / 2 : ℝ) - 2 * seedIsig (11 / 2 : ℝ) := by
    have : (zmEndLo : ℝ) / (16 * (seedTDen : ℝ)) =
        2 * (((tEnd : Int) : ℝ) / (seedTDen : ℝ)) - 2 * ((st.is16Hi : ℝ) / (16 * (seedTDen : ℝ))) := by
      dsimp only [zmEndLo]; push_cast; field_simp [ne_of_gt hTDR]; ring
    have htE : ((tEnd : Int) : ℝ) / (seedTDen : ℝ) = (11 / 2 : ℝ) := by dsimp only [tEnd]; norm_num [seedTDen]
    rw [this, htE]; linarith
  have hzm_hi : 2 * (11 / 2 : ℝ) - 2 * seedIsig (11 / 2 : ℝ) ≤ (zmEndHi : ℝ) / (16 * (seedTDen : ℝ)) := by
    have : (zmEndHi : ℝ) / (16 * (seedTDen : ℝ)) =
        2 * (((tEnd : Int) : ℝ) / (seedTDen : ℝ)) - 2 * ((st.is16Lo : ℝ) / (16 * (seedTDen : ℝ))) := by
      dsimp only [zmEndHi]; push_cast; field_simp [ne_of_gt hTDR]; ring
    have htE : ((tEnd : Int) : ℝ) / (seedTDen : ℝ) = (11 / 2 : ℝ) := by dsimp only [tEnd]; norm_num [seedTDen]
    rw [this, htE]; linarith
  have hexp_pos : 0 < (exp4SBounds zmEndLo zmEndHi).1 := by rw [hexp]; exact hqEnd.1
  have hqB := exp4SBounds_spec hzm_abs.1 hzm_abs.2 hzm_lo hzm_hi hexp_pos
  rw [hexp] at hqB
  have hq_pos : 0 < seedQS1Sq (11 / 2 : ℝ) := by unfold seedQS1Sq; positivity
  have hq_lt7 : seedQS1Sq (11 / 2 : ℝ) < 7 := by
    have h7 : (qEndHi : ℝ) / (seedS : ℝ) < 7 := by
      rw [div_lt_iff₀ hSR]
      have : (qEndHi : ℝ) < ((7 * seedS : Int) : ℝ) := Int.cast_lt.mpr hqEnd.2
      push_cast at this; linarith
    unfold seedQS1Sq; exact lt_of_le_of_lt hqB.2 h7
  have hc := abs_comp_le_of_norm_seedDVec_le hnorm_end
  simp only [PiLp.sub_apply, vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two] at hc
  have hw_rad : 8 * ((st.rB : ℝ) / (seedB : ℝ)) ≤
      ((edivHi (24 * st.rB * seedS) seedB : Int) : ℝ) / (3 * (seedS : ℝ)) := by
    have h1 := div_le_div_of_nonneg_right
      (div_le_edivHi (24 * st.rB * seedS) seedB (by decide)) (by positivity : (0 : ℝ) ≤ 3 * (seedS : ℝ))
    have h2 : (((24 * st.rB * seedS : Int) : ℝ) / (seedB : ℝ)) / (3 * (seedS : ℝ)) =
        8 * ((st.rB : ℝ) / (seedB : ℝ)) := by push_cast; field_simp [ne_of_gt hSR, ne_of_gt hBR]; ring
    rwa [h2] at h1
  have hpi_rad : (st.rB : ℝ) / (seedB : ℝ) ≤
      ((edivHi (3 * st.rB * seedS) seedB : Int) : ℝ) / (3 * (seedS : ℝ)) := by
    have h1 := div_le_div_of_nonneg_right
      (div_le_edivHi (3 * st.rB * seedS) seedB (by decide)) (by positivity : (0 : ℝ) ≤ 3 * (seedS : ℝ))
    have h2 : (((3 * st.rB * seedS : Int) : ℝ) / (seedB : ℝ)) / (3 * (seedS : ℝ)) =
        (st.rB : ℝ) / (seedB : ℝ) := by push_cast; field_simp [ne_of_gt hSR, ne_of_gt hBR]
    rwa [h2] at h1
  have ht_rad : ((st.rB : ℝ) / (seedB : ℝ)) / 2 ≤
      ((edivHi (3 * st.rB * seedS) (2 * seedB) : Int) : ℝ) / (3 * (seedS : ℝ)) := by
    have h1 := div_le_div_of_nonneg_right
      (div_le_edivHi (3 * st.rB * seedS) (2 * seedB) (by decide)) (by positivity : (0 : ℝ) ≤ 3 * (seedS : ℝ))
    have h2 : (((3 * st.rB * seedS : Int) : ℝ) / ((2 * seedB : Int) : ℝ)) / (3 * (seedS : ℝ)) =
        ((st.rB : ℝ) / (seedB : ℝ)) / 2 := by push_cast; field_simp [ne_of_gt hSR, ne_of_gt hBR]
    rwa [h2] at h1
  have hw_lo : (wLo3S : ℝ) / (3 * (seedS : ℝ)) ≤ seedY (11 / 2 : ℝ) 0 := by
    have : (wLo3S : ℝ) / (3 * (seedS : ℝ)) =
        (st.w3S : ℝ) / (3 * (seedS : ℝ)) - ((edivHi (24 * st.rB * seedS) seedB : Int) : ℝ) / (3 * (seedS : ℝ)) := by
      dsimp only [wLo3S]; push_cast; ring
    linarith [(abs_le.mp hc.1).1]
  have hw_hi : seedY (11 / 2 : ℝ) 0 ≤ (wHi3S : ℝ) / (3 * (seedS : ℝ)) := by
    have : (wHi3S : ℝ) / (3 * (seedS : ℝ)) =
        (st.w3S : ℝ) / (3 * (seedS : ℝ)) + ((edivHi (24 * st.rB * seedS) seedB : Int) : ℝ) / (3 * (seedS : ℝ)) := by
      dsimp only [wHi3S]; push_cast; ring
    linarith [(abs_le.mp hc.1).2]
  have hpi_lo : (piLo3S : ℝ) / (3 * (seedS : ℝ)) ≤ seedY (11 / 2 : ℝ) 1 := by
    have : (piLo3S : ℝ) / (3 * (seedS : ℝ)) =
        (st.pi3S : ℝ) / (3 * (seedS : ℝ)) - ((edivHi (3 * st.rB * seedS) seedB : Int) : ℝ) / (3 * (seedS : ℝ)) := by
      dsimp only [piLo3S]; push_cast; ring
    linarith [(abs_le.mp hc.2.1).1]
  have hpi_hi : seedY (11 / 2 : ℝ) 1 ≤ (piHi3S : ℝ) / (3 * (seedS : ℝ)) := by
    have : (piHi3S : ℝ) / (3 * (seedS : ℝ)) =
        (st.pi3S : ℝ) / (3 * (seedS : ℝ)) + ((edivHi (3 * st.rB * seedS) seedB : Int) : ℝ) / (3 * (seedS : ℝ)) := by
      dsimp only [piHi3S]; push_cast; ring
    linarith [(abs_le.mp hc.2.1).2]
  have ht_lo : (tLo3S : ℝ) / (3 * (seedS : ℝ)) ≤ seedY (11 / 2 : ℝ) 2 := by
    have : (tLo3S : ℝ) / (3 * (seedS : ℝ)) =
        (st.t3S : ℝ) / (3 * (seedS : ℝ)) - ((edivHi (3 * st.rB * seedS) (2 * seedB) : Int) : ℝ) / (3 * (seedS : ℝ)) := by
      dsimp only [tLo3S]; push_cast; ring
    linarith [(abs_le.mp hc.2.2).1]
  have ht_hi : seedY (11 / 2 : ℝ) 2 ≤ (tHi3S : ℝ) / (3 * (seedS : ℝ)) := by
    have : (tHi3S : ℝ) / (3 * (seedS : ℝ)) =
        (st.t3S : ℝ) / (3 * (seedS : ℝ)) + ((edivHi (3 * st.rB * seedS) (2 * seedB) : Int) : ℝ) / (3 * (seedS : ℝ)) := by
      dsimp only [tHi3S]; push_cast; ring
    linarith [(abs_le.mp hc.2.2).2]
  have hw23 : (3 / 4 : ℝ) ≤ (wLo3S : ℝ) / (3 * (seedS : ℝ)) := by
    have h1 : (((23 * seedS) / 10 : Int) : ℝ) ≤ (wLo3S : ℝ) := Int.cast_le.mpr hwEnd.1
    rw [le_div_iff₀ (by positivity)]; norm_num [seedS] at h1 ⊢; linarith
  have hw24 : (wHi3S : ℝ) / (3 * (seedS : ℝ)) ≤ (24 / 30 : ℝ) := by
    have h1 : (wHi3S : ℝ) ≤ (((24 * seedS) / 10 : Int) : ℝ) := Int.cast_le.mpr hwEnd.2
    rw [div_le_iff₀ (by positivity)]; norm_num [seedS] at h1 ⊢; linarith
  have hpi10 : (1 : ℝ) ≤ (piLo3S : ℝ) / (3 * (seedS : ℝ)) := by
    have h1 : ((3 * seedS : Int) : ℝ) ≤ (piLo3S : ℝ) := Int.cast_le.mpr hpiEnd.1
    rw [le_div_iff₀ (by positivity)]; push_cast at h1; linarith
  have hpi11 : (piHi3S : ℝ) / (3 * (seedS : ℝ)) ≤ (11 / 10 : ℝ) := by
    have h1 : (piHi3S : ℝ) ≤ (((33 * seedS) / 10 : Int) : ℝ) := Int.cast_le.mpr hpiEnd.2
    rw [div_le_iff₀ (by positivity)]; norm_num [seedS] at h1 ⊢; linarith
  have ht_pos : 0 < seedY (11 / 2 : ℝ) 2 :=
    lt_of_lt_of_le (div_pos (Int.cast_pos.mpr htLo_pos) (by positivity)) ht_lo
  have hX_lo_real : (63 / 1000 : ℝ) ^ 2 * seedY (11 / 2 : ℝ) 0 < (seedY (11 / 2 : ℝ) 2) ^ 2 := by
    have hXLoR : ((64 * 64 * 3 * seedS * wHi3S : Int) : ℝ) <
        ((1000 * 1000 * tLo3S * tLo3S : Int) : ℝ) := Int.cast_lt.mpr hXLo
    push_cast at hXLoR
    have h64 : (64 / 1000 : ℝ) ^ 2 * ((wHi3S : ℝ) / (3 * (seedS : ℝ))) <
        ((tLo3S : ℝ) / (3 * (seedS : ℝ))) ^ 2 := by
      have hden_pos : (0 : ℝ) < (3 * (seedS : ℝ)) ^ 2 := by positivity
      have h1 : (64 / 1000 : ℝ) ^ 2 * ((wHi3S : ℝ) / (3 * (seedS : ℝ))) * (3 * (seedS : ℝ)) ^ 2 =
          (64 * 64 * 3 * (seedS : ℝ) * (wHi3S : ℝ)) / (1000 * 1000) := by
        field_simp [ne_of_gt hSR]
      have h2 : ((tLo3S : ℝ) / (3 * (seedS : ℝ))) ^ 2 * (3 * (seedS : ℝ)) ^ 2 =
          (tLo3S : ℝ) ^ 2 := by
        rw [div_pow, div_mul_cancel₀ _ (ne_of_gt hden_pos)]
      have hlt_mul : (64 / 1000 : ℝ) ^ 2 * ((wHi3S : ℝ) / (3 * (seedS : ℝ))) * (3 * (seedS : ℝ)) ^ 2 <
          ((tLo3S : ℝ) / (3 * (seedS : ℝ))) ^ 2 * (3 * (seedS : ℝ)) ^ 2 := by
        rw [h1, h2]; linarith
      exact lt_of_mul_lt_mul_right hlt_mul (le_of_lt hden_pos)
    have ht_sq : ((tLo3S : ℝ) / (3 * (seedS : ℝ))) ^ 2 ≤ (seedY (11 / 2 : ℝ) 2) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt (div_pos (Int.cast_pos.mpr htLo_pos) (by positivity))) ht_lo 2
    have hw_pos : 0 < seedY (11 / 2 : ℝ) 0 := lt_of_lt_of_le (by norm_num) (hw23.trans hw_lo)
    calc (63 / 1000 : ℝ) ^ 2 * seedY (11 / 2 : ℝ) 0
        < (64 / 1000 : ℝ) ^ 2 * seedY (11 / 2 : ℝ) 0 :=
          mul_lt_mul_of_pos_right (by norm_num) hw_pos
      _ ≤ (64 / 1000 : ℝ) ^ 2 * ((wHi3S : ℝ) / (3 * (seedS : ℝ))) :=
          mul_le_mul_of_nonneg_left hw_hi (by norm_num)
      _ < ((tLo3S : ℝ) / (3 * (seedS : ℝ))) ^ 2 := h64
      _ ≤ (seedY (11 / 2 : ℝ) 2) ^ 2 := ht_sq
  have hX_hi_real : (seedY (11 / 2 : ℝ) 2) ^ 2 < (19 / 250 : ℝ) ^ 2 * seedY (11 / 2 : ℝ) 0 := by
    have hXHiR : ((1000 * 1000 * tHi3S * tHi3S : Int) : ℝ) <
        ((75 * 75 * 3 * seedS * wLo3S : Int) : ℝ) := Int.cast_lt.mpr hXHi
    push_cast at hXHiR
    have h75 : ((tHi3S : ℝ) / (3 * (seedS : ℝ))) ^ 2 <
        (75 / 1000 : ℝ) ^ 2 * ((wLo3S : ℝ) / (3 * (seedS : ℝ))) := by
      have hden_pos : (0 : ℝ) < (3 * (seedS : ℝ)) ^ 2 := by positivity
      have h1 : ((tHi3S : ℝ) / (3 * (seedS : ℝ))) ^ 2 * (3 * (seedS : ℝ)) ^ 2 =
          (tHi3S : ℝ) ^ 2 := by
        rw [div_pow, div_mul_cancel₀ _ (ne_of_gt hden_pos)]
      have h2 : (75 / 1000 : ℝ) ^ 2 * ((wLo3S : ℝ) / (3 * (seedS : ℝ))) * (3 * (seedS : ℝ)) ^ 2 =
          (75 * 75 * 3 * (seedS : ℝ) * (wLo3S : ℝ)) / (1000 * 1000) := by
        field_simp [ne_of_gt hSR]
      have hlt_mul : ((tHi3S : ℝ) / (3 * (seedS : ℝ))) ^ 2 * (3 * (seedS : ℝ)) ^ 2 <
          (75 / 1000 : ℝ) ^ 2 * ((wLo3S : ℝ) / (3 * (seedS : ℝ))) * (3 * (seedS : ℝ)) ^ 2 := by
        rw [h1, h2]; linarith
      exact lt_of_mul_lt_mul_right hlt_mul (le_of_lt hden_pos)
    have ht_sq : (seedY (11 / 2 : ℝ) 2) ^ 2 ≤ ((tHi3S : ℝ) / (3 * (seedS : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt ht_pos) ht_hi 2
    have hw_pos : 0 < seedY (11 / 2 : ℝ) 0 := lt_of_lt_of_le (by norm_num) (hw23.trans hw_lo)
    calc (seedY (11 / 2 : ℝ) 2) ^ 2
        ≤ ((tHi3S : ℝ) / (3 * (seedS : ℝ))) ^ 2 := ht_sq
      _ < (75 / 1000 : ℝ) ^ 2 * ((wLo3S : ℝ) / (3 * (seedS : ℝ))) := h75
      _ ≤ (75 / 1000 : ℝ) ^ 2 * seedY (11 / 2 : ℝ) 0 :=
          mul_le_mul_of_nonneg_left hw_lo (by norm_num)
      _ < (19 / 250 : ℝ) ^ 2 * seedY (11 / 2 : ℝ) 0 :=
          mul_lt_mul_of_pos_right (by norm_num) hw_pos
  exact ⟨hK1_end, hq_pos, hq_lt7, by linarith, by linarith, by linarith, by linarith,
    ht_pos, hX_lo_real, hX_hi_real,
    ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

private lemma seed_terminal_at_eleven_halves :
    (∀ τ ∈ Set.Icc (0 : ℝ) (11 / 2 : ℝ), SeedK1 τ (seedY τ)) ∧
    0 < seedQS1Sq (11 / 2 : ℝ) ∧
    seedQS1Sq (11 / 2 : ℝ) < 7 ∧
    (1 / 2 : ℝ) < seedY (11 / 2 : ℝ) 0 ∧ seedY (11 / 2 : ℝ) 0 < (3 / 2 : ℝ) ∧
    (1 / 5 : ℝ) < seedY (11 / 2 : ℝ) 1 ∧ seedY (11 / 2 : ℝ) 1 < (7 / 5 : ℝ) ∧
    0 < seedY (11 / 2 : ℝ) 2 ∧
    (63 / 1000 : ℝ) ^ 2 * seedY (11 / 2 : ℝ) 0 < (seedY (11 / 2 : ℝ) 2) ^ 2 ∧
    (seedY (11 / 2 : ℝ) 2) ^ 2 < (19 / 250 : ℝ) ^ 2 * seedY (11 / 2 : ℝ) 0 ∧
    ((3 / 4 : ℝ) ≤ seedY (11 / 2 : ℝ) 0 ∧ seedY (11 / 2 : ℝ) 0 ≤ (4 / 5 : ℝ) ∧
      (1 : ℝ) ≤ seedY (11 / 2 : ℝ) 1 ∧ seedY (11 / 2 : ℝ) 1 ≤ (11 / 10 : ℝ)) :=
  seed_terminal_of_state finalSeedState_inv checkAllSeedSegs_eq_true

/-! ### 4. 6-face positive invariance on `[11/2, ∞)` and global uncutoff ODE identities -/

/-- First-exit obstruction: if `g tStar < g t` for all `t ∈ [a, tStar)` with `a < tStar`,
then `g` cannot have a strictly positive derivative at `tStar`. -/
private lemma not_hasDerivAt_pos_of_gt_on_Ico {g : ℝ → ℝ} {a tStar g' : ℝ}
    (ha : a < tStar) (hgt : ∀ t ∈ Ico a tStar, g tStar < g t)
    (hd : HasDerivAt g g' tStar) : ¬ (0 < g') := by
  intro hg'_pos
  have htend := (Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto.mp hd)) (g' / 2) (by linarith)
  rw [Metric.eventually_nhds_iff] at htend
  rcases htend with ⟨δ, hδ_pos, hδ⟩
  set t : ℝ := max a (tStar - δ / 2)
  have ht_ge_a : a ≤ t := le_max_left _ _
  have ht_lt : t < tStar := max_lt ha (by linarith)
  have hsub_pos : 0 < tStar - t := by linarith
  have hdist_lt : dist t tStar < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith : t - tStar < 0)]
    have : tStar - δ / 2 ≤ t := le_max_right _ _
    linarith
  have hsmall := hδ hdist_lt
  simp only [Real.dist_eq, sub_zero, smul_eq_mul] at hsmall
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_neg (by linarith : t - tStar < 0)] at hsmall
  have hneg_sub : -(t - tStar) = tStar - t := by ring
  rw [hneg_sub] at hsmall
  have hval_gt : g tStar < g t := hgt t ⟨ht_ge_a, ht_lt⟩
  have hpos_inside : 0 < g t - g tStar - (t - tStar) * g' := by nlinarith
  rw [abs_of_pos (mul_pos (inv_pos.mpr hsub_pos) (abs_pos.mpr (ne_of_gt hpos_inside))),
    abs_of_pos hpos_inside, inv_mul_lt_iff₀ hsub_pos] at hsmall
  nlinarith

/-- Closed rational tail invariant box on `[11/2, ∞)`. -/
private def SeedTailBox (Y : Vec3) : Prop :=
  (1 / 2 : ℝ) ≤ Y 0 ∧ Y 0 ≤ 3 / 2 ∧
  (1 / 5 : ℝ) ≤ Y 1 ∧ Y 1 ≤ 7 / 5 ∧
  0 ≤ Y 2 ∧
  (63 / 1000 : ℝ) ^ 2 * Y 0 ≤ (Y 2) ^ 2 ∧
  (Y 2) ^ 2 ≤ (19 / 250 : ℝ) ^ 2 * Y 0

/-- Open rational tail invariant box on `[11/2, ∞)`. -/
private def SeedTailBoxOpen (Y : Vec3) : Prop :=
  (1 / 2 : ℝ) < Y 0 ∧ Y 0 < 3 / 2 ∧
  (1 / 5 : ℝ) < Y 1 ∧ Y 1 < 7 / 5 ∧
  0 < Y 2 ∧
  (63 / 1000 : ℝ) ^ 2 * Y 0 < (Y 2) ^ 2 ∧
  (Y 2) ^ 2 < (19 / 250 : ℝ) ^ 2 * Y 0

private lemma seedTailBoxOpen_imp_box {Y : Vec3} (h : SeedTailBoxOpen Y) : SeedTailBox Y :=
  ⟨le_of_lt h.1, le_of_lt h.2.1, le_of_lt h.2.2.1, le_of_lt h.2.2.2.1,
    le_of_lt h.2.2.2.2.1, le_of_lt h.2.2.2.2.2.1, le_of_lt h.2.2.2.2.2.2⟩

private lemma isOpen_seedTailBoxOpen_preimage :
    IsOpen {t : ℝ | SeedTailBoxOpen (seedY t)} := by
  have hc0 : Continuous (fun t : ℝ => seedY t 0) :=
    (contDiff_vec3_apply contDiff_seedY 0).continuous
  have hc1 : Continuous (fun t : ℝ => seedY t 1) :=
    (contDiff_vec3_apply contDiff_seedY 1).continuous
  have hc2 : Continuous (fun t : ℝ => seedY t 2) :=
    (contDiff_vec3_apply contDiff_seedY 2).continuous
  have o1 : IsOpen {t : ℝ | (1 / 2 : ℝ) < seedY t 0} := isOpen_lt continuous_const hc0
  have o2 : IsOpen {t : ℝ | seedY t 0 < (3 / 2 : ℝ)} := isOpen_lt hc0 continuous_const
  have o3 : IsOpen {t : ℝ | (1 / 5 : ℝ) < seedY t 1} := isOpen_lt continuous_const hc1
  have o4 : IsOpen {t : ℝ | seedY t 1 < (7 / 5 : ℝ)} := isOpen_lt hc1 continuous_const
  have o5 : IsOpen {t : ℝ | (0 : ℝ) < seedY t 2} := isOpen_lt continuous_const hc2
  have o6 : IsOpen {t : ℝ | (63 / 1000 : ℝ) ^ 2 * seedY t 0 < (seedY t 2) ^ 2} :=
    isOpen_lt (continuous_const.mul hc0) (hc2.pow 2)
  have o7 : IsOpen {t : ℝ | (seedY t 2) ^ 2 < (19 / 250 : ℝ) ^ 2 * seedY t 0} :=
    isOpen_lt (hc2.pow 2) (continuous_const.mul hc0)
  convert (((((o1.inter o2).inter o3).inter o4).inter o5).inter o6).inter o7 using 1
  ext t
  simp only [SeedTailBoxOpen, Set.mem_inter_iff, Set.mem_ofPred]
  tauto

private lemma seedTailBox_imp_SeedK1_and_X {t : ℝ} {Y : Vec3}
    (ht : (1 : ℝ) ≤ t) (hbox : SeedTailBox Y) :
    (1 / 25 : ℝ) < Y 2 ∧
    (63 / 1000 : ℝ) ≤ (Real.sqrt (Y 0))⁻¹ * Y 2 ∧
    (Real.sqrt (Y 0))⁻¹ * Y 2 ≤ (19 / 250 : ℝ) ∧
    SeedK1 t Y := by
  rcases hbox with ⟨hW0, hW1, hPi0, hPi1, hT_nn, hX0, hX1⟩
  have hW_pos : 0 < Y 0 := by linarith
  have hT_gt : (1 / 25 : ℝ) < Y 2 := by
    by_contra hle
    have h1 : Y 2 ≤ (1 / 25 : ℝ) := le_of_not_gt hle
    have hsq : (Y 2) ^ 2 ≤ (1 / 25 : ℝ) ^ 2 := pow_le_pow_left₀ hT_nn h1 2
    nlinarith
  have hT_le : Y 2 ≤ (11 / 10 : ℝ) := by
    by_contra hgt
    have h1 : (11 / 10 : ℝ) < Y 2 := lt_of_not_ge hgt
    have hsq : (11 / 10 : ℝ) ^ 2 ≤ (Y 2) ^ 2 := pow_le_pow_left₀ (by norm_num) (le_of_lt h1) 2
    nlinarith
  set s : ℝ := (Real.sqrt (Y 0))⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hW_pos)
  set X : ℝ := s * Y 2
  have hX_nn : 0 ≤ X := mul_nonneg (le_of_lt hs_pos) hT_nn
  have hX_sq : X ^ 2 * Y 0 = (Y 2) ^ 2 := by
    dsimp only [X, s]
    have hsqW : (Real.sqrt (Y 0)) ^ 2 = Y 0 := Real.sq_sqrt (le_of_lt hW_pos)
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hW_pos)]
    nlinarith
  have hX_lo : (63 / 1000 : ℝ) ≤ X := by
    by_contra hlt
    have h1 : X < (63 / 1000 : ℝ) := lt_of_not_ge hlt
    have hsq : X ^ 2 < (63 / 1000 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hX_hi : X ≤ (19 / 250 : ℝ) := by
    by_contra hgt
    have h1 : (19 / 250 : ℝ) < X := lt_of_not_ge hgt
    have hsq : (19 / 250 : ℝ) ^ 2 < X ^ 2 := by nlinarith
    nlinarith
  have hR : (1 / 100 : ℝ) ≤ seedDiscRRaw (seedSigma t) s (Y 2) := by
    rw [seedSigma_eq_five_fourths_of_ge ht]
    unfold seedDiscRRaw
    have hsT : 3 * s * Y 2 = 3 * X := by dsimp only [X]; ring
    rw [hsT]
    nlinarith [sq_nonneg (Y 2)]
  exact ⟨hT_gt, hX_lo, hX_hi, hW0, by linarith, hPi0, by linarith, le_of_lt hT_gt, hT_le, hR⟩

private lemma seedQS1Sq_tail_eq {t : ℝ} (ht : (11 / 2 : ℝ) ≤ t) :
    seedQS1Sq t = seedQS1Sq (11 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (t - (11 / 2 : ℝ))) := by
  have hplat : ∀ s ∈ Icc (11 / 2 : ℝ) t, seedSigma s = (5 / 4 : ℝ) :=
    fun s hs => seedSigma_eq_five_fourths_of_ge (by linarith [hs.1])
  have hlin := seedIsig_linear_on_plateau hplat t ⟨ht, le_rfl⟩
  unfold seedQS1Sq
  rw [mul_assoc, ← Real.exp_add, hlin]
  congr 2
  ring

private lemma seedQS1Sq_tail_bounds {t : ℝ} (ht : (11 / 2 : ℝ) ≤ t) :
    0 < seedQS1Sq t ∧ seedQS1Sq t < 7 := by
  have hterm := seed_terminal_at_eleven_halves
  rw [seedQS1Sq_tail_eq ht]
  have hexp_pos : 0 < Real.exp (-(1 / 2 : ℝ) * (t - (11 / 2 : ℝ))) := Real.exp_pos _
  have hexp_le : Real.exp (-(1 / 2 : ℝ) * (t - (11 / 2 : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  exact ⟨mul_pos hterm.2.1 hexp_pos, by nlinarith [hterm.2.2.1]⟩

private lemma tail_face_W_lo {W Pi T s q : ℝ}
    (hW : W = (1 / 2 : ℝ))
    (hPi : (1 / 5 : ℝ) ≤ Pi ∧ Pi ≤ 7 / 5)
    (hq : 0 < q ∧ q < 7)
    (hX : (63 / 1000 : ℝ) ≤ s * T ∧ s * T ≤ 19 / 250)
    (hT2 : T ^ 2 = W * (s * T) ^ 2) :
    0 < (1 - W) + (1 / 4 : ℝ) * q * Pi * ((-1 / 2 + 6 * s * T) * Pi - 4 * T ^ 2) := by
  set X : ℝ := s * T
  have hX_assoc : 6 * s * T = 6 * X := by dsimp only [X]; ring
  rw [hX_assoc, hT2, hW]
  have hbrk : -(11397 / 62500 : ℝ) ≤ (-1 / 2 + 6 * X) * Pi - 4 * (1 / 2 : ℝ) * X ^ 2 := by
    have hX2 : X ^ 2 ≤ (19 / 250 : ℝ) ^ 2 := by nlinarith [hX.1, hX.2]
    nlinarith [hX.1, hX.2, hPi.1, hPi.2, hX2]
  have hqPi_pos : 0 < (1 / 4 : ℝ) * q * Pi := by nlinarith [hq.1, hPi.1]
  have hqPi_lt : (1 / 4 : ℝ) * q * Pi < (49 / 20 : ℝ) := by nlinarith [hq.2, hPi.1, hPi.2]
  nlinarith

private lemma tail_face_W_hi {W Pi T s q : ℝ}
    (hW : W = (3 / 2 : ℝ))
    (hPi : (1 / 5 : ℝ) ≤ Pi)
    (hq : 0 < q)
    (hX : s * T ≤ (19 / 250 : ℝ)) :
    0 < -((1 - W) + (1 / 4 : ℝ) * q * Pi * ((-1 / 2 + 6 * s * T) * Pi - 4 * T ^ 2)) := by
  have hbrk_neg : (-1 / 2 + 6 * s * T) * Pi - 4 * T ^ 2 < 0 := by
    have : -1 / 2 + 6 * s * T ≤ -(11 / 250 : ℝ) := by linarith
    nlinarith [sq_nonneg T]
  have hPi_pos : 0 < Pi := by linarith
  have hqPi_pos : 0 < (1 / 4 : ℝ) * q * Pi := by positivity
  rw [hW]
  nlinarith

private lemma tail_face_Pi_lo {W Pi T s : ℝ}
    (hW : W ≤ (3 / 2 : ℝ))
    (hPi : Pi = (1 / 5 : ℝ))
    (hX : (63 / 1000 : ℝ) ≤ s * T ∧ s * T ≤ 19 / 250)
    (hT2 : T ^ 2 = W * (s * T) ^ 2) :
    0 < (-1 / 2 + 3 * s * T) * Pi + 2 * s * T - 2 * T ^ 2 := by
  set X : ℝ := s * T
  have h3 : 3 * s * T = 3 * X := by dsimp only [X]; ring
  have h2 : 2 * s * T = 2 * X := by dsimp only [X]; ring
  rw [h3, h2, hT2, hPi]
  have hX2_nn : 0 ≤ X ^ 2 := sq_nonneg X
  have hX2_hi : X ^ 2 ≤ (19 / 250 : ℝ) ^ 2 := by nlinarith [hX.1, hX.2]
  nlinarith

private lemma tail_face_Pi_hi {Pi T s : ℝ}
    (hPi : Pi = (7 / 5 : ℝ))
    (hX : s * T ≤ (19 / 250 : ℝ)) :
    0 < -((-1 / 2 + 3 * s * T) * Pi + 2 * s * T - 2 * T ^ 2) := by
  rw [hPi]
  nlinarith [sq_nonneg T]

private lemma tail_face_X_lo {W Pi T s q : ℝ}
    (hW : (1 / 2 : ℝ) ≤ W ∧ W ≤ 3 / 2)
    (hPi : (1 / 5 : ℝ) ≤ Pi)
    (hq : 0 < q)
    (hT2 : T ^ 2 = (63 / 1000 : ℝ) ^ 2 * W)
    (hsT : s * T = (63 / 1000 : ℝ)) :
    let rho := Real.sqrt (seedDiscRRaw (5 / 4 : ℝ) s T)
    let W' := (1 - W) + (1 / 4 : ℝ) * q * Pi * ((-1 / 2 + 6 * s * T) * Pi - 4 * T ^ 2)
    let T' := ((5 / 4 : ℝ) - 3) * T + s * (3 * s * T + (5 / 4 : ℝ) - 2 + 4 * rho)
    0 < 2 * T * T' - (63 / 1000 : ℝ) ^ 2 * W' := by
  dsimp only
  set rho := Real.sqrt (seedDiscRRaw (5 / 4 : ℝ) s T)
  set W' := (1 - W) + (1 / 4 : ℝ) * q * Pi * ((-1 / 2 + 6 * s * T) * Pi - 4 * T ^ 2)
  have h6 : 6 * s * T = 6 * (63 / 1000 : ℝ) := by
    calc 6 * s * T = 6 * (s * T) := by ring
      _ = 6 * (63 / 1000 : ℝ) := by rw [hsT]
  have h3 : 3 * s * T = 3 * (63 / 1000 : ℝ) := by
    calc 3 * s * T = 3 * (s * T) := by ring
      _ = 3 * (63 / 1000 : ℝ) := by rw [hsT]
  have hW'_le : W' ≤ 1 - W := by
    dsimp only [W']
    have hneg : (-1 / 2 + 6 * s * T) * Pi - 4 * T ^ 2 < 0 := by
      rw [h6]; nlinarith [sq_nonneg T]
    have hPi_pos : 0 < Pi := by linarith
    have hqPi : 0 < (1 / 4 : ℝ) * q * Pi := by positivity
    nlinarith
  have hrho_gt : (9 / 50 : ℝ) < rho := by
    dsimp only [rho]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 50)]
    apply Real.sqrt_lt_sqrt (by norm_num)
    unfold seedDiscRRaw
    rw [hT2, h3]
    linarith [hW.1]
  have hid : 2 * T * (((5 / 4 : ℝ) - 3) * T + s * (3 * s * T + (5 / 4 : ℝ) - 2 + 4 * rho)) -
      (63 / 1000 : ℝ) ^ 2 * W' =
      -(7 / 2 : ℝ) * T ^ 2 + 2 * (s * T) * (3 * (s * T) - 3 / 4 + 4 * rho) -
        (63 / 1000 : ℝ) ^ 2 * W' := by ring
  rw [hid, hT2, hsT]
  linarith [hW.2, hW'_le, hrho_gt]

private lemma tail_face_X_hi {W Pi T s q : ℝ}
    (hW : (1 / 2 : ℝ) ≤ W ∧ W ≤ 3 / 2)
    (hPi : (1 / 5 : ℝ) ≤ Pi ∧ Pi ≤ 7 / 5)
    (hq : 0 < q ∧ q < 7)
    (hT2 : T ^ 2 = (19 / 250 : ℝ) ^ 2 * W)
    (hsT : s * T = (19 / 250 : ℝ)) :
    let rho := Real.sqrt (seedDiscRRaw (5 / 4 : ℝ) s T)
    let W' := (1 - W) + (1 / 4 : ℝ) * q * Pi * ((-1 / 2 + 6 * s * T) * Pi - 4 * T ^ 2)
    let T' := ((5 / 4 : ℝ) - 3) * T + s * (3 * s * T + (5 / 4 : ℝ) - 2 + 4 * rho)
    0 < (19 / 250 : ℝ) ^ 2 * W' - 2 * T * T' := by
  dsimp only
  set rho := Real.sqrt (seedDiscRRaw (5 / 4 : ℝ) s T)
  set W' := (1 - W) + (1 / 4 : ℝ) * q * Pi * ((-1 / 2 + 6 * s * T) * Pi - 4 * T ^ 2)
  have h6 : 6 * s * T = 6 * (19 / 250 : ℝ) := by
    calc 6 * s * T = 6 * (s * T) := by ring
      _ = 6 * (19 / 250 : ℝ) := by rw [hsT]
  have h3 : 3 * s * T = 3 * (19 / 250 : ℝ) := by
    calc 3 * s * T = 3 * (s * T) := by ring
      _ = 3 * (19 / 250 : ℝ) := by rw [hsT]
  have hW'_gt : (3 / 4 : ℝ) - W < W' := by
    dsimp only [W']
    have hbrk : -(1 / 10 : ℝ) < (-1 / 2 + 6 * s * T) * Pi - 4 * T ^ 2 := by
      rw [h6, hT2]; linarith [hPi.2, hW.2]
    have hq_pos : 0 < q := hq.1
    have hPi_pos : 0 < Pi := by linarith [hPi.1]
    have hqPi_pos : 0 < (1 / 4 : ℝ) * q * Pi := by positivity
    have hqPi_lt : (1 / 4 : ℝ) * q * Pi < (5 / 2 : ℝ) := by nlinarith [hq.2, hPi.1, hPi.2]
    nlinarith
  have hR_pos : 0 ≤ seedDiscRRaw (5 / 4 : ℝ) s T := by
    unfold seedDiscRRaw
    rw [hT2, h3]; linarith [hW.1]
  have hrho_lt : rho < (141 / 1000 : ℝ) := by
    dsimp only [rho]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 141 / 1000)]
    apply Real.sqrt_lt_sqrt hR_pos
    unfold seedDiscRRaw
    rw [hT2, h3]; linarith [hW.2]
  have hid : (19 / 250 : ℝ) ^ 2 * W' -
      2 * T * (((5 / 4 : ℝ) - 3) * T + s * (3 * s * T + (5 / 4 : ℝ) - 2 + 4 * rho)) =
      (19 / 250 : ℝ) ^ 2 * W' + (7 / 2 : ℝ) * T ^ 2 -
        2 * (s * T) * (3 * (s * T) - 3 / 4 + 4 * rho) := by ring
  rw [hid, hT2, hsT]
  linarith [hW.1, hW'_gt, hrho_lt]

/-- First-exit extraction for `SeedTailBoxOpen` on `[11/2, ∞)`. -/
private lemma exists_first_exit_seedTailBox {t1 : ℝ}
    (ht1 : (11 / 2 : ℝ) ≤ t1) (hnot1 : ¬ SeedTailBoxOpen (seedY t1)) :
    ∃ tStar : ℝ, (11 / 2 : ℝ) < tStar ∧
      (∀ t ∈ Ico (11 / 2 : ℝ) tStar, SeedTailBoxOpen (seedY t)) ∧
      SeedTailBox (seedY tStar) ∧
      ¬ SeedTailBoxOpen (seedY tStar) := by
  let B_bad : Set ℝ := Ici (11 / 2 : ℝ) ∩ ({t : ℝ | SeedTailBoxOpen (seedY t)})ᶜ
  have hclosed : IsClosed B_bad :=
    isClosed_Ici.inter isOpen_seedTailBoxOpen_preimage.isClosed_compl
  have hne : B_bad.Nonempty := ⟨t1, ht1, hnot1⟩
  have hbdd : BddBelow B_bad := ⟨11 / 2, fun _ hx => hx.1⟩
  obtain ⟨hmem_star, hleast_star⟩ := hclosed.isLeast_csInf hne hbdd
  set tStar : ℝ := sInf B_bad
  have htStar_ge : (11 / 2 : ℝ) ≤ tStar := hmem_star.1
  have htStar_not : ¬ SeedTailBoxOpen (seedY tStar) := hmem_star.2
  have hterm := seed_terminal_at_eleven_halves
  have hinit_open : SeedTailBoxOpen (seedY (11 / 2 : ℝ)) :=
    ⟨hterm.2.2.2.1, hterm.2.2.2.2.1, hterm.2.2.2.2.2.1, hterm.2.2.2.2.2.2.1,
      hterm.2.2.2.2.2.2.2.1, hterm.2.2.2.2.2.2.2.2.1, hterm.2.2.2.2.2.2.2.2.2.1⟩
  have htStar_gt : (11 / 2 : ℝ) < tStar := by
    refine lt_of_le_of_ne htStar_ge ?_
    intro heq
    exact htStar_not (heq ▸ hinit_open)
  have hopen_before : ∀ t ∈ Ico (11 / 2 : ℝ) tStar, SeedTailBoxOpen (seedY t) := by
    intro t ht
    by_contra hnb
    exact not_le_of_gt ht.2 (hleast_star ⟨ht.1, hnb⟩)
  set seq : ℕ → ℝ := fun n => tStar - (tStar - (11 / 2 : ℝ)) / ((n : ℝ) + 2)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Ico (11 / 2 : ℝ) tStar := by
    intro n
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hden_ge : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have hden_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
    have hdiv_pos : 0 < (tStar - (11 / 2 : ℝ)) / ((n : ℝ) + 2) :=
      div_pos (by linarith) hden_pos
    have hdiv_le : (tStar - (11 / 2 : ℝ)) / ((n : ℝ) + 2) ≤ tStar - (11 / 2 : ℝ) :=
      div_le_self (by linarith) hden_ge
    dsimp only [seq]
    exact ⟨by linarith, by linarith⟩
  have hseq_tend : Tendsto seq atTop (𝓝 tStar) := by
    have h0 : Tendsto (fun n : ℕ => (tStar - (11 / 2 : ℝ)) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using tendsto_const_nhds.sub h0
  have hc0 : Continuous (fun t : ℝ => seedY t 0) :=
    (contDiff_vec3_apply contDiff_seedY 0).continuous
  have hc1 : Continuous (fun t : ℝ => seedY t 1) :=
    (contDiff_vec3_apply contDiff_seedY 1).continuous
  have hc2 : Continuous (fun t : ℝ => seedY t 2) :=
    (contDiff_vec3_apply contDiff_seedY 2).continuous
  have hbox_star : SeedTailBox (seedY tStar) := by
    have hb_n : ∀ n : ℕ, SeedTailBox (seedY (seq n)) :=
      fun n => seedTailBoxOpen_imp_box (hopen_before (seq n) (hseq_mem n))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ge_of_tendsto (hc0.continuousAt.tendsto.comp hseq_tend)
        (Filter.Eventually.of_forall fun n => (hb_n n).1)
    · exact le_of_tendsto (hc0.continuousAt.tendsto.comp hseq_tend)
        (Filter.Eventually.of_forall fun n => (hb_n n).2.1)
    · exact ge_of_tendsto (hc1.continuousAt.tendsto.comp hseq_tend)
        (Filter.Eventually.of_forall fun n => (hb_n n).2.2.1)
    · exact le_of_tendsto (hc1.continuousAt.tendsto.comp hseq_tend)
        (Filter.Eventually.of_forall fun n => (hb_n n).2.2.2.1)
    · exact ge_of_tendsto (hc2.continuousAt.tendsto.comp hseq_tend)
        (Filter.Eventually.of_forall fun n => (hb_n n).2.2.2.2.1)
    · exact le_of_tendsto_of_tendsto'
        (((continuous_const.mul hc0).continuousAt.tendsto).comp hseq_tend)
        (((hc2.pow 2).continuousAt.tendsto).comp hseq_tend)
        (fun n => (hb_n n).2.2.2.2.2.1)
    · exact le_of_tendsto_of_tendsto'
        (((hc2.pow 2).continuousAt.tendsto).comp hseq_tend)
        (((continuous_const.mul hc0).continuousAt.tendsto).comp hseq_tend)
        (fun n => (hb_n n).2.2.2.2.2.2)
  exact ⟨tStar, htStar_gt, hopen_before, hbox_star, htStar_not⟩

/-- Positive invariance of `SeedTailBoxOpen` on `[11/2, ∞)`. -/
private lemma seedTailBoxOpen_of_ge_eleven_halves :
    ∀ t : ℝ, (11 / 2 : ℝ) ≤ t → SeedTailBoxOpen (seedY t) := by
  intro t1 ht1
  by_contra hnot1
  obtain ⟨tStar, htStar_gt, hopen_before, hbox_star, htStar_not⟩ :=
    exists_first_exit_seedTailBox ht1 hnot1
  obtain ⟨hT_gt25, hX_lo, hX_hi, hK1_star⟩ :=
    seedTailBox_imp_SeedK1_and_X (by linarith : (1 : ℝ) ≤ tStar) hbox_star
  have hT_pos : 0 < seedY tStar 2 := by linarith
  have hsig_star : seedSigma tStar = (5 / 4 : ℝ) :=
    seedSigma_eq_five_fourths_of_ge (by linarith)
  have hq_star := seedQS1Sq_tail_bounds (le_of_lt htStar_gt)
  have hraw_star := seedVecField_eq_raw_of_SeedK1 hK1_star
  set W := seedY tStar 0
  set Pi := seedY tStar 1
  set T := seedY tStar 2
  set s := (Real.sqrt W)⁻¹
  set rho := Real.sqrt (seedDiscRRaw (5 / 4 : ℝ) s T)
  set q := seedQS1Sq tStar
  have hdY := hasDerivAt_seedY tStar
  rw [hraw_star, hsig_star] at hdY
  have hdW : HasDerivAt (fun t => seedY t 0)
      ((1 - W) + (1 / 4 : ℝ) * q * Pi * ((-1 / 2 + 6 * s * T) * Pi - 4 * T ^ 2)) tStar := by
    convert hasDerivAt_vec3_apply hdY 0 using 1
    simp only [seedRawFWith, vec3Mk_apply_zero]; ring
  have hdPi : HasDerivAt (fun t => seedY t 1)
      ((-1 / 2 + 3 * s * T) * Pi + 2 * s * T - 2 * T ^ 2) tStar := by
    convert hasDerivAt_vec3_apply hdY 1 using 1
    simp only [seedRawFWith, vec3Mk_apply_one]; ring
  have hdT : HasDerivAt (fun t => seedY t 2)
      (((5 / 4 : ℝ) - 3) * T + s * (3 * s * T + (5 / 4 : ℝ) - 2 + 4 * rho)) tStar := by
    convert hasDerivAt_vec3_apply hdY 2 using 1
    simp only [seedRawFWith, vec3Mk_apply_two]; rfl
  have hW_pos : 0 < W := by linarith [hbox_star.1]
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hW_pos)
  have hsT_nn : 0 ≤ s * T := le_of_lt (mul_pos hs_pos hT_pos)
  have hT2_id : T ^ 2 = W * (s * T) ^ 2 := by
    dsimp only [s]
    have hsqW : (Real.sqrt W) ^ 2 = W := Real.sq_sqrt (le_of_lt hW_pos)
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hW_pos)]
    nlinarith
  rcases hbox_star with ⟨hW0, hW1, hPi0, hPi1, _, hX0, hX1⟩
  rcases lt_or_eq_of_le hW0 with hW0_lt | hW0_eq
  · rcases lt_or_eq_of_le hW1 with hW1_lt | hW1_eq
    · rcases lt_or_eq_of_le hPi0 with hPi0_lt | hPi0_eq
      · rcases lt_or_eq_of_le hPi1 with hPi1_lt | hPi1_eq
        · rcases lt_or_eq_of_le hX0 with hX0_lt | hX0_eq
          · rcases lt_or_eq_of_le hX1 with hX1_lt | hX1_eq
            · exact htStar_not ⟨hW0_lt, hW1_lt, hPi0_lt, hPi1_lt, hT_pos, hX0_lt, hX1_lt⟩
            · -- Face 6: T^2 = (19/250)^2 * W
              have hsT_eq : s * T = (19 / 250 : ℝ) := by
                have h1 : W * (s * T) ^ 2 = W * (19 / 250 : ℝ) ^ 2 := by
                  calc W * (s * T) ^ 2 = T ^ 2 := hT2_id.symm
                    _ = (19 / 250 : ℝ) ^ 2 * W := hX1_eq
                    _ = W * (19 / 250 : ℝ) ^ 2 := mul_comm _ _
                have h2 : (s * T) ^ 2 = (19 / 250 : ℝ) ^ 2 := mul_left_cancel₀ (ne_of_gt hW_pos) h1
                exact (sq_eq_sq₀ hsT_nn (by norm_num)).mp h2
              have hdg : HasDerivAt
                  (fun t => (19 / 250 : ℝ) ^ 2 * seedY t 0 - (seedY t 2) ^ 2)
                  ((19 / 250 : ℝ) ^ 2 * ((1 - W) + (1 / 4 : ℝ) * q * Pi *
                    ((-1 / 2 + 6 * s * T) * Pi - 4 * T ^ 2)) -
                    2 * T * (((5 / 4 : ℝ) - 3) * T + s * (3 * s * T + (5 / 4 : ℝ) - 2 + 4 * rho)))
                  tStar := by
                have hT2_d : HasDerivAt (fun t => (seedY t 2) ^ 2)
                    (2 * T * (((5 / 4 : ℝ) - 3) * T + s * (3 * s * T + (5 / 4 : ℝ) - 2 + 4 * rho)))
                    tStar := by
                  convert hdT.pow 2 using 1; dsimp only [T]; ring
                exact (hdW.const_mul ((19 / 250 : ℝ) ^ 2)).sub hT2_d
              refine not_hasDerivAt_pos_of_gt_on_Ico htStar_gt (fun t ht => ?_) hdg
                (tail_face_X_hi ⟨hW0, hW1⟩ ⟨hPi0, hPi1⟩ hq_star hX1_eq hsT_eq)
              have ho := (hopen_before t ht).2.2.2.2.2.2
              dsimp only [W, T] at hX1_eq
              linarith
          · -- Face 5: T^2 = (63/1000)^2 * W
            have hsT_eq : s * T = (63 / 1000 : ℝ) := by
              have h1 : W * (s * T) ^ 2 = W * (63 / 1000 : ℝ) ^ 2 := by
                calc W * (s * T) ^ 2 = T ^ 2 := hT2_id.symm
                  _ = (63 / 1000 : ℝ) ^ 2 * W := hX0_eq.symm
                  _ = W * (63 / 1000 : ℝ) ^ 2 := mul_comm _ _
              have h2 : (s * T) ^ 2 = (63 / 1000 : ℝ) ^ 2 := mul_left_cancel₀ (ne_of_gt hW_pos) h1
              exact (sq_eq_sq₀ hsT_nn (by norm_num)).mp h2
            have hdg : HasDerivAt
                (fun t => (seedY t 2) ^ 2 - (63 / 1000 : ℝ) ^ 2 * seedY t 0)
                (2 * T * (((5 / 4 : ℝ) - 3) * T + s * (3 * s * T + (5 / 4 : ℝ) - 2 + 4 * rho)) -
                  (63 / 1000 : ℝ) ^ 2 * ((1 - W) + (1 / 4 : ℝ) * q * Pi *
                    ((-1 / 2 + 6 * s * T) * Pi - 4 * T ^ 2)))
                tStar := by
              have hT2_d : HasDerivAt (fun t => (seedY t 2) ^ 2)
                  (2 * T * (((5 / 4 : ℝ) - 3) * T + s * (3 * s * T + (5 / 4 : ℝ) - 2 + 4 * rho)))
                  tStar := by
                convert hdT.pow 2 using 1; dsimp only [T]; ring
              exact hT2_d.sub (hdW.const_mul ((63 / 1000 : ℝ) ^ 2))
            refine not_hasDerivAt_pos_of_gt_on_Ico htStar_gt (fun t ht => ?_) hdg
              (tail_face_X_lo ⟨hW0, hW1⟩ hPi0 hq_star.1 hX0_eq.symm hsT_eq)
            have ho := (hopen_before t ht).2.2.2.2.2.1
            dsimp only [W, T] at hX0_eq
            linarith
        · -- Face 4: Pi = 7/5
          have hdg : HasDerivAt (fun t => (7 / 5 : ℝ) - seedY t 1)
              (-((-1 / 2 + 3 * s * T) * Pi + 2 * s * T - 2 * T ^ 2)) tStar :=
            hdPi.const_sub (7 / 5 : ℝ)
          refine not_hasDerivAt_pos_of_gt_on_Ico htStar_gt (fun t ht => ?_) hdg
            (tail_face_Pi_hi hPi1_eq hX_hi)
          have ho := (hopen_before t ht).2.2.2.1
          dsimp only [Pi] at hPi1_eq
          linarith
      · -- Face 3: Pi = 1/5
        have hdg : HasDerivAt (fun t => seedY t 1 - (1 / 5 : ℝ))
            ((-1 / 2 + 3 * s * T) * Pi + 2 * s * T - 2 * T ^ 2) tStar :=
          hdPi.sub_const (1 / 5 : ℝ)
        refine not_hasDerivAt_pos_of_gt_on_Ico htStar_gt (fun t ht => ?_) hdg
          (tail_face_Pi_lo hW1 hPi0_eq.symm ⟨hX_lo, hX_hi⟩ hT2_id)
        have ho := (hopen_before t ht).2.2.1
        dsimp only [Pi] at hPi0_eq
        linarith
    · -- Face 2: W = 3/2
      have hdg : HasDerivAt (fun t => (3 / 2 : ℝ) - seedY t 0)
          (-((1 - W) + (1 / 4 : ℝ) * q * Pi * ((-1 / 2 + 6 * s * T) * Pi - 4 * T ^ 2))) tStar :=
        hdW.const_sub (3 / 2 : ℝ)
      refine not_hasDerivAt_pos_of_gt_on_Ico htStar_gt (fun t ht => ?_) hdg
        (tail_face_W_hi hW1_eq hPi0 hq_star.1 hX_hi)
      have ho := (hopen_before t ht).2.1
      dsimp only [W] at hW1_eq
      linarith
  · -- Face 1: W = 1/2
    have hdg : HasDerivAt (fun t => seedY t 0 - (1 / 2 : ℝ))
        ((1 - W) + (1 / 4 : ℝ) * q * Pi * ((-1 / 2 + 6 * s * T) * Pi - 4 * T ^ 2)) tStar :=
      hdW.sub_const (1 / 2 : ℝ)
    refine not_hasDerivAt_pos_of_gt_on_Ico htStar_gt (fun t ht => ?_) hdg
      (tail_face_W_lo hW0_eq.symm ⟨hPi0, hPi1⟩ hq_star ⟨hX_lo, hX_hi⟩ hT2_id)
    have ho := (hopen_before t ht).1
    dsimp only [W] at hW0_eq
    linarith

/-- The entire global trajectory `seedY t` remains inside the uncutoff region `SeedK1` for all `t : ℝ`. -/
private lemma seedK1_all (t : ℝ) : SeedK1 t (seedY t) := by
  rcases le_or_gt t 0 with ht0 | ht_pos
  · rw [seedY_eq_kasner_of_nonpos ht0]
    unfold SeedK1 seedY0 seedDiscRRaw
    rw [seedSigma_eq_zero_of_nonpos ht0]
    simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two, Real.sqrt_one, inv_one]
    norm_num
  · rcases le_or_gt t (11 / 2 : ℝ) with ht11 | ht_tail
    · exact seed_terminal_at_eleven_halves.1 t ⟨le_of_lt ht_pos, ht11⟩
    · exact (seedTailBox_imp_SeedK1_and_X (by linarith)
        (seedTailBoxOpen_imp_box (seedTailBoxOpen_of_ge_eleven_halves t (le_of_lt ht_tail)))).2.2.2

/-- Exact discriminant square root `ρ(t) = √(R(σ(t), W(t)^{-1/2}, T(t)))`. -/
def seedRho (t : ℝ) : ℝ :=
  Real.sqrt (seedDiscRRaw (seedSigma t) ((Real.sqrt (seedW t))⁻¹) (seedT t))

lemma contDiff_seedW : ContDiff ℝ (⊤ : ℕ∞) seedW :=
  contDiff_vec3_apply contDiff_seedY 0

lemma contDiff_seedPi : ContDiff ℝ (⊤ : ℕ∞) seedPi :=
  contDiff_vec3_apply contDiff_seedY 1

lemma contDiff_seedT : ContDiff ℝ (⊤ : ℕ∞) seedT :=
  contDiff_vec3_apply contDiff_seedY 2

lemma seedW_bounds (t : ℝ) : (1 / 2 : ℝ) ≤ seedW t ∧ seedW t ≤ 8 :=
  ⟨(seedK1_all t).1, (seedK1_all t).2.1⟩

lemma seedPi_bounds (t : ℝ) : (1 / 5 : ℝ) ≤ seedPi t ∧ seedPi t ≤ 3 :=
  ⟨(seedK1_all t).2.2.1, (seedK1_all t).2.2.2.1⟩

lemma seedT_bounds (t : ℝ) : (1 / 25 : ℝ) ≤ seedT t ∧ seedT t ≤ 11 / 10 :=
  ⟨(seedK1_all t).2.2.2.2.1, (seedK1_all t).2.2.2.2.2.1⟩

private lemma seedDiscR_ge_one_hundredth (t : ℝ) :
    (1 / 100 : ℝ) ≤ seedDiscRRaw (seedSigma t) ((Real.sqrt (seedW t))⁻¹) (seedT t) :=
  (seedK1_all t).2.2.2.2.2.2

lemma seedRho_sq (t : ℝ) :
    (seedRho t) ^ 2 = seedDiscRRaw (seedSigma t) ((Real.sqrt (seedW t))⁻¹) (seedT t) :=
  Real.sq_sqrt (le_trans (by norm_num) (seedDiscR_ge_one_hundredth t))

lemma seedRho_bounds (t : ℝ) : (1 / 10 : ℝ) ≤ seedRho t ∧ seedRho t ≤ 2 := by
  constructor
  · unfold seedRho
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    exact Real.sqrt_le_sqrt (by
      have := seedDiscR_ge_one_hundredth t; norm_num; linarith)
  · unfold seedRho
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    unfold seedDiscRRaw
    have hT := seedT_bounds t
    have hs_pos : 0 < (Real.sqrt (seedW t))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (seedW_bounds t).1))
    have hsig_nn := seedSigma_nonneg t
    have hsT_nn : 0 ≤ 3 * (Real.sqrt (seedW t))⁻¹ * seedT t := by
      have : 0 ≤ seedT t := le_trans (by norm_num) hT.1
      positivity
    nlinarith [hT.1, hT.2]

lemma contDiff_seedRho : ContDiff ℝ (⊤ : ℕ∞) seedRho := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (Real.sqrt (seedW t))⁻¹) := by
    have hsqrt : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.sqrt (seedW t)) := by
      rw [contDiff_iff_contDiffAt]
      intro t
      exact contDiff_seedW.contDiffAt.sqrt
        (ne_of_gt (lt_of_lt_of_le (by norm_num) (seedW_bounds t).1))
    rw [contDiff_iff_contDiffAt]
    intro t
    exact hsqrt.contDiffAt.inv
      (ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (seedW_bounds t).1)))
  have hR : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ => seedDiscRRaw (seedSigma t) ((Real.sqrt (seedW t))⁻¹) (seedT t)) := by
    unfold seedDiscRRaw
    exact (contDiff_seedT.pow 2).add
      (contDiff_const.mul ((contDiff_const.sub contDiff_seedSigma).sub
        ((contDiff_const.mul hs).mul contDiff_seedT)))
  unfold seedRho
  rw [contDiff_iff_contDiffAt]
  intro t
  exact hR.contDiffAt.sqrt
    (ne_of_gt (lt_of_lt_of_le (by norm_num) (seedDiscR_ge_one_hundredth t)))

lemma seed_eq_kasner_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    seedSigma t = 0 ∧ seedS1 t = -3 ∧
    seedW t = 1 ∧ seedPi t = 4 / 3 ∧ seedT t = 1 ∧ seedRho t = 1 / 2 := by
  have hsig := seedSigma_eq_zero_of_nonpos ht
  have hs1 := seedS1_eq_neg_three_of_nonpos ht
  have hy := seedY_eq_kasner_of_nonpos ht
  have hw : seedW t = 1 := by unfold seedW; rw [hy]; simp [seedY0]
  have hpi : seedPi t = 4 / 3 := by unfold seedPi; rw [hy]; simp [seedY0]
  have hT : seedT t = 1 := by unfold seedT; rw [hy]; simp [seedY0]
  have hrho : seedRho t = 1 / 2 := by
    unfold seedRho seedDiscRRaw
    rw [hsig, hw, hT, Real.sqrt_one, inv_one]
    have : (1 : ℝ) ^ 2 + 1 / 2 * (3 / 2 - 0 - 3 * 1 * 1) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  exact ⟨hsig, hs1, hw, hpi, hT, hrho⟩

lemma hasDerivAt_seedW (t : ℝ) :
    HasDerivAt seedW
      ((1 - seedW t) + (1 / 4 : ℝ) * seedQS1Sq t * seedPi t *
        ((2 * seedSigma t - 3 + 6 * (Real.sqrt (seedW t))⁻¹ * seedT t) * seedPi t -
          4 * (seedT t) ^ 2)) t := by
  unfold seedW seedPi seedT
  have hd := hasDerivAt_seedY t
  rw [seedVecField_eq_raw_of_SeedK1 (seedK1_all t)] at hd
  simpa only [seedRawFWith, vec3Mk_apply_zero] using hasDerivAt_vec3_apply hd 0

lemma hasDerivAt_seedPi (t : ℝ) :
    HasDerivAt seedPi
      ((2 * seedSigma t - 3 + 3 * (Real.sqrt (seedW t))⁻¹ * seedT t) * seedPi t +
        2 * (Real.sqrt (seedW t))⁻¹ * seedT t - 2 * (seedT t) ^ 2) t := by
  unfold seedW seedPi seedT
  have hd := hasDerivAt_seedY t
  rw [seedVecField_eq_raw_of_SeedK1 (seedK1_all t)] at hd
  simpa only [seedRawFWith, vec3Mk_apply_one] using hasDerivAt_vec3_apply hd 1

lemma hasDerivAt_seedT (t : ℝ) :
    HasDerivAt seedT
      ((seedSigma t - 3) * seedT t +
        (Real.sqrt (seedW t))⁻¹ *
          (3 * (Real.sqrt (seedW t))⁻¹ * seedT t + seedSigma t - 2 + 4 * seedRho t)) t := by
  unfold seedRho seedW seedT
  have hd := hasDerivAt_seedY t
  rw [seedVecField_eq_raw_of_SeedK1 (seedK1_all t)] at hd
  simpa only [seedRawFWith, vec3Mk_apply_two] using hasDerivAt_vec3_apply hd 2

/-! ### 5. Integrating-factor `O(e^{-t/2})` and `O(e^{-5t/4})` global asymptotic decay -/

private def seedPhiTail (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * seedPi t *
    ((-1 / 2 + 6 * (Real.sqrt (seedW t))⁻¹ * seedT t) * seedPi t - 4 * (seedT t) ^ 2)

private lemma tail_core_deriv_bounds {t : ℝ} (ht : (11 / 2 : ℝ) ≤ t) :
    deriv seedSigma t = 0 ∧
    (1 / 2 : ℝ) ≤ seedW t ∧ seedW t ≤ 3 / 2 ∧
    (1 / 5 : ℝ) ≤ seedPi t ∧ seedPi t ≤ 7 / 5 ∧
    0 ≤ seedT t ∧ seedT t ≤ 11 / 10 ∧
    (63 / 1000 : ℝ) ≤ (Real.sqrt (seedW t))⁻¹ * seedT t ∧
    (Real.sqrt (seedW t))⁻¹ * seedT t ≤ 19 / 250 ∧
    (1 / 2 : ℝ) ≤ Real.sqrt (seedW t) ∧
    (Real.sqrt (seedW t))⁻¹ ≤ 2 ∧
    |seedPhiTail t| ≤ 3 ∧
    |deriv seedW t| ≤ 25 ∧
    |deriv seedPi t| ≤ 10 ∧
    |deriv seedT t| ≤ 30 := by
  have hopen := seedTailBoxOpen_of_ge_eleven_halves t ht
  have hbox := seedTailBoxOpen_imp_box hopen
  obtain ⟨_, hX_lo, hX_hi, _⟩ := seedTailBox_imp_SeedK1_and_X (by linarith) hbox
  rcases hbox with ⟨hW0, hW1, hPi0, hPi1, hT_nn, _, _⟩
  change (1 / 2 : ℝ) ≤ seedW t at hW0
  change seedW t ≤ (3 / 2 : ℝ) at hW1
  change (1 / 5 : ℝ) ≤ seedPi t at hPi0
  change seedPi t ≤ (7 / 5 : ℝ) at hPi1
  change (0 : ℝ) ≤ seedT t at hT_nn
  change (63 / 1000 : ℝ) ≤ (Real.sqrt (seedW t))⁻¹ * seedT t at hX_lo
  change (Real.sqrt (seedW t))⁻¹ * seedT t ≤ (19 / 250 : ℝ) at hX_hi
  have hT_hi : seedT t ≤ (11 / 10 : ℝ) := (seedT_bounds t).2
  have hsig : seedSigma t = (5 / 4 : ℝ) := seedSigma_eq_five_fourths_of_ge (by linarith)
  have hq := seedQS1Sq_tail_bounds ht
  have hrho := seedRho_bounds t
  have hds : deriv seedSigma t = 0 := by
    have hev : seedSigma =ᶠ[𝓝 t] (fun _ => (5 / 4 : ℝ)) :=
      Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : (1 : ℝ) < t)) fun s hs =>
        seedSigma_eq_five_fourths_of_ge (le_of_lt hs)
    exact ((hasDerivAt_const t (5 / 4 : ℝ)).congr_of_eventuallyEq hev).deriv
  have hW_pos : 0 < seedW t := by linarith
  have hsqrtW_ge : (1 / 2 : ℝ) ≤ Real.sqrt (seedW t) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs_pos : 0 < (Real.sqrt (seedW t))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hW_pos)
  have hs_le : (Real.sqrt (seedW t))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; exact hsqrtW_ge
  have hT2 : (seedT t) ^ 2 ≤ (121 / 100 : ℝ) := by nlinarith
  have hT2_nn : 0 ≤ (seedT t) ^ 2 := sq_nonneg _
  have hPhi : |seedPhiTail t| ≤ 3 := by
    unfold seedPhiTail
    set X := (Real.sqrt (seedW t))⁻¹ * seedT t
    have h6 : 6 * (Real.sqrt (seedW t))⁻¹ * seedT t = 6 * X := by dsimp only [X]; ring
    rw [h6]
    have hlin_lo : -(1 / 2 : ℝ) ≤ -1 / 2 + 6 * X := by linarith
    have hlin_hi : -1 / 2 + 6 * X ≤ 0 := by linarith
    have hp_lo : -(7 / 10 : ℝ) ≤ (-1 / 2 + 6 * X) * seedPi t := by nlinarith
    have hp_hi : (-1 / 2 + 6 * X) * seedPi t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlin_hi (by linarith)
    have hbrk_abs : |(-1 / 2 + 6 * X) * seedPi t - 4 * (seedT t) ^ 2| ≤ 6 := by
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos (by linarith)]
    nlinarith [abs_nonneg ((-1 / 2 + 6 * X) * seedPi t - 4 * (seedT t) ^ 2)]
  have hdW_eq : deriv seedW t = (1 - seedW t) + seedQS1Sq t * seedPhiTail t := by
    rw [(hasDerivAt_seedW t).deriv, hsig]
    unfold seedPhiTail
    ring
  have hdW : |deriv seedW t| ≤ 25 := by
    rw [hdW_eq]
    have h1 : |1 - seedW t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have h2 : |seedQS1Sq t * seedPhiTail t| ≤ 21 := by
      rw [abs_mul, abs_of_pos hq.1]
      nlinarith [abs_nonneg (seedPhiTail t)]
    linarith [abs_add_le (1 - seedW t) (seedQS1Sq t * seedPhiTail t)]
  have hdPi : |deriv seedPi t| ≤ 10 := by
    rw [(hasDerivAt_seedPi t).deriv, hsig]
    set X := (Real.sqrt (seedW t))⁻¹ * seedT t
    have h3 : 3 * (Real.sqrt (seedW t))⁻¹ * seedT t = 3 * X := by dsimp only [X]; ring
    have h2 : 2 * (Real.sqrt (seedW t))⁻¹ * seedT t = 2 * X := by dsimp only [X]; ring
    rw [h3, h2, abs_le]
    constructor <;> nlinarith
  have hdT : |deriv seedT t| ≤ 30 := by
    rw [(hasDerivAt_seedT t).deriv, hsig]
    set X := (Real.sqrt (seedW t))⁻¹ * seedT t
    have h3 : 3 * (Real.sqrt (seedW t))⁻¹ * seedT t = 3 * X := by dsimp only [X]; ring
    rw [h3, abs_le]
    constructor <;> nlinarith [hrho.1, hrho.2]
  exact ⟨hds, hW0, hW1, hPi0, hPi1, hT_nn, hT_hi, hX_lo, hX_hi,
    hsqrtW_ge, hs_le, hPhi, hdW, hdPi, hdT⟩

private lemma tail_rho_deriv_bound {t : ℝ} (ht : (11 / 2 : ℝ) ≤ t) :
    |deriv seedRho t| ≤ 1500 := by
  obtain ⟨hds, hW0, _, _, _, hT_nn, hT_hi, _, _, hsqrtW_ge, hs_le, _, hdW, _, hdT⟩ :=
    tail_core_deriv_bounds ht
  have hW_pos : 0 < seedW t := by linarith
  have hs_pos : 0 < (Real.sqrt (seedW t))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hW_pos)
  have hrho := seedRho_bounds t
  have hW_d : HasDerivAt seedW (deriv seedW t) t :=
    (contDiff_seedW.differentiable (by simp) t).hasDerivAt
  have hT_d : HasDerivAt seedT (deriv seedT t) t :=
    (contDiff_seedT.differentiable (by simp) t).hasDerivAt
  have hsig_d : HasDerivAt seedSigma (deriv seedSigma t) t :=
    (contDiff_seedSigma.differentiable (by simp) t).hasDerivAt
  set ds : ℝ := -(deriv seedW t / (2 * Real.sqrt (seedW t))) / (Real.sqrt (seedW t)) ^ 2
  have hs_d : HasDerivAt (fun τ => (Real.sqrt (seedW τ))⁻¹) ds t :=
    (hW_d.sqrt (ne_of_gt hW_pos)).fun_inv (ne_of_gt (Real.sqrt_pos.mpr hW_pos))
  have hds_bound : |ds| ≤ 50 := by
    dsimp only [ds]
    rw [Real.sq_sqrt (le_of_lt hW_pos), abs_div, abs_neg, abs_div,
      abs_of_pos (by linarith : 0 < 2 * Real.sqrt (seedW t)), abs_of_pos hW_pos]
    have hdiv1 : |deriv seedW t| / (2 * Real.sqrt (seedW t)) ≤ 25 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    rw [div_le_iff₀ hW_pos]
    nlinarith
  have h1_T : |2 * seedT t * deriv seedT t| ≤ 66 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hT_nn]
    nlinarith
  have h2_dsT : |ds * seedT t| ≤ 55 := by
    rw [abs_mul, abs_of_nonneg hT_nn]; nlinarith
  have h3_sdT : |(Real.sqrt (seedW t))⁻¹ * deriv seedT t| ≤ 60 := by
    rw [abs_mul, abs_of_pos hs_pos]; nlinarith
  have h4_st : |ds * seedT t + (Real.sqrt (seedW t))⁻¹ * deriv seedT t| ≤ 115 :=
    (abs_add_le _ _).trans (by linarith)
  set dR : ℝ := 2 * seedT t * deriv seedT t +
    (1 / 2 : ℝ) * (-deriv seedSigma t -
      3 * (ds * seedT t + (Real.sqrt (seedW t))⁻¹ * deriv seedT t))
  have hR_d : HasDerivAt
      (fun τ => seedDiscRRaw (seedSigma τ) ((Real.sqrt (seedW τ))⁻¹) (seedT τ)) dR t := by
    unfold seedDiscRRaw
    have hT2_d : HasDerivAt (fun τ => (seedT τ) ^ 2) (2 * seedT t * deriv seedT t) t := by
      convert hT_d.pow 2 using 1; ring
    have hst_d : HasDerivAt (fun τ => 3 * (Real.sqrt (seedW τ))⁻¹ * seedT τ)
        (3 * (ds * seedT t + (Real.sqrt (seedW t))⁻¹ * deriv seedT t)) t := by
      have hp := (hs_d.fun_mul hT_d).const_mul (3 : ℝ)
      have hfn : (fun τ => (3 : ℝ) * ((Real.sqrt (seedW τ))⁻¹ * seedT τ)) =
          (fun τ => 3 * (Real.sqrt (seedW τ))⁻¹ * seedT τ) := funext fun _ => by ring
      rwa [hfn] at hp
    have hin_d : HasDerivAt
        (fun τ => (3 / 2 : ℝ) - seedSigma τ - 3 * (Real.sqrt (seedW τ))⁻¹ * seedT τ)
        (-deriv seedSigma t - 3 * (ds * seedT t + (Real.sqrt (seedW t))⁻¹ * deriv seedT t)) t :=
      (hsig_d.const_sub (3 / 2 : ℝ)).sub hst_d
    exact hT2_d.add (hin_d.const_mul (1 / 2 : ℝ))
  have hrho_d : HasDerivAt seedRho (dR / (2 * seedRho t)) t := by
    unfold seedRho
    exact hR_d.sqrt (ne_of_gt (lt_of_lt_of_le (by norm_num) (seedDiscR_ge_one_hundredth t)))
  rw [hrho_d.deriv]
  have hdR_abs : |dR| ≤ 250 := by
    dsimp only [dR]
    rw [hds]
    have h5 : |(1 / 2 : ℝ) * (-0 - 3 * (ds * seedT t + (Real.sqrt (seedW t))⁻¹ * deriv seedT t))| ≤
        (345 / 2 : ℝ) := by
      have : (1 / 2 : ℝ) * (-0 - 3 * (ds * seedT t + (Real.sqrt (seedW t))⁻¹ * deriv seedT t)) =
          (-(3 / 2 : ℝ)) * (ds * seedT t + (Real.sqrt (seedW t))⁻¹ * deriv seedT t) := by ring
      have ha32 : |-(3 / 2 : ℝ)| = (3 / 2 : ℝ) := by norm_num
      rw [this, abs_mul, ha32]; linarith
    exact (abs_add_le _ _).trans (by linarith)
  rw [abs_div, abs_of_pos (by linarith [hrho.1] : 0 < 2 * seedRho t),
    div_le_iff₀ (by linarith [hrho.1] : 0 < 2 * seedRho t)]
  nlinarith [hrho.1]

private lemma tail_phi_deriv_bound {t : ℝ} (ht : (11 / 2 : ℝ) ≤ t) :
    |deriv seedPhiTail t| ≤ 600 := by
  obtain ⟨_, hW0, _, hPi0, hPi1, hT_nn, hT_hi, hX_lo, hX_hi,
    hsqrtW_ge, hs_le, _, hdW, hdPi, hdT⟩ := tail_core_deriv_bounds ht
  have hW_pos : 0 < seedW t := by linarith
  have hs_pos : 0 < (Real.sqrt (seedW t))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hW_pos)
  have hW_d : HasDerivAt seedW (deriv seedW t) t :=
    (contDiff_seedW.differentiable (by simp) t).hasDerivAt
  have hPi_d : HasDerivAt seedPi (deriv seedPi t) t :=
    (contDiff_seedPi.differentiable (by simp) t).hasDerivAt
  have hT_d : HasDerivAt seedT (deriv seedT t) t :=
    (contDiff_seedT.differentiable (by simp) t).hasDerivAt
  set ds : ℝ := -(deriv seedW t / (2 * Real.sqrt (seedW t))) / (Real.sqrt (seedW t)) ^ 2
  have hs_d : HasDerivAt (fun τ => (Real.sqrt (seedW τ))⁻¹) ds t :=
    (hW_d.sqrt (ne_of_gt hW_pos)).fun_inv (ne_of_gt (Real.sqrt_pos.mpr hW_pos))
  have hds_bound : |ds| ≤ 50 := by
    dsimp only [ds]
    rw [Real.sq_sqrt (le_of_lt hW_pos), abs_div, abs_neg, abs_div,
      abs_of_pos (by linarith : 0 < 2 * Real.sqrt (seedW t)), abs_of_pos hW_pos]
    have hdiv1 : |deriv seedW t| / (2 * Real.sqrt (seedW t)) ≤ 25 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    rw [div_le_iff₀ hW_pos]
    nlinarith
  have h1_T : |2 * seedT t * deriv seedT t| ≤ 66 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hT_nn]
    nlinarith
  have h2_dsT : |ds * seedT t| ≤ 55 := by
    rw [abs_mul, abs_of_nonneg hT_nn]; nlinarith
  have h3_sdT : |(Real.sqrt (seedW t))⁻¹ * deriv seedT t| ≤ 60 := by
    rw [abs_mul, abs_of_pos hs_pos]; nlinarith
  have h4_st : |ds * seedT t + (Real.sqrt (seedW t))⁻¹ * deriv seedT t| ≤ 115 :=
    (abs_add_le _ _).trans (by linarith)
  set A : ℝ → ℝ := fun τ =>
    (-1 / 2 + 6 * (Real.sqrt (seedW τ))⁻¹ * seedT τ) * seedPi τ - 4 * (seedT τ) ^ 2
  set dA : ℝ :=
    6 * (ds * seedT t + (Real.sqrt (seedW t))⁻¹ * deriv seedT t) * seedPi t +
    (-1 / 2 + 6 * (Real.sqrt (seedW t))⁻¹ * seedT t) * deriv seedPi t -
    8 * seedT t * deriv seedT t
  have hA_d : HasDerivAt A dA t := by
    have h6st : HasDerivAt (fun τ => -1 / 2 + 6 * (Real.sqrt (seedW τ))⁻¹ * seedT τ)
        (6 * (ds * seedT t + (Real.sqrt (seedW t))⁻¹ * deriv seedT t)) t := by
      have hp := ((hs_d.fun_mul hT_d).const_mul (6 : ℝ)).const_add (-1 / 2 : ℝ)
      have hfn : (fun τ => (-1 / 2 : ℝ) + 6 * ((Real.sqrt (seedW τ))⁻¹ * seedT τ)) =
          (fun τ => -1 / 2 + 6 * (Real.sqrt (seedW τ))⁻¹ * seedT τ) := funext fun _ => by ring
      rwa [hfn] at hp
    have h4T2 : HasDerivAt (fun τ => 4 * (seedT τ) ^ 2) (8 * seedT t * deriv seedT t) t := by
      have hp := (hT_d.pow 2).const_mul (4 : ℝ)
      exact hp.congr_deriv (by ring)
    have hmulA := h6st.fun_mul hPi_d
    have hsubA := hmulA.sub h4T2
    exact hsubA.congr_deriv (by ring)
  have hPhi_d : HasDerivAt seedPhiTail ((1 / 4 : ℝ) * (deriv seedPi t * A t + seedPi t * dA)) t := by
    have hp := (hPi_d.fun_mul hA_d).const_mul (1 / 4 : ℝ)
    have hfn : (fun τ => (1 / 4 : ℝ) * (seedPi τ * A τ)) = seedPhiTail :=
      funext fun τ => by unfold seedPhiTail; dsimp only [A]; ring
    rw [hfn] at hp
    exact hp.congr_deriv (by ring)
  rw [hPhi_d.deriv]
  have hAt_abs : |A t| ≤ 25 := by
    dsimp only [A]
    set X := (Real.sqrt (seedW t))⁻¹ * seedT t
    have h6 : 6 * (Real.sqrt (seedW t))⁻¹ * seedT t = 6 * X := by dsimp only [X]; ring
    rw [h6]
    have hlin_lo : -(1 / 2 : ℝ) ≤ -1 / 2 + 6 * X := by linarith
    have hlin_hi : -1 / 2 + 6 * X ≤ 0 := by linarith
    have hp_lo : -(7 / 10 : ℝ) ≤ (-1 / 2 + 6 * X) * seedPi t := by nlinarith
    have hp_hi : (-1 / 2 + 6 * X) * seedPi t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlin_hi (by linarith)
    have hT2 : (seedT t) ^ 2 ≤ (121 / 100 : ℝ) := by nlinarith
    have hT2_nn : 0 ≤ (seedT t) ^ 2 := sq_nonneg _
    rw [abs_le]; constructor <;> linarith
  have hdA_abs : |dA| ≤ 1500 := by
    dsimp only [dA]
    have p1 : |6 * (ds * seedT t + (Real.sqrt (seedW t))⁻¹ * deriv seedT t) * seedPi t| ≤ 966 := by
      have : 6 * (ds * seedT t + (Real.sqrt (seedW t))⁻¹ * deriv seedT t) * seedPi t =
          (6 * seedPi t) * (ds * seedT t + (Real.sqrt (seedW t))⁻¹ * deriv seedT t) := by ring
      rw [this, abs_mul, abs_of_pos (by linarith)]
      nlinarith
    have p2 : |(-1 / 2 + 6 * (Real.sqrt (seedW t))⁻¹ * seedT t) * deriv seedPi t| ≤ 140 := by
      rw [abs_mul]
      have : |-1 / 2 + 6 * (Real.sqrt (seedW t))⁻¹ * seedT t| ≤ 14 := by
        set X := (Real.sqrt (seedW t))⁻¹ * seedT t
        have h6 : 6 * (Real.sqrt (seedW t))⁻¹ * seedT t = 6 * X := by dsimp only [X]; ring
        rw [h6, abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg (deriv seedPi t)]
    have p3 : |8 * seedT t * deriv seedT t| ≤ 264 := by
      have hrew : 8 * seedT t * deriv seedT t = (4 : ℝ) * (2 * seedT t * deriv seedT t) := by ring
      have ha4 : |(4 : ℝ)| = 4 := by norm_num
      rw [hrew, abs_mul, ha4]
      linarith [h1_T]
    have t1 := abs_sub
      (6 * (ds * seedT t + (Real.sqrt (seedW t))⁻¹ * deriv seedT t) * seedPi t +
        (-1 / 2 + 6 * (Real.sqrt (seedW t))⁻¹ * seedT t) * deriv seedPi t)
      (8 * seedT t * deriv seedT t)
    have t2 := abs_add_le
      (6 * (ds * seedT t + (Real.sqrt (seedW t))⁻¹ * deriv seedT t) * seedPi t)
      ((-1 / 2 + 6 * (Real.sqrt (seedW t))⁻¹ * seedT t) * deriv seedPi t)
    linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have q1 : |deriv seedPi t * A t| ≤ 250 := by
    rw [abs_mul]; nlinarith [abs_nonneg (deriv seedPi t), abs_nonneg (A t)]
  have q2 : |seedPi t * dA| ≤ 2100 := by
    rw [abs_mul, abs_of_pos (by linarith)]; nlinarith [abs_nonneg dA]
  have q3 := abs_add_le (deriv seedPi t * A t) (seedPi t * dA)
  linarith

private lemma tail_exp_decay_bounds :
    ∃ C_tail : ℝ, 0 ≤ C_tail ∧
      ∀ t : ℝ, (11 / 2 : ℝ) ≤ t →
        |seedW t - 1| ≤ C_tail * Real.exp (-t / 2) ∧
        |deriv seedW t| ≤ C_tail * Real.exp (-t / 2) ∧
        |deriv (deriv seedW) t| ≤ C_tail * Real.exp (-t / 2) ∧
        |seedS1 t| ≤ C_tail * Real.exp (-(5 / 4 : ℝ) * t) ∧
        |deriv seedS1 t| ≤ C_tail * Real.exp (-(5 / 4 : ℝ) * t) := by
  let Cq : ℝ := 7 * Real.exp (11 / 4 : ℝ)
  have hCq_pos : 0 < Cq := by dsimp only [Cq]; positivity
  have hq_exp : ∀ t : ℝ, (11 / 2 : ℝ) ≤ t → seedQS1Sq t ≤ Cq * Real.exp (-t / 2) := by
    intro t ht
    rw [seedQS1Sq_tail_eq ht]
    have hexp_split : Real.exp (-(1 / 2 : ℝ) * (t - (11 / 2 : ℝ))) =
        Real.exp (11 / 4 : ℝ) * Real.exp (-t / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    have hlt7 := (seedQS1Sq_tail_bounds (le_refl (11 / 2 : ℝ))).2
    calc seedQS1Sq (11 / 2 : ℝ) * (Real.exp (11 / 4 : ℝ) * Real.exp (-t / 2))
        ≤ 7 * (Real.exp (11 / 4 : ℝ) * Real.exp (-t / 2)) :=
          mul_le_mul_of_nonneg_right (le_of_lt hlt7) (by positivity)
      _ = Cq * Real.exp (-t / 2) := by dsimp only [Cq]; ring
  set fint : ℝ → ℝ := fun s => Real.exp s * (seedW s - 1)
  have hfint_d : ∀ s : ℝ,
      HasDerivAt fint (Real.exp s * (seedW s - 1 + deriv seedW s)) s := by
    intro s
    have hW_d : HasDerivAt (fun τ => seedW τ - 1) (deriv seedW s) s :=
      ((contDiff_seedW.differentiable (by simp) s).hasDerivAt).sub_const 1
    convert (Real.hasDerivAt_exp s).mul hW_d using 1
    ring
  have hfint_tail_bound : ∀ s : ℝ, (11 / 2 : ℝ) ≤ s →
      |Real.exp s * (seedW s - 1 + deriv seedW s)| ≤ 3 * Cq * Real.exp (s / 2) := by
    intro s hs
    have hsig : seedSigma s = (5 / 4 : ℝ) := seedSigma_eq_five_fourths_of_ge (by linarith)
    have hid : seedW s - 1 + deriv seedW s = seedQS1Sq s * seedPhiTail s := by
      rw [(hasDerivAt_seedW s).deriv, hsig]; unfold seedPhiTail; ring
    rw [hid, abs_mul, abs_mul, abs_of_pos (Real.exp_pos s),
      abs_of_pos (seedQS1Sq_tail_bounds hs).1]
    have hPhi := (tail_core_deriv_bounds hs).2.2.2.2.2.2.2.2.2.2.2.1
    have hq := hq_exp s hs
    have hexp_half : Real.exp s * (Cq * Real.exp (-s / 2)) = Cq * Real.exp (s / 2) := by
      rw [← mul_assoc, mul_comm (Real.exp s) Cq, mul_assoc, ← Real.exp_add]
      congr 2; ring
    calc Real.exp s * (seedQS1Sq s * |seedPhiTail s|)
        ≤ Real.exp s * ((Cq * Real.exp (-s / 2)) * 3) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos s))
          exact mul_le_mul hq hPhi (abs_nonneg _) (by positivity)
      _ = 3 * (Real.exp s * (Cq * Real.exp (-s / 2))) := by ring
      _ = 3 * Cq * Real.exp (s / 2) := by rw [hexp_half]; ring
  set ghi : ℝ → ℝ := fun s => fint s - 6 * Cq * Real.exp (s / 2)
  set glo : ℝ → ℝ := fun s => fint s + 6 * Cq * Real.exp (s / 2)
  have h6exp_d : ∀ s : ℝ,
      HasDerivAt (fun τ => 6 * Cq * Real.exp (τ / 2)) (3 * Cq * Real.exp (s / 2)) s := by
    intro s
    have hhalf : HasDerivAt (fun τ : ℝ => τ / 2) (1 / 2 : ℝ) s := by
      simpa using (hasDerivAt_id s).div_const (2 : ℝ)
    convert (hhalf.exp).const_mul (6 * Cq) using 1
    ring
  have hghi_d : ∀ s : ℝ,
      HasDerivAt ghi (Real.exp s * (seedW s - 1 + deriv seedW s) - 3 * Cq * Real.exp (s / 2)) s :=
    fun s => (hfint_d s).sub (h6exp_d s)
  have hglo_d : ∀ s : ℝ,
      HasDerivAt glo (Real.exp s * (seedW s - 1 + deriv seedW s) + 3 * Cq * Real.exp (s / 2)) s :=
    fun s => (hfint_d s).add (h6exp_d s)
  have hanti : AntitoneOn ghi (Ici (11 / 2 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (11 / 2 : ℝ))
    · exact (show Differentiable ℝ ghi from fun s => (hghi_d s).differentiableAt).continuous.continuousOn
    · exact (show Differentiable ℝ ghi from fun s => (hghi_d s).differentiableAt).differentiableOn
    · intro s hs
      rw [(hghi_d s).deriv]
      have hmem : (11 / 2 : ℝ) ≤ s := (interior_subset hs)
      linarith [(abs_le.mp (hfint_tail_bound s hmem)).2]
  have hmono : MonotoneOn glo (Ici (11 / 2 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (11 / 2 : ℝ))
    · exact (show Differentiable ℝ glo from fun s => (hglo_d s).differentiableAt).continuous.continuousOn
    · exact (show Differentiable ℝ glo from fun s => (hglo_d s).differentiableAt).differentiableOn
    · intro s hs
      rw [(hglo_d s).deriv]
      have hmem : (11 / 2 : ℝ) ≤ s := (interior_subset hs)
      linarith [(abs_le.mp (hfint_tail_bound s hmem)).1]
  let CW0 : ℝ := Real.exp (11 / 4 : ℝ) * |seedW (11 / 2 : ℝ) - 1| + 6 * Cq
  let CW1 : ℝ := CW0 + 3 * Cq
  let CW2 : ℝ := CW1 + 602 * Cq
  let CS0 : ℝ := 3 * Real.exp (55 / 8 : ℝ)
  let CS1 : ℝ := (15 / 4 : ℝ) * Real.exp (55 / 8 : ℝ)
  let C_tail : ℝ := CW2 + CS0 + CS1
  have hC_nn : 0 ≤ C_tail := by
    dsimp only [C_tail, CW2, CW1, CW0, CS0, CS1]
    positivity
  refine ⟨C_tail, hC_nn, fun t ht => ?_⟩
  have hmem0 : (11 / 2 : ℝ) ∈ Ici (11 / 2 : ℝ) := le_rfl
  have hW_sub : |seedW t - 1| ≤ CW0 * Real.exp (-t / 2) := by
    have hhi := hanti hmem0 ht ht
    have hlo := hmono hmem0 ht ht
    dsimp only [ghi, glo, fint] at hhi hlo
    have hexp11_pos : 0 < 6 * Cq * Real.exp ((11 / 2 : ℝ) / 2) := by positivity
    have hfint_abs : |Real.exp t * (seedW t - 1)| ≤
        Real.exp (11 / 2 : ℝ) * |seedW (11 / 2 : ℝ) - 1| + 6 * Cq * Real.exp (t / 2) := by
      have habs0 : |Real.exp (11 / 2 : ℝ) * (seedW (11 / 2 : ℝ) - 1)| =
          Real.exp (11 / 2 : ℝ) * |seedW (11 / 2 : ℝ) - 1| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have h1 := le_abs_self (Real.exp (11 / 2 : ℝ) * (seedW (11 / 2 : ℝ) - 1))
      have h2 := neg_le_abs (Real.exp (11 / 2 : ℝ) * (seedW (11 / 2 : ℝ) - 1))
      rw [habs0] at h1 h2
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hmul := mul_le_mul_of_nonneg_left hfint_abs (le_of_lt (Real.exp_pos (-t)))
    have hlhs : Real.exp (-t) * |Real.exp t * (seedW t - 1)| = |seedW t - 1| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos t), ← mul_assoc, ← Real.exp_add]
      norm_num
    rw [hlhs, mul_add] at hmul
    have hr1 : Real.exp (-t) * (Real.exp (11 / 2 : ℝ) * |seedW (11 / 2 : ℝ) - 1|) ≤
        (Real.exp (11 / 4 : ℝ) * |seedW (11 / 2 : ℝ) - 1|) * Real.exp (-t / 2) := by
      have hexp_le : Real.exp (-t + (11 / 2 : ℝ)) ≤ Real.exp ((11 / 4 : ℝ) + (-t / 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_add, Real.exp_add] at hexp_le
      calc Real.exp (-t) * (Real.exp (11 / 2 : ℝ) * |seedW (11 / 2 : ℝ) - 1|)
          = (Real.exp (-t) * Real.exp (11 / 2 : ℝ)) * |seedW (11 / 2 : ℝ) - 1| := by ring
        _ ≤ (Real.exp (11 / 4 : ℝ) * Real.exp (-t / 2)) * |seedW (11 / 2 : ℝ) - 1| :=
            mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
        _ = (Real.exp (11 / 4 : ℝ) * |seedW (11 / 2 : ℝ) - 1|) * Real.exp (-t / 2) := by ring
    have hr2 : Real.exp (-t) * (6 * Cq * Real.exp (t / 2)) = 6 * Cq * Real.exp (-t / 2) := by
      calc Real.exp (-t) * (6 * Cq * Real.exp (t / 2))
          = 6 * Cq * (Real.exp (-t) * Real.exp (t / 2)) := by ring
        _ = 6 * Cq * Real.exp (-t / 2) := by rw [← Real.exp_add]; congr 2; ring
    rw [hr2] at hmul
    dsimp only [CW0]
    linarith
  have hsig_t : seedSigma t = (5 / 4 : ℝ) := seedSigma_eq_five_fourths_of_ge (by linarith)
  have hPhi_t := (tail_core_deriv_bounds ht).2.2.2.2.2.2.2.2.2.2.2.1
  have hdPhi_t := (tail_phi_deriv_bound ht)
  have hdW_t : |deriv seedW t| ≤ CW1 * Real.exp (-t / 2) := by
    have heq : deriv seedW t = -(seedW t - 1) + seedQS1Sq t * seedPhiTail t := by
      rw [(hasDerivAt_seedW t).deriv, hsig_t]; unfold seedPhiTail; ring
    rw [heq]
    have h1 := abs_add_le (-(seedW t - 1)) (seedQS1Sq t * seedPhiTail t)
    rw [abs_neg] at h1
    have h2 : |seedQS1Sq t * seedPhiTail t| ≤ 3 * Cq * Real.exp (-t / 2) := by
      rw [abs_mul, abs_of_pos (seedQS1Sq_tail_bounds ht).1]
      have hq := hq_exp t ht
      calc seedQS1Sq t * |seedPhiTail t|
          ≤ (Cq * Real.exp (-t / 2)) * 3 := mul_le_mul hq hPhi_t (abs_nonneg _) (by positivity)
        _ = 3 * Cq * Real.exp (-t / 2) := by ring
    dsimp only [CW1]
    linarith
  have hddW_t : |deriv (deriv seedW) t| ≤ CW2 * Real.exp (-t / 2) := by
    have hev : deriv seedW =ᶠ[𝓝 t] (fun s => (1 - seedW s) + seedQS1Sq s * seedPhiTail s) := by
      refine Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : (1 : ℝ) < t)) fun s hs => ?_
      rw [(hasDerivAt_seedW s).deriv, seedSigma_eq_five_fourths_of_ge (le_of_lt hs)]
      unfold seedPhiTail; ring
    have hq_d : HasDerivAt seedQS1Sq (-(1 / 2 : ℝ) * seedQS1Sq t) t := by
      unfold seedQS1Sq
      have hlin_d : HasDerivAt (fun s => 2 * s - 2 * seedIsig s) (2 - 2 * seedSigma t) t := by
        have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
          simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
        have h2 : HasDerivAt (fun s : ℝ => 2 * seedIsig s) (2 * seedSigma t) t :=
          (hasDerivAt_seedIsig t).const_mul (2 : ℝ)
        exact h1.sub h2
      convert (hlin_d.exp).const_mul (3969 / 100 : ℝ) using 1
      rw [hsig_t]; ring
    have hPhi_cd : ContDiff ℝ (⊤ : ℕ∞) seedPhiTail := by
      unfold seedPhiTail
      have hs : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ => (Real.sqrt (seedW τ))⁻¹) := by
        have hsqrt : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ => Real.sqrt (seedW τ)) := by
          rw [contDiff_iff_contDiffAt]; intro τ
          exact contDiff_seedW.contDiffAt.sqrt
            (ne_of_gt (lt_of_lt_of_le (by norm_num) (seedW_bounds τ).1))
        rw [contDiff_iff_contDiffAt]; intro τ
        exact hsqrt.contDiffAt.inv
          (ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (seedW_bounds τ).1)))
      exact (contDiff_const.mul contDiff_seedPi).mul
        (((contDiff_const.add ((contDiff_const.mul hs).mul contDiff_seedT)).mul
          contDiff_seedPi).sub (contDiff_const.mul (contDiff_seedT.pow 2)))
    have hPhi_d : HasDerivAt seedPhiTail (deriv seedPhiTail t) t :=
      (hPhi_cd.differentiable (by simp) t).hasDerivAt
    have hW_d : HasDerivAt (fun s => 1 - seedW s) (-deriv seedW t) t :=
      ((contDiff_seedW.differentiable (by simp) t).hasDerivAt).const_sub 1
    have hrhs_d : HasDerivAt (fun s => (1 - seedW s) + seedQS1Sq s * seedPhiTail s)
        (-deriv seedW t + ((-(1 / 2 : ℝ) * seedQS1Sq t) * seedPhiTail t +
          seedQS1Sq t * deriv seedPhiTail t)) t :=
      hW_d.add (hq_d.mul hPhi_d)
    rw [(hrhs_d.congr_of_eventuallyEq hev).deriv]
    have hq := hq_exp t ht
    have hq_pos := (seedQS1Sq_tail_bounds ht).1
    have hp1 : |(-(1 / 2 : ℝ) * seedQS1Sq t) * seedPhiTail t| ≤ 2 * Cq * Real.exp (-t / 2) := by
      have : (-(1 / 2 : ℝ) * seedQS1Sq t) * seedPhiTail t =
          (-(1 / 2 : ℝ)) * (seedQS1Sq t * seedPhiTail t) := by ring
      rw [this, abs_mul, abs_mul, abs_of_pos hq_pos]
      have ha12 : |-(1 / 2 : ℝ)| = (1 / 2 : ℝ) := by norm_num
      rw [ha12]
      have hm : seedQS1Sq t * |seedPhiTail t| ≤ (Cq * Real.exp (-t / 2)) * 3 :=
        mul_le_mul hq hPhi_t (abs_nonneg _) (by positivity)
      nlinarith [Real.exp_pos (-t / 2)]
    have hp2 : |seedQS1Sq t * deriv seedPhiTail t| ≤ 600 * Cq * Real.exp (-t / 2) := by
      rw [abs_mul, abs_of_pos hq_pos]
      calc seedQS1Sq t * |deriv seedPhiTail t|
          ≤ (Cq * Real.exp (-t / 2)) * 600 :=
            mul_le_mul hq hdPhi_t (abs_nonneg _) (by positivity)
        _ = 600 * Cq * Real.exp (-t / 2) := by ring
    have t1 := abs_add_le (-deriv seedW t)
      ((-(1 / 2 : ℝ) * seedQS1Sq t) * seedPhiTail t + seedQS1Sq t * deriv seedPhiTail t)
    have t2 := abs_add_le ((-(1 / 2 : ℝ) * seedQS1Sq t) * seedPhiTail t)
      (seedQS1Sq t * deriv seedPhiTail t)
    rw [abs_neg] at t1
    dsimp only [CW2]
    linarith
  have hS1_t : |seedS1 t| ≤ CS0 * Real.exp (-(5 / 4 : ℝ) * t) := by
    have hplat : ∀ s ∈ Icc (11 / 2 : ℝ) t, seedSigma s = (5 / 4 : ℝ) :=
      fun s hs => seedSigma_eq_five_fourths_of_ge (by linarith [hs.1])
    have hlin := seedIsig_linear_on_plateau hplat t ⟨ht, le_rfl⟩
    have hIsig_nn : 0 ≤ seedIsig (11 / 2 : ℝ) := by
      have h0 : seedIsig 0 = 0 := seedIsig_eq_zero_of_nonpos le_rfl
      linarith [(seedIsig_sub_bounds (a := 0) (b := 11 / 2) (by norm_num)).1]
    have hneg_le : -seedIsig t ≤ (55 / 8 : ℝ) + (-(5 / 4 : ℝ) * t) := by linarith
    unfold seedS1
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have ha3 : |(-3 : ℝ)| = 3 := by norm_num
    rw [ha3]
    have hexp := Real.exp_le_exp.mpr hneg_le
    rw [Real.exp_add] at hexp
    calc 3 * Real.exp (-seedIsig t)
        ≤ 3 * (Real.exp (55 / 8 : ℝ) * Real.exp (-(5 / 4 : ℝ) * t)) :=
          mul_le_mul_of_nonneg_left hexp (by norm_num)
      _ = CS0 * Real.exp (-(5 / 4 : ℝ) * t) := by dsimp only [CS0]; ring
  have hdS1_t : |deriv seedS1 t| ≤ CS1 * Real.exp (-(5 / 4 : ℝ) * t) := by
    rw [(hasDerivAt_seedS1 t).deriv, hsig_t, abs_mul]
    have ha54 : |-(5 / 4 : ℝ)| = (5 / 4 : ℝ) := by norm_num
    rw [ha54]
    calc (5 / 4 : ℝ) * |seedS1 t|
        ≤ (5 / 4 : ℝ) * (CS0 * Real.exp (-(5 / 4 : ℝ) * t)) :=
          mul_le_mul_of_nonneg_left hS1_t (by norm_num)
      _ = CS1 * Real.exp (-(5 / 4 : ℝ) * t) := by dsimp only [CS1, CS0]; ring
  have hCS_nn : 0 ≤ CS0 + CS1 := by dsimp only [CS0, CS1]; positivity
  have hCW0_le : CW0 ≤ C_tail := by
    dsimp only [C_tail, CW2, CW1]; linarith [hCq_pos, hCS_nn]
  have hCW1_le : CW1 ≤ C_tail := by
    dsimp only [C_tail, CW2]; linarith [hCq_pos, hCS_nn]
  have hCW2_le : CW2 ≤ C_tail := by dsimp only [C_tail]; linarith [hCS_nn]
  have hCS0_le : CS0 ≤ C_tail := by
    have : 0 ≤ CS1 := by dsimp only [CS1]; positivity
    have : 0 ≤ CW2 := by
      have : 0 ≤ CW0 := by dsimp only [CW0]; positivity
      have : 0 ≤ CW1 := by dsimp only [CW1]; positivity
      dsimp only [CW2]; positivity
    dsimp only [C_tail]; linarith
  have hCS1_le : CS1 ≤ C_tail := by
    have : 0 ≤ CS0 := by dsimp only [CS0]; positivity
    have : 0 ≤ CW2 := by
      have : 0 ≤ CW0 := by dsimp only [CW0]; positivity
      have : 0 ≤ CW1 := by dsimp only [CW1]; positivity
      dsimp only [CW2]; positivity
    dsimp only [C_tail]; linarith
  exact ⟨hW_sub.trans (mul_le_mul_of_nonneg_right hCW0_le (le_of_lt (Real.exp_pos _))),
    hdW_t.trans (mul_le_mul_of_nonneg_right hCW1_le (le_of_lt (Real.exp_pos _))),
    hddW_t.trans (mul_le_mul_of_nonneg_right hCW2_le (le_of_lt (Real.exp_pos _))),
    hS1_t.trans (mul_le_mul_of_nonneg_right hCS0_le (le_of_lt (Real.exp_pos _))),
    hdS1_t.trans (mul_le_mul_of_nonneg_right hCS1_le (le_of_lt (Real.exp_pos _)))⟩

private lemma extend_exp_decay_from_tail {f : ℝ → ℝ} {α C_tail : ℝ}
    (hf : Continuous f) (htail : ∀ t : ℝ, (11 / 2 : ℝ) ≤ t → |f t| ≤ C_tail * Real.exp (-α * t)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, (-1 : ℝ) ≤ t → |f t| ≤ C * Real.exp (-α * t) := by
  let g : ℝ → ℝ := fun t => f t * Real.exp (α * t)
  have hg : Continuous g :=
    hf.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) (11 / 2 : ℝ)) hg.continuousOn
  let C : ℝ := max 1 (max M C_tail)
  refine ⟨C, le_max_left _ _, fun t ht => ?_⟩
  rcases le_or_gt (11 / 2 : ℝ) t with hge | hlt
  · exact (htail t hge).trans
      (mul_le_mul_of_nonneg_right ((le_max_right M C_tail).trans (le_max_right 1 _))
        (le_of_lt (Real.exp_pos _)))
  · have hmem : t ∈ Icc (-1 : ℝ) (11 / 2 : ℝ) := ⟨ht, le_of_lt hlt⟩
    have hb := hM t hmem
    rw [Real.norm_eq_abs] at hb
    dsimp only [g] at hb
    rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hb
    have hmul := mul_le_mul_of_nonneg_right hb (le_of_lt (Real.exp_pos (-α * t)))
    have hlhs : |f t| * Real.exp (α * t) * Real.exp (-α * t) = |f t| := by
      rw [mul_assoc, ← Real.exp_add]
      have : α * t + -α * t = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    rw [hlhs] at hmul
    exact hmul.trans
      (mul_le_mul_of_nonneg_right ((le_max_left M C_tail).trans (le_max_right 1 _))
        (le_of_lt (Real.exp_pos _)))

private lemma extend_global_bound {f : ℝ → ℝ} {C_tail : ℝ}
    (hf : Continuous f)
    (hzero : ∀ t : ℝ, t < 0 → f t = 0)
    (htail : ∀ t : ℝ, (11 / 2 : ℝ) ≤ t → |f t| ≤ C_tail) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, |f t| ≤ C := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (11 / 2 : ℝ)) hf.continuousOn
  let C : ℝ := max 1 (max M C_tail)
  refine ⟨C, le_max_left _ _, fun t => ?_⟩
  rcases lt_or_ge t 0 with hneg | hnn
  · rw [hzero t hneg, abs_zero]
    exact le_trans zero_le_one (le_max_left _ _)
  · rcases le_or_gt (11 / 2 : ℝ) t with hge | hlt
    · exact (htail t hge).trans ((le_max_right M C_tail).trans (le_max_right 1 _))
    · have hb := hM t ⟨hnn, le_of_lt hlt⟩
      rw [Real.norm_eq_abs] at hb
      exact hb.trans ((le_max_left M C_tail).trans (le_max_right 1 _))

/-- Uniform asymptotic decay of `W - 1, W', W'', S₁, S₁'` on `[-1, ∞)` and global first-derivative
bounds for `σ, W, Π, T, ρ` on `ℝ`. -/
theorem exists_seed_global_decay :
    ∃ C_ode : ℝ, 1 ≤ C_ode ∧
      (∀ t : ℝ, (-1 : ℝ) ≤ t →
        |seedW t - 1| ≤ C_ode * Real.exp (-t / 2) ∧
        |deriv seedW t| ≤ C_ode * Real.exp (-t / 2) ∧
        |deriv (deriv seedW) t| ≤ C_ode * Real.exp (-t / 2) ∧
        |seedS1 t| ≤ C_ode * Real.exp (-(5 / 4 : ℝ) * t) ∧
        |deriv seedS1 t| ≤ C_ode * Real.exp (-(5 / 4 : ℝ) * t)) ∧
      (∀ t : ℝ,
        |deriv seedSigma t| ≤ C_ode ∧
        |deriv seedW t| ≤ C_ode ∧
        |deriv seedPi t| ≤ C_ode ∧
        |deriv seedT t| ≤ C_ode ∧
        |deriv seedRho t| ≤ C_ode) := by
  obtain ⟨Ct, _, htail⟩ := tail_exp_decay_bounds
  have hcW0 : Continuous (fun t => seedW t - 1) := contDiff_seedW.continuous.sub continuous_const
  have hcW1 : Continuous (deriv seedW) :=
    (contDiff_seedW.of_le (by simp)).continuous_deriv le_rfl
  have hcW2 : Continuous (deriv (deriv seedW)) := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv seedW) :=
      (contDiff_infty_iff_deriv.mp contDiff_seedW).2
    exact (h1.of_le (by simp)).continuous_deriv le_rfl
  have hcS0 : Continuous seedS1 := contDiff_seedS1.continuous
  have hcS1 : Continuous (deriv seedS1) :=
    (contDiff_seedS1.of_le (by simp)).continuous_deriv le_rfl
  have hcSig1 : Continuous (deriv seedSigma) :=
    (contDiff_seedSigma.of_le (by simp)).continuous_deriv le_rfl
  have hcPi1 : Continuous (deriv seedPi) :=
    (contDiff_seedPi.of_le (by simp)).continuous_deriv le_rfl
  have hcT1 : Continuous (deriv seedT) :=
    (contDiff_seedT.of_le (by simp)).continuous_deriv le_rfl
  have hcRho1 : Continuous (deriv seedRho) :=
    (contDiff_seedRho.of_le (by simp)).continuous_deriv le_rfl
  obtain ⟨C1, hC1, hb1⟩ := extend_exp_decay_from_tail (α := 1 / 2) hcW0
    (fun t ht => by convert (htail t ht).1 using 3; ring)
  obtain ⟨C2, _, hb2⟩ := extend_exp_decay_from_tail (α := 1 / 2) hcW1
    (fun t ht => by convert (htail t ht).2.1 using 3; ring)
  obtain ⟨C3, _, hb3⟩ := extend_exp_decay_from_tail (α := 1 / 2) hcW2
    (fun t ht => by convert (htail t ht).2.2.1 using 3; ring)
  obtain ⟨C4, _, hb4⟩ := extend_exp_decay_from_tail (α := 5 / 4) hcS0
    (fun t ht => (htail t ht).2.2.2.1)
  obtain ⟨C5, _, hb5⟩ := extend_exp_decay_from_tail (α := 5 / 4) hcS1
    (fun t ht => (htail t ht).2.2.2.2)
  have hzero_neg : ∀ (f : ℝ → ℝ) (c : ℝ), (∀ s ≤ 0, f s = c) → ∀ t < 0, deriv f t = 0 := by
    intro f c hfc t ht
    have hev : f =ᶠ[𝓝 t] (fun _ => c) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs => hfc s (le_of_lt hs)
    exact ((hasDerivAt_const t c).congr_of_eventuallyEq hev).deriv
  obtain ⟨C6, _, hb6⟩ := extend_global_bound hcSig1
    (hzero_neg seedSigma 0 fun _ hs => (seed_eq_kasner_of_nonpos hs).1)
    (fun t ht => by rw [(tail_core_deriv_bounds ht).1, abs_zero])
  obtain ⟨C7, _, hb7⟩ := extend_global_bound hcW1
    (hzero_neg seedW 1 fun _ hs => (seed_eq_kasner_of_nonpos hs).2.2.1)
    (fun t ht => (tail_core_deriv_bounds ht).2.2.2.2.2.2.2.2.2.2.2.2.1)
  obtain ⟨C8, _, hb8⟩ := extend_global_bound hcPi1
    (hzero_neg seedPi (4 / 3) fun _ hs => (seed_eq_kasner_of_nonpos hs).2.2.2.1)
    (fun t ht => (tail_core_deriv_bounds ht).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  obtain ⟨C9, _, hb9⟩ := extend_global_bound hcT1
    (hzero_neg seedT 1 fun _ hs => (seed_eq_kasner_of_nonpos hs).2.2.2.2.1)
    (fun t ht => (tail_core_deriv_bounds ht).2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  obtain ⟨C10, _, hb10⟩ := extend_global_bound hcRho1
    (hzero_neg seedRho (1 / 2) fun _ hs => (seed_eq_kasner_of_nonpos hs).2.2.2.2.2)
    (fun t ht => (tail_rho_deriv_bound ht))
  let C_ode : ℝ := C1 + C2 + C3 + C4 + C5 + C6 + C7 + C8 + C9 + C10
  have hpos_i : 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ C3 ∧ 0 ≤ C4 ∧ 0 ≤ C5 ∧
      0 ≤ C6 ∧ 0 ≤ C7 ∧ 0 ≤ C8 ∧ 0 ≤ C9 ∧ 0 ≤ C10 :=
    ⟨by linarith, le_trans (abs_nonneg _) (by simpa using hb2 0 (by norm_num)),
     le_trans (abs_nonneg _) (by simpa using hb3 0 (by norm_num)),
     le_trans (abs_nonneg _) (by simpa using hb4 0 (by norm_num)),
     le_trans (abs_nonneg _) (by simpa using hb5 0 (by norm_num)),
     le_trans (abs_nonneg _) (hb6 0),
     le_trans (abs_nonneg _) (hb7 0),
     le_trans (abs_nonneg _) (hb8 0),
     le_trans (abs_nonneg _) (hb9 0),
     le_trans (abs_nonneg _) (hb10 0)⟩
  rcases hpos_i with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩
  refine ⟨C_ode, by dsimp only [C_ode]; linarith, fun t ht => ?_, fun t => ?_⟩
  · have e1 : -(1 / 2 : ℝ) * t = -t / 2 := by ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · calc |seedW t - 1| ≤ C1 * Real.exp (-(1 / 2 : ℝ) * t) := hb1 t ht
        _ = C1 * Real.exp (-t / 2) := by rw [e1]
        _ ≤ C_ode * Real.exp (-t / 2) :=
            mul_le_mul_of_nonneg_right (by dsimp only [C_ode]; linarith) (le_of_lt (Real.exp_pos _))
    · calc |deriv seedW t| ≤ C2 * Real.exp (-(1 / 2 : ℝ) * t) := hb2 t ht
        _ = C2 * Real.exp (-t / 2) := by rw [e1]
        _ ≤ C_ode * Real.exp (-t / 2) :=
            mul_le_mul_of_nonneg_right (by dsimp only [C_ode]; linarith) (le_of_lt (Real.exp_pos _))
    · calc |deriv (deriv seedW) t| ≤ C3 * Real.exp (-(1 / 2 : ℝ) * t) := hb3 t ht
        _ = C3 * Real.exp (-t / 2) := by rw [e1]
        _ ≤ C_ode * Real.exp (-t / 2) :=
            mul_le_mul_of_nonneg_right (by dsimp only [C_ode]; linarith) (le_of_lt (Real.exp_pos _))
    · exact (hb4 t ht).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [C_ode]; linarith) (le_of_lt (Real.exp_pos _)))
    · exact (hb5 t ht).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [C_ode]; linarith) (le_of_lt (Real.exp_pos _)))
  · exact ⟨(hb6 t).trans (by dsimp only [C_ode]; linarith),
      (hb7 t).trans (by dsimp only [C_ode]; linarith),
      (hb8 t).trans (by dsimp only [C_ode]; linarith),
      (hb9 t).trans (by dsimp only [C_ode]; linarith),
      (hb10 t).trans (by dsimp only [C_ode]; linarith)⟩

/-- Certified handoff invariants at `t = 11/2` and on `[11/2, ∞)` used by the global
asymptotically flat radial seed extension `GlobalSeedODE.lean`. -/
theorem seed_handoff_at_eleven_halves :
    (∀ t : ℝ, (1 : ℝ) ≤ t → seedSigma t = (5 / 4 : ℝ)) ∧
    ((3 / 4 : ℝ) ≤ seedW (11 / 2 : ℝ) ∧ seedW (11 / 2 : ℝ) ≤ (4 / 5 : ℝ)) ∧
    ((1 : ℝ) ≤ seedPi (11 / 2 : ℝ) ∧ seedPi (11 / 2 : ℝ) ≤ (11 / 10 : ℝ)) ∧
    (0 < seedQS1Sq (11 / 2 : ℝ) ∧ seedQS1Sq (11 / 2 : ℝ) < 7) ∧
    (∀ t : ℝ, (11 / 2 : ℝ) ≤ t →
      seedQS1Sq t = seedQS1Sq (11 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (t - (11 / 2 : ℝ)))) ∧
    (∀ t : ℝ, (11 / 2 : ℝ) ≤ t →
      (1 / 5 : ℝ) < seedPi t ∧ seedPi t < (7 / 5 : ℝ) ∧
      0 < seedT t ∧
      (63 / 1000 : ℝ) < (Real.sqrt (seedW t))⁻¹ * seedT t ∧
      (Real.sqrt (seedW t))⁻¹ * seedT t < (19 / 250 : ℝ)) ∧
    (∀ t : ℝ, (1 / 100 : ℝ) ≤ seedDiscRRaw (seedSigma t) ((Real.sqrt (seedW t))⁻¹) (seedT t)) := by
  have hterm := seed_terminal_at_eleven_halves
  rcases hterm.2.2.2.2.2.2.2.2.2.2 with ⟨hw0, hw1, hpi0, hpi1⟩
  refine ⟨fun _ ht => seedSigma_eq_five_fourths_of_ge ht,
    ⟨hw0, hw1⟩, ⟨hpi0, hpi1⟩, ⟨hterm.2.1, hterm.2.2.1⟩,
    fun _ ht => seedQS1Sq_tail_eq ht, fun t ht => ?_, seedDiscR_ge_one_hundredth⟩
  have ho := seedTailBoxOpen_of_ge_eleven_halves t ht
  rcases ho with ⟨hW0, _, hPi0, hPi1, hT_pos, hX0, hX1⟩
  change (1 / 2 : ℝ) < seedW t at hW0
  change (1 / 5 : ℝ) < seedPi t at hPi0
  change seedPi t < (7 / 5 : ℝ) at hPi1
  change (0 : ℝ) < seedT t at hT_pos
  change (63 / 1000 : ℝ) ^ 2 * seedW t < (seedT t) ^ 2 at hX0
  change (seedT t) ^ 2 < (19 / 250 : ℝ) ^ 2 * seedW t at hX1
  have hW_pos : 0 < seedW t := by linarith
  set X : ℝ := (Real.sqrt (seedW t))⁻¹ * seedT t
  have hX_pos : 0 < X := mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hW_pos)) hT_pos
  have hX_sq : X ^ 2 * seedW t = (seedT t) ^ 2 := by
    dsimp only [X]
    rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hW_pos), mul_comm ((seedW t)⁻¹),
      mul_assoc, inv_mul_cancel₀ (ne_of_gt hW_pos), mul_one]
  have hsq_lo : (63 / 1000 : ℝ) ^ 2 < X ^ 2 :=
    lt_of_mul_lt_mul_right (by rw [hX_sq]; exact hX0) (le_of_lt hW_pos)
  have hlo : (63 / 1000 : ℝ) < X :=
    (sq_lt_sq₀ (by norm_num) (le_of_lt hX_pos)).mp hsq_lo
  have hsq_hi : X ^ 2 < (19 / 250 : ℝ) ^ 2 :=
    lt_of_mul_lt_mul_right (by rw [hX_sq]; exact hX1) (le_of_lt hW_pos)
  have hhi : X < (19 / 250 : ℝ) :=
    (sq_lt_sq₀ (le_of_lt hX_pos) (by norm_num)).mp hsq_hi
  exact ⟨hPi0, hPi1, hT_pos, hlo, hhi⟩

end TruthMines.VacuumTrappedSurfaces
