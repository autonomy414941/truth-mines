module

public import TruthMines.TsallisMutualInformation.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Strict Relative Convexity of Binary Shannon Entropy Over Order-1/2 Tsallis Entropy

Complete machine-checked proof of Lemma 3.8 of Javanmard, Mirrokni, and Woodruff (`arXiv:2612.11578`)
and its strict relative-convexity consequence:

1. **Closed-form algebraic factorization (`binEntropy_eq_Psi_s1` and `binEntropy_eq_Gamma_D`)**:
   Binary Shannon entropy `h₂(p) = -p log p - (1 - p) log(1 - p)` factors on `[0, 1]` as
   `h₂(p) = Ψ(s₁(p)) = Γ(D(2p - 1))`, where
   `Ψ(s) = h₂((1 - √(1 - s²(s + 2)²)) / 2)` on `[0, √2 - 1]` and
   `Γ(u) = h₂((1 - u √(2 - u²)) / 2)` on `[1, √2]`.
2. **Strict monotonicity and strict convexity (`Psi_strictMonoOn`, `Psi_strictConvexOn`)**:
   On `u ∈ (1, √2)`, `Γ'(u) > 0` and `Γ''(u) > 2(u² - 1) > 0`. Consequently `Γ` (resp. `Ψ`) is
   strictly increasing and strictly convex on `[1, √2]` (resp. `[0, √2 - 1]`).
3. **Pointwise and global implication with automatic dictator rigidity
   (`shannonMI_le_and_dictator_of_DDeficit_le`, `unbalanced_courtade_kumar_of_tsallisMI`)**:
   For *any* correlation `ρ ∈ [-1, 1]` and *any* `{0, 1}` Boolean function `g`, the nonstrict
   order-1/2 Tsallis mutual information bound
   `I_{1/2}^{Tsallis}(g(X); Y) ≤ b(1/2) - b(d(ρ))`
   implies *both* the General Unbalanced Courtade–Kumar inequality
   `I(g(X); Y) ≤ log 2 - h₂(d(ρ))`
   *and* strict dictator/anti-dictator uniqueness for `0 < |ρ| < 1` (without requiring equality
   rigidity on the Tsallis side), combining strict convexity of `Γ` with the Parseval second-moment
   dictator characterization `isDictator_of_E_T_sq_eq`.
-/

@[expose] public section

namespace TruthMines.TsallisMutualInformation

open Finset Real TruthMines.Core.BooleanAnalysis

/-! ## Algebraic Factorization `h₂(p) = Ψ(s₁(p)) = Γ(D(2p - 1))` -/

/-- The positive bias/correlation coordinate `t(u) = u √(2 - u²) ∈ [0, 1]` for `u ∈ [1, √2]`. -/
noncomputable def tOfD (u : ℝ) : ℝ :=
  u * Real.sqrt (2 - u ^ 2)

/-- Binary Shannon entropy in the `D`-coordinate `u = 1 + s₁(p) ∈ [1, √2]`. -/
noncomputable def Gamma (u : ℝ) : ℝ :=
  binEntropy ((1 - tOfD u) / 2)

/-- Binary Shannon entropy in the `s₁`-coordinate `s = s₁(p) ∈ [0, √2 - 1]`
(Lemma 3.8 of `arXiv:2612.11578`). -/
noncomputable def Psi (s : ℝ) : ℝ :=
  binEntropy ((1 - Real.sqrt (1 - s ^ 2 * (s + 2) ^ 2)) / 2)

/-- Explicit first derivative of `Γ` on `(1, √2)`. -/
noncomputable def GammaDeriv (u : ℝ) : ℝ :=
  (u ^ 2 - 1) / Real.sqrt (2 - u ^ 2) * Real.log ((1 + tOfD u) / (1 - tOfD u))

/-- Explicit second derivative of `Γ` on `(1, √2)`. -/
noncomputable def GammaDeriv2 (u : ℝ) : ℝ :=
  u * (3 - u ^ 2) / Real.sqrt (2 - u ^ 2) ^ 3 * Real.log ((1 + tOfD u) / (1 - tOfD u)) -
    4 / (2 - u ^ 2)

theorem binEntropy_symm (p : ℝ) : binEntropy (1 - p) = binEntropy p := by
  unfold binEntropy
  have h : 1 - (1 - p) = p := by ring
  rw [h]
  ring

theorem binEntropy_zero : binEntropy 0 = 0 := by
  simp [binEntropy]

theorem binEntropy_one : binEntropy 1 = 0 := by
  simp [binEntropy]

theorem binEntropy_half : binEntropy (1 / 2) = Real.log 2 := by
  unfold binEntropy
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  have h2 : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
  rw [h1, h2, Real.log_inv]
  ring

theorem continuous_binEntropy : Continuous binEntropy := by
  have h : binEntropy = fun p : ℝ => -(p * Real.log p) - (1 - p) * Real.log (1 - p) := by
    funext p; unfold binEntropy; ring
  rw [h]
  exact Real.continuous_mul_log.neg.sub
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id'))

theorem continuous_tOfD : Continuous tOfD :=
  continuous_id'.mul ((continuous_const.sub (continuous_pow 2)).sqrt)

theorem continuous_Gamma : Continuous Gamma :=
  continuous_binEntropy.comp ((continuous_const.sub continuous_tOfD).div_const 2)

theorem continuous_Psi : Continuous Psi :=
  continuous_binEntropy.comp
    ((continuous_const.sub
      ((continuous_const.sub
        ((continuous_pow 2).mul ((continuous_id'.add continuous_const).pow 2))).sqrt)).div_const 2)

theorem Psi_eq_Gamma_add_one {s : ℝ} (hs0 : 0 ≤ s) :
    Psi s = Gamma (1 + s) := by
  unfold Psi Gamma tOfD
  have hu : 0 ≤ 1 + s := by linarith
  have hpoly : 1 - s ^ 2 * (s + 2) ^ 2 = (1 + s) ^ 2 * (2 - (1 + s) ^ 2) := by ring
  rw [hpoly, Real.sqrt_mul (sq_nonneg (1 + s)), Real.sqrt_sq hu]

theorem tOfD_D {t : ℝ} (ht : |t| ≤ 1) : tOfD (D t) = |t| := by
  unfold tOfD
  have ht2 : 0 ≤ 1 - t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have hu0 : 0 ≤ D t := D_nonneg t
  have hu2 : D t ^ 2 = 1 + Real.sqrt (1 - t ^ 2) := by
    unfold D; exact Real.sq_sqrt (by positivity)
  have hprod : D t ^ 2 * (2 - D t ^ 2) = t ^ 2 := by
    rw [hu2]
    have hr2 : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt ht2
    nlinarith
  calc D t * Real.sqrt (2 - D t ^ 2)
      = Real.sqrt (D t ^ 2) * Real.sqrt (2 - D t ^ 2) := by rw [Real.sqrt_sq hu0]
    _ = Real.sqrt (D t ^ 2 * (2 - D t ^ 2)) := (Real.sqrt_mul (sq_nonneg _) _).symm
    _ = Real.sqrt (t ^ 2) := by rw [hprod]
    _ = |t| := Real.sqrt_sq_eq_abs t

theorem Gamma_D_eq_binEntropy_bscCrossover {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    Gamma (D ρ) = binEntropy (bscCrossover ρ) := by
  unfold Gamma bscCrossover
  rw [tOfD_D hρ]

theorem Gamma_one : Gamma 1 = 0 := by
  have h := Gamma_D_eq_binEntropy_bscCrossover (ρ := 1) (by norm_num)
  rw [D_one] at h
  rw [h]
  unfold bscCrossover
  norm_num [binEntropy_zero]

theorem Gamma_sqrt_two : Gamma (Real.sqrt 2) = Real.log 2 := by
  have h := Gamma_D_eq_binEntropy_bscCrossover (ρ := 0) (by norm_num)
  rw [D_zero] at h
  rw [h]
  unfold bscCrossover
  norm_num [binEntropy_half]

/-- Exact `D`-coordinate factorization `h₂(p) = Γ(D(2p - 1))` for all `p ∈ [0, 1]`. -/
theorem binEntropy_eq_Gamma_D {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binEntropy p = Gamma (D (2 * p - 1)) := by
  have habs : |2 * p - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  unfold Gamma
  rw [tOfD_D habs]
  rcases le_or_gt 0 (2 * p - 1) with hpos | hneg
  · rw [abs_of_nonneg hpos, show (1 - (2 * p - 1)) / 2 = 1 - p by ring, binEntropy_symm]
  · rw [abs_of_neg hneg, show (1 - -(2 * p - 1)) / 2 = p by ring]

/-- **Lemma 3.8 (Factorization Identity, `arXiv:2612.11578`)**:
for all `p ∈ [0, 1]`, `h₂(p) = Ψ(s₁(p))`. -/
theorem binEntropy_eq_Psi_s1 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binEntropy p = Psi (s1 p) := by
  rw [Psi_eq_Gamma_add_one (s1_nonneg hp0 hp1), s1_eq_D hp0 hp1]
  have h : 1 + (D (2 * p - 1) - 1) = D (2 * p - 1) := by ring
  rw [h, ← binEntropy_eq_Gamma_D hp0 hp1]

/-! ## Calculus, Strict Monotonicity, and Strict Convexity on `[1, √2]` -/

private lemma u_bounds_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 1 (Real.sqrt 2)) :
    1 < u ^ 2 ∧ u ^ 2 < 2 ∧ 0 < 2 - u ^ 2 ∧ 0 < u ^ 2 - 1 ∧
      0 < tOfD u ∧ tOfD u < 1 ∧ 1 - tOfD u ^ 2 = (u ^ 2 - 1) ^ 2 := by
  obtain ⟨hu1, hu2⟩ := hu
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have husq1 : 1 < u ^ 2 := by nlinarith
  have husq2 : u ^ 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
  have h2u : 0 < 2 - u ^ 2 := by linarith
  have hu1' : 0 < u ^ 2 - 1 := by linarith
  have ht_pos : 0 < tOfD u := by
    unfold tOfD
    exact mul_pos (by linarith) (Real.sqrt_pos.mpr h2u)
  have ht_sq : 1 - tOfD u ^ 2 = (u ^ 2 - 1) ^ 2 := by
    unfold tOfD
    rw [mul_pow, Real.sq_sqrt h2u.le]
    ring
  have ht_lt1 : tOfD u < 1 := by
    have hsq_lt : tOfD u ^ 2 < 1 := by nlinarith
    nlinarith
  exact ⟨husq1, husq2, h2u, hu1', ht_pos, ht_lt1, ht_sq⟩

private lemma hasDerivAt_tOfD {u : ℝ} (hu : u ∈ Set.Ioo 1 (Real.sqrt 2)) :
    HasDerivAt tOfD (-2 * (u ^ 2 - 1) / Real.sqrt (2 - u ^ 2)) u := by
  obtain ⟨_, _, h2u, _, _, _, _⟩ := u_bounds_of_mem_Ioo hu
  have hpoly : HasDerivAt (fun x : ℝ => 2 - x ^ 2) (0 - 2 * u ^ (2 - 1)) u :=
    (hasDerivAt_const u 2).sub (hasDerivAt_pow 2 u)
  have hpoly' : HasDerivAt (fun x : ℝ => 2 - x ^ 2) (-2 * u) u := by
    convert hpoly using 1; ring
  have hsq : HasDerivAt (fun x : ℝ => Real.sqrt (2 - x ^ 2))
      ((-2 * u) / (2 * Real.sqrt (2 - u ^ 2))) u :=
    hpoly'.sqrt h2u.ne'
  have hmul : HasDerivAt tOfD
      (1 * Real.sqrt (2 - u ^ 2) + u * ((-2 * u) / (2 * Real.sqrt (2 - u ^ 2)))) u :=
    (hasDerivAt_id u).mul hsq
  convert hmul using 1
  have hr0 : Real.sqrt (2 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h2u).ne'
  have hr2 : Real.sqrt (2 - u ^ 2) ^ 2 = 2 - u ^ 2 := Real.sq_sqrt h2u.le
  field_simp
  nlinarith

private lemma hasDerivAt_binEntropy_half_sub {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt (fun x : ℝ => binEntropy ((1 - x) / 2))
      (-(1 / 2) * Real.log ((1 + t) / (1 - t))) t := by
  have hp1_pos : 0 < (1 - t) / 2 := by linarith
  have hp2_pos : 0 < (1 + t) / 2 := by linarith
  have hd1 : HasDerivAt (fun x : ℝ => (1 - x) / 2) (-1 / 2) t := by
    have h : HasDerivAt (fun x : ℝ => (1 - x) / 2) ((0 - 1) / 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div_const 2
    exact (show (0 - 1 : ℝ) / 2 = -1 / 2 by ring) ▸ h
  have hd2 : HasDerivAt (fun x : ℝ => (1 + x) / 2) (1 / 2) t := by
    have h : HasDerivAt (fun x : ℝ => (1 + x) / 2) ((0 + 1) / 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).div_const 2
    exact (show (0 + 1 : ℝ) / 2 = 1 / 2 by ring) ▸ h
  have hterm1 : HasDerivAt (fun x : ℝ => -(((1 - x) / 2) * Real.log ((1 - x) / 2)))
      (-((Real.log ((1 - t) / 2) + 1) * (-1 / 2))) t := by
    have h := HasDerivAt.comp t (Real.hasDerivAt_mul_log hp1_pos.ne') hd1
    exact h.neg
  have hterm2 : HasDerivAt (fun x : ℝ => ((1 + x) / 2) * Real.log ((1 + x) / 2))
      ((Real.log ((1 + t) / 2) + 1) * (1 / 2)) t := by
    have h := HasDerivAt.comp t (Real.hasDerivAt_mul_log hp2_pos.ne') hd2
    exact h
  have hsub : HasDerivAt (fun x : ℝ => -(((1 - x) / 2) * Real.log ((1 - x) / 2)) -
      ((1 + x) / 2) * Real.log ((1 + x) / 2))
      (-((Real.log ((1 - t) / 2) + 1) * (-1 / 2)) -
        (Real.log ((1 + t) / 2) + 1) * (1 / 2)) t :=
    hterm1.sub hterm2
  have hfun : (fun x : ℝ => -(((1 - x) / 2) * Real.log ((1 - x) / 2)) -
      ((1 + x) / 2) * Real.log ((1 + x) / 2)) =
      fun x : ℝ => binEntropy ((1 - x) / 2) := by
    funext x
    unfold binEntropy
    have e : 1 - (1 - x) / 2 = (1 + x) / 2 := by ring
    rw [e]
    ring
  rw [hfun] at hsub
  have hval : -((Real.log ((1 - t) / 2) + 1) * (-1 / 2)) -
      (Real.log ((1 + t) / 2) + 1) * (1 / 2) =
      -(1 / 2) * Real.log ((1 + t) / (1 - t)) := by
    have hdiv : ((1 + t) / 2) / ((1 - t) / 2) = (1 + t) / (1 - t) := by field_simp
    have hlog : Real.log ((1 + t) / (1 - t)) =
        Real.log ((1 + t) / 2) - Real.log ((1 - t) / 2) := by
      rw [← hdiv, Real.log_div hp2_pos.ne' hp1_pos.ne']
    rw [hlog]
    ring
  rwa [hval] at hsub

theorem hasDerivAt_Gamma {u : ℝ} (hu : u ∈ Set.Ioo 1 (Real.sqrt 2)) :
    HasDerivAt Gamma (GammaDeriv u) u := by
  obtain ⟨_, _, _, _, ht0, ht1, _⟩ := u_bounds_of_mem_Ioo hu
  have hH := hasDerivAt_binEntropy_half_sub (by linarith : -1 < tOfD u) ht1
  have ht := hasDerivAt_tOfD hu
  have hcomp : HasDerivAt Gamma
      ((-(1 / 2) * Real.log ((1 + tOfD u) / (1 - tOfD u))) *
        (-2 * (u ^ 2 - 1) / Real.sqrt (2 - u ^ 2))) u :=
    hH.comp u ht
  convert hcomp using 1
  unfold GammaDeriv
  ring

theorem GammaDeriv_pos {u : ℝ} (hu : u ∈ Set.Ioo 1 (Real.sqrt 2)) :
    0 < GammaDeriv u := by
  obtain ⟨_, _, h2u, hu1', ht0, ht1, _⟩ := u_bounds_of_mem_Ioo hu
  unfold GammaDeriv
  have hq : 1 < (1 + tOfD u) / (1 - tOfD u) := by
    rw [one_lt_div (by linarith)]
    linarith
  exact mul_pos (div_pos hu1' (Real.sqrt_pos.mpr h2u)) (Real.log_pos hq)

theorem two_mul_lt_log_one_add_div_one_sub {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    2 * t < Real.log ((1 + t) / (1 - t)) := by
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x
  have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
    intro x hx
    have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
    have hx2 : 1 - x ≠ 0 := by linarith [hx.2]
    exact (((continuousAt_const.add continuousAt_id).log hx1).sub
      ((continuousAt_const.sub continuousAt_id).log hx2) |>.sub
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hg_deriv : ∀ x ∈ interior (Set.Icc 0 t),
      HasDerivWithinAt g (2 * x ^ 2 / (1 - x ^ 2)) (interior (Set.Icc 0 t)) x := by
    rw [interior_Icc]
    intro x hx
    have hp1 : 1 + x ≠ 0 := by linarith [hx.1]
    have hp2 : 1 - x ≠ 0 := by linarith [hx.2]
    have hd1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      have h : HasDerivAt (fun y : ℝ => Real.log (1 + y)) ((0 + 1) / (1 + x)) x :=
        ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).log hp1
      exact (show (0 + 1 : ℝ) / (1 + x) = 1 / (1 + x) by ring) ▸ h
    have hd2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x := by
      have h : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((0 - 1) / (1 - x)) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log hp2
      exact (show (0 - 1 : ℝ) / (1 - x) = -1 / (1 - x) by ring) ▸ h
    have hd3 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      have h : HasDerivAt (fun y : ℝ => 2 * y) (2 * 1) x := (hasDerivAt_id x).const_mul (2 : ℝ)
      rwa [mul_one] at h
    have hd := (hd1.sub hd2).sub hd3
    have heq : 1 / (1 + x) - -1 / (1 - x) - 2 = 2 * x ^ 2 / (1 - x ^ 2) := by
      have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      field_simp
      ring
    rw [heq] at hd
    exact hd.hasDerivWithinAt
  have hg_pos : ∀ x ∈ interior (Set.Icc 0 t), 0 < 2 * x ^ 2 / (1 - x ^ 2) := by
    rw [interior_Icc]
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2.trans ht1
    have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
    positivity
  have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 t) hg_cont hg_deriv hg_pos
  have hlt := hmono ⟨le_rfl, ht0.le⟩ ⟨ht0.le, le_rfl⟩ ht0
  have hg0 : g 0 = 0 := by simp [g]
  have hgt : g t = Real.log ((1 + t) / (1 - t)) - 2 * t := by
    simp only [g, Real.log_div (by linarith : 1 + t ≠ 0) (by linarith : 1 - t ≠ 0)]
  linarith

theorem hasDerivAt_GammaDeriv {u : ℝ} (hu : u ∈ Set.Ioo 1 (Real.sqrt 2)) :
    HasDerivAt GammaDeriv (GammaDeriv2 u) u := by
  obtain ⟨_, _, h2u, hu1', ht0, ht1, ht_sq⟩ := u_bounds_of_mem_Ioo hu
  have hr_pos : 0 < Real.sqrt (2 - u ^ 2) := Real.sqrt_pos.mpr h2u
  have hr2 : Real.sqrt (2 - u ^ 2) ^ 2 = 2 - u ^ 2 := Real.sq_sqrt h2u.le
  -- Derivative of A(u) = (u^2 - 1) / sqrt(2 - u^2)
  have hnumA : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * u) u := by
    have h : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * u ^ (2 - 1) - 0) u :=
      (hasDerivAt_pow 2 u).sub (hasDerivAt_const u (1 : ℝ))
    exact (show (2 : ℝ) * u ^ (2 - 1) - 0 = 2 * u by ring) ▸ h
  have hpoly : HasDerivAt (fun x : ℝ => 2 - x ^ 2) (-2 * u) u := by
    have h : HasDerivAt (fun x : ℝ => 2 - x ^ 2) (0 - 2 * u ^ (2 - 1)) u :=
      (hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_pow 2 u)
    exact (show (0 : ℝ) - 2 * u ^ (2 - 1) = -2 * u by ring) ▸ h
  have hdenA : HasDerivAt (fun x : ℝ => Real.sqrt (2 - x ^ 2))
      ((-2 * u) / (2 * Real.sqrt (2 - u ^ 2))) u := hpoly.sqrt h2u.ne'
  have hA : HasDerivAt (fun x : ℝ => (x ^ 2 - 1) / Real.sqrt (2 - x ^ 2))
      (u * (3 - u ^ 2) / Real.sqrt (2 - u ^ 2) ^ 3) u := by
    have h : HasDerivAt (fun x : ℝ => (x ^ 2 - 1) / Real.sqrt (2 - x ^ 2))
        ((2 * u * Real.sqrt (2 - u ^ 2) - (u ^ 2 - 1) * ((-2 * u) / (2 * Real.sqrt (2 - u ^ 2)))) /
          Real.sqrt (2 - u ^ 2) ^ 2) u := hnumA.div hdenA hr_pos.ne'
    have hval : (2 * u * Real.sqrt (2 - u ^ 2) -
        (u ^ 2 - 1) * ((-2 * u) / (2 * Real.sqrt (2 - u ^ 2)))) /
        Real.sqrt (2 - u ^ 2) ^ 2 = u * (3 - u ^ 2) / Real.sqrt (2 - u ^ 2) ^ 3 := by
      have hne4 : Real.sqrt (2 - u ^ 2) ≠ 0 := hr_pos.ne'
      field_simp
      rw [hr2]
      ring
    rwa [hval] at h
  -- Derivative of B(u) = log((1 + tOfD u) / (1 - tOfD u))
  have ht := hasDerivAt_tOfD hu
  have h1pt : 0 < 1 + tOfD u := by linarith
  have h1mt : 0 < 1 - tOfD u := by linarith
  have hq : HasDerivAt (fun x : ℝ => (1 + tOfD x) / (1 - tOfD x))
      (((-2 * (u ^ 2 - 1) / Real.sqrt (2 - u ^ 2)) * (1 - tOfD u) -
        (1 + tOfD u) * (-(-2 * (u ^ 2 - 1) / Real.sqrt (2 - u ^ 2)))) /
        (1 - tOfD u) ^ 2) u := by
    have hplus : HasDerivAt (fun x : ℝ => 1 + tOfD x)
        (-2 * (u ^ 2 - 1) / Real.sqrt (2 - u ^ 2)) u := by
      have h : HasDerivAt (fun x : ℝ => 1 + tOfD x)
          (0 + (-2 * (u ^ 2 - 1) / Real.sqrt (2 - u ^ 2))) u :=
        (hasDerivAt_const u (1 : ℝ)).add ht
      rwa [zero_add] at h
    have hminus : HasDerivAt (fun x : ℝ => 1 - tOfD x)
        (-(-2 * (u ^ 2 - 1) / Real.sqrt (2 - u ^ 2))) u := by
      have h : HasDerivAt (fun x : ℝ => 1 - tOfD x)
          (0 - (-2 * (u ^ 2 - 1) / Real.sqrt (2 - u ^ 2))) u :=
        (hasDerivAt_const u (1 : ℝ)).sub ht
      rwa [zero_sub] at h
    exact hplus.div hminus h1mt.ne'
  have hB : HasDerivAt (fun x : ℝ => Real.log ((1 + tOfD x) / (1 - tOfD x)))
      (-4 / ((u ^ 2 - 1) * Real.sqrt (2 - u ^ 2))) u := by
    have h := hq.log (div_pos h1pt h1mt).ne'
    have hval : (((-2 * (u ^ 2 - 1) / Real.sqrt (2 - u ^ 2)) * (1 - tOfD u) -
        (1 + tOfD u) * (-(-2 * (u ^ 2 - 1) / Real.sqrt (2 - u ^ 2)))) /
        (1 - tOfD u) ^ 2) / ((1 + tOfD u) / (1 - tOfD u)) =
        -4 / ((u ^ 2 - 1) * Real.sqrt (2 - u ^ 2)) := by
      have h1t2 : (1 + tOfD u) * (1 - tOfD u) = (u ^ 2 - 1) ^ 2 := by nlinarith [ht_sq]
      have hne1 : u ^ 2 - 1 ≠ 0 := hu1'.ne'
      have hne2 : 1 + tOfD u ≠ 0 := h1pt.ne'
      have hne3 : 1 - tOfD u ≠ 0 := h1mt.ne'
      have hne4 : Real.sqrt (2 - u ^ 2) ≠ 0 := hr_pos.ne'
      field_simp
      rw [show (1 - tOfD u) * (1 + tOfD u) = (u ^ 2 - 1) ^ 2 by linarith [h1t2]]
      ring
    rwa [hval] at h
  -- Product rule for GammaDeriv = A * B
  have hprod : HasDerivAt GammaDeriv
      (u * (3 - u ^ 2) / Real.sqrt (2 - u ^ 2) ^ 3 * Real.log ((1 + tOfD u) / (1 - tOfD u)) +
        (u ^ 2 - 1) / Real.sqrt (2 - u ^ 2) * (-4 / ((u ^ 2 - 1) * Real.sqrt (2 - u ^ 2)))) u :=
    hA.mul hB
  have hval : u * (3 - u ^ 2) / Real.sqrt (2 - u ^ 2) ^ 3 * Real.log ((1 + tOfD u) / (1 - tOfD u)) +
      (u ^ 2 - 1) / Real.sqrt (2 - u ^ 2) * (-4 / ((u ^ 2 - 1) * Real.sqrt (2 - u ^ 2))) =
      GammaDeriv2 u := by
    unfold GammaDeriv2
    have hne1 : u ^ 2 - 1 ≠ 0 := hu1'.ne'
    have hne4 : Real.sqrt (2 - u ^ 2) ≠ 0 := hr_pos.ne'
    have h2u_ne : 2 - u ^ 2 ≠ 0 := h2u.ne'
    have hr3 : Real.sqrt (2 - u ^ 2) ^ 3 = (2 - u ^ 2) * Real.sqrt (2 - u ^ 2) := by
      rw [pow_succ, hr2]
    field_simp
    rw [hr3]
    ring
  rwa [hval] at hprod

/-- Strong convexity lower bound `Γ''(u) > 2(u² - 1) > 0` on `(1, √2)`. -/
theorem two_mul_sq_sub_one_lt_GammaDeriv2 {u : ℝ} (hu : u ∈ Set.Ioo 1 (Real.sqrt 2)) :
    2 * (u ^ 2 - 1) < GammaDeriv2 u := by
  obtain ⟨_, husq2, h2u, hu1', ht0, ht1, _⟩ := u_bounds_of_mem_Ioo hu
  have hr_pos : 0 < Real.sqrt (2 - u ^ 2) := Real.sqrt_pos.mpr h2u
  have hr2 : Real.sqrt (2 - u ^ 2) ^ 2 = 2 - u ^ 2 := Real.sq_sqrt h2u.le
  have hlog := two_mul_lt_log_one_add_div_one_sub ht0 ht1
  have hcoef_pos : 0 < u * (3 - u ^ 2) / Real.sqrt (2 - u ^ 2) ^ 3 := by
    have hu_pos : 0 < u := by linarith [hu.1]
    have h3u : 0 < 3 - u ^ 2 := by linarith
    positivity
  unfold GammaDeriv2
  have hmul := mul_lt_mul_of_pos_left hlog hcoef_pos
  have hbase : u * (3 - u ^ 2) / Real.sqrt (2 - u ^ 2) ^ 3 * (2 * tOfD u) - 4 / (2 - u ^ 2) =
      2 * (u ^ 2 - 1) := by
    unfold tOfD
    have hne4 : Real.sqrt (2 - u ^ 2) ≠ 0 := hr_pos.ne'
    have h2u_ne : 2 - u ^ 2 ≠ 0 := h2u.ne'
    field_simp
    nlinarith [hr2]
  linarith

theorem GammaDeriv2_pos {u : ℝ} (hu : u ∈ Set.Ioo 1 (Real.sqrt 2)) :
    0 < GammaDeriv2 u := by
  obtain ⟨husq1, _, _, _, _, _, _⟩ := u_bounds_of_mem_Ioo hu
  linarith [two_mul_sq_sub_one_lt_GammaDeriv2 hu]

/-- `Γ'` is strictly increasing on `(1, √2)`. -/
theorem GammaDeriv_strictMonoOn : StrictMonoOn GammaDeriv (Set.Ioo 1 (Real.sqrt 2)) := by
  have hcont : ContinuousOn GammaDeriv (Set.Ioo 1 (Real.sqrt 2)) :=
    fun u hu => (hasDerivAt_GammaDeriv hu).continuousAt.continuousWithinAt
  have hderiv : ∀ u ∈ interior (Set.Ioo 1 (Real.sqrt 2)),
      HasDerivWithinAt GammaDeriv (GammaDeriv2 u) (interior (Set.Ioo 1 (Real.sqrt 2))) u := by
    rw [interior_Ioo]
    exact fun u hu => (hasDerivAt_GammaDeriv hu).hasDerivWithinAt
  have hpos : ∀ u ∈ interior (Set.Ioo 1 (Real.sqrt 2)), 0 < GammaDeriv2 u := by
    rw [interior_Ioo]
    exact fun u hu => GammaDeriv2_pos hu
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 1 (Real.sqrt 2)) hcont hderiv hpos

/-- `Γ` is strictly increasing on `[1, √2]`. -/
theorem Gamma_strictMonoOn : StrictMonoOn Gamma (Set.Icc 1 (Real.sqrt 2)) := by
  have hderiv : ∀ u ∈ interior (Set.Icc 1 (Real.sqrt 2)),
      HasDerivWithinAt Gamma (GammaDeriv u) (interior (Set.Icc 1 (Real.sqrt 2))) u := by
    rw [interior_Icc]
    exact fun u hu => (hasDerivAt_Gamma hu).hasDerivWithinAt
  have hpos : ∀ u ∈ interior (Set.Icc 1 (Real.sqrt 2)), 0 < GammaDeriv u := by
    rw [interior_Icc]
    exact fun u hu => GammaDeriv_pos hu
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 1 (Real.sqrt 2))
    continuous_Gamma.continuousOn hderiv hpos

/-- `Γ` is strictly convex on `[1, √2]`. -/
theorem Gamma_strictConvexOn : StrictConvexOn ℝ (Set.Icc 1 (Real.sqrt 2)) Gamma := by
  refine strictConvexOn_of_deriv2_pos (convex_Icc 1 (Real.sqrt 2))
    continuous_Gamma.continuousOn ?_
  rw [interior_Icc]
  intro u hu
  have hev : deriv Gamma =ᶠ[nhds u] GammaDeriv := by
    refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) ?_
    intro v hv
    exact (hasDerivAt_Gamma hv).deriv
  change 0 < deriv (deriv Gamma) u
  rw [hev.deriv_eq, (hasDerivAt_GammaDeriv hu).deriv]
  exact GammaDeriv2_pos hu

/-- **Lemma 3.8 (Strict Monotonicity of `Ψ`, `arXiv:2612.11578`)**:
`Ψ` is strictly increasing on `[0, √2 - 1]`. -/
theorem Psi_strictMonoOn : StrictMonoOn Psi (Set.Icc 0 (Real.sqrt 2 - 1)) := by
  intro a ha b hb hab
  rw [Psi_eq_Gamma_add_one ha.1, Psi_eq_Gamma_add_one hb.1]
  exact Gamma_strictMonoOn ⟨by linarith [ha.1], by linarith [ha.2]⟩
    ⟨by linarith [hb.1], by linarith [hb.2]⟩ (by linarith)

/-- **Lemma 3.8 (Strict Convexity of `Ψ`, `arXiv:2612.11578`)**:
`Ψ` is strictly convex on `[0, √2 - 1]`. -/
theorem Psi_strictConvexOn : StrictConvexOn ℝ (Set.Icc 0 (Real.sqrt 2 - 1)) Psi := by
  refine ⟨convex_Icc 0 (Real.sqrt 2 - 1), ?_⟩
  intro x hx y hy hxy a b ha hb hab
  simp only [smul_eq_mul]
  have hlin0 : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha.le hx.1) (mul_nonneg hb.le hy.1)
  rw [Psi_eq_Gamma_add_one hlin0, Psi_eq_Gamma_add_one hx.1, Psi_eq_Gamma_add_one hy.1]
  have e : 1 + (a * x + b * y) = a * (1 + x) + b * (1 + y) := by
    linear_combination (-1 : ℝ) * hab
  rw [e]
  exact Gamma_strictConvexOn.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by intro h; apply hxy; linarith) ha hb hab

/-! ## Strict Jensen, Chord-Shift Majorization, and Unbalanced Courtade–Kumar Deduction -/

/-- Strict supporting-tangent inequality for `Γ` around any interior point `v ∈ (1, √2)`. -/
private lemma Gamma_gt_linear_support {v u : ℝ} (hv : v ∈ Set.Ioo 1 (Real.sqrt 2))
    (hu : u ∈ Set.Icc 1 (Real.sqrt 2)) (huv : u ≠ v) :
    Gamma v + GammaDeriv v * (u - v) < Gamma u := by
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Gamma GammaDeriv hlt
      continuous_Gamma.continuousOn
      (fun x hx => hasDerivAt_Gamma ⟨lt_of_le_of_lt hu.1 hx.1, lt_trans hx.2 hv.2⟩)
    have hc_mem : c ∈ Set.Ioo 1 (Real.sqrt 2) := ⟨lt_of_le_of_lt hu.1 hc.1, lt_trans hc.2 hv.2⟩
    have hlt_deriv : GammaDeriv c < GammaDeriv v := GammaDeriv_strictMonoOn hc_mem hv hc.2
    have hpos : 0 < v - u := sub_pos.mpr hlt
    have hdiff : Gamma v - Gamma u = GammaDeriv c * (v - u) := by
      rw [hslope, div_mul_cancel₀ _ hpos.ne']
    have hmul : GammaDeriv c * (v - u) < GammaDeriv v * (v - u) :=
      mul_lt_mul_of_pos_right hlt_deriv hpos
    linarith
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Gamma GammaDeriv hgt
      continuous_Gamma.continuousOn
      (fun x hx => hasDerivAt_Gamma ⟨lt_trans hv.1 hx.1, lt_of_lt_of_le hx.2 hu.2⟩)
    have hc_mem : c ∈ Set.Ioo 1 (Real.sqrt 2) := ⟨lt_trans hv.1 hc.1, lt_of_lt_of_le hc.2 hu.2⟩
    have hlt_deriv : GammaDeriv v < GammaDeriv c := GammaDeriv_strictMonoOn hv hc_mem hc.1
    have hpos : 0 < u - v := sub_pos.mpr hgt
    have hdiff : Gamma u - Gamma v = GammaDeriv c * (u - v) := by
      rw [hslope, div_mul_cancel₀ _ hpos.ne']
    have hmul : GammaDeriv v * (u - v) < GammaDeriv c * (u - v) :=
      mul_lt_mul_of_pos_right hlt_deriv hpos
    linarith

/-- Strict equality characterization in Jensen's inequality for `Γ` on `[1, √2]`:
if `U(x) ∈ [1, √2]` for all `x` and `Γ(E[U]) = E[Γ(U)]`, then `U` is constant (`U(x) = E[U]`). -/
theorem eq_E_of_Gamma_E_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : (ι → Bool) → ℝ} (hU : ∀ x, U x ∈ Set.Icc 1 (Real.sqrt 2))
    (heq : Gamma (E U) = E (fun x => Gamma (U x))) :
    ∀ x, U x = E U := by
  have hEU_lo : 1 ≤ E U := by
    calc (1 : ℝ) = E (fun _ : ι → Bool => 1) := (E_const 1).symm
      _ ≤ E U := E_mono fun x => (hU x).1
  have hEU_hi : E U ≤ Real.sqrt 2 := by
    calc E U ≤ E (fun _ : ι → Bool => Real.sqrt 2) := E_mono fun x => (hU x).2
      _ = Real.sqrt 2 := E_const _
  intro x₀
  by_contra hne
  rcases eq_or_lt_of_le hEU_lo with h1 | hgt1
  · have hstrict : 1 < U x₀ := lt_of_le_of_ne (hU x₀).1 (by rw [h1]; exact Ne.symm hne)
    have hlt := E_lt_of_le_of_lt (f := fun _ : ι → Bool => (1 : ℝ)) (g := U)
      (fun x => (hU x).1) x₀ hstrict
    rw [E_const, ← h1] at hlt
    exact lt_irrefl _ hlt
  · rcases eq_or_lt_of_le hEU_hi with h2 | hlt2
    · have hstrict : U x₀ < Real.sqrt 2 := lt_of_le_of_ne (hU x₀).2 (by rwa [← h2])
      have hlt := E_lt_of_le_of_lt (f := U) (g := fun _ : ι → Bool => Real.sqrt 2)
        (fun x => (hU x).2) x₀ hstrict
      rw [E_const, h2] at hlt
      exact lt_irrefl _ hlt
    · have hv : E U ∈ Set.Ioo 1 (Real.sqrt 2) := ⟨hgt1, hlt2⟩
      let L : (ι → Bool) → ℝ := fun x => Gamma (E U) + GammaDeriv (E U) * (U x - E U)
      have hL_le : ∀ x, L x ≤ Gamma (U x) := by
        intro x
        by_cases hx : U x = E U
        · simp [L, hx]
        · exact (Gamma_gt_linear_support hv (hU x) hx).le
      have hL_lt : L x₀ < Gamma (U x₀) := Gamma_gt_linear_support hv (hU x₀) hne
      have hEL_lt := E_lt_of_le_of_lt hL_le x₀ hL_lt
      have hEL_eq : E L = Gamma (E U) := by
        dsimp only [L]
        rw [E_add, E_const, E_smul, E_sub, E_const]
        ring
      rw [hEL_eq, heq] at hEL_lt
      exact lt_irrefl _ hEL_lt

/-- Strict right-shift chord inequality for `Γ`:
for `1 ≤ a < b ≤ √2` and `0 < s` with `b + s ≤ √2`,
`Γ(b) - Γ(a) < Γ(b + s) - Γ(a + s)`. -/
theorem Gamma_sub_lt_shift {a b s : ℝ} (ha : 1 ≤ a) (hab : a < b) (hs : 0 < s)
    (hbs : b + s ≤ Real.sqrt 2) :
    Gamma b - Gamma a < Gamma (b + s) - Gamma (a + s) := by
  let φ : ℝ → ℝ := fun x => Gamma (x + s) - Gamma x
  have hcont : ContinuousOn φ (Set.Icc a b) :=
    ((continuous_Gamma.comp (continuous_id'.add continuous_const)).sub continuous_Gamma).continuousOn
  have hderiv : ∀ x ∈ interior (Set.Icc a b),
      HasDerivWithinAt φ (GammaDeriv (x + s) - GammaDeriv x) (interior (Set.Icc a b)) x := by
    rw [interior_Icc]
    intro x hx
    have hx_mem : x ∈ Set.Ioo 1 (Real.sqrt 2) := ⟨lt_of_le_of_lt ha hx.1, by linarith [hx.2]⟩
    have hxs_mem : x + s ∈ Set.Ioo 1 (Real.sqrt 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hd1 : HasDerivAt (fun y : ℝ => Gamma (y + s)) (GammaDeriv (x + s)) x := by
      have h := HasDerivAt.comp x (hasDerivAt_Gamma hxs_mem) ((hasDerivAt_id x).add_const s)
      rw [mul_one] at h
      exact h
    exact (hd1.sub (hasDerivAt_Gamma hx_mem)).hasDerivWithinAt
  have hpos : ∀ x ∈ interior (Set.Icc a b), 0 < GammaDeriv (x + s) - GammaDeriv x := by
    rw [interior_Icc]
    intro x hx
    have hx_mem : x ∈ Set.Ioo 1 (Real.sqrt 2) := ⟨lt_of_le_of_lt ha hx.1, by linarith [hx.2]⟩
    have hxs_mem : x + s ∈ Set.Ioo 1 (Real.sqrt 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact sub_pos.mpr (GammaDeriv_strictMonoOn hx_mem hxs_mem (by linarith))
  have hmono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hcont hderiv hpos
  have hlt := hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  dsimp only [φ] at hlt
  linarith

theorem Gamma_sub_le_shift {a b s : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hs : 0 ≤ s)
    (hbs : b + s ≤ Real.sqrt 2) :
    Gamma b - Gamma a ≤ Gamma (b + s) - Gamma (a + s) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · rcases eq_or_lt_of_le hs with rfl | hsp
    · simp
    · exact (Gamma_sub_lt_shift ha hlt hsp hbs).le

private lemma eq_zero_of_D_eq_sqrt_two {t : ℝ} (h : D t = Real.sqrt 2) : t = 0 := by
  by_contra hne
  have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero hne
  unfold D at h
  have hsq : (Real.sqrt (1 + Real.sqrt (1 - t ^ 2))) ^ 2 = (Real.sqrt 2) ^ 2 := by rw [h]
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num)] at hsq
  have hr1 : Real.sqrt (1 - t ^ 2) = 1 := by linarith
  have hr2 : Real.sqrt (1 - t ^ 2) ^ 2 = 1 := by rw [hr1]; norm_num
  rcases le_or_gt 0 (1 - t ^ 2) with hnn | hneg
  · rw [Real.sq_sqrt hnn] at hr2
    linarith
  · rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at hr1
    norm_num at hr1

private lemma abs_eq_abs_of_D_eq {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (h : D a = D b) :
    |a| = |b| := by
  rw [← D_abs a, ← D_abs b] at h
  exact D_strictAntiOn.injOn ⟨abs_nonneg a, ha⟩ ⟨abs_nonneg b, hb⟩ h

/-- **Pointwise Relative-Convexity & Dictator-Rigidity Theorem (Signed Form)**:
for *any* finite index type `ι`, *any* correlation `ρ ∈ [-1, 1]`, and *any* `[0, 1]`-bounded
function `g : (ι → Bool) → ℝ` (with `f = 2g - 1`), the *nonstrict* order-1/2 Tsallis deficit bound
`D(E[f]) - E[D(T_ρ f)] ≤ √2 - D(ρ)` implies:
1. the General Unbalanced Courtade–Kumar inequality
   `I(g(X); Y) ≤ log 2 - h₂(d(ρ))`, and
2. strict dictator uniqueness: if `0 < |ρ| < 1` and `I(g(X); Y) = log 2 - h₂(d(ρ))`, then
   `g` is automatically `{0, 1}`-valued and a coordinate dictator or anti-dictator! -/
theorem shannonMI_le_and_dictator_of_DDeficit_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : |ρ| ≤ 1) {g : (ι → Bool) → ℝ} (hg : IsUnitBounded g)
    (hts : DDeficit ρ (signedOfZeroOne g) ≤ Real.sqrt 2 - D ρ) :
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (0 < |ρ| → |ρ| < 1 →
      shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) →
      IsZeroOneDictator g) := by
  let f := signedOfZeroOne g
  have hf : IsBounded f := isBounded_signedOfZeroOne_iff.mpr hg
  obtain ⟨hEg0, hEg1⟩ := E_mem_Icc_of_isUnitBounded hg
  have hshannon_eq : shannonMI ρ g =
      Gamma (D (E f)) - E (fun x => Gamma (D (T ρ f x))) := by
    unfold shannonMI
    rw [binEntropy_eq_Gamma_D hEg0 hEg1, ← E_signedOfZeroOne]
    congr 1; congr 1; funext x
    obtain ⟨hTx0, hTx1⟩ := T_mem_Icc_of_isUnitBounded hρ hg x
    rw [binEntropy_eq_Gamma_D hTx0 hTx1, ← T_signedOfZeroOne]
  have hrhs_eq : Real.log 2 - binEntropy (bscCrossover ρ) =
      Gamma (Real.sqrt 2) - Gamma (D ρ) := by
    rw [Gamma_sqrt_two, Gamma_D_eq_binEntropy_bscCrossover hρ]
  let U : (ι → Bool) → ℝ := fun x => D (T ρ f x)
  have hU_mem : ∀ x, U x ∈ Set.Icc 1 (Real.sqrt 2) :=
    fun x => ⟨D_ge_one _, D_le_sqrt_two _⟩
  let u₀ : ℝ := D (E f)
  let ubar : ℝ := E U
  have hu₀_mem : u₀ ∈ Set.Icc 1 (Real.sqrt 2) := ⟨D_ge_one _, D_le_sqrt_two _⟩
  have hubar_lo : 1 ≤ ubar := by
    calc (1 : ℝ) = E (fun _ : ι → Bool => 1) := (E_const 1).symm
      _ ≤ ubar := E_mono fun x => (hU_mem x).1
  have hubar_le_u₀ : ubar ≤ u₀ := by
    have h := DDeficit_nonneg hρ hf
    unfold DDeficit at h
    dsimp only [ubar, u₀, U]
    linarith
  have hjensen : Gamma ubar ≤ E (fun x => Gamma (U x)) :=
    convexOn_map_E_le Gamma_strictConvexOn.convexOn hU_mem
  let δ : ℝ := u₀ - ubar
  let s : ℝ := Real.sqrt 2 - u₀
  have hs0 : 0 ≤ s := sub_nonneg.mpr hu₀_mem.2
  have hshift : Gamma u₀ - Gamma ubar ≤
      Gamma (Real.sqrt 2) - Gamma (Real.sqrt 2 - δ) := by
    have h := Gamma_sub_le_shift hubar_lo hubar_le_u₀ hs0
      (show u₀ + s ≤ Real.sqrt 2 by dsimp only [s]; linarith)
    have e1 : u₀ + s = Real.sqrt 2 := by dsimp only [s]; ring
    have e2 : ubar + s = Real.sqrt 2 - δ := by dsimp only [s, δ]; ring
    rwa [e1, e2] at h
  have huρ_le : D ρ ≤ Real.sqrt 2 - δ := by
    change DDeficit ρ f ≤ Real.sqrt 2 - D ρ at hts
    unfold DDeficit at hts
    dsimp only [δ, u₀, ubar, U]
    linarith
  have hDR_mem : D ρ ∈ Set.Icc 1 (Real.sqrt 2) := ⟨D_ge_one _, D_le_sqrt_two _⟩
  have hsub_mem : Real.sqrt 2 - δ ∈ Set.Icc 1 (Real.sqrt 2) :=
    ⟨by linarith [hDR_mem.1], by dsimp only [δ]; linarith⟩
  have hmono : Gamma (D ρ) ≤ Gamma (Real.sqrt 2 - δ) :=
    Gamma_strictMonoOn.monotoneOn hDR_mem hsub_mem huρ_le
  rw [hshannon_eq, hrhs_eq]
  refine ⟨by linarith, fun hρ0 hρ1 heq => ?_⟩
  -- Step 1: Equality forces every step in the chain to hold with equality.
  have hmono_eq : Gamma (D ρ) = Gamma (Real.sqrt 2 - δ) := by linarith
  have hδ_eq : D ρ = Real.sqrt 2 - δ :=
    Gamma_strictMonoOn.injOn hDR_mem hsub_mem hmono_eq
  have hδ_pos : 0 < δ := by
    have hlt := D_lt_sqrt_two hρ0 hρ
    linarith
  have hubar_lt_u₀ : ubar < u₀ := by dsimp only [δ] at hδ_pos; linarith
  -- Step 2: Shift s = √2 - u₀ must vanish, forcing u₀ = √2 and hence E f = 0.
  have hs_zero : s = 0 := by
    by_contra hs_ne
    have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_ne)
    have hstrict_shift := Gamma_sub_lt_shift hubar_lo hubar_lt_u₀ hs_pos
      (show u₀ + s ≤ Real.sqrt 2 by dsimp only [s]; linarith)
    have e1 : u₀ + s = Real.sqrt 2 := by dsimp only [s]; ring
    have e2 : ubar + s = Real.sqrt 2 - δ := by dsimp only [s, δ]; ring
    rw [e1, e2] at hstrict_shift
    linarith
  have hu₀_eq : D (E f) = Real.sqrt 2 := by dsimp only [s, u₀] at hs_zero; linarith
  have hEf_zero : E f = 0 := eq_zero_of_D_eq_sqrt_two hu₀_eq
  have hubar_eq : ubar = D ρ := by dsimp only [δ, u₀] at hδ_eq; linarith
  -- Step 3: Strict Jensen forces D(T_ρ f(x)) = D(ρ) everywhere, hence (T_ρ f(x))² = ρ².
  have hjensen_eq : Gamma ubar = E (fun x => Gamma (U x)) := by linarith
  have hU_const : ∀ x, D (T ρ f x) = D ρ := by
    intro x
    rw [← hubar_eq]
    exact eq_E_of_Gamma_E_eq hU_mem hjensen_eq x
  have hT_sq : ∀ x, T ρ f x ^ 2 = ρ ^ 2 := by
    intro x
    have habs_eq : |T ρ f x| = |ρ| :=
      abs_eq_abs_of_D_eq (abs_T_le_one hρ hf x) hρ (hU_const x)
    rw [← sq_abs (T ρ f x), ← sq_abs ρ, habs_eq]
  have hET_sq : E (fun x => T ρ f x ^ 2) = ρ ^ 2 := by
    simp only [hT_sq, E_const]
  exact isDictator_signedOfZeroOne_iff.mp
    (isDictator_of_E_T_sq_eq hρ0 hρ1 hf hEf_zero hET_sq)

/-- **Pointwise `{0, 1}` Relative-Convexity Theorem**:
for any correlation `ρ ∈ [-1, 1]` and any `{0, 1}` Boolean function `g`,
the nonstrict order-1/2 Tsallis mutual information bound implies the Unbalanced Courtade–Kumar
inequality together with strict dictator uniqueness for `0 < |ρ| < 1`. -/
theorem shannonMI_le_and_dictator_of_tsallisMI_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : |ρ| ≤ 1) {g : (ι → Bool) → ℝ} (hg : IsZeroOne g)
    (hts : tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ)) :
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (0 < |ρ| → |ρ| < 1 →
      shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) →
      IsZeroOneDictator g) := by
  have hgU := isUnitBounded_of_isZeroOne hg
  rw [tsallisMI_eq_two_mul_DDeficit hρ hgU, tsallisHalf_half_sub_bscCrossover hρ] at hts
  exact shannonMI_le_and_dictator_of_DDeficit_le hρ hgU (by linarith)

/-- **Global Implication Theorem (`Conjecture 3.11 ⟹ Unbalanced Courtade–Kumar`)**:
Conjecture 3.11 implies the General Unbalanced Courtade–Kumar Theorem across all dimensions,
biases, and correlations `ρ ∈ [-1, 1]`, including strict dictator/anti-dictator uniqueness. -/
theorem unbalanced_courtade_kumar_of_tsallisMI (H : OrderHalfTsallisMIConjecture) :
    UnbalancedCourtadeKumar := by
  intro ι _ _ ρ hρ g hg
  exact shannonMI_le_and_dictator_of_tsallisMI_le hρ hg (H hρ hg).1

/-- **Unconditional Extreme-Bias Unbalanced Courtade–Kumar Theorem**:
for `0 < |ρ| < 1`, every `{0, 1}` Boolean function `g` with extreme bias
`s₁(E[g]) ≤ s₁(1/2) - s₁(d(ρ))` strictly satisfies the Unbalanced Courtade–Kumar inequality
`I(g(X); Y) < log 2 - h₂(d(ρ))`. -/
theorem shannonMI_lt_of_extreme_bias {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1) {g : (ι → Bool) → ℝ} (hg : IsZeroOne g)
    (hbias : s1 (E g) ≤ s1 (1 / 2) - s1 (bscCrossover ρ)) :
    shannonMI ρ g < Real.log 2 - binEntropy (bscCrossover ρ) := by
  have hts_lt := tsallisMI_lt_of_extreme_bias hρ0 hρ1 hg hbias
  obtain ⟨hle, hdict⟩ := shannonMI_le_and_dictator_of_tsallisMI_le hρ1.le hg hts_lt.le
  refine lt_of_le_of_ne hle fun heq => ?_
  have hd := hdict hρ0 hρ1 heq
  have heq_ts := tsallisMI_of_isZeroOneDictator hρ1.le hd
  linarith

end TruthMines.TsallisMutualInformation
end
