module

public import Mathlib.Analysis.ODE.ExistUnique
public import TruthMines.Results.VacuumTrappedSurfaces.SeedODE

/-!
# Globally asymptotically flat `C^∞` Einstein vacuum radial seed ODE extension

This module extends the kernel-certified radial Einstein vacuum ODE trajectory
`(seedSigma, seedS1, seedW, seedPi, seedT, seedRho)` from `SeedODE.lean` across `[31/4, ∞)` by
ramping the curvature decay exponent smoothly from `5/4` to `38/25 > 3/2` via an antisymmetric
slope-1 ramp `afEta(u) = ∫_{u - 1}^u Real.smoothTransition(s) ds`:

1. **Exact agreement on `(-∞, 31/4]`**:
   `afSigma(t) = seedSigma(t)` for all `t ≤ 31/4`, so by Picard–Lindelöf uniqueness
   `(afW, afPi, afT, afRho, afS1) = (seedW, seedPi, seedT, seedRho, seedS1)` identically on
   `(-∞, 31/4]`, inheriting the flat-Kasner core on `(-∞, 0]` and the 67-segment Chebyshev–Sylvester
   enclosure of `SeedCert.lean` / `SeedODE.lean` without modifying `SeedCert.lean`.
2. **Global moving-tube invariance on `[31/4, ∞)`**:
   Across `[31/4, ∞)`, `(afW(t), afPi(t), afT(t) / √(afW(t)))` stays strictly inside a quadratic
   moving tube around `X_c(σ) = 68/1000 - (326/1000)(σ - 5/4) + (40/1000)(σ - 5/4)²` with
   `afW(t) ∈ (4/5, 21/20)` and discriminant `R ≥ 1/100` (`afRho(t) ≥ 1/10`), driving `afT(t)`
   smoothly across `0` without encountering any root or coordinate singularity.
3. **Strictly positive Schwarzschild ADM mass & global `O(e^{-t})` / `O(e^{-38t/25})` asymptotics**:
   `e^t (1 - afW(t))` converges exponentially (`O(e^{-t/25})`) as `t → ∞` to a strictly positive
   constant `afMassConst > 0`, yielding genuine `O(‖y‖^{-1})` Schwarzschild radial asymptotics for
   `afGSeed - I₃` and `O(‖y‖^{-38/25})` (`38/25 > 3/2`, hence global `L²(ℝ³)` and `H^{1/2}(ℝ³)`)
   decay for `afKSeed`.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Metric Set
open scoped ContDiff NNReal Real Topology

namespace TruthMines.VacuumTrappedSurfaces

/-! ### 1. Antisymmetric `C^∞` slope-1 ramp `afEta` and extended decay profile `afSigma` -/

private lemma expNegInvGlue_add_symm_pos (x : ℝ) :
    0 < expNegInvGlue x + expNegInvGlue (1 - x) := by
  rcases lt_or_ge 0 x with hx | hx
  · have h1 : 0 < expNegInvGlue x := by
      rw [expNegInvGlue, ite_eq_right_iff.mpr fun h => (not_le.mpr hx h).elim]
      exact Real.exp_pos _
    have h2 : 0 ≤ expNegInvGlue (1 - x) := by
      unfold expNegInvGlue; split_ifs <;> positivity
    linarith
  · have h1x : 0 < 1 - x := by linarith
    have h1 : 0 ≤ expNegInvGlue x := by
      unfold expNegInvGlue; split_ifs <;> positivity
    have h2 : 0 < expNegInvGlue (1 - x) := by
      rw [expNegInvGlue, ite_eq_right_iff.mpr fun h => (not_le.mpr h1x h).elim]
      exact Real.exp_pos _
    linarith

private lemma smoothTransition_add_symm (x : ℝ) :
    Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  change expNegInvGlue x / (expNegInvGlue x + expNegInvGlue (1 - x)) +
    expNegInvGlue (1 - x) / (expNegInvGlue (1 - x) + expNegInvGlue (1 - (1 - x))) = 1
  have hsub : 1 - (1 - x) = x := by ring
  rw [hsub, add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div]
  exact div_self (ne_of_gt (expNegInvGlue_add_symm_pos x))

private lemma smoothTransition_half : Real.smoothTransition (1 / 2 : ℝ) = (1 / 2 : ℝ) := by
  have h := smoothTransition_add_symm (1 / 2 : ℝ)
  norm_num at h
  linarith

/-- Smooth antisymmetric slope-1 ramp `η(u) = ∫_{u - 1}^u Real.smoothTransition(s) ds`, satisfying
`η = 0` on `(-∞, 0]`, `η = 1` on `[2, ∞)`, `0 ≤ η' ≤ 1`, `η(u) + η(2 - u) = 1`, and `∫_0^2 η = 1`. -/
private def afEta (u : ℝ) : ℝ :=
  ∫ s in (u - 1)..u, Real.smoothTransition s

private lemma hasDerivAt_afEta (u : ℝ) :
    HasDerivAt afEta (Real.smoothTransition u - Real.smoothTransition (u - 1)) u := by
  have hcont : Continuous Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous
  let F : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, Real.smoothTransition s
  have hFd : ∀ x : ℝ, HasDerivAt F (Real.smoothTransition x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 x))
      hcont.continuousAt
  have heq : afEta = fun x => F x - F (x - 1) := by
    ext x
    dsimp only [afEta, F]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (hcont.intervalIntegrable 0 (x - 1)) (hcont.intervalIntegrable (x - 1) x)
    linarith
  rw [heq]
  have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 u := (hasDerivAt_id u).sub_const 1
  have hFsub : HasDerivAt (fun x : ℝ => F (x - 1)) (Real.smoothTransition (u - 1)) u := by
    have hcomp := (hFd (u - 1)).comp u hsub
    exact hcomp.congr_deriv (mul_one _)
  exact (hFd u).sub hFsub

private lemma contDiff_afEta : ContDiff ℝ (⊤ : ℕ∞) afEta := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    have hd : Differentiable ℝ afEta := fun u => (hasDerivAt_afEta u).differentiableAt
    exact contDiff_zero.mpr hd.continuous
  | succ n _ =>
    have hdiff : Differentiable ℝ afEta := fun u => (hasDerivAt_afEta u).differentiableAt
    have hdeq : deriv afEta = fun u => Real.smoothTransition u - Real.smoothTransition (u - 1) :=
      funext fun u => (hasDerivAt_afEta u).deriv
    have hcd : ContDiff ℝ ((n : ℕ) + 1 : ℕ∞ω) afEta := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨hdiff, fun h => by simp at h, ?_⟩
      rw [hdeq]
      have hst : ContDiff ℝ (n : ℕ∞ω) Real.smoothTransition :=
        (Real.smoothTransition.contDiff (n := ⊤)).of_le (by simp)
      exact hst.sub (hst.comp (contDiff_id.sub contDiff_const))
    exact_mod_cast hcd

private lemma deriv_afEta_bounds (u : ℝ) : 0 ≤ deriv afEta u ∧ deriv afEta u ≤ 1 := by
  rw [(hasDerivAt_afEta u).deriv]
  have hmono : Real.smoothTransition (u - 1) ≤ Real.smoothTransition u :=
    Real.smoothTransition.monotone (by linarith)
  have hnn : 0 ≤ Real.smoothTransition (u - 1) := Real.smoothTransition.nonneg _
  have hle1 : Real.smoothTransition u ≤ 1 := Real.smoothTransition.le_one _
  exact ⟨by linarith, by linarith⟩

private lemma afEta_monotone : Monotone afEta := by
  apply monotone_of_deriv_nonneg (fun u => (hasDerivAt_afEta u).differentiableAt)
  exact fun u => (deriv_afEta_bounds u).1

private lemma afEta_eq_zero_of_nonpos {u : ℝ} (hu : u ≤ 0) : afEta u = 0 := by
  unfold afEta
  have h0 : ∀ s ∈ Set.uIcc (u - 1) u, Real.smoothTransition s = 0 := by
    intro s hs
    rw [Set.uIcc_of_le (by linarith)] at hs
    exact Real.smoothTransition.zero_of_nonpos (by linarith [hs.2])
  rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]

private lemma afEta_eq_one_of_two_le {u : ℝ} (hu : (2 : ℝ) ≤ u) : afEta u = 1 := by
  unfold afEta
  have h1 : ∀ s ∈ Set.uIcc (u - 1) u, Real.smoothTransition s = 1 := by
    intro s hs
    rw [Set.uIcc_of_le (by linarith)] at hs
    exact Real.smoothTransition.one_of_one_le (by linarith [hs.1])
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma afEta_bounds (u : ℝ) : 0 ≤ afEta u ∧ afEta u ≤ 1 := by
  constructor
  · rcases le_or_gt u 0 with h | h
    · rw [afEta_eq_zero_of_nonpos h]
    · calc (0 : ℝ) = afEta 0 := (afEta_eq_zero_of_nonpos le_rfl).symm
        _ ≤ afEta u := afEta_monotone (le_of_lt h)
  · rcases le_or_gt 2 u with h | h
    · rw [afEta_eq_one_of_two_le h]
    · calc afEta u ≤ afEta 2 := afEta_monotone (le_of_lt h)
        _ = 1 := afEta_eq_one_of_two_le le_rfl

private lemma afEta_add_symm (u : ℝ) : afEta u + afEta (2 - u) = 1 := by
  have hcont : Continuous Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := ⊤)).continuous
  have h2 : afEta (2 - u) = ∫ s in (u - 1)..u, Real.smoothTransition (1 - s) := by
    unfold afEta
    have hc := intervalIntegral.integral_comp_sub_left (f := Real.smoothTransition) (d := 1)
      (a := u - 1) (b := u)
    have ha : (1 : ℝ) - (u - 1) = 2 - u := by ring
    have hb : (2 - u) - 1 = 1 - u := by ring
    rw [hb, ← ha, ← hc]
  rw [h2]
  unfold afEta
  have hcont_sym : Continuous (fun s : ℝ => Real.smoothTransition (1 - s)) :=
    hcont.comp (continuous_const.sub continuous_id)
  rw [← intervalIntegral.integral_add
    (hcont.intervalIntegrable _ _)
    (hcont_sym.intervalIntegrable _ _)]
  have h1 : ∀ s ∈ Set.uIcc (u - 1) u,
      Real.smoothTransition s + Real.smoothTransition (1 - s) = (1 : ℝ) :=
    fun s _ => smoothTransition_add_symm s
  rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma afEta_integral_zero_two : ∫ u in (0 : ℝ)..2, afEta u = 1 := by
  have hcont : Continuous afEta := contDiff_afEta.continuous
  have hsym := intervalIntegral.integral_comp_sub_left (f := afEta) (d := 2) (a := 0) (b := 2)
  have h20 : (2 : ℝ) - 0 = 2 := by ring
  have h22 : (2 : ℝ) - 2 = 0 := by ring
  rw [h22, h20] at hsym
  have hcont_sym : Continuous (fun u : ℝ => afEta (2 - u)) :=
    hcont.comp (continuous_const.sub continuous_id)
  have hsum : (∫ u in (0 : ℝ)..2, afEta u) + (∫ u in (0 : ℝ)..2, afEta (2 - u)) = 2 := by
    rw [← intervalIntegral.integral_add
      (hcont.intervalIntegrable 0 2)
      (hcont_sym.intervalIntegrable 0 2)]
    have h1 : ∀ u ∈ Set.uIcc (0 : ℝ) 2, afEta u + afEta (2 - u) = (1 : ℝ) :=
      fun u _ => afEta_add_symm u
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hsym] at hsum
  linarith

private lemma afEta_five_fourths_bounds :
    (5 / 8 : ℝ) ≤ afEta (5 / 4 : ℝ) ∧ afEta (5 / 4 : ℝ) ≤ (3 / 4 : ℝ) := by
  have h1_val : afEta 1 = (1 / 2 : ℝ) := by
    have h := afEta_add_symm 1
    norm_num at h
    linarith
  constructor
  · set g : ℝ → ℝ := fun u => afEta u - (1 / 2 : ℝ) * u
    have hgd : ∀ u : ℝ, HasDerivAt g
        (Real.smoothTransition u - Real.smoothTransition (u - 1) - (1 / 2 : ℝ)) u :=
      fun u => (hasDerivAt_afEta u).sub (((hasDerivAt_id u).const_mul (1 / 2 : ℝ)).congr_deriv (by ring))
    have hmono : MonotoneOn g (Icc (1 : ℝ) (5 / 4 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 1 (5 / 4))
      · exact (show Differentiable ℝ g from fun u => (hgd u).differentiableAt).continuous.continuousOn
      · exact (show Differentiable ℝ g from fun u => (hgd u).differentiableAt).differentiableOn
      · intro u hu
        rw [(hgd u).deriv]
        have hmem := interior_subset hu
        have hu1 : Real.smoothTransition u = 1 := Real.smoothTransition.one_of_one_le hmem.1
        have hu2 : Real.smoothTransition (u - 1) ≤ (1 / 2 : ℝ) := by
          rw [← smoothTransition_half]
          exact Real.smoothTransition.monotone (by linarith [hmem.2])
        linarith
    have hle := hmono (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num)
    dsimp only [g] at hle
    rw [h1_val] at hle
    linarith
  · set g : ℝ → ℝ := fun u => afEta u - u
    have hgd : ∀ u : ℝ, HasDerivAt g
        (Real.smoothTransition u - Real.smoothTransition (u - 1) - 1) u :=
      fun u => (hasDerivAt_afEta u).sub (hasDerivAt_id u)
    have hanti : AntitoneOn g (Icc (1 : ℝ) (5 / 4 : ℝ)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 1 (5 / 4))
      · exact (show Differentiable ℝ g from fun u => (hgd u).differentiableAt).continuous.continuousOn
      · exact (show Differentiable ℝ g from fun u => (hgd u).differentiableAt).differentiableOn
      · intro u _
        rw [(hgd u).deriv]
        linarith [(deriv_afEta_bounds u).2, (hasDerivAt_afEta u).deriv]
    have hle := hanti (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num)
    dsimp only [g] at hle
    rw [h1_val] at hle
    linarith

/-- Extended asymptotically flat curvature decay profile `σ_af(t)`: agrees identically with
`seedSigma(t)` on `(-∞, 31/4]` and ramps smoothly from `5/4` to `38/25 = 1.52 > 3/2` on
`[31/4, 91/4]` (`t₀ = 31/4`, `H = 15/2`, `t₀ + 2 H = 91/4`). -/
def afSigma (t : ℝ) : ℝ :=
  seedSigma t + (27 / 100 : ℝ) * afEta ((t - (31 / 4 : ℝ)) / (15 / 2 : ℝ))

lemma contDiff_afSigma : ContDiff ℝ (⊤ : ℕ∞) afSigma := by
  unfold afSigma
  exact contDiff_seedSigma.add
    (contDiff_const.mul (contDiff_afEta.comp ((contDiff_id.sub contDiff_const).div_const _)))

private lemma afSigma_eq_seedSigma_of_le {t : ℝ} (ht : t ≤ (31 / 4 : ℝ)) :
    afSigma t = seedSigma t := by
  unfold afSigma
  rw [afEta_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)),
    mul_zero, add_zero]

private lemma afSigma_eq_of_ge_one {t : ℝ} (ht : (1 : ℝ) ≤ t) :
    afSigma t = (5 / 4 : ℝ) + (27 / 100 : ℝ) * afEta ((t - (31 / 4 : ℝ)) / (15 / 2 : ℝ)) := by
  unfold afSigma
  rw [seed_handoff_at_eleven_halves.1 t ht]

private lemma afSigma_eq_top_of_ge {t : ℝ} (ht : (91 / 4 : ℝ) ≤ t) :
    afSigma t = (38 / 25 : ℝ) := by
  rw [afSigma_eq_of_ge_one (by linarith), afEta_eq_one_of_two_le (by linarith)]
  norm_num

lemma afSigma_bounds (t : ℝ) : 0 ≤ afSigma t ∧ afSigma t ≤ (38 / 25 : ℝ) := by
  unfold afSigma
  have hs0 := seedSigma_nonneg t
  have hs1 := seedSigma_le t
  have he := afEta_bounds ((t - (31 / 4 : ℝ)) / (15 / 2 : ℝ))
  exact ⟨by linarith, by linarith⟩

private lemma deriv_afSigma_bounds_on_ramp {t : ℝ} (ht : (31 / 4 : ℝ) ≤ t) :
    0 ≤ deriv afSigma t ∧ deriv afSigma t ≤ (9 / 250 : ℝ) := by
  have hev : afSigma =ᶠ[𝓝 t]
      (fun s => (5 / 4 : ℝ) + (27 / 100 : ℝ) * afEta ((s - (31 / 4 : ℝ)) / (15 / 2 : ℝ))) :=
    Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : (1 : ℝ) < t)) fun s hs =>
      afSigma_eq_of_ge_one (le_of_lt hs)
  set u : ℝ := (t - (31 / 4 : ℝ)) / (15 / 2 : ℝ)
  have hu_d : HasDerivAt (fun s : ℝ => (s - (31 / 4 : ℝ)) / (15 / 2 : ℝ)) (2 / 15 : ℝ) t :=
    (((hasDerivAt_id t).sub_const (31 / 4 : ℝ)).div_const (15 / 2 : ℝ)).congr_deriv (by norm_num)
  have hcomp : HasDerivAt (fun s => afEta ((s - (31 / 4 : ℝ)) / (15 / 2 : ℝ)))
      (deriv afEta u * (2 / 15 : ℝ)) t := by
    have ha : HasDerivAt afEta (deriv afEta u) u :=
      (contDiff_afEta.differentiable (by simp) u).hasDerivAt
    exact ha.comp t hu_d
  have hlin : HasDerivAt
      (fun s => (5 / 4 : ℝ) + (27 / 100 : ℝ) * afEta ((s - (31 / 4 : ℝ)) / (15 / 2 : ℝ)))
      ((27 / 100 : ℝ) * (deriv afEta u * (2 / 15 : ℝ))) t := by
    simpa using (hcomp.const_mul (27 / 100 : ℝ)).const_add (5 / 4 : ℝ)
  rw [(hlin.congr_of_eventuallyEq hev).deriv]
  have heb := deriv_afEta_bounds u
  exact ⟨by linarith, by linarith⟩

/-- Cumulative integral `I_{σ_af}(t) = ∫_0^t afSigma(s) ds`. -/
private def afIsig (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, afSigma s

private lemma hasDerivAt_afIsig (t : ℝ) : HasDerivAt afIsig (afSigma t) t := by
  have hcont : Continuous afSigma := contDiff_afSigma.continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
    hcont.continuousAt

private lemma contDiff_afIsig : ContDiff ℝ (⊤ : ℕ∞) afIsig := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    have hd : Differentiable ℝ afIsig := fun t => (hasDerivAt_afIsig t).differentiableAt
    exact contDiff_zero.mpr hd.continuous
  | succ n _ =>
    have hdiff : Differentiable ℝ afIsig := fun t => (hasDerivAt_afIsig t).differentiableAt
    have hdeq : deriv afIsig = afSigma := funext fun t => (hasDerivAt_afIsig t).deriv
    have hcd : ContDiff ℝ ((n : ℕ) + 1 : ℕ∞ω) afIsig := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨hdiff, fun h => by simp at h, ?_⟩
      rw [hdeq]
      exact contDiff_afSigma.of_le (by simp)
    exact_mod_cast hcd

private lemma afIsig_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : afIsig t = 0 := by
  unfold afIsig
  have hzero : ∀ s ∈ uIcc (0 : ℝ) t, afSigma s = 0 := by
    intro s hs
    rw [uIcc_of_ge ht] at hs
    rw [afSigma_eq_seedSigma_of_le (by linarith [hs.2]), (seed_eq_kasner_of_nonpos hs.2).1]
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]

/-- Extended radial extrinsic-curvature decay amplitude `S_{1,af}(t) = -3 exp(-I_{σ_af}(t))`. -/
def afS1 (t : ℝ) : ℝ :=
  -3 * Real.exp (-afIsig t)

/-- Extended coupling factor `q(t) S_{1,af}(t)² = (3969/100) exp(2t - 2 I_{σ_af}(t))`. -/
def afQS1Sq (t : ℝ) : ℝ :=
  (3969 / 100 : ℝ) * Real.exp (2 * t - 2 * afIsig t)

lemma contDiff_afS1 : ContDiff ℝ (⊤ : ℕ∞) afS1 :=
  contDiff_const.mul (Real.contDiff_exp.comp contDiff_afIsig.neg)

private lemma contDiff_afQS1Sq : ContDiff ℝ (⊤ : ℕ∞) afQS1Sq :=
  contDiff_const.mul
    (Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).sub (contDiff_const.mul contDiff_afIsig)))

lemma hasDerivAt_afS1 (t : ℝ) : HasDerivAt afS1 (-afSigma t * afS1 t) t := by
  have hneg : HasDerivAt (fun s : ℝ => -afIsig s) (-afSigma t) t := (hasDerivAt_afIsig t).neg
  have hexp : HasDerivAt (fun s : ℝ => -3 * Real.exp (-afIsig s))
      (-3 * (Real.exp (-afIsig t) * (-afSigma t))) t := (hneg.exp).const_mul (-3 : ℝ)
  change HasDerivAt (fun s : ℝ => -3 * Real.exp (-afIsig s)) (-afSigma t * afS1 t) t
  convert hexp using 1
  unfold afS1
  ring

lemma afQS1Sq_eq_mul_afS1_sq (t : ℝ) :
    (21 / 10 : ℝ) ^ 2 * Real.exp (2 * t) * (afS1 t) ^ 2 = afQS1Sq t := by
  unfold afS1 afQS1Sq
  have hexp : Real.exp (2 * t - 2 * afIsig t) =
      Real.exp (2 * t) * (Real.exp (-afIsig t)) ^ 2 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [hexp]
  ring

private lemma afS1_eq_seedS1_of_le {t : ℝ} (ht : t ≤ (31 / 4 : ℝ)) :
    afS1 t = seedS1 t ∧ afQS1Sq t = seedQS1Sq t := by
  set g : ℝ → ℝ := fun s => seedS1 s * Real.exp (afIsig s)
  have hgd : ∀ s : ℝ, HasDerivAt g
      ((-seedSigma s * seedS1 s) * Real.exp (afIsig s) +
        seedS1 s * (Real.exp (afIsig s) * afSigma s)) s :=
    fun s => (hasDerivAt_seedS1 s).mul ((hasDerivAt_afIsig s).exp)
  have hg0 : g 0 = -3 := by
    dsimp only [g]
    rw [afIsig_eq_zero_of_nonpos le_rfl, (seed_eq_kasner_of_nonpos le_rfl).2.1,
      Real.exp_zero, mul_one]
  have hg_eq : g t = -3 := by
    rcases le_total t 0 with ht0 | ht0
    · have hmono : MonotoneOn g (Icc t 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc t 0)
        · exact (show Differentiable ℝ g from fun s => (hgd s).differentiableAt).continuous.continuousOn
        · exact (show Differentiable ℝ g from fun s => (hgd s).differentiableAt).differentiableOn
        · intro s hs
          rw [(hgd s).deriv, afSigma_eq_seedSigma_of_le (by linarith [(interior_subset hs).2])]
          ring_nf; exact le_rfl
      have hanti : AntitoneOn g (Icc t 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc t 0)
        · exact (show Differentiable ℝ g from fun s => (hgd s).differentiableAt).continuous.continuousOn
        · exact (show Differentiable ℝ g from fun s => (hgd s).differentiableAt).differentiableOn
        · intro s hs
          rw [(hgd s).deriv, afSigma_eq_seedSigma_of_le (by linarith [(interior_subset hs).2])]
          ring_nf; exact le_rfl
      have h1 := hmono (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
      have h2 := hanti (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
      linarith
    · have hmono : MonotoneOn g (Icc 0 t) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        · exact (show Differentiable ℝ g from fun s => (hgd s).differentiableAt).continuous.continuousOn
        · exact (show Differentiable ℝ g from fun s => (hgd s).differentiableAt).differentiableOn
        · intro s hs
          rw [(hgd s).deriv, afSigma_eq_seedSigma_of_le (by linarith [(interior_subset hs).2])]
          ring_nf; exact le_rfl
      have hanti : AntitoneOn g (Icc 0 t) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        · exact (show Differentiable ℝ g from fun s => (hgd s).differentiableAt).continuous.continuousOn
        · exact (show Differentiable ℝ g from fun s => (hgd s).differentiableAt).differentiableOn
        · intro s hs
          rw [(hgd s).deriv, afSigma_eq_seedSigma_of_le (by linarith [(interior_subset hs).2])]
          ring_nf; exact le_rfl
      have h1 := hmono (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
      have h2 := hanti (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
      linarith
  have hs1_eq : afS1 t = seedS1 t := by
    unfold afS1
    have hmul := congr_arg (fun z => z * Real.exp (-afIsig t)) hg_eq
    dsimp only [g] at hmul
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
    exact hmul.symm
  refine ⟨hs1_eq, ?_⟩
  rw [← afQS1Sq_eq_mul_afS1_sq, ← seedQS1Sq_eq_mul_seedS1_sq, hs1_eq]

/-! ### 2. Globally `C^∞` ODE vector field `afVecField`, solution `afY`, and `(-∞, 31/4]` uniqueness -/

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

/-- Compactly supported 3D box cutoff equal to `1` on `[1/2, 8] × [-21, 3] × [-1/2, 11/10]`
and `0` outside `(1/4, 9) × (-22, 4) × (-1, 6/5)` (accommodating the sign crossing `T < 0`
and negative asymptotic `Π` regime on `[31/4, ∞)`). -/
private def afBoxChi (Y : Vec3) : ℝ :=
  smoothBox1D (1 / 4) (1 / 2) 8 9 (Y 0) *
    smoothBox1D (-22) (-21) 3 4 (Y 1) *
    smoothBox1D (-1) (-1 / 2) (11 / 10) (6 / 5) (Y 2)

private lemma contDiff_afBoxChi : ContDiff ℝ (⊤ : ℕ∞) afBoxChi := by
  unfold afBoxChi
  have c0 := (contDiff_smoothBox1D (1 / 4) (1 / 2) 8 9).comp (contDiff_vec3_apply contDiff_id 0)
  have c1 := (contDiff_smoothBox1D (-22) (-21) 3 4).comp (contDiff_vec3_apply contDiff_id 1)
  have c2 := (contDiff_smoothBox1D (-1) (-1 / 2) (11 / 10) (6 / 5)).comp
    (contDiff_vec3_apply contDiff_id 2)
  exact (c0.mul c1).mul c2

private lemma afBoxChi_eq_one {Y : Vec3}
    (h0 : (1 / 2 : ℝ) ≤ Y 0 ∧ Y 0 ≤ 8)
    (h1 : (-21 : ℝ) ≤ Y 1 ∧ Y 1 ≤ 3)
    (h2 : (-1 / 2 : ℝ) ≤ Y 2 ∧ Y 2 ≤ 11 / 10) :
    afBoxChi Y = 1 := by
  unfold afBoxChi
  rw [smoothBox1D_eq_one (by norm_num) (by norm_num) h0.1 h0.2,
    smoothBox1D_eq_one (by norm_num) (by norm_num) h1.1 h1.2,
    smoothBox1D_eq_one (by norm_num) (by norm_num) h2.1 h2.2]
  ring

private lemma afBoxChi_support_bounds {Y : Vec3} (hne : afBoxChi Y ≠ 0) :
    (1 / 4 : ℝ) ≤ Y 0 ∧ Y 0 ≤ 9 ∧
    (-22 : ℝ) ≤ Y 1 ∧ Y 1 ≤ 4 ∧
    (-1 : ℝ) ≤ Y 2 ∧ Y 2 ≤ 6 / 5 := by
  unfold afBoxChi at hne
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra h; exact hne (by
      rw [smoothBox1D_eq_zero_of_le (by norm_num) (le_of_not_ge h)]; ring)
  · by_contra h; exact hne (by
      rw [smoothBox1D_eq_zero_of_ge (by norm_num) (le_of_not_ge h)]; ring)
  · by_contra h; exact hne (by
      rw [smoothBox1D_eq_zero_of_le (a0 := -22) (by norm_num) (le_of_not_ge h)]; ring)
  · by_contra h; exact hne (by
      rw [smoothBox1D_eq_zero_of_ge (b1 := 3) (by norm_num) (le_of_not_ge h)]; ring)
  · by_contra h; exact hne (by
      rw [smoothBox1D_eq_zero_of_le (a0 := -1) (by norm_num) (le_of_not_ge h)]; ring)
  · by_contra h; exact hne (by
      rw [smoothBox1D_eq_zero_of_ge (b1 := 11 / 10) (by norm_num) (le_of_not_ge h)]; ring)

private def afClampedS (W : ℝ) : ℝ :=
  (Real.sqrt (clampPos (1 / 4 : ℝ) W))⁻¹

private def afClampedRho (sig W T : ℝ) : ℝ :=
  Real.sqrt (clampPos (1 / 200 : ℝ) (seedDiscRRaw sig (afClampedS W) T))

private def afRawFWith (qS1 sig W Pi T s rho : ℝ) : Vec3 :=
  vec3Mk
    ((1 - W) + (1 / 4 : ℝ) * qS1 * Pi * ((2 * sig - 3 + 6 * s * T) * Pi - 4 * T ^ 2))
    ((2 * sig - 3 + 3 * s * T) * Pi + 2 * s * T - 2 * T ^ 2)
    ((sig - 3) * T + s * (3 * s * T + sig - 2 + 4 * rho))

private def afVecField (t : ℝ) (Y : Vec3) : Vec3 :=
  let sig := afSigma t
  let s := afClampedS (Y 0)
  let rho := afClampedRho sig (Y 0) (Y 2)
  afBoxChi Y • afRawFWith (afQS1Sq t) sig (Y 0) (Y 1) (Y 2) s rho

private def afY0 : Vec3 :=
  vec3Mk 1 (4 / 3) 1

/-- Uncutoff region `AfK1` on which `afVecField` reduces identically to the exact nonlinear
radial Einstein vacuum vector field `afRawFWith`. -/
private def AfK1 (t : ℝ) (Y : Vec3) : Prop :=
  (1 / 2 : ℝ) ≤ Y 0 ∧ Y 0 ≤ 8 ∧
  (-21 : ℝ) ≤ Y 1 ∧ Y 1 ≤ 3 ∧
  (-1 / 2 : ℝ) ≤ Y 2 ∧ Y 2 ≤ 11 / 10 ∧
  (1 / 100 : ℝ) ≤ seedDiscRRaw (afSigma t) ((Real.sqrt (Y 0))⁻¹) (Y 2)

private lemma afVecField_eq_raw_of_AfK1 {t : ℝ} {Y : Vec3} (hK : AfK1 t Y) :
    afVecField t Y =
      afRawFWith (afQS1Sq t) (afSigma t) (Y 0) (Y 1) (Y 2)
        ((Real.sqrt (Y 0))⁻¹)
        (Real.sqrt (seedDiscRRaw (afSigma t) ((Real.sqrt (Y 0))⁻¹) (Y 2))) := by
  rcases hK with ⟨hW0, hW1, hPi0, hPi1, hT0, hT1, hR⟩
  unfold afVecField
  dsimp only
  have hchi : afBoxChi Y = 1 := afBoxChi_eq_one ⟨hW0, hW1⟩ ⟨hPi0, hPi1⟩ ⟨hT0, hT1⟩
  have hs : afClampedS (Y 0) = (Real.sqrt (Y 0))⁻¹ := by
    unfold afClampedS
    rw [clampPos_eq_self (by norm_num) (by linarith)]
  have hrho : afClampedRho (afSigma t) (Y 0) (Y 2) =
      Real.sqrt (seedDiscRRaw (afSigma t) ((Real.sqrt (Y 0))⁻¹) (Y 2)) := by
    unfold afClampedRho
    rw [hs, clampPos_eq_self (by norm_num) (by linarith)]
  rw [hchi, hs, hrho, one_smul]

private lemma contDiff_afClampedS : ContDiff ℝ (⊤ : ℕ∞) afClampedS := by
  unfold afClampedS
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

private lemma contDiff_afVecField_uncurry :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry afVecField) := by
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.1) := contDiff_fst
  have hY : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.2) := contDiff_snd
  have hW : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.2 0) := contDiff_vec3_apply hY 0
  have hPi : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.2 1) := contDiff_vec3_apply hY 1
  have hT : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => p.2 2) := contDiff_vec3_apply hY 2
  have hsig : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => afSigma p.1) :=
    contDiff_afSigma.comp ht
  have hq : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => afQS1Sq p.1) :=
    contDiff_afQS1Sq.comp ht
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => afClampedS (p.2 0)) :=
    contDiff_afClampedS.comp hW
  have hRraw : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => seedDiscRRaw (afSigma p.1) (afClampedS (p.2 0)) (p.2 2)) := by
    unfold seedDiscRRaw
    exact (hT.pow 2).add (contDiff_const.mul
      ((contDiff_const.sub hsig).sub ((contDiff_const.mul hs).mul hT)))
  have hRcl : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 =>
        clampPos (1 / 200 : ℝ) (seedDiscRRaw (afSigma p.1) (afClampedS (p.2 0)) (p.2 2))) :=
    (contDiff_clampPos (1 / 200 : ℝ)).comp hRraw
  have hrho : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => afClampedRho (afSigma p.1) (p.2 0) (p.2 2)) := by
    unfold afClampedRho
    rw [contDiff_iff_contDiffAt]
    intro p
    exact hRcl.contDiffAt.sqrt (ne_of_gt
      (lt_of_lt_of_le (by norm_num) (le_clampPos (by norm_num) _)))
  have hchi : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => afBoxChi p.2) :=
    contDiff_afBoxChi.comp hY
  have hF0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 =>
      (1 - p.2 0) + (1 / 4 : ℝ) * afQS1Sq p.1 * p.2 1 *
        ((2 * afSigma p.1 - 3 + 6 * afClampedS (p.2 0) * p.2 2) * p.2 1 - 4 * p.2 2 ^ 2)) :=
    (contDiff_const.sub hW).add
      (((contDiff_const.mul hq).mul hPi).mul
        (((((contDiff_const.mul hsig).sub contDiff_const).add
          ((contDiff_const.mul hs).mul hT)).mul hPi).sub (contDiff_const.mul (hT.pow 2))))
  have hF1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 =>
      (2 * afSigma p.1 - 3 + 3 * afClampedS (p.2 0) * p.2 2) * p.2 1 +
        2 * afClampedS (p.2 0) * p.2 2 - 2 * p.2 2 ^ 2) :=
    ((((((contDiff_const.mul hsig).sub contDiff_const).add
      ((contDiff_const.mul hs).mul hT)).mul hPi).add
        ((contDiff_const.mul hs).mul hT)).sub (contDiff_const.mul (hT.pow 2)))
  have hF2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 =>
      (afSigma p.1 - 3) * p.2 2 + afClampedS (p.2 0) *
        (3 * afClampedS (p.2 0) * p.2 2 + afSigma p.1 - 2 +
          4 * afClampedRho (afSigma p.1) (p.2 0) (p.2 2))) :=
    ((hsig.sub contDiff_const).mul hT).add
      (hs.mul (((((contDiff_const.mul hs).mul hT).add hsig).sub contDiff_const).add
        (contDiff_const.mul hrho)))
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 =>
    afBoxChi p.2 • vec3Mk _ _ _)
  exact hchi.smul (contDiff_vec3Mk hF0 hF1 hF2)

private lemma afVecField_eq_zero_of_norm_ge {t : ℝ} {Y : Vec3} (hY : (25 : ℝ) ≤ ‖Y‖) :
    afVecField t Y = 0 := by
  by_cases hchi : afBoxChi Y = 0
  · simp [afVecField, hchi]
  · exfalso
    obtain ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩ := afBoxChi_support_bounds hchi
    have hsq : (25 : ℝ) ^ 2 ≤ ‖Y‖ ^ 2 := sq_le_sq' (by linarith) hY
    rw [norm_sq_eq_sum_fin3] at hsq
    nlinarith

private lemma exists_af_global_bounds_on_slab (N : ℕ) :
    ∃ L K : ℝ≥0,
      (∀ t ∈ Icc (-(N : ℝ)) (N : ℝ), ∀ Y : Vec3, ‖afVecField t Y‖ ≤ (L : ℝ)) ∧
      (∀ t ∈ Icc (-(N : ℝ)) (N : ℝ), LipschitzWith K (afVecField t)) := by
  let S_N : Set (ℝ × Vec3) := Icc (-(N : ℝ)) (N : ℝ) ×ˢ closedBall (0 : Vec3) 26
  have hcomp : IsCompact S_N := isCompact_Icc.prod (isCompact_closedBall (0 : Vec3) 26)
  have hcd1 : ContDiff ℝ 1 (Function.uncurry afVecField) :=
    contDiff_afVecField_uncurry.of_le (by simp)
  have hcontF : Continuous (Function.uncurry afVecField) := hcd1.continuous
  obtain ⟨L0, hL0⟩ := hcomp.exists_bound_of_continuousOn hcontF.continuousOn
  let L : ℝ≥0 := ⟨max L0 0, le_max_right L0 0⟩
  have hnorm_le : ∀ t ∈ Icc (-(N : ℝ)) (N : ℝ), ∀ Y : Vec3, ‖afVecField t Y‖ ≤ (L : ℝ) := by
    intro t ht Y
    by_cases hY : ‖Y‖ ≤ 26
    · have hmem : (t, Y) ∈ S_N := ⟨ht, by simpa [mem_closedBall, dist_zero_right] using hY⟩
      exact (hL0 (t, Y) hmem).trans (le_max_left L0 0)
    · rw [afVecField_eq_zero_of_norm_ge (by linarith : (25 : ℝ) ≤ ‖Y‖), norm_zero]
      exact le_max_right L0 0
  have hcontDF : Continuous (fun p : ℝ × Vec3 => fderiv ℝ (Function.uncurry afVecField) p) :=
    hcd1.continuous_fderiv one_ne_zero
  obtain ⟨K0, hK0⟩ := hcomp.exists_bound_of_continuousOn hcontDF.continuousOn
  let K : ℝ≥0 := ⟨max K0 0, le_max_right K0 0⟩
  have hlip : ∀ t ∈ Icc (-(N : ℝ)) (N : ℝ), LipschitzWith K (afVecField t) := by
    intro t ht
    rw [← lipschitzOnWith_univ]
    apply convex_univ.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
    · intro Y _
      have hd : DifferentiableAt ℝ (Function.uncurry afVecField) (t, Y) :=
        hcd1.differentiable one_ne_zero (t, Y)
      exact hd.comp Y ((differentiableAt_const t).prodMk differentiableAt_id)
    · intro Y _
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      by_cases hY : ‖Y‖ ≤ 26
      · have hmem : (t, Y) ∈ S_N := ⟨ht, by simpa [mem_closedBall, dist_zero_right] using hY⟩
        have hinr : HasFDerivAt (fun Z : Vec3 => (t, Z))
            (ContinuousLinearMap.inr ℝ ℝ Vec3) Y :=
          ((hasFDerivAt_const t Y).prodMk (hasFDerivAt_id Y))
        have hd : DifferentiableAt ℝ (Function.uncurry afVecField) (t, Y) :=
          hcd1.differentiable one_ne_zero (t, Y)
        have hfeq : fderiv ℝ (afVecField t) Y =
            (fderiv ℝ (Function.uncurry afVecField) (t, Y)).comp
              (ContinuousLinearMap.inr ℝ ℝ Vec3) :=
          (hd.hasFDerivAt.comp Y hinr).fderiv
        rw [hfeq]
        calc ‖(fderiv ℝ (Function.uncurry afVecField) (t, Y)).comp
              (ContinuousLinearMap.inr ℝ ℝ Vec3)‖
            ≤ ‖fderiv ℝ (Function.uncurry afVecField) (t, Y)‖ *
                ‖(ContinuousLinearMap.inr ℝ ℝ Vec3)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖fderiv ℝ (Function.uncurry afVecField) (t, Y)‖ * 1 := by
              gcongr
              exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
                simp [Prod.norm_def]
          _ = ‖fderiv ℝ (Function.uncurry afVecField) (t, Y)‖ := mul_one _
          _ ≤ K0 := hK0 (t, Y) hmem
          _ ≤ (K : ℝ) := le_max_left K0 0
      · have hopen : IsOpen {Z : Vec3 | (25 : ℝ) < ‖Z‖} :=
          isOpen_lt continuous_const continuous_norm
        have hmem25 : Y ∈ {Z : Vec3 | (25 : ℝ) < ‖Z‖} := by
          change (25 : ℝ) < ‖Y‖; linarith
        have hev : afVecField t =ᶠ[𝓝 Y] (fun _ => (0 : Vec3)) :=
          Filter.eventually_of_mem (hopen.mem_nhds hmem25) fun Z hZ =>
            afVecField_eq_zero_of_norm_ge (le_of_lt hZ)
        have h0fd : HasFDerivAt (afVecField t) (0 : Vec3 →L[ℝ] Vec3) Y :=
          (hasFDerivAt_const (0 : Vec3) Y).congr_of_eventuallyEq hev
        rw [h0fd.fderiv, norm_zero]
        exact le_max_right K0 0
  exact ⟨L, K, hnorm_le, hlip⟩

private lemma exists_af_slab_solution (N : ℕ) :
    ∃ α : ℝ → Vec3, α 0 = afY0 ∧
      ∀ t ∈ Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ),
        HasDerivWithinAt α (afVecField t (α t))
          (Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)) t := by
  set M : ℕ := N + 1
  obtain ⟨L, K, hL, hK⟩ := exists_af_global_bounds_on_slab M
  have h0mem : (0 : ℝ) ∈ Icc (-(M : ℝ)) (M : ℝ) := by
    constructor <;> [linarith [Nat.cast_nonneg (α := ℝ) M]; exact Nat.cast_nonneg M]
  let a : ℝ≥0 := L * (M : ℝ≥0) + 1
  have hpl : IsPicardLindelof afVecField ⟨0, h0mem⟩ afY0 a 0 L K :=
    { lipschitzOnWith := fun t ht => (hK t ht).lipschitzOnWith
      continuousOn := fun x _ =>
        (contDiff_afVecField_uncurry.continuous.comp
          (continuous_id.prodMk (continuous_const (y := x)))).continuousOn
      norm_le := fun t ht x _ => hL t ht x
      mul_max_le := by
        rw [tsub_zero]
        dsimp only [a]
        push_cast
        simp only [sub_zero, zero_sub, neg_neg, max_self]
        linarith }
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private def afSolSlab (N : ℕ) : ℝ → Vec3 :=
  (exists_af_slab_solution N).choose

private lemma afSolSlab_zero (N : ℕ) : afSolSlab N 0 = afY0 :=
  (exists_af_slab_solution N).choose_spec.1

private lemma afSolSlab_derivWithin (N : ℕ) :
    ∀ t ∈ Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ),
      HasDerivWithinAt (afSolSlab N) (afVecField t (afSolSlab N t))
        (Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)) t :=
  (exists_af_slab_solution N).choose_spec.2

private lemma afSolSlab_hasDerivAt (N : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)) :
    HasDerivAt (afSolSlab N) (afVecField t (afSolSlab N t)) t :=
  (afSolSlab_derivWithin N t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

private lemma afSolSlab_eqOn {M N : ℕ} (hMN : M ≤ N) :
    EqOn (afSolSlab M) (afSolSlab N)
      (Icc (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ)) := by
  obtain ⟨_, K, _, hK⟩ := exists_af_global_bounds_on_slab (N + 1)
  have hMN1 : ((M + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hMN 1
  have hsub : Icc (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ) ⊆
      Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h0 : (0 : ℝ) ∈ Ioo (-((M + 1 : ℕ) : ℝ)) ((M + 1 : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    exact ⟨by linarith, hpos⟩
  apply ODE_solution_unique_of_mem_Icc
    (v := afVecField) (s := fun _ => Set.univ) (K := K) (t₀ := 0)
  · intro t ht; exact (hK t (hsub ⟨le_of_lt ht.1, le_of_lt ht.2⟩)).lipschitzOnWith
  · exact h0
  · exact (show ContinuousOn (afSolSlab M) _ from fun t ht => (afSolSlab_derivWithin M t ht).continuousWithinAt)
  · intro t ht; exact afSolSlab_hasDerivAt M ht
  · intro _ _; trivial
  · exact (show ContinuousOn (afSolSlab N) _ from fun t ht => (afSolSlab_derivWithin N t ht).continuousWithinAt).mono hsub
  · intro t ht
    exact afSolSlab_hasDerivAt N ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro _ _; trivial
  · rw [afSolSlab_zero M, afSolSlab_zero N]

private def afY (t : ℝ) : Vec3 :=
  afSolSlab (Nat.ceil |t| + 1) t

private lemma afY_eq_slab_on {N : ℕ} {t : ℝ}
    (ht : t ∈ Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)) :
    afY t = afSolSlab N t := by
  unfold afY
  set M : ℕ := Nat.ceil |t| + 1
  rcases le_total M N with hMN | hNM
  · have habs : |t| ≤ ((M + 1 : ℕ) : ℝ) := by
      have hc : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
      have hm : (Nat.ceil |t| : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by
        dsimp only [M]; push_cast; linarith
      exact hc.trans hm
    exact afSolSlab_eqOn hMN ⟨(abs_le.mp habs).1, (abs_le.mp habs).2⟩
  · exact (afSolSlab_eqOn hNM ht).symm

private lemma hasDerivAt_afY (t : ℝ) :
    HasDerivAt afY (afVecField t (afY t)) t := by
  let N : ℕ := Nat.ceil |t| + 1
  have hN : |t| < ((N + 1 : ℕ) : ℝ) := by
    have hc : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
    dsimp only [N]; push_cast; linarith
  have ht_mem : t ∈ Ioo (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) := abs_lt.mp hN
  have hev : afY =ᶠ[𝓝 t] afSolSlab N :=
    Filter.eventually_of_mem (Ioo_mem_nhds ht_mem.1 ht_mem.2) fun s hs =>
      afY_eq_slab_on ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  have hyt : afY t = afSolSlab N t := hev.self_of_nhds
  rw [hyt]
  exact (afSolSlab_hasDerivAt N ht_mem).congr_of_eventuallyEq hev

private lemma contDiff_afY : ContDiff ℝ (⊤ : ℕ∞) afY := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    have hd : Differentiable ℝ afY := fun t => (hasDerivAt_afY t).differentiableAt
    exact contDiff_zero.mpr hd.continuous
  | succ n ih =>
    have hdiff : Differentiable ℝ afY := fun t => (hasDerivAt_afY t).differentiableAt
    have hdeq : deriv afY = fun t => Function.uncurry afVecField (t, afY t) :=
      funext fun t => (hasDerivAt_afY t).deriv
    have hcd : ContDiff ℝ ((n : ℕ) + 1 : ℕ∞ω) afY := by
      rw [contDiff_succ_iff_deriv]
      refine ⟨hdiff, fun h => by simp at h, ?_⟩
      rw [hdeq]
      exact (contDiff_afVecField_uncurry.of_le (by simp)).comp (contDiff_id.prodMk ih)
    exact_mod_cast hcd

/-- Extended radial metric factor `W_af(t) = afY t 0`. -/
def afW (t : ℝ) : ℝ := afY t 0

/-- Extended normalized radial trace component `Π_af(t) = afY t 1`. -/
def afPi (t : ℝ) : ℝ := afY t 1

/-- Extended scaled tangential component `T_af(t) = afY t 2`. -/
def afT (t : ℝ) : ℝ := afY t 2

private lemma afY_zero : afY 0 = afY0 := by
  rw [afY_eq_slab_on (N := 0) (by norm_num), afSolSlab_zero 0]

/-- By Picard–Lindelöf uniqueness, `afY(t)` coincides identically with `(seedW(t), seedPi(t), seedT(t))`
on `(-∞, 31/4]`. -/
private lemma afY_eq_seed_of_le {t : ℝ} (ht : t ≤ (31 / 4 : ℝ)) :
    afY t = vec3Mk (seedW t) (seedPi t) (seedT t) := by
  set seedVec : ℝ → Vec3 := fun s => vec3Mk (seedW s) (seedPi s) (seedT s)
  have hseed0 : seedVec 0 = afY0 := by
    obtain ⟨_, _, hw0, hpi0, hT0, _⟩ := seed_eq_kasner_of_nonpos (le_rfl : (0 : ℝ) ≤ 0)
    dsimp only [seedVec, afY0]
    rw [hw0, hpi0, hT0]
  have hseed_cont : Continuous seedVec :=
    (contDiff_vec3Mk contDiff_seedW contDiff_seedPi contDiff_seedT).continuous
  have hseed_deriv : ∀ s ≤ (31 / 4 : ℝ), HasDerivAt seedVec (afVecField s (seedVec s)) s := by
    intro s hs
    have hK : AfK1 s (seedVec s) := by
      dsimp only [AfK1, seedVec]
      simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
      have hw := seedW_bounds s
      have hpi := seedPi_bounds s
      have hT := seedT_bounds s
      have hR := seed_handoff_at_eleven_halves.2.2.2.2.2.2 s
      rw [afSigma_eq_seedSigma_of_le hs]
      exact ⟨hw.1, hw.2, by linarith [hpi.1], hpi.2, by linarith [hT.1], hT.2, hR⟩
    rw [afVecField_eq_raw_of_AfK1 hK]
    dsimp only [seedVec, afRawFWith]
    simp only [vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
    rw [afSigma_eq_seedSigma_of_le hs, (afS1_eq_seedS1_of_le hs).2]
    have hrho_eq : seedRho s =
        Real.sqrt (seedDiscRRaw (seedSigma s) ((Real.sqrt (seedW s))⁻¹) (seedT s)) := by
      rw [← seedRho_sq s, Real.sqrt_sq (le_trans (by norm_num) (seedRho_bounds s).1)]
    have hdT := hasDerivAt_seedT s
    rw [hrho_eq] at hdT
    exact hasDerivAt_vec3Mk (hasDerivAt_seedW s) (hasDerivAt_seedPi s) hdT
  let N : ℕ := max 8 (Nat.ceil |t| + 1)
  obtain ⟨_, K, _, hKlip⟩ := exists_af_global_bounds_on_slab N
  have hN_pos : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left 8 (Nat.ceil |t| + 1)
  have ht_ge : -(N : ℝ) < t := by
    have hc : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
    have hm : (Nat.ceil |t| + 1 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_max_right 8 (Nat.ceil |t| + 1)
    linarith [(abs_le.mp hc).1]
  have hsub : Icc (-(N : ℝ)) (31 / 4 : ℝ) ⊆ Icc (-(N : ℝ)) (N : ℝ) :=
    fun s hs => ⟨hs.1, hs.2.trans (by linarith)⟩
  have heqOn : EqOn afY seedVec (Icc (-(N : ℝ)) (31 / 4 : ℝ)) := by
    apply ODE_solution_unique_of_mem_Icc
      (v := afVecField) (s := fun _ => Set.univ) (K := K) (t₀ := 0)
    · intro s hs; exact (hKlip s (hsub ⟨le_of_lt hs.1, le_of_lt hs.2⟩)).lipschitzOnWith
    · exact ⟨by linarith, by norm_num⟩
    · exact contDiff_afY.continuous.continuousOn
    · intro s _; exact hasDerivAt_afY s
    · intro _ _; trivial
    · exact hseed_cont.continuousOn
    · intro s hs; exact hseed_deriv s (le_of_lt hs.2)
    · intro _ _; trivial
    · rw [afY_zero, hseed0]
  exact heqOn ⟨le_of_lt ht_ge, ht⟩

private lemma af_eq_seed_of_le {t : ℝ} (ht : t ≤ (31 / 4 : ℝ)) :
    afW t = seedW t ∧ afPi t = seedPi t ∧ afT t = seedT t := by
  have hy := afY_eq_seed_of_le ht
  exact ⟨by unfold afW; rw [hy, vec3Mk_apply_zero],
    by unfold afPi; rw [hy, vec3Mk_apply_one],
    by unfold afT; rw [hy, vec3Mk_apply_two]⟩

/-! ### 3. Phase 1 funnel contraction on `[11/2, 31/4]` to the handoff window at `t₀ = 31/4` -/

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

/-- First-exit lemma for any open invariant predicate `P : ℝ → Prop` on `[t0, t1]` (`P t0` holds). -/
private lemma forall_Icc_of_no_first_exit {t0 t1 : ℝ} {P Pcl : ℝ → Prop}
    (hopen : IsOpen {t : ℝ | P t})
    (hcl : IsClosed {t : ℝ | Pcl t})
    (himp : ∀ t, P t → Pcl t)
    (h0 : P t0)
    (hstep : ∀ tStar ∈ Ioc t0 t1, (∀ t ∈ Ico t0 tStar, P t) → Pcl tStar → P tStar) :
    ∀ t ∈ Icc t0 t1, P t := by
  intro t ht
  by_contra hnot
  let B : Set ℝ := Icc t0 t ∩ ({s : ℝ | P s})ᶜ
  have hB_closed : IsClosed B := isClosed_Icc.inter hopen.isClosed_compl
  have hB_ne : B.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩
  have hB_bdd : BddBelow B := ⟨t0, fun _ hs => hs.1.1⟩
  obtain ⟨hmem_star, hleast_star⟩ := hB_closed.isLeast_csInf hB_ne hB_bdd
  set tStar : ℝ := sInf B
  have htStar_ge : t0 ≤ tStar := hmem_star.1.1
  have htStar_le : tStar ≤ t1 := hmem_star.1.2.trans ht.2
  have htStar_not : ¬ P tStar := hmem_star.2
  have htStar_gt : t0 < tStar := lt_of_le_of_ne htStar_ge fun heq => htStar_not (heq ▸ h0)
  have hbefore : ∀ s ∈ Ico t0 tStar, P s := by
    intro s hs
    by_contra hns
    exact not_le_of_gt hs.2 (hleast_star ⟨⟨hs.1, (le_of_lt hs.2).trans hmem_star.1.2⟩, hns⟩)
  set seq : ℕ → ℝ := fun n => tStar - (tStar - t0) / ((n : ℝ) + 2)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Ico t0 tStar := by
    intro n
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hdiv_pos : 0 < (tStar - t0) / ((n : ℝ) + 2) := div_pos (by linarith) (by linarith)
    have hdiv_le : (tStar - t0) / ((n : ℝ) + 2) ≤ tStar - t0 :=
      div_le_self (by linarith) (by linarith)
    dsimp only [seq]
    exact ⟨by linarith, by linarith⟩
  have hseq_tend : Tendsto seq atTop (𝓝 tStar) := by
    have h0' : Tendsto (fun n : ℕ => (tStar - t0) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using tendsto_const_nhds.sub h0'
  have hpcl_star : Pcl tStar :=
    hcl.mem_of_tendsto hseq_tend (Filter.Eventually.of_forall fun n => himp _ (hbefore _ (hseq_mem n)))
  exact htStar_not (hstep tStar ⟨htStar_gt, htStar_le⟩ hbefore hpcl_star)

/-- Quadratic Taylor lower bound `1 + x + x² / 2 ≤ exp x` for `x ≥ 0`. -/
private lemma one_add_add_sq_div_two_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma exp_neg_nine_eighths_le : Real.exp (-(9 / 8 : ℝ)) ≤ (128 / 353 : ℝ) := by
  have h1 : (353 / 128 : ℝ) ≤ Real.exp (9 / 8 : ℝ) := by
    have h := one_add_add_sq_div_two_le_exp (x := (9 / 8 : ℝ)) (by norm_num)
    norm_num at h
    exact h
  have hmul : (353 / 128 : ℝ) * Real.exp (-(9 / 8 : ℝ)) ≤ 1 := by
    calc (353 / 128 : ℝ) * Real.exp (-(9 / 8 : ℝ))
        ≤ Real.exp (9 / 8 : ℝ) * Real.exp (-(9 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
      _ = 1 := by rw [← Real.exp_add]; norm_num
  linarith

private lemma seedPi_lt_twenty_three_twentieths {t : ℝ} (ht : (11 / 2 : ℝ) ≤ t) :
    seedPi t < (23 / 20 : ℝ) := by
  have hhand := seed_handoff_at_eleven_halves
  have hopen : IsOpen {s : ℝ | seedPi s < (23 / 20 : ℝ)} :=
    isOpen_lt contDiff_seedPi.continuous continuous_const
  have hcl : IsClosed {s : ℝ | seedPi s ≤ (23 / 20 : ℝ)} :=
    isClosed_le contDiff_seedPi.continuous continuous_const
  refine forall_Icc_of_no_first_exit (t0 := (11 / 2 : ℝ)) (t1 := t) hopen hcl
    (fun _ h => le_of_lt h) (by linarith [hhand.2.2.1.2]) ?_ t ⟨ht, le_rfl⟩
  intro tStar htStar hbefore hle_star
  rcases lt_or_eq_of_le hle_star with hlt | heq
  · exact hlt
  · exfalso
    have ht_ge : (11 / 2 : ℝ) ≤ tStar := le_of_lt htStar.1
    obtain ⟨_, _, _, hX_lo, hX_hi⟩ := hhand.2.2.2.2.2.1 tStar ht_ge
    have hsig : seedSigma tStar = (5 / 4 : ℝ) := hhand.1 tStar (by linarith)
    have hd : HasDerivAt (fun s => (23 / 20 : ℝ) - seedPi s)
        (-((2 * seedSigma tStar - 3 + 3 * (Real.sqrt (seedW tStar))⁻¹ * seedT tStar) *
          seedPi tStar + 2 * (Real.sqrt (seedW tStar))⁻¹ * seedT tStar - 2 * (seedT tStar) ^ 2))
        tStar := by
      simpa using (hasDerivAt_seedPi tStar).const_sub (23 / 20 : ℝ)
    refine not_hasDerivAt_pos_of_gt_on_Ico htStar.1
      (fun s hs => by rw [heq]; linarith [hbefore s hs]) hd ?_
    rw [hsig, heq]
    set X : ℝ := (Real.sqrt (seedW tStar))⁻¹ * seedT tStar
    have h3 : 3 * (Real.sqrt (seedW tStar))⁻¹ * seedT tStar = 3 * X := by dsimp only [X]; ring
    have h2 : 2 * (Real.sqrt (seedW tStar))⁻¹ * seedT tStar = 2 * X := by dsimp only [X]; ring
    rw [h3, h2]
    nlinarith [sq_nonneg (seedT tStar), hX_lo, hX_hi]

private lemma seedW_phase1_bounds :
    (∀ t : ℝ, (11 / 2 : ℝ) ≤ t →
      (7 / 10 : ℝ) < seedW t ∧ seedW t < 1 ∧
      (1 / 5 : ℝ) * Real.exp (11 / 2 : ℝ) ≤ Real.exp t * (1 - seedW t)) ∧
    (4 / 5 : ℝ) < seedW (31 / 4 : ℝ) := by
  have hhand := seed_handoff_at_eleven_halves
  set M : ℝ → ℝ := fun s => Real.exp s * (1 - seedW s)
  have hMd : ∀ s : ℝ, HasDerivAt M
      (-Real.exp s * (1 / 4 : ℝ) * seedQS1Sq s * seedPi s *
        ((2 * seedSigma s - 3 + 6 * (Real.sqrt (seedW s))⁻¹ * seedT s) * seedPi s -
          4 * (seedT s) ^ 2)) s := by
    intro s
    have h1W := (hasDerivAt_seedW s).const_sub (1 : ℝ)
    convert (Real.hasDerivAt_exp s).mul h1W using 1
    ring
  have hmono_M : MonotoneOn M (Ici (11 / 2 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (11 / 2 : ℝ))
    · exact (show Differentiable ℝ M from fun s => (hMd s).differentiableAt).continuous.continuousOn
    · exact (show Differentiable ℝ M from fun s => (hMd s).differentiableAt).differentiableOn
    · intro s hs
      rw [(hMd s).deriv]
      have hge : (11 / 2 : ℝ) ≤ s := interior_subset hs
      have hsig : seedSigma s = (5 / 4 : ℝ) := hhand.1 s (by linarith)
      obtain ⟨hPi_lo, _, _, _, hX_hi⟩ := hhand.2.2.2.2.2.1 s hge
      have hq_pos : 0 < seedQS1Sq s := by
        rw [hhand.2.2.2.2.1 s hge]
        exact mul_pos hhand.2.2.2.1.1 (Real.exp_pos _)
      rw [hsig]
      set X : ℝ := (Real.sqrt (seedW s))⁻¹ * seedT s
      have h6 : 6 * (Real.sqrt (seedW s))⁻¹ * seedT s = 6 * X := by dsimp only [X]; ring
      rw [h6]
      have hbrk_neg : (2 * (5 / 4 : ℝ) - 3 + 6 * X) * seedPi s - 4 * (seedT s) ^ 2 < 0 := by
        have hlin : 2 * (5 / 4 : ℝ) - 3 + 6 * X < 0 := by linarith
        have hp_neg : (2 * (5 / 4 : ℝ) - 3 + 6 * X) * seedPi s < 0 :=
          mul_neg_of_neg_of_pos hlin (by linarith)
        linarith [sq_nonneg (seedT s)]
      have hpos1 : 0 < Real.exp s * (1 / 4 : ℝ) * seedQS1Sq s * seedPi s := by
        have : 0 < seedPi s := by linarith
        positivity
      have hprod_neg : (Real.exp s * (1 / 4 : ℝ) * seedQS1Sq s * seedPi s) *
          ((2 * (5 / 4 : ℝ) - 3 + 6 * X) * seedPi s - 4 * (seedT s) ^ 2) < 0 :=
        mul_neg_of_pos_of_neg hpos1 hbrk_neg
      linarith
  have hM_11_lo : (1 / 5 : ℝ) * Real.exp (11 / 2 : ℝ) ≤ M (11 / 2 : ℝ) := by
    dsimp only [M]
    calc (1 / 5 : ℝ) * Real.exp (11 / 2 : ℝ)
        = Real.exp (11 / 2 : ℝ) * (1 / 5 : ℝ) := mul_comm _ _
      _ ≤ Real.exp (11 / 2 : ℝ) * (1 - seedW (11 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith [hhand.2.1.2]) (le_of_lt (Real.exp_pos _))
  have hM_11_hi : M (11 / 2 : ℝ) ≤ (1 / 4 : ℝ) * Real.exp (11 / 2 : ℝ) := by
    dsimp only [M]
    calc Real.exp (11 / 2 : ℝ) * (1 - seedW (11 / 2 : ℝ))
        ≤ Real.exp (11 / 2 : ℝ) * (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith [hhand.2.1.1]) (le_of_lt (Real.exp_pos _))
      _ = (1 / 4 : ℝ) * Real.exp (11 / 2 : ℝ) := mul_comm _ _
  have hW_lt_one : ∀ t : ℝ, (11 / 2 : ℝ) ≤ t →
      seedW t < 1 ∧ (1 / 5 : ℝ) * Real.exp (11 / 2 : ℝ) ≤ M t := by
    intro t ht
    have hge := hM_11_lo.trans (hmono_M (le_rfl : (11 / 2 : ℝ) ∈ Ici (11 / 2 : ℝ)) ht ht)
    have hpos : 0 < Real.exp t * (1 - seedW t) :=
      lt_of_lt_of_le (by positivity) hge
    have h1W : 0 < 1 - seedW t := (mul_pos_iff_of_pos_left (Real.exp_pos t)).mp hpos
    exact ⟨by linarith, hge⟩
  set U : ℝ → ℝ := fun s => M s - (7 / 10 : ℝ) * Real.exp (11 / 4 : ℝ) * Real.exp (s / 2)
  have hUd : ∀ s : ℝ, HasDerivAt U
      (deriv M s - (7 / 20 : ℝ) * Real.exp (11 / 4 : ℝ) * Real.exp (s / 2)) s := by
    intro s
    have hhalf : HasDerivAt (fun τ : ℝ => τ / 2) (1 / 2 : ℝ) s := by
      simpa using (hasDerivAt_id s).div_const (2 : ℝ)
    have hexp_d : HasDerivAt
        (fun τ => (7 / 10 : ℝ) * Real.exp (11 / 4 : ℝ) * Real.exp (τ / 2))
        ((7 / 20 : ℝ) * Real.exp (11 / 4 : ℝ) * Real.exp (s / 2)) s := by
      convert (hhalf.exp).const_mul ((7 / 10 : ℝ) * Real.exp (11 / 4 : ℝ)) using 1
      ring
    exact ((hMd s).congr_deriv (hMd s).deriv.symm).sub hexp_d
  have hanti_U : AntitoneOn U (Ici (11 / 2 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (11 / 2 : ℝ))
    · exact (show Differentiable ℝ U from fun s => (hUd s).differentiableAt).continuous.continuousOn
    · exact (show Differentiable ℝ U from fun s => (hUd s).differentiableAt).differentiableOn
    · intro s hs
      rw [(hUd s).deriv, (hMd s).deriv]
      have hge : (11 / 2 : ℝ) ≤ s := interior_subset hs
      have hsig : seedSigma s = (5 / 4 : ℝ) := hhand.1 s (by linarith)
      obtain ⟨hPi_lo, _, hT_pos, hX_lo, hX_hi⟩ := hhand.2.2.2.2.2.1 s hge
      have hPi_hi : seedPi s < (23 / 20 : ℝ) := seedPi_lt_twenty_three_twentieths hge
      have hW_lt1 : seedW s < 1 := (hW_lt_one s hge).1
      have hW_lo : (1 / 2 : ℝ) ≤ seedW s := (seedW_bounds s).1
      set X : ℝ := (Real.sqrt (seedW s))⁻¹ * seedT s
      have hT2_eq : (seedT s) ^ 2 = seedW s * X ^ 2 := by
        dsimp only [X]
        rw [mul_pow, inv_pow, Real.sq_sqrt (by linarith), ← mul_assoc,
          mul_inv_cancel₀ (by linarith), one_mul]
      have hT2_le : (seedT s) ^ 2 ≤ (19 / 250 : ℝ) ^ 2 := by
        rw [hT2_eq]
        have hX_pos : 0 ≤ X := le_of_lt (by linarith)
        have hX2 : X ^ 2 ≤ (19 / 250 : ℝ) ^ 2 := pow_le_pow_left₀ hX_pos (le_of_lt hX_hi) 2
        calc seedW s * X ^ 2 ≤ 1 * X ^ 2 := mul_le_mul_of_nonneg_right (le_of_lt hW_lt1) (sq_nonneg X)
          _ ≤ 1 * (19 / 250 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hX2 zero_le_one
          _ = (19 / 250 : ℝ) ^ 2 := one_mul _
      rw [hsig]
      have h6 : 6 * (Real.sqrt (seedW s))⁻¹ * seedT s = 6 * X := by dsimp only [X]; ring
      rw [h6]
      have hcoeff : -(1 / 4 : ℝ) * seedPi s *
          ((2 * (5 / 4 : ℝ) - 3 + 6 * X) * seedPi s - 4 * (seedT s) ^ 2) ≤ (1 / 20 : ℝ) := by
        have h1 : ((1 / 2 : ℝ) - 6 * X) * seedPi s ≤
            ((1 / 2 : ℝ) - 6 * (63 / 1000 : ℝ)) * (23 / 20 : ℝ) :=
          mul_le_mul (by linarith) (le_of_lt hPi_hi) (by linarith) (by norm_num)
        have h2 : (((1 / 2 : ℝ) - 6 * X) * seedPi s + 4 * (seedT s) ^ 2) * ((1 / 4 : ℝ) * seedPi s) ≤
            (((1 / 2 : ℝ) - 6 * (63 / 1000 : ℝ)) * (23 / 20 : ℝ) + 4 * (19 / 250 : ℝ) ^ 2) *
              ((1 / 4 : ℝ) * (23 / 20 : ℝ)) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
        have hid_c : -(1 / 4 : ℝ) * seedPi s *
            ((2 * (5 / 4 : ℝ) - 3 + 6 * X) * seedPi s - 4 * (seedT s) ^ 2) =
            (((1 / 2 : ℝ) - 6 * X) * seedPi s + 4 * (seedT s) ^ 2) * ((1 / 4 : ℝ) * seedPi s) := by
          ring
        rw [hid_c]
        linarith
      have hq_eq := hhand.2.2.2.2.1 s hge
      have hexp_q : Real.exp s * seedQS1Sq s ≤ 7 * Real.exp (11 / 4 : ℝ) * Real.exp (s / 2) := by
        rw [hq_eq]
        have hexp_id : Real.exp s * Real.exp (-(1 / 2 : ℝ) * (s - (11 / 2 : ℝ))) =
            Real.exp (11 / 4 : ℝ) * Real.exp (s / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc Real.exp s * (seedQS1Sq (11 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (s - (11 / 2 : ℝ))))
            = seedQS1Sq (11 / 2 : ℝ) * (Real.exp s * Real.exp (-(1 / 2 : ℝ) * (s - (11 / 2 : ℝ)))) := by ring
          _ = seedQS1Sq (11 / 2 : ℝ) * (Real.exp (11 / 4 : ℝ) * Real.exp (s / 2)) := by rw [hexp_id]
          _ ≤ 7 * (Real.exp (11 / 4 : ℝ) * Real.exp (s / 2)) :=
              mul_le_mul_of_nonneg_right (le_of_lt hhand.2.2.2.1.2) (by positivity)
          _ = 7 * Real.exp (11 / 4 : ℝ) * Real.exp (s / 2) := by ring
      have hlhs : -Real.exp s * (1 / 4 : ℝ) * seedQS1Sq s * seedPi s *
          ((2 * (5 / 4 : ℝ) - 3 + 6 * X) * seedPi s - 4 * (seedT s) ^ 2) =
          (Real.exp s * seedQS1Sq s) *
            (-(1 / 4 : ℝ) * seedPi s *
              ((2 * (5 / 4 : ℝ) - 3 + 6 * X) * seedPi s - 4 * (seedT s) ^ 2)) := by ring
      rw [hlhs]
      have hq_nn : 0 ≤ Real.exp s * seedQS1Sq s := by
        rw [hq_eq]; have := hhand.2.2.2.1.1; positivity
      have hmul_c : (Real.exp s * seedQS1Sq s) *
            (-(1 / 4 : ℝ) * seedPi s *
              ((2 * (5 / 4 : ℝ) - 3 + 6 * X) * seedPi s - 4 * (seedT s) ^ 2)) ≤
            (7 * Real.exp (11 / 4 : ℝ) * Real.exp (s / 2)) * (1 / 20 : ℝ) := by
        rcases le_or_gt (-(1 / 4 : ℝ) * seedPi s *
            ((2 * (5 / 4 : ℝ) - 3 + 6 * X) * seedPi s - 4 * (seedT s) ^ 2)) 0 with hnp | hpos
        · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hq_nn hnp) (by positivity)
        · exact mul_le_mul hexp_q hcoeff (le_of_lt hpos) (by positivity)
      linarith
  have h1W_bound : ∀ t : ℝ, (11 / 2 : ℝ) ≤ t →
      1 - seedW t ≤
        (7 / 10 : ℝ) * Real.exp (-(t - (11 / 2 : ℝ)) / 2) -
          (9 / 20 : ℝ) * (Real.exp (-(t - (11 / 2 : ℝ)) / 2)) ^ 2 := by
    intro t ht
    have hU := hanti_U (le_rfl : (11 / 2 : ℝ) ∈ Ici (11 / 2 : ℝ)) ht ht
    dsimp only [U] at hU
    have he11 : (7 / 10 : ℝ) * Real.exp (11 / 4 : ℝ) * Real.exp ((11 / 2 : ℝ) / 2) =
        (7 / 10 : ℝ) * Real.exp (11 / 2 : ℝ) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [he11] at hU
    have hMt : M t ≤ (7 / 10 : ℝ) * Real.exp (11 / 4 : ℝ) * Real.exp (t / 2) -
        (9 / 20 : ℝ) * Real.exp (11 / 2 : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hMt (le_of_lt (Real.exp_pos (-t)))
    have hl : Real.exp (-t) * M t = 1 - seedW t := by
      dsimp only [M]; rw [← mul_assoc, ← Real.exp_add]; norm_num
    have hr1 : Real.exp (-t) * ((7 / 10 : ℝ) * Real.exp (11 / 4 : ℝ) * Real.exp (t / 2)) =
        (7 / 10 : ℝ) * Real.exp (-(t - (11 / 2 : ℝ)) / 2) := by
      calc Real.exp (-t) * ((7 / 10 : ℝ) * Real.exp (11 / 4 : ℝ) * Real.exp (t / 2))
          = (7 / 10 : ℝ) * (Real.exp (-t) * (Real.exp (11 / 4 : ℝ) * Real.exp (t / 2))) := by ring
        _ = (7 / 10 : ℝ) * Real.exp (-(t - (11 / 2 : ℝ)) / 2) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    have hr2 : Real.exp (-t) * ((9 / 20 : ℝ) * Real.exp (11 / 2 : ℝ)) =
        (9 / 20 : ℝ) * (Real.exp (-(t - (11 / 2 : ℝ)) / 2)) ^ 2 := by
      calc Real.exp (-t) * ((9 / 20 : ℝ) * Real.exp (11 / 2 : ℝ))
          = (9 / 20 : ℝ) * (Real.exp (-t) * Real.exp (11 / 2 : ℝ)) := by ring
        _ = (9 / 20 : ℝ) * (Real.exp (-(t - (11 / 2 : ℝ)) / 2)) ^ 2 := by
            rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    rw [hl, mul_sub, hr1, hr2] at hmul
    exact hmul
  refine ⟨fun t ht => ?_, ?_⟩
  · have h1 := h1W_bound t ht
    set x : ℝ := Real.exp (-(t - (11 / 2 : ℝ)) / 2)
    have hsq : (7 / 10 : ℝ) * x - (9 / 20 : ℝ) * x ^ 2 =
        (49 / 180 : ℝ) - (9 / 20 : ℝ) * (x - (7 / 9 : ℝ)) ^ 2 := by ring
    have hnn := sq_nonneg (x - (7 / 9 : ℝ))
    have hle : 1 - seedW t ≤ (49 / 180 : ℝ) := by linarith
    exact ⟨by linarith, (hW_lt_one t ht).1, (hW_lt_one t ht).2⟩
  · have h1 := h1W_bound (31 / 4 : ℝ) (by norm_num)
    have heq_arg : -((31 / 4 : ℝ) - (11 / 2 : ℝ)) / 2 = -(9 / 8 : ℝ) := by norm_num
    rw [heq_arg] at h1
    set x : ℝ := Real.exp (-(9 / 8 : ℝ))
    have hx_pos : 0 < x := Real.exp_pos _
    have hx_le : x ≤ (128 / 353 : ℝ) := exp_neg_nine_eighths_le
    have hid : ((7 / 10 : ℝ) * (128 / 353 : ℝ) - (9 / 20 : ℝ) * (128 / 353 : ℝ) ^ 2) -
        ((7 / 10 : ℝ) * x - (9 / 20 : ℝ) * x ^ 2) =
        ((128 / 353 : ℝ) - x) * ((7 / 10 : ℝ) - (9 / 20 : ℝ) * ((128 / 353 : ℝ) + x)) := by
      ring
    have hdiff_nn : 0 ≤ ((7 / 10 : ℝ) * (128 / 353 : ℝ) - (9 / 20 : ℝ) * (128 / 353 : ℝ) ^ 2) -
        ((7 / 10 : ℝ) * x - (9 / 20 : ℝ) * x ^ 2) := by
      rw [hid]
      exact mul_nonneg (by linarith) (by linarith)
    linarith

private lemma hasDerivAt_inv_sqrt_mul {W T : ℝ → ℝ} {W' T' t : ℝ}
    (hW_pos : 0 < W t)
    (hdW : HasDerivAt W W' t) (hdT : HasDerivAt T T' t) :
    HasDerivAt (fun s => (Real.sqrt (W s))⁻¹ * T s)
      ((Real.sqrt (W t))⁻¹ * T' - ((Real.sqrt (W t))⁻¹ * T t) * W' / (2 * W t)) t := by
  set sqW := Real.sqrt (W t)
  have hsq_pos : 0 < sqW := Real.sqrt_pos.mpr hW_pos
  have hds : HasDerivAt (fun s => (Real.sqrt (W s))⁻¹) (-(W' / (2 * sqW)) / sqW ^ 2) t :=
    (hdW.sqrt (ne_of_gt hW_pos)).fun_inv (ne_of_gt hsq_pos)
  convert hds.fun_mul hdT using 1
  have hsq2 : sqW ^ 2 = W t := Real.sq_sqrt (le_of_lt hW_pos)
  rw [hsq2]
  field_simp [ne_of_gt hW_pos, ne_of_gt hsq_pos]
  ring

private lemma phase1_bot_wall_scalar {W X rho Wp : ℝ}
    (hW0 : (7 / 10 : ℝ) < W) (hW1 : W < 1)
    (hX0 : (62 / 1000 : ℝ) ≤ X) (hX1 : X ≤ (65 / 1000 : ℝ))
    (hrho_nn : 0 ≤ rho)
    (hrho2 : rho ^ 2 = W * X ^ 2 + (1 / 2 : ℝ) * ((3 / 2 : ℝ) - (5 / 4 : ℝ) - 3 * X))
    (hWp : Wp ≤ 1 - W) :
    0 < -2 * W * (4 / 3000 : ℝ) - (7 / 2 : ℝ) * W * X +
      2 * (3 * X - (3 / 4 : ℝ) + 4 * rho) - X * Wp := by
  set rl : ℝ := (422 / 1000 : ℝ) - (77 / 20 : ℝ) * X
  have hrl_nn : 0 ≤ rl := by dsimp only [rl]; linarith
  have hrl2 : rl ^ 2 ≤ rho ^ 2 := by
    rw [hrho2]
    set a : ℝ := X - (62 / 1000 : ℝ)
    set b : ℝ := (65 / 1000 : ℝ) - X
    have ha_nn : 0 ≤ a := by dsimp only [a]; linarith
    have hb_nn : 0 ≤ b := by dsimp only [b]; linarith
    have hbern : (7 / 10 : ℝ) * X ^ 2 + (1 / 2 : ℝ) * ((3 / 2 : ℝ) - (5 / 4 : ℝ) - 3 * X) - rl ^ 2 =
        (36397 / 300 : ℝ) * b ^ 2 + (4841 / 20 : ℝ) * a * b + (5117 / 48 : ℝ) * a ^ 2 := by
      dsimp only [rl, a, b]; ring
    have hW7 : (7 / 10 : ℝ) * X ^ 2 ≤ W * X ^ 2 :=
      mul_le_mul_of_nonneg_right (le_of_lt hW0) (sq_nonneg X)
    have hb_pos : 0 ≤ (36397 / 300 : ℝ) * b ^ 2 + (4841 / 20 : ℝ) * a * b + (5117 / 48 : ℝ) * a ^ 2 := by
      positivity
    linarith
  have hrho_ge : rl ≤ rho := (sq_le_sq₀ hrl_nn hrho_nn).mp hrl2
  have hXWp : -X * (1 - W) ≤ -X * Wp := by
    have : X * Wp ≤ X * (1 - W) := mul_le_mul_of_nonneg_left hWp (by linarith)
    linarith
  dsimp only [rl] at hrho_ge
  nlinarith

private lemma phase1_top_wall_scalar {W X rho Wp : ℝ}
    (hW0 : (7 / 10 : ℝ) < W) (hW1 : W < 1)
    (hX0 : (71 / 1000 : ℝ) ≤ X) (hX1 : X ≤ (77 / 1000 : ℝ))
    (hrho_nn : 0 ≤ rho)
    (hrho2 : rho ^ 2 = W * X ^ 2 + (1 / 2 : ℝ) * ((3 / 2 : ℝ) - (5 / 4 : ℝ) - 3 * X))
    (hWp : (13 / 20 : ℝ) - W ≤ Wp) :
    2 * W * (8 / 3000 : ℝ) - (7 / 2 : ℝ) * W * X +
      2 * (3 * X - (3 / 4 : ℝ) + 4 * rho) - X * Wp < 0 := by
  set rh : ℝ := (495 / 1000 : ℝ) - (24 / 5 : ℝ) * X
  have hrh_nn : 0 ≤ rh := by dsimp only [rh]; linarith
  have hrh2 : rho ^ 2 ≤ rh ^ 2 := by
    rw [hrho2]
    have hWX2 : W * X ^ 2 ≤ 1 * X ^ 2 :=
      mul_le_mul_of_nonneg_right (le_of_lt hW1) (sq_nonneg X)
    have hsos : rh ^ 2 - (1 * X ^ 2 + (1 / 2 : ℝ) * ((3 / 2 : ℝ) - (5 / 4 : ℝ) - 3 * X)) =
        (551 / 25 : ℝ) * (X - (813 / 11020 : ℝ)) ^ 2 + (59 / 881600 : ℝ) := by
      dsimp only [rh]; ring
    have hnn := sq_nonneg (X - (813 / 11020 : ℝ))
    linarith
  have hrho_le : rho ≤ rh := (sq_le_sq₀ hrho_nn hrh_nn).mp hrh2
  have hXWp : -X * Wp ≤ -X * ((13 / 20 : ℝ) - W) := by
    have : X * ((13 / 20 : ℝ) - W) ≤ X * Wp := mul_le_mul_of_nonneg_left hWp (by linarith)
    linarith
  dsimp only [rh] at hrho_le
  nlinarith

private lemma seedX_at_thirty_one_fourths :
    (65 / 1000 : ℝ) < (Real.sqrt (seedW (31 / 4 : ℝ)))⁻¹ * seedT (31 / 4 : ℝ) ∧
    (Real.sqrt (seedW (31 / 4 : ℝ)))⁻¹ * seedT (31 / 4 : ℝ) < (71 / 1000 : ℝ) := by
  have hhand := seed_handoff_at_eleven_halves
  set Xfn : ℝ → ℝ := fun s => (Real.sqrt (seedW s))⁻¹ * seedT s
  have hX_cont : Continuous Xfn := by
    have hsqrt : Continuous (fun s => Real.sqrt (seedW s)) := contDiff_seedW.continuous.sqrt
    have hinv : Continuous (fun s => (Real.sqrt (seedW s))⁻¹) :=
      hsqrt.inv₀ fun s => ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (seedW_bounds s).1))
    exact hinv.mul contDiff_seedT.continuous
  set Xtop : ℝ → ℝ := fun s => (77 / 1000 : ℝ) - (8 / 3000 : ℝ) * (s - (11 / 2 : ℝ))
  set Xbot : ℝ → ℝ := fun s => (62 / 1000 : ℝ) + (4 / 3000 : ℝ) * (s - (11 / 2 : ℝ))
  have hX_init := hhand.2.2.2.2.2.1 (11 / 2 : ℝ) le_rfl
  constructor
  · have hopen : IsOpen {s : ℝ | Xbot s < Xfn s} :=
      isOpen_lt ((continuous_id.sub continuous_const).const_mul _ |>.const_add _) hX_cont
    have hcl : IsClosed {s : ℝ | Xbot s ≤ Xfn s} :=
      isClosed_le ((continuous_id.sub continuous_const).const_mul _ |>.const_add _) hX_cont
    have hall := forall_Icc_of_no_first_exit (t0 := (11 / 2 : ℝ)) (t1 := (31 / 4 : ℝ)) hopen hcl
      (fun _ h => le_of_lt h) (by dsimp only [Xbot, Xfn]; norm_num; linarith [hX_init.2.2.2.1]) ?_
      (31 / 4 : ℝ) (by norm_num)
    · dsimp only [Xbot, Xfn] at hall; linarith
    · intro tStar htStar hbefore hle_star
      rcases lt_or_eq_of_le hle_star with hlt | heq
      · exact hlt
      · exfalso
        have ht_ge : (11 / 2 : ℝ) ≤ tStar := le_of_lt htStar.1
        have ht_le : tStar ≤ (31 / 4 : ℝ) := htStar.2
        have hW_b := seedW_phase1_bounds.1 tStar ht_ge
        have hW_pos : 0 < seedW tStar := by linarith [hW_b.1]
        have hsig : seedSigma tStar = (5 / 4 : ℝ) := hhand.1 tStar (by linarith)
        have hPi_lo := (hhand.2.2.2.2.2.1 tStar ht_ge).1
        have hq_pos : 0 < seedQS1Sq tStar := by
          rw [hhand.2.2.2.2.1 tStar ht_ge]
          exact mul_pos hhand.2.2.2.1.1 (Real.exp_pos _)
        set W := seedW tStar
        set X := Xfn tStar
        have hX_eq_bot : X = Xbot tStar := heq.symm
        have hX_lo62 : (62 / 1000 : ℝ) ≤ X := by rw [hX_eq_bot]; dsimp only [Xbot]; linarith
        have hX_hi65 : X ≤ (65 / 1000 : ℝ) := by rw [hX_eq_bot]; dsimp only [Xbot]; linarith
        have hdX := hasDerivAt_inv_sqrt_mul hW_pos (hasDerivAt_seedW tStar) (hasDerivAt_seedT tStar)
        have hd_bot : HasDerivAt Xbot (4 / 3000 : ℝ) tStar := by
          dsimp only [Xbot]
          simpa using (((hasDerivAt_id tStar).sub_const (11 / 2 : ℝ)).const_mul (4 / 3000 : ℝ)).const_add
            (62 / 1000 : ℝ)
        have hdg : HasDerivAt (fun s => Xfn s - Xbot s)
            (((Real.sqrt W)⁻¹ *
                ((seedSigma tStar - 3) * seedT tStar +
                  (Real.sqrt W)⁻¹ * (3 * (Real.sqrt W)⁻¹ * seedT tStar + seedSigma tStar - 2 + 4 * seedRho tStar)) -
                X * ((1 - W) + (1 / 4 : ℝ) * seedQS1Sq tStar * seedPi tStar *
                  ((2 * seedSigma tStar - 3 + 6 * (Real.sqrt W)⁻¹ * seedT tStar) * seedPi tStar -
                    4 * (seedT tStar) ^ 2)) / (2 * W)) - (4 / 3000 : ℝ)) tStar :=
          hdX.sub hd_bot
        refine not_hasDerivAt_pos_of_gt_on_Ico htStar.1
          (fun s hs => by have hb := hbefore s hs; linarith [heq]) hdg ?_
        set Wp := (1 - W) + (1 / 4 : ℝ) * seedQS1Sq tStar * seedPi tStar *
          ((2 * seedSigma tStar - 3 + 6 * (Real.sqrt W)⁻¹ * seedT tStar) * seedPi tStar -
            4 * (seedT tStar) ^ 2)
        have hWp_le : Wp ≤ 1 - W := by
          dsimp only [Wp]
          rw [hsig]
          have h6 : 6 * (Real.sqrt W)⁻¹ * seedT tStar = 6 * X := by dsimp only [X, Xfn, W]; ring
          rw [h6]
          have hbrk : (2 * (5 / 4 : ℝ) - 3 + 6 * X) * seedPi tStar - 4 * (seedT tStar) ^ 2 ≤ 0 := by
            have hl : 2 * (5 / 4 : ℝ) - 3 + 6 * X < 0 := by linarith
            have hp : (2 * (5 / 4 : ℝ) - 3 + 6 * X) * seedPi tStar < 0 :=
              mul_neg_of_neg_of_pos hl (by linarith)
            linarith [sq_nonneg (seedT tStar)]
          have hqp : 0 ≤ (1 / 4 : ℝ) * seedQS1Sq tStar * seedPi tStar := by
            have : 0 ≤ seedPi tStar := by linarith
            positivity
          have hprod : ((1 / 4 : ℝ) * seedQS1Sq tStar * seedPi tStar) *
              ((2 * (5 / 4 : ℝ) - 3 + 6 * X) * seedPi tStar - 4 * (seedT tStar) ^ 2) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hqp hbrk
          linarith
        have hT2_id : (seedT tStar) ^ 2 = W * X ^ 2 := by
          dsimp only [X, Xfn, W]
          rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hW_pos), ← mul_assoc,
            mul_inv_cancel₀ (ne_of_gt hW_pos), one_mul]
        have hrho2 : (seedRho tStar) ^ 2 =
            W * X ^ 2 + (1 / 2 : ℝ) * ((3 / 2 : ℝ) - (5 / 4 : ℝ) - 3 * X) := by
          rw [seedRho_sq tStar, hsig]
          unfold seedDiscRRaw
          rw [hT2_id]
          have h3 : 3 * (Real.sqrt (seedW tStar))⁻¹ * seedT tStar = 3 * X := by
            dsimp only [X, Xfn]; ring
          rw [h3]
        set Xp := (Real.sqrt W)⁻¹ *
            ((seedSigma tStar - 3) * seedT tStar +
              (Real.sqrt W)⁻¹ * (3 * (Real.sqrt W)⁻¹ * seedT tStar + seedSigma tStar - 2 + 4 * seedRho tStar)) -
            X * Wp / (2 * W)
        have h2W_clean : 2 * W * (Xp - (4 / 3000 : ℝ)) =
            -2 * W * (4 / 3000 : ℝ) - (7 / 2 : ℝ) * W * X +
              2 * (3 * X - (3 / 4 : ℝ) + 4 * seedRho tStar) - X * Wp := by
          dsimp only [Xp]
          rw [hsig]
          have h3 : 3 * (Real.sqrt W)⁻¹ * seedT tStar = 3 * X := by dsimp only [X, Xfn, W]; ring
          have hX_def : (Real.sqrt W)⁻¹ * seedT tStar = X := rfl
          have hs2 : (Real.sqrt W)⁻¹ * (Real.sqrt W)⁻¹ = W⁻¹ := by
            rw [← mul_inv, ← sq, Real.sq_sqrt (le_of_lt hW_pos)]
          rw [h3]
          calc 2 * W * ((Real.sqrt W)⁻¹ * (((5 / 4 : ℝ) - 3) * seedT tStar +
                (Real.sqrt W)⁻¹ * (3 * X + (5 / 4 : ℝ) - 2 + 4 * seedRho tStar)) -
                X * Wp / (2 * W) - (4 / 3000 : ℝ))
              = 2 * W * (-(7 / 4 : ℝ) * ((Real.sqrt W)⁻¹ * seedT tStar) +
                  ((Real.sqrt W)⁻¹ * (Real.sqrt W)⁻¹) * (3 * X - (3 / 4 : ℝ) + 4 * seedRho tStar)) -
                  (2 * W) * (X * Wp / (2 * W)) - 2 * W * (4 / 3000 : ℝ) := by ring
            _ = 2 * W * (-(7 / 4 : ℝ) * X + W⁻¹ * (3 * X - (3 / 4 : ℝ) + 4 * seedRho tStar)) -
                  X * Wp - 2 * W * (4 / 3000 : ℝ) := by
                rw [hX_def, hs2, mul_div_cancel₀ _ (ne_of_gt (by linarith : 0 < 2 * W))]
            _ = -(7 / 2 : ℝ) * W * X + 2 * (W * W⁻¹) * (3 * X - (3 / 4 : ℝ) + 4 * seedRho tStar) -
                  X * Wp - 2 * W * (4 / 3000 : ℝ) := by ring
            _ = -2 * W * (4 / 3000 : ℝ) - (7 / 2 : ℝ) * W * X +
                  2 * (3 * X - (3 / 4 : ℝ) + 4 * seedRho tStar) - X * Wp := by
                rw [mul_inv_cancel₀ (ne_of_gt hW_pos)]; ring
        have hpos_2W : 0 < 2 * W * (Xp - (4 / 3000 : ℝ)) := by
          rw [h2W_clean]
          exact phase1_bot_wall_scalar hW_b.1 hW_b.2.1 hX_lo62 hX_hi65
            (le_trans (by norm_num) (seedRho_bounds tStar).1) hrho2 hWp_le
        have hXp_gt : (4 / 3000 : ℝ) < Xp := by
          have : 0 < Xp - (4 / 3000 : ℝ) :=
            (mul_pos_iff_of_pos_left (by linarith : 0 < 2 * W)).mp hpos_2W
          linarith
        linarith
  · have hopen : IsOpen {s : ℝ | Xfn s < Xtop s} :=
      isOpen_lt hX_cont (continuous_const.sub ((continuous_id.sub continuous_const).const_mul _))
    have hcl : IsClosed {s : ℝ | Xfn s ≤ Xtop s} :=
      isClosed_le hX_cont (continuous_const.sub ((continuous_id.sub continuous_const).const_mul _))
    have hall := forall_Icc_of_no_first_exit (t0 := (11 / 2 : ℝ)) (t1 := (31 / 4 : ℝ)) hopen hcl
      (fun _ h => le_of_lt h) (by dsimp only [Xtop, Xfn]; norm_num; linarith [hX_init.2.2.2.2]) ?_
      (31 / 4 : ℝ) (by norm_num)
    · dsimp only [Xtop, Xfn] at hall; linarith
    · intro tStar htStar hbefore hle_star
      rcases lt_or_eq_of_le hle_star with hlt | heq
      · exact hlt
      · exfalso
        have ht_ge : (11 / 2 : ℝ) ≤ tStar := le_of_lt htStar.1
        have ht_le : tStar ≤ (31 / 4 : ℝ) := htStar.2
        have hW_b := seedW_phase1_bounds.1 tStar ht_ge
        have hW_pos : 0 < seedW tStar := by linarith [hW_b.1]
        have hsig : seedSigma tStar = (5 / 4 : ℝ) := hhand.1 tStar (by linarith)
        obtain ⟨hPi_lo, _, _, hX_lo, hX_hi⟩ := hhand.2.2.2.2.2.1 tStar ht_ge
        have hPi_hi : seedPi tStar < (23 / 20 : ℝ) := seedPi_lt_twenty_three_twentieths ht_ge
        set W := seedW tStar
        set X := Xfn tStar
        have hX_eq_top : X = Xtop tStar := heq
        have hX_lo71 : (71 / 1000 : ℝ) ≤ X := by rw [hX_eq_top]; dsimp only [Xtop]; linarith
        have hX_hi77 : X ≤ (77 / 1000 : ℝ) := by rw [hX_eq_top]; dsimp only [Xtop]; linarith
        have hdX := hasDerivAt_inv_sqrt_mul hW_pos (hasDerivAt_seedW tStar) (hasDerivAt_seedT tStar)
        have hd_top : HasDerivAt Xtop (-(8 / 3000 : ℝ)) tStar := by
          have h1 := (((hasDerivAt_id tStar).sub_const (11 / 2 : ℝ)).const_mul (8 / 3000 : ℝ)).const_sub
            (77 / 1000 : ℝ)
          exact h1.congr_deriv (by ring)
        have hdg : HasDerivAt (fun s => Xtop s - Xfn s)
            ((-(8 / 3000 : ℝ)) -
              ((Real.sqrt W)⁻¹ *
                ((seedSigma tStar - 3) * seedT tStar +
                  (Real.sqrt W)⁻¹ * (3 * (Real.sqrt W)⁻¹ * seedT tStar + seedSigma tStar - 2 + 4 * seedRho tStar)) -
                X * ((1 - W) + (1 / 4 : ℝ) * seedQS1Sq tStar * seedPi tStar *
                  ((2 * seedSigma tStar - 3 + 6 * (Real.sqrt W)⁻¹ * seedT tStar) * seedPi tStar -
                    4 * (seedT tStar) ^ 2)) / (2 * W))) tStar :=
          hd_top.sub hdX
        refine not_hasDerivAt_pos_of_gt_on_Ico htStar.1
          (fun s hs => by have hb := hbefore s hs; linarith [heq]) hdg ?_
        set Wp := (1 - W) + (1 / 4 : ℝ) * seedQS1Sq tStar * seedPi tStar *
          ((2 * seedSigma tStar - 3 + 6 * (Real.sqrt W)⁻¹ * seedT tStar) * seedPi tStar -
            4 * (seedT tStar) ^ 2)
        have hT2_id : (seedT tStar) ^ 2 = W * X ^ 2 := by
          dsimp only [X, Xfn, W]
          rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hW_pos), ← mul_assoc,
            mul_inv_cancel₀ (ne_of_gt hW_pos), one_mul]
        have hWp_ge : (13 / 20 : ℝ) - W ≤ Wp := by
          dsimp only [Wp]
          rw [hsig]
          have h6 : 6 * (Real.sqrt W)⁻¹ * seedT tStar = 6 * X := by dsimp only [X, Xfn, W]; ring
          rw [h6, hT2_id]
          have hq_lt7 : seedQS1Sq tStar < 7 := by
            rw [hhand.2.2.2.2.1 tStar ht_ge]
            have hexp1 : Real.exp (-(1 / 2 : ℝ) * (tStar - (11 / 2 : ℝ))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by linarith)
            calc seedQS1Sq (11 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (tStar - (11 / 2 : ℝ)))
                ≤ seedQS1Sq (11 / 2 : ℝ) * 1 :=
                  mul_le_mul_of_nonneg_left hexp1 (le_of_lt hhand.2.2.2.1.1)
              _ < 7 := by linarith [hhand.2.2.2.1.2]
          have hq_pos : 0 < seedQS1Sq tStar := by
            rw [hhand.2.2.2.2.1 tStar ht_ge]
            exact mul_pos hhand.2.2.2.1.1 (Real.exp_pos _)
          have hX2 : X ^ 2 ≤ (77 / 1000 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hX_hi77 2
          have hWX2 : W * X ^ 2 ≤ (77 / 1000 : ℝ) ^ 2 := by
            calc W * X ^ 2 ≤ 1 * X ^ 2 :=
                  mul_le_mul_of_nonneg_right (le_of_lt hW_b.2.1) (sq_nonneg X)
              _ ≤ 1 * (77 / 1000 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hX2 zero_le_one
              _ = (77 / 1000 : ℝ) ^ 2 := one_mul _
          have hcoeff : -(1 / 20 : ℝ) ≤
              (1 / 4 : ℝ) * seedPi tStar *
                ((2 * (5 / 4 : ℝ) - 3 + 6 * X) * seedPi tStar - 4 * W * X ^ 2) := by
            have h1 : (-((2 * (5 / 4 : ℝ) - 3 + 6 * X) * seedPi tStar - 4 * W * X ^ 2)) *
                ((1 / 4 : ℝ) * seedPi tStar) ≤ (1 / 20 : ℝ) := by
              have ha : (-(2 * (5 / 4 : ℝ) - 3 + 6 * X)) * seedPi tStar ≤
                  ((1 / 2 : ℝ) - 6 * (71 / 1000 : ℝ)) * (23 / 20 : ℝ) := by
                rcases le_or_gt (-(2 * (5 / 4 : ℝ) - 3 + 6 * X)) 0 with hnp | hpos
                · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hnp (by linarith)) (by norm_num)
                · exact mul_le_mul (by linarith) (le_of_lt hPi_hi) (by linarith) (by norm_num)
              have hb : ((-(2 * (5 / 4 : ℝ) - 3 + 6 * X)) * seedPi tStar + 4 * W * X ^ 2) *
                  ((1 / 4 : ℝ) * seedPi tStar) ≤
                  (((1 / 2 : ℝ) - 6 * (71 / 1000 : ℝ)) * (23 / 20 : ℝ) + 4 * (77 / 1000 : ℝ) ^ 2) *
                    ((1 / 4 : ℝ) * (23 / 20 : ℝ)) := by
                rcases le_or_gt ((-(2 * (5 / 4 : ℝ) - 3 + 6 * X)) * seedPi tStar + 4 * W * X ^ 2) 0 with hnp | hpos
                · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hnp (by linarith)) (by norm_num)
                · exact mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
              have hid_b : (-((2 * (5 / 4 : ℝ) - 3 + 6 * X) * seedPi tStar - 4 * W * X ^ 2)) *
                  ((1 / 4 : ℝ) * seedPi tStar) =
                  ((-(2 * (5 / 4 : ℝ) - 3 + 6 * X)) * seedPi tStar + 4 * W * X ^ 2) *
                    ((1 / 4 : ℝ) * seedPi tStar) := by ring
              rw [hid_b]
              linarith
            linarith
          have hmul_q : -(7 / 20 : ℝ) ≤ seedQS1Sq tStar *
              ((1 / 4 : ℝ) * seedPi tStar *
                ((2 * (5 / 4 : ℝ) - 3 + 6 * X) * seedPi tStar - 4 * W * X ^ 2)) := by
            have h2 : (-(1 / 4 : ℝ) * seedPi tStar *
                ((2 * (5 / 4 : ℝ) - 3 + 6 * X) * seedPi tStar - 4 * W * X ^ 2)) *
                seedQS1Sq tStar ≤ (1 / 20 : ℝ) * 7 := by
              rcases le_or_gt (-(1 / 4 : ℝ) * seedPi tStar *
                  ((2 * (5 / 4 : ℝ) - 3 + 6 * X) * seedPi tStar - 4 * W * X ^ 2)) 0 with hnp | hpos
              · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hnp (le_of_lt hq_pos)) (by norm_num)
              · exact mul_le_mul (by linarith) (le_of_lt hq_lt7) (le_of_lt hq_pos) (by norm_num)
            linarith
          linarith
        have hrho2 : (seedRho tStar) ^ 2 =
            W * X ^ 2 + (1 / 2 : ℝ) * ((3 / 2 : ℝ) - (5 / 4 : ℝ) - 3 * X) := by
          rw [seedRho_sq tStar, hsig]
          unfold seedDiscRRaw
          rw [hT2_id]
          have h3 : 3 * (Real.sqrt (seedW tStar))⁻¹ * seedT tStar = 3 * X := by
            dsimp only [X, Xfn]; ring
          rw [h3]
        set Xp := (Real.sqrt W)⁻¹ *
            ((seedSigma tStar - 3) * seedT tStar +
              (Real.sqrt W)⁻¹ * (3 * (Real.sqrt W)⁻¹ * seedT tStar + seedSigma tStar - 2 + 4 * seedRho tStar)) -
            X * Wp / (2 * W)
        have h2W_clean : 2 * W * (Xp - (-(8 / 3000 : ℝ))) =
            2 * W * (8 / 3000 : ℝ) - (7 / 2 : ℝ) * W * X +
              2 * (3 * X - (3 / 4 : ℝ) + 4 * seedRho tStar) - X * Wp := by
          dsimp only [Xp]
          rw [hsig]
          have h3 : 3 * (Real.sqrt W)⁻¹ * seedT tStar = 3 * X := by dsimp only [X, Xfn, W]; ring
          have hX_def : (Real.sqrt W)⁻¹ * seedT tStar = X := rfl
          have hs2 : (Real.sqrt W)⁻¹ * (Real.sqrt W)⁻¹ = W⁻¹ := by
            rw [← mul_inv, ← sq, Real.sq_sqrt (le_of_lt hW_pos)]
          rw [h3]
          calc 2 * W * (((Real.sqrt W)⁻¹ * (((5 / 4 : ℝ) - 3) * seedT tStar +
                (Real.sqrt W)⁻¹ * (3 * X + (5 / 4 : ℝ) - 2 + 4 * seedRho tStar)) -
                X * Wp / (2 * W)) - (-(8 / 3000 : ℝ)))
              = 2 * W * (-(7 / 4 : ℝ) * ((Real.sqrt W)⁻¹ * seedT tStar) +
                  ((Real.sqrt W)⁻¹ * (Real.sqrt W)⁻¹) * (3 * X - (3 / 4 : ℝ) + 4 * seedRho tStar)) -
                  (2 * W) * (X * Wp / (2 * W)) + 2 * W * (8 / 3000 : ℝ) := by ring
            _ = 2 * W * (-(7 / 4 : ℝ) * X + W⁻¹ * (3 * X - (3 / 4 : ℝ) + 4 * seedRho tStar)) -
                  X * Wp + 2 * W * (8 / 3000 : ℝ) := by
                rw [hX_def, hs2, mul_div_cancel₀ _ (ne_of_gt (by linarith : 0 < 2 * W))]
            _ = -(7 / 2 : ℝ) * W * X + 2 * (W * W⁻¹) * (3 * X - (3 / 4 : ℝ) + 4 * seedRho tStar) -
                  X * Wp + 2 * W * (8 / 3000 : ℝ) := by ring
            _ = 2 * W * (8 / 3000 : ℝ) - (7 / 2 : ℝ) * W * X +
                  2 * (3 * X - (3 / 4 : ℝ) + 4 * seedRho tStar) - X * Wp := by
                rw [mul_inv_cancel₀ (ne_of_gt hW_pos)]; ring
        have hneg_2W : 2 * W * (Xp - (-(8 / 3000 : ℝ))) < 0 := by
          rw [h2W_clean]
          exact phase1_top_wall_scalar hW_b.1 hW_b.2.1 hX_lo71 hX_hi77
            (le_trans (by norm_num) (seedRho_bounds tStar).1) hrho2 hWp_ge
        have hXp_lt : Xp - (-(8 / 3000 : ℝ)) < 0 := by
          by_contra hnn
          have : 0 ≤ 2 * W * (Xp - (-(8 / 3000 : ℝ))) :=
            mul_nonneg (by linarith) (le_of_not_gt hnn)
          linarith
        linarith

/-! ### 4. Quadratic moving-tube invariance on `[31/4, ∞)` and global uncutoff ODE identities -/

private def afXc (sig : ℝ) : ℝ :=
  (68 / 1000 : ℝ) - (326 / 1000 : ℝ) * (sig - (5 / 4 : ℝ)) +
    (40 / 1000 : ℝ) * (sig - (5 / 4 : ℝ)) ^ 2

private def afXlo (t : ℝ) : ℝ := afXc (afSigma t) - (3 / 1000 : ℝ)
private def afXhi (t : ℝ) : ℝ := afXc (afSigma t) + (3 / 1000 : ℝ)

private lemma hasDerivAt_afXlo (t : ℝ) :
    HasDerivAt afXlo
      ((-(326 / 1000 : ℝ) + (80 / 1000 : ℝ) * (afSigma t - (5 / 4 : ℝ))) * deriv afSigma t) t := by
  unfold afXlo afXc
  have hsig : HasDerivAt (fun s => afSigma s - (5 / 4 : ℝ)) (deriv afSigma t) t :=
    ((contDiff_afSigma.differentiable (by simp) t).hasDerivAt).sub_const (5 / 4 : ℝ)
  have h1 : HasDerivAt (fun s => (326 / 1000 : ℝ) * (afSigma s - (5 / 4 : ℝ)))
      ((326 / 1000 : ℝ) * deriv afSigma t) t := hsig.const_mul (326 / 1000 : ℝ)
  have h2 : HasDerivAt (fun s => (40 / 1000 : ℝ) * (afSigma s - (5 / 4 : ℝ)) ^ 2)
      ((40 / 1000 : ℝ) * (2 * (afSigma t - (5 / 4 : ℝ)) * deriv afSigma t)) t := by
    have hp := hsig.pow 2
    convert hp.const_mul (40 / 1000 : ℝ) using 1
    ring
  convert (((hasDerivAt_const t (68 / 1000 : ℝ)).sub h1).add h2).sub_const (3 / 1000 : ℝ) using 1
  ring

private lemma hasDerivAt_afXhi (t : ℝ) :
    HasDerivAt afXhi
      ((-(326 / 1000 : ℝ) + (80 / 1000 : ℝ) * (afSigma t - (5 / 4 : ℝ))) * deriv afSigma t) t := by
  have h := (hasDerivAt_afXlo t).add_const (6 / 1000 : ℝ)
  have hfn : (fun s => afXlo s + (6 / 1000 : ℝ)) = afXhi := by
    ext s; unfold afXlo afXhi; ring
  rwa [hfn] at h

private lemma pos_bernstein_deg2 {c0 c1 c2 u v h : ℝ}
    (hc0 : 0 < c0) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : u + v = h) (hh : 0 < h) :
    0 < c0 * v ^ 2 + c1 * u * v + c2 * u ^ 2 := by
  rcases le_or_gt (h / 2) u with hu2 | hu2
  · have hu_pos : 0 < u := lt_of_lt_of_le (by linarith) hu2
    have h1 : 0 ≤ c0 * v ^ 2 + c1 * u * v := by positivity
    have h2 : 0 < c2 * u ^ 2 := by positivity
    linarith
  · have hv_pos : 0 < v := by linarith
    have h1 : 0 < c0 * v ^ 2 := by positivity
    have h2 : 0 ≤ c1 * u * v + c2 * u ^ 2 := by positivity
    linarith

private lemma pos_bernstein_deg4 {c0 c1 c2 c3 c4 u v : ℝ}
    (hc0 : 0 < c0) (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3) (hc4 : 0 < c4)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hsum : u + v = (27 / 100 : ℝ)) :
    0 < c0 * v ^ 4 + c1 * u * v ^ 3 + c2 * u ^ 2 * v ^ 2 + c3 * u ^ 3 * v + c4 * u ^ 4 := by
  rcases le_or_gt (27 / 200 : ℝ) u with hu2 | hu2
  · have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu2
    have h1 : 0 ≤ c0 * v ^ 4 + c1 * u * v ^ 3 + c2 * u ^ 2 * v ^ 2 + c3 * u ^ 3 * v := by
      positivity
    have h2 : 0 < c4 * u ^ 4 := by positivity
    linarith
  · have hv_pos : 0 < v := by linarith
    have h1 : 0 < c0 * v ^ 4 := by positivity
    have h2 : 0 ≤ c1 * u * v ^ 3 + c2 * u ^ 2 * v ^ 2 + c3 * u ^ 3 * v + c4 * u ^ 4 := by
      positivity
    linarith

private lemma pos_of_bilinear_corners {lW1 lW2 ld1 ld2 c00 c01 c10 c11 val : ℝ}
    (hw1 : 0 ≤ lW1) (hw2 : 0 ≤ lW2) (hw_sum : lW1 + lW2 = 1)
    (hd1 : 0 ≤ ld1) (hd2 : 0 ≤ ld2) (hd_sum : ld1 + ld2 = 1)
    (h00 : 0 < c00) (h01 : 0 < c01) (h10 : 0 < c10) (h11 : 0 < c11)
    (heq : val = lW1 * ld1 * c00 + lW1 * ld2 * c01 + lW2 * ld1 * c10 + lW2 * ld2 * c11) :
    0 < val := by
  rw [heq]
  set m := min (min c00 c01) (min c10 c11)
  have hm_pos : 0 < m := lt_min (lt_min h00 h01) (lt_min h10 h11)
  have hm00 : m ≤ c00 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hm01 : m ≤ c01 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hm10 : m ≤ c10 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm11 : m ≤ c11 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hle : m ≤ lW1 * ld1 * c00 + lW1 * ld2 * c01 + lW2 * ld1 * c10 + lW2 * ld2 * c11 := by
    calc m = (lW1 + lW2) * (ld1 + ld2) * m := by rw [hw_sum, hd_sum]; ring
      _ = (lW1 * ld1) * m + (lW1 * ld2) * m + (lW2 * ld1) * m + (lW2 * ld2) * m := by ring
      _ ≤ (lW1 * ld1) * c00 + (lW1 * ld2) * c01 + (lW2 * ld1) * c10 + (lW2 * ld2) * c11 := by
          refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
          · exact mul_le_mul_of_nonneg_left hm00 (mul_nonneg hw1 hd1)
          · exact mul_le_mul_of_nonneg_left hm01 (mul_nonneg hw1 hd2)
          · exact mul_le_mul_of_nonneg_left hm10 (mul_nonneg hw2 hd1)
          · exact mul_le_mul_of_nonneg_left hm11 (mul_nonneg hw2 hd2)
      _ = lW1 * ld1 * c00 + lW1 * ld2 * c01 + lW2 * ld1 * c10 + lW2 * ld2 * c11 := by ring
  exact lt_of_lt_of_le hm_pos hle

/-- Pointwise properties inside the closed Phase 2/3 tube `W ∈ [4/5, 21/20]`,
`X ∈ [afXlo t, afXhi t]` for `t ≥ 31/4`: discriminant `≥ 1/100`, `|T| ≤ 1/10`,
`2 σ - 3 + 6 X < -11/250`, `2 σ - 3 + 6 X ≥ -11/100`, and `|X| ≤ 71/1000`. -/
private lemma afTube_basic_estimates {t W T : ℝ}
    (ht : (31 / 4 : ℝ) ≤ t)
    (hW : (4 / 5 : ℝ) ≤ W ∧ W ≤ (21 / 20 : ℝ))
    (hX : afXlo t ≤ (Real.sqrt W)⁻¹ * T ∧ (Real.sqrt W)⁻¹ * T ≤ afXhi t) :
    let u := afSigma t - (5 / 4 : ℝ)
    let X := (Real.sqrt W)⁻¹ * T
    (0 ≤ u ∧ u ≤ (27 / 100 : ℝ)) ∧
    (-(3 / 100 : ℝ) ≤ X ∧ X ≤ (71 / 1000 : ℝ)) ∧
    (-(1 / 10 : ℝ) ≤ T ∧ T ≤ (1 / 10 : ℝ)) ∧
    (-(11 / 100 : ℝ) ≤ 2 * afSigma t - 3 + 6 * X ∧
      2 * afSigma t - 3 + 6 * X ≤ -(11 / 250 : ℝ)) ∧
    (1 / 100 : ℝ) ≤ seedDiscRRaw (afSigma t) ((Real.sqrt W)⁻¹) T := by
  dsimp only
  set u := afSigma t - (5 / 4 : ℝ)
  set v := (27 / 100 : ℝ) - u
  set X := (Real.sqrt W)⁻¹ * T
  have hsig_eq := afSigma_eq_of_ge_one (by linarith : (1 : ℝ) ≤ t)
  have heta_b := afEta_bounds ((t - (31 / 4 : ℝ)) / (15 / 2 : ℝ))
  have hu0 : 0 ≤ u := by dsimp only [u]; rw [hsig_eq]; linarith [heta_b.1]
  have hu1 : u ≤ (27 / 100 : ℝ) := by dsimp only [u]; rw [hsig_eq]; linarith [heta_b.2]
  have hv0 : 0 ≤ v := by dsimp only [v]; linarith
  have huv : u + v = (27 / 100 : ℝ) := by dsimp only [v]; ring
  have hXlo_def : afXlo t = (65 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2 := by
    unfold afXlo afXc; dsimp only [u]; ring
  have hXhi_def : afXhi t = (71 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2 := by
    unfold afXhi afXc; dsimp only [u]; ring
  have hX_hi71 : X ≤ (71 / 1000 : ℝ) := by
    have h1 : afXhi t ≤ (71 / 1000 : ℝ) := by
      rw [hXhi_def]
      have : (40 / 1000 : ℝ) * u ^ 2 ≤ (326 / 1000 : ℝ) * u := by
        have : u * ((326 / 1000 : ℝ) - (40 / 1000 : ℝ) * u) ≥ 0 :=
          mul_nonneg hu0 (by linarith)
        linarith
      linarith
    exact hX.2.trans h1
  have hX_lo03 : -(3 / 100 : ℝ) ≤ X := by
    have h1 : -(3 / 100 : ℝ) ≤ afXlo t := by
      rw [hXlo_def]
      have : 0 ≤ u ^ 2 := sq_nonneg u
      linarith
    exact h1.trans hX.1
  have hW_pos : 0 < W := by linarith [hW.1]
  have hsqW_pos : 0 < Real.sqrt W := Real.sqrt_pos.mpr hW_pos
  have hsqW_le : Real.sqrt W ≤ (11 / 10 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 10)]
    exact Real.sqrt_le_sqrt (by linarith [hW.2])
  have hT_eq : T = Real.sqrt W * X := by
    dsimp only [X]
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hsqW_pos), one_mul]
  have hT_b : -(1 / 10 : ℝ) ≤ T ∧ T ≤ (1 / 10 : ℝ) := by
    rw [hT_eq]
    have h1 : -(1 / 10 : ℝ) ≤ Real.sqrt W * (-(3 / 100 : ℝ)) := by nlinarith
    have h2 : Real.sqrt W * (-(3 / 100 : ℝ)) ≤ Real.sqrt W * X :=
      mul_le_mul_of_nonneg_left hX_lo03 (le_of_lt hsqW_pos)
    have h3 : Real.sqrt W * X ≤ Real.sqrt W * (71 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left hX_hi71 (le_of_lt hsqW_pos)
    have h4 : Real.sqrt W * (71 / 1000 : ℝ) ≤ (1 / 10 : ℝ) := by nlinarith
    exact ⟨by linarith, by linarith⟩
  have ha_lo : -(11 / 100 : ℝ) ≤ 2 * afSigma t - 3 + 6 * X := by
    have hsig_u : afSigma t = (5 / 4 : ℝ) + u := by dsimp only [u]; ring
    have h1 : -(11 / 100 : ℝ) ≤ 2 * ((5 / 4 : ℝ) + u) - 3 + 6 * afXlo t := by
      rw [hXlo_def]
      have : 0 ≤ (44 / 1000 : ℝ) * u + (240 / 1000 : ℝ) * u ^ 2 := by
        have := sq_nonneg u; positivity
      linarith
    rw [hsig_u]; linarith [hX.1]
  have ha_hi : 2 * afSigma t - 3 + 6 * X ≤ -(11 / 250 : ℝ) := by
    have hsig_u : afSigma t = (5 / 4 : ℝ) + u := by ring
    have hbern : -(11 / 250 : ℝ) - (2 * ((5 / 4 : ℝ) + u) - 3 + 6 * afXhi t) =
        (100 / 243 : ℝ) * v ^ 2 + (802 / 1215 : ℝ) * u * v + (52 / 6075 : ℝ) * u ^ 2 := by
      rw [hXhi_def]; ring
    have hpos : 0 < (100 / 243 : ℝ) * v ^ 2 + (802 / 1215 : ℝ) * u * v + (52 / 6075 : ℝ) * u ^ 2 :=
      pos_bernstein_deg2 (by norm_num) (by norm_num) (by norm_num) hu0 hv0 huv (by norm_num)
    rw [hsig_u]; linarith [hX.2, hbern, hpos]
  have hR_ge : (1 / 100 : ℝ) ≤ seedDiscRRaw (afSigma t) ((Real.sqrt W)⁻¹) T := by
    unfold seedDiscRRaw
    have hsig_u : afSigma t = (5 / 4 : ℝ) + u := by ring
    have h3 : 3 * (Real.sqrt W)⁻¹ * T = 3 * X := by ring
    rw [h3, hsig_u]
    have hbern : (1 / 2 : ℝ) * ((3 / 2 : ℝ) - ((5 / 4 : ℝ) + u) - 3 * afXhi t) - (1 / 100 : ℝ) =
        (85 / 729 : ℝ) * v ^ 2 + (1403 / 7290 : ℝ) * u * v + (289 / 18225 : ℝ) * u ^ 2 := by
      rw [hXhi_def]; ring
    have hpos : 0 < (85 / 729 : ℝ) * v ^ 2 + (1403 / 7290 : ℝ) * u * v + (289 / 18225 : ℝ) * u ^ 2 :=
      pos_bernstein_deg2 (by norm_num) (by norm_num) (by norm_num) hu0 hv0 huv (by norm_num)
    have hT2_nn : 0 ≤ T ^ 2 := sq_nonneg T
    linarith [hX.2, hbern, hpos]
  exact ⟨⟨hu0, hu1⟩, ⟨hX_lo03, hX_hi71⟩, hT_b, ⟨ha_lo, ha_hi⟩, hR_ge⟩

/-- Pure scalar wall inequalities for `Π = 23/20`, `X = afXlo`, and `X = afXhi` across all
`u ∈ [0, 27/100]`, `W ∈ [4/5, 21/20]`, and `dWp ∈ [-3/20, 1/1000]`. -/
private lemma afTube_wall_Pi_hi {u W T X : ℝ}
    (hu : 0 ≤ u ∧ u ≤ (27 / 100 : ℝ))
    (hW : (4 / 5 : ℝ) ≤ W)
    (hX_hi : X ≤ (71 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2) :
    (2 * ((5 / 4 : ℝ) + u) - 3 + 3 * X) * (23 / 20 : ℝ) + 2 * X - 2 * T ^ 2 < 0 := by
  set v := (27 / 100 : ℝ) - u
  set Xhi := (71 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2
  have hv0 : 0 ≤ v := by change 0 ≤ (27 / 100 : ℝ) - u; linarith [hu.2]
  have huv : u + v = (27 / 100 : ℝ) := by ring
  have hbern : -((2 * ((5 / 4 : ℝ) + u) - 3 + 3 * Xhi) * (23 / 20 : ℝ) + 2 * Xhi) =
      (3761 / 1458 : ℝ) * v ^ 2 + (234809 / 72900 : ℝ) * u * v + (77167 / 182250 : ℝ) * u ^ 2 := by
    ring
  have hpos : 0 < (3761 / 1458 : ℝ) * v ^ 2 + (234809 / 72900 : ℝ) * u * v +
      (77167 / 182250 : ℝ) * u ^ 2 :=
    pos_bernstein_deg2 (by norm_num) (by norm_num) (by norm_num) hu.1 hv0 huv (by norm_num)
  have hmono_X : (2 * ((5 / 4 : ℝ) + u) - 3 + 3 * X) * (23 / 20 : ℝ) + 2 * X ≤
      (2 * ((5 / 4 : ℝ) + u) - 3 + 3 * Xhi) * (23 / 20 : ℝ) + 2 * Xhi := by
    have hdiff : ((2 * ((5 / 4 : ℝ) + u) - 3 + 3 * Xhi) * (23 / 20 : ℝ) + 2 * Xhi) -
        ((2 * ((5 / 4 : ℝ) + u) - 3 + 3 * X) * (23 / 20 : ℝ) + 2 * X) =
        (109 / 20 : ℝ) * (Xhi - X) := by ring
    have hX_le : X ≤ Xhi := hX_hi
    linarith
  have hT2 : 0 ≤ T ^ 2 := sq_nonneg T
  have _ := hW
  linarith

private lemma afTube_wall_X_lo {u W rho dWp dsig : ℝ}
    (hu : 0 ≤ u ∧ u ≤ (27 / 100 : ℝ))
    (hW : (4 / 5 : ℝ) ≤ W ∧ W ≤ (21 / 20 : ℝ))
    (hdWp : -(3 / 20 : ℝ) ≤ dWp ∧ dWp ≤ (1 / 1000 : ℝ))
    (hdsig : 0 ≤ dsig)
    (hrho_nn : 0 ≤ rho)
    (hrho2 : rho ^ 2 =
      W * ((65 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2) ^ 2 +
        (1 / 2 : ℝ) * ((3 / 2 : ℝ) - ((5 / 4 : ℝ) + u) -
          3 * ((65 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2))) :
    let sig := (5 / 4 : ℝ) + u
    let Xlo := (65 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2
    let dXlo := (-(326 / 1000 : ℝ) + (80 / 1000 : ℝ) * u) * dsig
    0 < -2 * W * dXlo + 2 * W * (sig - 3) * Xlo +
      2 * (3 * Xlo + sig - 2 + 4 * rho) - Xlo * ((1 - W) + dWp) := by
  dsimp only
  set v := (27 / 100 : ℝ) - u
  set sig := (5 / 4 : ℝ) + u
  set Xlo := (65 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2
  set rlo := (172 / 1000 : ℝ) - (135 / 1000 : ℝ) * u + (80 / 1000 : ℝ) * u ^ 2
  have hv0 : 0 ≤ v := by dsimp only [v]; linarith [hu.2]
  have huv : u + v = (27 / 100 : ℝ) := by dsimp only [v]; ring
  have hrlo_nn : 0 ≤ rlo := by
    dsimp only [rlo]
    have := sq_nonneg u
    linarith [hu.2]
  have hrho_ge : rlo ≤ rho := by
    apply (sq_le_sq₀ hrlo_nn hrho_nn).mp
    rw [hrho2]
    have hW45 : (4 / 5 : ℝ) * Xlo ^ 2 ≤ W * Xlo ^ 2 :=
      mul_le_mul_of_nonneg_right hW.1 (sq_nonneg Xlo)
    have hbern : ((4 / 5 : ℝ) * Xlo ^ 2 + (1 / 2 : ℝ) * ((3 / 2 : ℝ) - sig - 3 * Xlo)) - rlo ^ 2 =
        (1600 / 6561 : ℝ) * v ^ 4 + (256 / 243 : ℝ) * u * v ^ 3 +
          (1607537 / 1093500 : ℝ) * u ^ 2 * v ^ 2 + (6215411 / 8201250 : ℝ) * u ^ 3 * v +
          (2522977 / 27337500 : ℝ) * u ^ 4 := by
      ring
    have hp : 0 < (1600 / 6561 : ℝ) * v ^ 4 + (256 / 243 : ℝ) * u * v ^ 3 +
        (1607537 / 1093500 : ℝ) * u ^ 2 * v ^ 2 + (6215411 / 8201250 : ℝ) * u ^ 3 * v +
        (2522977 / 27337500 : ℝ) * u ^ 4 :=
      pos_bernstein_deg4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hu.1 hv0 huv
    linarith
  have hdXlo_np : (-(326 / 1000 : ℝ) + (80 / 1000 : ℝ) * u) * dsig ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith [hu.2]) hdsig
  have h2W_dXlo : 0 ≤ -2 * W * ((-(326 / 1000 : ℝ) + (80 / 1000 : ℝ) * u) * dsig) := by
    have hW_nn : 0 ≤ 2 * W := by linarith [hW.1]
    nlinarith
  set lW1 := 4 * ((21 / 20 : ℝ) - W)
  set lW2 := 4 * (W - (4 / 5 : ℝ))
  set ld1 := ((1 / 1000 : ℝ) - dWp) / (151 / 1000 : ℝ)
  set ld2 := (dWp - (-(3 / 20 : ℝ))) / (151 / 1000 : ℝ)
  set c00 := 2 * (4 / 5 : ℝ) * (sig - 3) * Xlo + 2 * (3 * Xlo + sig - 2 + 4 * rlo) -
    Xlo * ((1 - (4 / 5 : ℝ)) + (-(3 / 20 : ℝ)))
  set c01 := 2 * (4 / 5 : ℝ) * (sig - 3) * Xlo + 2 * (3 * Xlo + sig - 2 + 4 * rlo) -
    Xlo * ((1 - (4 / 5 : ℝ)) + (1 / 1000 : ℝ))
  set c10 := 2 * (21 / 20 : ℝ) * (sig - 3) * Xlo + 2 * (3 * Xlo + sig - 2 + 4 * rlo) -
    Xlo * ((1 - (21 / 20 : ℝ)) + (-(3 / 20 : ℝ)))
  set c11 := 2 * (21 / 20 : ℝ) * (sig - 3) * Xlo + 2 * (3 * Xlo + sig - 2 + 4 * rlo) -
    Xlo * ((1 - (21 / 20 : ℝ)) + (1 / 1000 : ℝ))
  have hc00 : 0 < c00 := by
    have hb : c00 = (8075000 / 531441 : ℝ) * v ^ 4 + (32221700 / 531441 : ℝ) * u * v ^ 3 +
        (16665592 / 177147 : ℝ) * u ^ 2 * v ^ 2 + (178772116 / 2657205 : ℝ) * u ^ 3 * v +
        (49521736 / 2657205 : ℝ) * u ^ 4 := by
      dsimp only [c00, Xlo, rlo, sig, v]; ring
    rw [hb]
    exact pos_bernstein_deg4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hu.1 hv0 huv
  have hc01 : 0 < c01 := by
    have hb : c01 = (2364500 / 177147 : ℝ) * v ^ 4 + (9874934 / 177147 : ℝ) * u * v ^ 3 +
        (26695028 / 295245 : ℝ) * u ^ 2 * v ^ 2 + (11909222 / 177147 : ℝ) * u ^ 3 * v +
        (17013196 / 885735 : ℝ) * u ^ 4 := by
      dsimp only [c01, Xlo, rlo, sig, v]; ring
    rw [hb]
    exact pos_bernstein_deg4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hu.1 hv0 huv
  have hc10 : 0 < c10 := by
    have hb : c10 = (1337500 / 177147 : ℝ) * v ^ 4 + (7450150 / 177147 : ℝ) * u * v ^ 3 +
        (4820834 / 59049 : ℝ) * u ^ 2 * v ^ 2 + (59898332 / 885735 : ℝ) * u ^ 3 * v +
        (18149072 / 885735 : ℝ) * u ^ 4 := by
      dsimp only [c10, Xlo, rlo, sig, v]; ring
    rw [hb]
    exact pos_bernstein_deg4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hu.1 hv0 huv
  have hc11 : 0 < c11 := by
    have hb : c11 = (3031000 / 531441 : ℝ) * v ^ 4 + (19753552 / 531441 : ℝ) * u * v ^ 3 +
        (69069634 / 885735 : ℝ) * u ^ 2 * v ^ 2 + (35912242 / 531441 : ℝ) * u ^ 3 * v +
        (55965068 / 2657205 : ℝ) * u ^ 4 := by
      dsimp only [c11, Xlo, rlo, sig, v]; ring
    rw [hb]
    exact pos_bernstein_deg4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hu.1 hv0 huv
  have hbase : 0 < 2 * W * (sig - 3) * Xlo + 2 * (3 * Xlo + sig - 2 + 4 * rlo) -
      Xlo * ((1 - W) + dWp) := by
    refine pos_of_bilinear_corners (lW1 := lW1) (lW2 := lW2) (ld1 := ld1) (ld2 := ld2)
      (by change 0 ≤ 4 * ((21 / 20 : ℝ) - W); linarith [hW.2])
      (by change 0 ≤ 4 * (W - (4 / 5 : ℝ)); linarith [hW.1])
      (by ring)
      (by change 0 ≤ ((1 / 1000 : ℝ) - dWp) / (151 / 1000 : ℝ); linarith [hdWp.2])
      (by change 0 ≤ (dWp - (-(3 / 20 : ℝ))) / (151 / 1000 : ℝ); linarith [hdWp.1])
      (by ring)
      hc00 hc01 hc10 hc11 (by ring)
  linarith

private lemma afTube_wall_X_hi {u W rho dWp dsig : ℝ}
    (hu : 0 ≤ u ∧ u ≤ (27 / 100 : ℝ))
    (hW : (4 / 5 : ℝ) ≤ W ∧ W ≤ (21 / 20 : ℝ))
    (hdWp : -(3 / 20 : ℝ) ≤ dWp ∧ dWp ≤ (1 / 1000 : ℝ))
    (hdsig : dsig ≤ (9 / 250 : ℝ))
    (hrho_nn : 0 ≤ rho)
    (hrho2 : rho ^ 2 =
      W * ((71 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2) ^ 2 +
        (1 / 2 : ℝ) * ((3 / 2 : ℝ) - ((5 / 4 : ℝ) + u) -
          3 * ((71 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2))) :
    let sig := (5 / 4 : ℝ) + u
    let Xhi := (71 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2
    let dXhi := (-(326 / 1000 : ℝ) + (80 / 1000 : ℝ) * u) * dsig;
    -2 * W * dXhi + 2 * W * (sig - 3) * Xhi +
      2 * (3 * Xhi + sig - 2 + 4 * rho) - Xhi * ((1 - W) + dWp) < 0 := by
  dsimp only
  set v := (27 / 100 : ℝ) - u
  set sig := (5 / 4 : ℝ) + u
  set Xhi := (71 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2
  set rhi := (156 / 1000 : ℝ) - (195 / 1000 : ℝ) * u + (75 / 1000 : ℝ) * u ^ 2
  set dXmin := (-(326 / 1000 : ℝ) + (80 / 1000 : ℝ) * u) * (9 / 250 : ℝ)
  have hv0 : 0 ≤ v := by change 0 ≤ (27 / 100 : ℝ) - u; linarith [hu.2]
  have huv : u + v = (27 / 100 : ℝ) := by ring
  have hrhi_nn : 0 ≤ rhi := by
    change 0 ≤ (156 / 1000 : ℝ) - (195 / 1000 : ℝ) * u + (75 / 1000 : ℝ) * u ^ 2
    have := sq_nonneg u
    linarith [hu.2]
  have hrho_le : rho ≤ rhi := by
    apply (sq_le_sq₀ hrho_nn hrhi_nn).mp
    rw [hrho2]
    have hW21 : W * Xhi ^ 2 ≤ (21 / 20 : ℝ) * Xhi ^ 2 :=
      mul_le_mul_of_nonneg_right hW.2 (sq_nonneg Xhi)
    have hbern : rhi ^ 2 - ((21 / 20 : ℝ) * Xhi ^ 2 + (1 / 2 : ℝ) * ((3 / 2 : ℝ) - sig - 3 * Xhi)) =
        (54295 / 531441 : ℝ) * v ^ 4 + (919391 / 2657205 : ℝ) * u * v ^ 3 +
          (10586902 / 22143375 : ℝ) * u ^ 2 * v ^ 2 + (850219241 / 2657205000 : ℝ) * u ^ 3 * v +
          (9527586989 / 106288200000 : ℝ) * u ^ 4 := by
      ring
    have hp : 0 < (54295 / 531441 : ℝ) * v ^ 4 + (919391 / 2657205 : ℝ) * u * v ^ 3 +
        (10586902 / 22143375 : ℝ) * u ^ 2 * v ^ 2 + (850219241 / 2657205000 : ℝ) * u ^ 3 * v +
        (9527586989 / 106288200000 : ℝ) * u ^ 4 :=
      pos_bernstein_deg4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hu.1 hv0 huv
    linarith
  have hdX_ge : dXmin ≤ (-(326 / 1000 : ℝ) + (80 / 1000 : ℝ) * u) * dsig := by
    change (-(326 / 1000 : ℝ) + (80 / 1000 : ℝ) * u) * (9 / 250 : ℝ) ≤
      (-(326 / 1000 : ℝ) + (80 / 1000 : ℝ) * u) * dsig
    have hslope_neg : -(326 / 1000 : ℝ) + (80 / 1000 : ℝ) * u ≤ 0 := by linarith [hu.2]
    exact mul_le_mul_of_nonpos_left hdsig hslope_neg
  have h2W_dX : -2 * W * ((-(326 / 1000 : ℝ) + (80 / 1000 : ℝ) * u) * dsig) ≤ -2 * W * dXmin := by
    have hW_nn : 0 ≤ 2 * W := by linarith [hW.1]
    have : (2 * W) * dXmin ≤ (2 * W) * ((-(326 / 1000 : ℝ) + (80 / 1000 : ℝ) * u) * dsig) :=
      mul_le_mul_of_nonneg_left hdX_ge hW_nn
    linarith
  set lW1 := 4 * ((21 / 20 : ℝ) - W)
  set lW2 := 4 * (W - (4 / 5 : ℝ))
  set ld1 := ((1 / 1000 : ℝ) - dWp) / (151 / 1000 : ℝ)
  set ld2 := (dWp - (-(3 / 20 : ℝ))) / (151 / 1000 : ℝ)
  set c00 := -(-2 * (4 / 5 : ℝ) * dXmin + 2 * (4 / 5 : ℝ) * (sig - 3) * Xhi +
    2 * (3 * Xhi + sig - 2 + 4 * rhi) - Xhi * ((1 - (4 / 5 : ℝ)) + (-(3 / 20 : ℝ))))
  set c01 := -(-2 * (4 / 5 : ℝ) * dXmin + 2 * (4 / 5 : ℝ) * (sig - 3) * Xhi +
    2 * (3 * Xhi + sig - 2 + 4 * rhi) - Xhi * ((1 - (4 / 5 : ℝ)) + (1 / 1000 : ℝ)))
  set c10 := -(-2 * (21 / 20 : ℝ) * dXmin + 2 * (21 / 20 : ℝ) * (sig - 3) * Xhi +
    2 * (3 * Xhi + sig - 2 + 4 * rhi) - Xhi * ((1 - (21 / 20 : ℝ)) + (-(3 / 20 : ℝ))))
  set c11 := -(-2 * (21 / 20 : ℝ) * dXmin + 2 * (21 / 20 : ℝ) * (sig - 3) * Xhi +
    2 * (3 * Xhi + sig - 2 + 4 * rhi) - Xhi * ((1 - (21 / 20 : ℝ)) + (1 / 1000 : ℝ)))
  have hc00 : 0 < c00 := by
    have hb : c00 = (106360 / 59049 : ℝ) * v ^ 4 + (1859164 / 59049 : ℝ) * u * v ^ 3 +
        (1591256 / 19683 : ℝ) * u ^ 2 * v ^ 2 + (21907436 / 295245 : ℝ) * u ^ 3 * v +
        (6802616 / 295245 : ℝ) * u ^ 4 := by
      ring
    rw [hb]
    exact pos_bernstein_deg4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hu.1 hv0 huv
  have hc01 : 0 < c01 := by
    have hb : c01 = (2029340 / 531441 : ℝ) * v ^ 4 + (19691774 / 531441 : ℝ) * u * v ^ 3 +
        (75755396 / 885735 : ℝ) * u ^ 2 * v ^ 2 + (39822542 / 531441 : ℝ) * u ^ 3 * v +
        (60158692 / 2657205 : ℝ) * u ^ 4 := by
      ring
    rw [hb]
    exact pos_bernstein_deg4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hu.1 hv0 huv
  have hc10 : 0 < c10 := by
    have hb : c10 = (4807940 / 531441 : ℝ) * v ^ 4 + (25714406 / 531441 : ℝ) * u * v ^ 3 +
        (16058674 / 177147 : ℝ) * u ^ 2 * v ^ 2 + (191376244 / 2657205 : ℝ) * u ^ 3 * v +
        (55028464 / 2657205 : ℝ) * u ^ 4 := by
      ring
    rw [hb]
    exact pos_bernstein_deg4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hu.1 hv0 huv
  have hc11 : 0 < c11 := by
    have hb : c11 = (5880040 / 531441 : ℝ) * v ^ 4 + (28673704 / 531441 : ℝ) * u * v ^ 3 +
        (84442246 / 885735 : ℝ) * u ^ 2 * v ^ 2 + (38664406 / 531441 : ℝ) * u ^ 3 * v +
        (53963612 / 2657205 : ℝ) * u ^ 4 := by
      ring
    rw [hb]
    exact pos_bernstein_deg4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hu.1 hv0 huv
  have hbase : 0 < -(-2 * W * dXmin + 2 * W * (sig - 3) * Xhi +
      2 * (3 * Xhi + sig - 2 + 4 * rhi) - Xhi * ((1 - W) + dWp)) := by
    refine pos_of_bilinear_corners (lW1 := lW1) (lW2 := lW2) (ld1 := ld1) (ld2 := ld2)
      (by change 0 ≤ 4 * ((21 / 20 : ℝ) - W); linarith [hW.2])
      (by change 0 ≤ 4 * (W - (4 / 5 : ℝ)); linarith [hW.1])
      (by ring)
      (by change 0 ≤ ((1 / 1000 : ℝ) - dWp) / (151 / 1000 : ℝ); linarith [hdWp.2])
      (by change 0 ≤ (dWp - (-(3 / 20 : ℝ))) / (151 / 1000 : ℝ); linarith [hdWp.1])
      (by ring)
      hc00 hc01 hc10 hc11 (by ring)
  linarith

/-- Completion-of-square upper bound `(1/4) * Pi * (a * Pi - 4 * T²) ≤ W² * X⁴ / (-a)` for `a < 0`
and `T² = W * X²`. -/
private lemma quad_pi_upper_bound {a W X T Pi : ℝ}
    (ha : a < 0) (hT2 : T ^ 2 = W * X ^ 2) :
    (1 / 4 : ℝ) * Pi * (a * Pi - 4 * T ^ 2) ≤ W ^ 2 * X ^ 4 / (-a) := by
  have hna_pos : 0 < -a := by linarith
  rw [le_div_iff₀ hna_pos, hT2]
  have hid : W ^ 2 * X ^ 4 - ((1 / 4 : ℝ) * Pi * (a * Pi - 4 * (W * X ^ 2))) * (-a) =
      ((1 / 2 : ℝ) * a * Pi - W * X ^ 2) ^ 2 := by ring
  have hnn := sq_nonneg ((1 / 2 : ℝ) * a * Pi - W * X ^ 2)
  linarith

/-- Monotone `O(e^{-(t - 31/4)/2})` decay of `afQS1Sq` on `[31/4, ∞)`. -/
private lemma afQS1Sq_ramp_decay_bounds :
    (∀ t : ℝ, (31 / 4 : ℝ) ≤ t →
      0 < afQS1Sq t ∧
      afQS1Sq t ≤ (12 / 5 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (t - (31 / 4 : ℝ)))) ∧
    (∀ t : ℝ, (137 / 8 : ℝ) ≤ t → afQS1Sq t ≤ (1 / 20 : ℝ)) ∧
    (∀ t : ℝ, (91 / 4 : ℝ) ≤ t → afQS1Sq t ≤ (1 / 200 : ℝ)) := by
  have hhand := seed_handoff_at_eleven_halves
  have hexp_sharp : Real.exp (-(9 / 8 : ℝ)) ≤ (1024 / 3067 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (9 / 8 : ℝ)) (by norm_num) 4
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    have h1 : (3067 / 1024 : ℝ) ≤ Real.exp (9 / 8 : ℝ) := by linarith
    have hmul : (3067 / 1024 : ℝ) * Real.exp (-(9 / 8 : ℝ)) ≤ 1 := by
      calc (3067 / 1024 : ℝ) * Real.exp (-(9 / 8 : ℝ))
          ≤ Real.exp (9 / 8 : ℝ) * Real.exp (-(9 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
        _ = 1 := by rw [← Real.exp_add]; norm_num
    linarith
  have hq0 : afQS1Sq (31 / 4 : ℝ) ≤ (12 / 5 : ℝ) := by
    rw [(afS1_eq_seedS1_of_le le_rfl).2, hhand.2.2.2.2.1 (31 / 4 : ℝ) (by norm_num)]
    have heq_arg : -(1 / 2 : ℝ) * ((31 / 4 : ℝ) - (11 / 2 : ℝ)) = -(9 / 8 : ℝ) := by norm_num
    rw [heq_arg]
    calc seedQS1Sq (11 / 2 : ℝ) * Real.exp (-(9 / 8 : ℝ))
        ≤ 7 * (1024 / 3067 : ℝ) :=
          mul_le_mul (le_of_lt hhand.2.2.2.1.2) hexp_sharp
            (le_of_lt (Real.exp_pos _)) (by norm_num)
      _ ≤ (12 / 5 : ℝ) := by norm_num
  set g : ℝ → ℝ := fun s => (2 * s - 2 * afIsig s) + (1 / 2 : ℝ) * s
  have hgd : ∀ s : ℝ, HasDerivAt g ((5 / 2 : ℝ) - 2 * afSigma s) s := by
    intro s
    have h1 : HasDerivAt (fun τ : ℝ => 2 * τ - 2 * afIsig τ) (2 - 2 * afSigma s) s := by
      have ha : HasDerivAt (fun τ : ℝ => 2 * τ) 2 s :=
        ((hasDerivAt_id s).const_mul (2 : ℝ)).congr_deriv (by ring)
      exact ha.sub ((hasDerivAt_afIsig s).const_mul (2 : ℝ))
    have h2 : HasDerivAt (fun τ : ℝ => (1 / 2 : ℝ) * τ) (1 / 2 : ℝ) s :=
      ((hasDerivAt_id s).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    exact (h1.add h2).congr_deriv (by ring)
  have hanti : AntitoneOn g (Ici (31 / 4 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (31 / 4 : ℝ))
    · exact (show Differentiable ℝ g from fun s => (hgd s).differentiableAt).continuous.continuousOn
    · exact (show Differentiable ℝ g from fun s => (hgd s).differentiableAt).differentiableOn
    · intro s hs
      rw [(hgd s).deriv]
      have hge : (31 / 4 : ℝ) ≤ s := interior_subset hs
      rw [afSigma_eq_of_ge_one (by linarith)]
      have he := (afEta_bounds ((s - (31 / 4 : ℝ)) / (15 / 2 : ℝ))).1
      linarith
  have hmain : ∀ t : ℝ, (31 / 4 : ℝ) ≤ t →
      0 < afQS1Sq t ∧
      afQS1Sq t ≤ (12 / 5 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (t - (31 / 4 : ℝ))) := by
    intro t ht
    refine ⟨by unfold afQS1Sq; positivity, ?_⟩
    have hg_le := hanti (le_rfl : (31 / 4 : ℝ) ∈ Ici (31 / 4 : ℝ)) ht ht
    dsimp only [g] at hg_le
    have hexp_le : Real.exp (2 * t - 2 * afIsig t) ≤
        Real.exp (2 * (31 / 4 : ℝ) - 2 * afIsig (31 / 4 : ℝ) + (-(1 / 2 : ℝ) * (t - (31 / 4 : ℝ)))) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add] at hexp_le
    have hq_le : afQS1Sq t ≤ afQS1Sq (31 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (t - (31 / 4 : ℝ))) := by
      unfold afQS1Sq
      calc (3969 / 100 : ℝ) * Real.exp (2 * t - 2 * afIsig t)
          ≤ (3969 / 100 : ℝ) *
              (Real.exp (2 * (31 / 4 : ℝ) - 2 * afIsig (31 / 4 : ℝ)) *
                Real.exp (-(1 / 2 : ℝ) * (t - (31 / 4 : ℝ)))) :=
            mul_le_mul_of_nonneg_left hexp_le (by norm_num)
        _ = ((3969 / 100 : ℝ) * Real.exp (2 * (31 / 4 : ℝ) - 2 * afIsig (31 / 4 : ℝ))) *
              Real.exp (-(1 / 2 : ℝ) * (t - (31 / 4 : ℝ))) := by ring
    exact hq_le.trans (mul_le_mul_of_nonneg_right hq0 (le_of_lt (Real.exp_pos _)))
  refine ⟨hmain, fun t ht => ?_, fun t ht => ?_⟩
  · have hm := (hmain t (by linarith)).2
    have hexp_mono : Real.exp (-(1 / 2 : ℝ) * (t - (31 / 4 : ℝ))) ≤ Real.exp (-(75 / 16 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have he25 : (1937 / 512 : ℝ) ≤ Real.exp (25 / 16 : ℝ) := by
      have h := one_add_add_sq_div_two_le_exp (x := (25 / 16 : ℝ)) (by norm_num)
      norm_num at h; exact h
    have he75 : (1937 / 512 : ℝ) ^ 3 ≤ Real.exp (75 / 16 : ℝ) := by
      have h3 : Real.exp (75 / 16 : ℝ) = (Real.exp (25 / 16 : ℝ)) ^ 3 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [h3]; exact pow_le_pow_left₀ (by norm_num) he25 3
    have hmul : (1937 / 512 : ℝ) ^ 3 * Real.exp (-(75 / 16 : ℝ)) ≤ 1 := by
      calc (1937 / 512 : ℝ) ^ 3 * Real.exp (-(75 / 16 : ℝ))
          ≤ Real.exp (75 / 16 : ℝ) * Real.exp (-(75 / 16 : ℝ)) :=
            mul_le_mul_of_nonneg_right he75 (le_of_lt (Real.exp_pos _))
        _ = 1 := by rw [← Real.exp_add]; norm_num
    have hexp_bound : Real.exp (-(75 / 16 : ℝ)) ≤ 1 / (1937 / 512 : ℝ) ^ 3 := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    calc afQS1Sq t
        ≤ (12 / 5 : ℝ) * Real.exp (-(75 / 16 : ℝ)) :=
          hm.trans (mul_le_mul_of_nonneg_left hexp_mono (by norm_num))
      _ ≤ (12 / 5 : ℝ) * (1 / (1937 / 512 : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hexp_bound (by norm_num)
      _ ≤ (1 / 20 : ℝ) := by norm_num
  · have hm := (hmain t (by linarith)).2
    have hexp_mono : Real.exp (-(1 / 2 : ℝ) * (t - (31 / 4 : ℝ))) ≤ Real.exp (-(15 / 2 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have he15 : (29 / 8 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
      have h := one_add_add_sq_div_two_le_exp (x := (3 / 2 : ℝ)) (by norm_num)
      norm_num at h; exact h
    have he75 : (29 / 8 : ℝ) ^ 5 ≤ Real.exp (15 / 2 : ℝ) := by
      have h5 : Real.exp (15 / 2 : ℝ) = (Real.exp (3 / 2 : ℝ)) ^ 5 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [h5]; exact pow_le_pow_left₀ (by norm_num) he15 5
    have hmul : (29 / 8 : ℝ) ^ 5 * Real.exp (-(15 / 2 : ℝ)) ≤ 1 := by
      calc (29 / 8 : ℝ) ^ 5 * Real.exp (-(15 / 2 : ℝ))
          ≤ Real.exp (15 / 2 : ℝ) * Real.exp (-(15 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right he75 (le_of_lt (Real.exp_pos _))
        _ = 1 := by rw [← Real.exp_add]; norm_num
    have hexp_bound : Real.exp (-(15 / 2 : ℝ)) ≤ 1 / (29 / 8 : ℝ) ^ 5 := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    calc afQS1Sq t
        ≤ (12 / 5 : ℝ) * Real.exp (-(15 / 2 : ℝ)) :=
          hm.trans (mul_le_mul_of_nonneg_left hexp_mono (by norm_num))
      _ ≤ (12 / 5 : ℝ) * (1 / (29 / 8 : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_left hexp_bound (by norm_num)
      _ ≤ (1 / 200 : ℝ) := by norm_num

/-- Master moving-tube invariance engine on `[t0, t1] ⊆ [31/4, ∞)` for any lower `Π`-wall
`Pilo : ℝ → ℝ` (`Pilo ≥ -20`). Checks the 5 shared faces (`W = 4/5`, `W = 21/20`, `Π = 23/20`,
`X = afXlo`, `X = afXhi`) once and delegates only the lower `Π = Pilo` face and `dWp ≥ -3/20`. -/
private lemma afTube_invariant_on_Icc {t0 t1 : ℝ} {Pilo : ℝ → ℝ}
    (ht0 : (31 / 4 : ℝ) ≤ t0)
    (hPilo_cont : Continuous Pilo)
    (hPilo_ge : ∀ t ∈ Icc t0 t1, (-20 : ℝ) ≤ Pilo t)
    (hinit : (4 / 5 : ℝ) < afW t0 ∧ afW t0 < (21 / 20 : ℝ) ∧
      Pilo t0 < afPi t0 ∧ afPi t0 < (23 / 20 : ℝ) ∧
      afXlo t0 < (Real.sqrt (afW t0))⁻¹ * afT t0 ∧
      (Real.sqrt (afW t0))⁻¹ * afT t0 < afXhi t0)
    (hdWp_lo : ∀ t ∈ Ioc t0 t1,
      (4 / 5 : ℝ) ≤ afW t → afW t ≤ (21 / 20 : ℝ) →
      Pilo t ≤ afPi t → afPi t ≤ (23 / 20 : ℝ) →
      afXlo t ≤ (Real.sqrt (afW t))⁻¹ * afT t →
      (Real.sqrt (afW t))⁻¹ * afT t ≤ afXhi t →
      -(3 / 20 : ℝ) ≤
        (1 / 4 : ℝ) * afQS1Sq t * afPi t *
          ((2 * afSigma t - 3 + 6 * (Real.sqrt (afW t))⁻¹ * afT t) * afPi t - 4 * (afT t) ^ 2))
    (hPilo_face : ∀ tStar ∈ Ioc t0 t1,
      (∀ t ∈ Ico t0 tStar, Pilo t < afPi t) →
      (4 / 5 : ℝ) ≤ afW tStar → afW tStar ≤ (21 / 20 : ℝ) →
      afPi tStar = Pilo tStar →
      afXlo tStar ≤ (Real.sqrt (afW tStar))⁻¹ * afT tStar →
      (Real.sqrt (afW tStar))⁻¹ * afT tStar ≤ afXhi tStar →
      False) :
    ∀ t ∈ Icc t0 t1,
      (4 / 5 : ℝ) < afW t ∧ afW t < (21 / 20 : ℝ) ∧
      Pilo t < afPi t ∧ afPi t < (23 / 20 : ℝ) ∧
      afXlo t < (Real.sqrt (afW t))⁻¹ * afT t ∧
      (Real.sqrt (afW t))⁻¹ * afT t < afXhi t := by
  have hcW : Continuous afW := (contDiff_vec3_apply contDiff_afY 0).continuous
  have hcPi : Continuous afPi := (contDiff_vec3_apply contDiff_afY 1).continuous
  have hcT : Continuous afT := (contDiff_vec3_apply contDiff_afY 2).continuous
  -- Note `(Real.sqrt (clampPos (1/4) (afW t)))⁻¹ * afT t` is globally continuous and agrees with
  -- `(Real.sqrt (afW t))⁻¹ * afT t` whenever `afW t ≥ 1/2` (`4/5 ≥ 1/2`)!
  set Xcl : ℝ → ℝ := fun s => afClampedS (afW s) * afT s
  have hXcl_cont : Continuous Xcl := (contDiff_afClampedS.continuous.comp hcW).mul hcT
  have hXcl_eq : ∀ s : ℝ, (4 / 5 : ℝ) ≤ afW s → Xcl s = (Real.sqrt (afW s))⁻¹ * afT s := by
    intro s hs
    dsimp only [Xcl, afClampedS]
    rw [clampPos_eq_self (by norm_num) (by linarith)]
  have hcXlo : Continuous afXlo := by
    unfold afXlo afXc
    exact ((continuous_const.sub (continuous_const.mul (contDiff_afSigma.continuous.sub continuous_const))).add
      (continuous_const.mul ((contDiff_afSigma.continuous.sub continuous_const).pow 2))).sub continuous_const
  have hcXhi : Continuous afXhi := by
    unfold afXhi afXc
    exact ((continuous_const.sub (continuous_const.mul (contDiff_afSigma.continuous.sub continuous_const))).add
      (continuous_const.mul ((contDiff_afSigma.continuous.sub continuous_const).pow 2))).add continuous_const
  let P : ℝ → Prop := fun s =>
    (4 / 5 : ℝ) < afW s ∧ afW s < (21 / 20 : ℝ) ∧
    Pilo s < afPi s ∧ afPi s < (23 / 20 : ℝ) ∧
    afXlo s < Xcl s ∧ Xcl s < afXhi s
  let Pcl : ℝ → Prop := fun s =>
    (4 / 5 : ℝ) ≤ afW s ∧ afW s ≤ (21 / 20 : ℝ) ∧
    Pilo s ≤ afPi s ∧ afPi s ≤ (23 / 20 : ℝ) ∧
    afXlo s ≤ Xcl s ∧ Xcl s ≤ afXhi s
  have hopen : IsOpen {s : ℝ | P s} := by
    dsimp only [P]
    exact (isOpen_lt continuous_const hcW).inter <|
      (isOpen_lt hcW continuous_const).inter <|
      (isOpen_lt hPilo_cont hcPi).inter <|
      (isOpen_lt hcPi continuous_const).inter <|
      (isOpen_lt hcXlo hXcl_cont).inter (isOpen_lt hXcl_cont hcXhi)
  have hcl : IsClosed {s : ℝ | Pcl s} := by
    dsimp only [Pcl]
    exact (isClosed_le continuous_const hcW).inter <|
      (isClosed_le hcW continuous_const).inter <|
      (isClosed_le hPilo_cont hcPi).inter <|
      (isClosed_le hcPi continuous_const).inter <|
      (isClosed_le hcXlo hXcl_cont).inter (isClosed_le hXcl_cont hcXhi)
  have h0P : P t0 := by
    dsimp only [P]
    rw [hXcl_eq t0 (le_of_lt hinit.1)]
    exact hinit
  intro t ht
  have hPt := forall_Icc_of_no_first_exit hopen hcl
    (fun _ h => ⟨le_of_lt h.1, le_of_lt h.2.1, le_of_lt h.2.2.1, le_of_lt h.2.2.2.1,
      le_of_lt h.2.2.2.2.1, le_of_lt h.2.2.2.2.2⟩) h0P ?_ t ht
  · dsimp only [P] at hPt
    rw [hXcl_eq t (le_of_lt hPt.1)] at hPt
    exact hPt
  · intro tStar htStar hbefore hpcl
    rcases hpcl with ⟨hW0, hW1, hPi0, hPi1, hX0_cl, hX1_cl⟩
    have hX_eq_star := hXcl_eq tStar hW0
    rw [hX_eq_star] at hX0_cl hX1_cl
    have ht_ge31 : (31 / 4 : ℝ) ≤ tStar := ht0.trans (le_of_lt htStar.1)
    obtain ⟨hu_b, hX_b, hT_b, ha_b, hR_ge⟩ :=
      afTube_basic_estimates ht_ge31 ⟨hW0, hW1⟩ ⟨hX0_cl, hX1_cl⟩
    have hPilo_20 : (-20 : ℝ) ≤ Pilo tStar := hPilo_ge tStar ⟨le_of_lt htStar.1, htStar.2⟩
    have hK1_star : AfK1 tStar (afY tStar) := by
      unfold AfK1
      change (1 / 2 : ℝ) ≤ afW tStar ∧ afW tStar ≤ 8 ∧
        (-21 : ℝ) ≤ afPi tStar ∧ afPi tStar ≤ 3 ∧
        (-1 / 2 : ℝ) ≤ afT tStar ∧ afT tStar ≤ 11 / 10 ∧
        (1 / 100 : ℝ) ≤ seedDiscRRaw (afSigma tStar) ((Real.sqrt (afW tStar))⁻¹) (afT tStar)
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith [hT_b.1],
        by linarith [hT_b.2], hR_ge⟩
    have hdY := hasDerivAt_afY tStar
    rw [afVecField_eq_raw_of_AfK1 hK1_star] at hdY
    set W := afW tStar
    set Pi := afPi tStar
    set T := afT tStar
    set s := (Real.sqrt W)⁻¹
    set X := s * T
    set rho := Real.sqrt (seedDiscRRaw (afSigma tStar) s T)
    set q := afQS1Sq tStar
    set dWp := (1 / 4 : ℝ) * q * Pi * ((2 * afSigma tStar - 3 + 6 * s * T) * Pi - 4 * T ^ 2)
    have hdW : HasDerivAt afW ((1 - W) + dWp) tStar := by
      dsimp only [W, Pi, T, s, dWp]
      unfold afW afPi afT
      simpa only [afRawFWith, vec3Mk_apply_zero] using hasDerivAt_vec3_apply hdY 0
    have hdPi : HasDerivAt afPi
        ((2 * afSigma tStar - 3 + 3 * s * T) * Pi + 2 * s * T - 2 * T ^ 2) tStar := by
      dsimp only [W, Pi, T, s]
      unfold afW afPi afT
      simpa only [afRawFWith, vec3Mk_apply_one] using hasDerivAt_vec3_apply hdY 1
    have hdT : HasDerivAt afT
        ((afSigma tStar - 3) * T + s * (3 * s * T + afSigma tStar - 2 + 4 * rho)) tStar := by
      dsimp only [W, T, s, rho]
      unfold afW afT
      simpa only [afRawFWith, vec3Mk_apply_two] using hasDerivAt_vec3_apply hdY 2
    have hW_pos : 0 < W := by linarith
    have hT2_id : T ^ 2 = W * X ^ 2 := by
      dsimp only [X, s]
      rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hW_pos), ← mul_assoc,
        mul_inv_cancel₀ (ne_of_gt hW_pos), one_mul]
    have hdWp_hi : dWp ≤ (1 / 1000 : ℝ) := by
      dsimp only [dWp]
      have hq_b := afQS1Sq_ramp_decay_bounds.1 tStar ht_ge31
      have hq_le : q ≤ (12 / 5 : ℝ) := by
        have hexp1 : Real.exp (-(1 / 2 : ℝ) * (tStar - (31 / 4 : ℝ))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith)
        calc q ≤ (12 / 5 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (tStar - (31 / 4 : ℝ))) := hq_b.2
          _ ≤ (12 / 5 : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp1 (by norm_num)
          _ = (12 / 5 : ℝ) := mul_one _
      set a := 2 * afSigma tStar - 3 + 6 * X
      have h6 : 6 * s * T = 6 * X := by ring
      have hquad : (1 / 4 : ℝ) * Pi * ((2 * afSigma tStar - 3 + 6 * s * T) * Pi - 4 * T ^ 2) ≤
          W ^ 2 * X ^ 4 / (-a) := by
        rw [h6]; exact quad_pi_upper_bound (by linarith [ha_b.2]) hT2_id
      have hW2 : W ^ 2 ≤ (21 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hW_pos) hW1 2
      have hdiv : W ^ 2 * X ^ 4 / (-a) ≤ (5 / 12000 : ℝ) := by
        set u := afSigma tStar - (5 / 4 : ℝ)
        have hXhi_u : afXhi tStar =
            (71 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2 := by
          unfold afXhi afXc; ring
        have hsig_u : afSigma tStar = (5 / 4 : ℝ) + u := by ring
        rcases le_or_gt u (1 / 20 : ℝ) with hu_small | hu_big
        · have hu2 : u ^ 2 ≤ (1 / 400 : ℝ) :=
            pow_le_pow_left₀ hu_b.1 hu_small 2 |>.trans (by norm_num)
          have hna : (71 / 1000 : ℝ) ≤ -a := by
            change (71 / 1000 : ℝ) ≤ -(2 * afSigma tStar - 3 + 6 * X)
            rw [hsig_u]
            linarith [hX1_cl, hXhi_u, hu_small, hu2]
          have hX2 : X ^ 2 ≤ (71 / 1000 : ℝ) ^ 2 := by
            have : |X| ≤ (71 / 1000 : ℝ) := abs_le.mpr ⟨by linarith [hX_b.1], hX_b.2⟩
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg X) this 2
          have hX4 : X ^ 4 ≤ (71 / 1000 : ℝ) ^ 4 := by
            have := pow_le_pow_left₀ (sq_nonneg X) hX2 2; linarith
          have hnum : W ^ 2 * X ^ 4 ≤ (21 / 20 : ℝ) ^ 2 * (71 / 1000 : ℝ) ^ 4 :=
            mul_le_mul hW2 hX4 (by positivity) (by norm_num)
          calc W ^ 2 * X ^ 4 / (-a)
              ≤ ((21 / 20 : ℝ) ^ 2 * (71 / 1000 : ℝ) ^ 4) / (-a) :=
                div_le_div_of_nonneg_right hnum (by linarith)
            _ ≤ ((21 / 20 : ℝ) ^ 2 * (71 / 1000 : ℝ) ^ 4) / (71 / 1000 : ℝ) :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) hna
            _ ≤ (5 / 12000 : ℝ) := by norm_num
        · have hX_hi56 : X ≤ (14 / 250 : ℝ) := by
            have h1 : u * ((326 / 1000 : ℝ) - (40 / 1000 : ℝ) * u) ≥
                (1 / 20 : ℝ) * (315 / 1000 : ℝ) :=
              mul_le_mul (le_of_lt hu_big) (by linarith [hu_b.2]) (by norm_num) (le_of_lt (by linarith))
            have h2 : afXhi tStar = (71 / 1000 : ℝ) - u * ((326 / 1000 : ℝ) - (40 / 1000 : ℝ) * u) := by
              rw [hXhi_u]; ring
            linarith [hX1_cl]
          have hX2 : X ^ 2 ≤ (14 / 250 : ℝ) ^ 2 := by
            have : |X| ≤ (14 / 250 : ℝ) := abs_le.mpr ⟨by linarith [hX_b.1], hX_hi56⟩
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg X) this 2
          have hX4 : X ^ 4 ≤ (14 / 250 : ℝ) ^ 4 := by
            have := pow_le_pow_left₀ (sq_nonneg X) hX2 2; linarith
          have hnum : W ^ 2 * X ^ 4 ≤ (21 / 20 : ℝ) ^ 2 * (14 / 250 : ℝ) ^ 4 :=
            mul_le_mul hW2 hX4 (by positivity) (by norm_num)
          have hna : (11 / 250 : ℝ) ≤ -a := by
            change (11 / 250 : ℝ) ≤ -(2 * afSigma tStar - 3 + 6 * X); linarith [ha_b.2]
          calc W ^ 2 * X ^ 4 / (-a)
              ≤ ((21 / 20 : ℝ) ^ 2 * (14 / 250 : ℝ) ^ 4) / (-a) :=
                div_le_div_of_nonneg_right hnum (by linarith)
            _ ≤ ((21 / 20 : ℝ) ^ 2 * (14 / 250 : ℝ) ^ 4) / (11 / 250 : ℝ) :=
                div_le_div_of_nonneg_left (by norm_num) (by norm_num) hna
            _ ≤ (5 / 12000 : ℝ) := by norm_num
      have hq_rewrite : (1 / 4 : ℝ) * q * Pi * ((2 * afSigma tStar - 3 + 6 * s * T) * Pi - 4 * T ^ 2) =
          q * ((1 / 4 : ℝ) * Pi * ((2 * afSigma tStar - 3 + 6 * s * T) * Pi - 4 * T ^ 2)) := by ring
      rw [hq_rewrite]
      rcases le_or_gt ((1 / 4 : ℝ) * Pi * ((2 * afSigma tStar - 3 + 6 * s * T) * Pi - 4 * T ^ 2)) 0 with hnp | hpos
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hq_b.1) hnp) (by norm_num)
      · calc q * ((1 / 4 : ℝ) * Pi * ((2 * afSigma tStar - 3 + 6 * s * T) * Pi - 4 * T ^ 2))
            ≤ (12 / 5 : ℝ) * (5 / 12000 : ℝ) :=
              mul_le_mul hq_le (hquad.trans hdiv) (le_of_lt hpos) (by norm_num)
          _ ≤ (1 / 1000 : ℝ) := by norm_num
    have hdWp_lo_star : -(3 / 20 : ℝ) ≤ dWp :=
      hdWp_lo tStar htStar hW0 hW1 hPi0 hPi1 hX0_cl hX1_cl
    rcases lt_or_eq_of_le hW0 with hW0_lt | hW0_eq
    · rcases lt_or_eq_of_le hW1 with hW1_lt | hW1_eq
      · rcases lt_or_eq_of_le hPi0 with hPi0_lt | hPi0_eq
        · rcases lt_or_eq_of_le hPi1 with hPi1_lt | hPi1_eq
          · rcases lt_or_eq_of_le hX0_cl with hX0_lt | hX0_eq
            · rcases lt_or_eq_of_le hX1_cl with hX1_lt | hX1_eq
              · dsimp only [P]
                rw [hX_eq_star]
                exact ⟨hW0_lt, hW1_lt, hPi0_lt, hPi1_lt, hX0_lt, hX1_lt⟩
              · -- Face 6: X = afXhi
                exfalso
                have hev_X : Xcl =ᶠ[𝓝 tStar] (fun τ => (Real.sqrt (afW τ))⁻¹ * afT τ) := by
                  have ho : IsOpen {τ : ℝ | (1 / 2 : ℝ) < afW τ} := isOpen_lt continuous_const hcW
                  refine Filter.eventually_of_mem
                    (ho.mem_nhds (show (1 / 2 : ℝ) < afW tStar by linarith [hW0])) fun τ hτ => ?_
                  dsimp only [Xcl, afClampedS]
                  rw [clampPos_eq_self (by norm_num) (by linarith [show (1 / 2 : ℝ) < afW τ from hτ])]
                have hdX := (hasDerivAt_inv_sqrt_mul hW_pos hdW hdT).congr_of_eventuallyEq hev_X
                have hd_diff := (hasDerivAt_afXhi tStar).sub hdX
                refine not_hasDerivAt_pos_of_gt_on_Ico htStar.1
                  (fun τ hτ => by
                    dsimp only [_root_.Pi.sub_apply]
                    have hb := (hbefore τ hτ).2.2.2.2.2
                    rw [hX_eq_star, hX1_eq]; linarith) hd_diff ?_
                set u := afSigma tStar - (5 / 4 : ℝ)
                have hsig_u : afSigma tStar = (5 / 4 : ℝ) + u := by dsimp only [u]; ring
                have hXhi_u : afXhi tStar =
                    (71 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2 := by
                  unfold afXhi afXc; dsimp only [u]; ring
                have hrho2 : rho ^ 2 =
                    W * ((71 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2) ^ 2 +
                      (1 / 2 : ℝ) * ((3 / 2 : ℝ) - ((5 / 4 : ℝ) + u) -
                        3 * ((71 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2)) := by
                  dsimp only [rho]
                  rw [Real.sq_sqrt (le_trans (by norm_num) hR_ge)]
                  unfold seedDiscRRaw
                  have h3 : 3 * s * T = 3 * X := by dsimp only [X]; ring
                  rw [h3, hT2_id, hX1_eq, hXhi_u, hsig_u]
                have hdsig := deriv_afSigma_bounds_on_ramp ht_ge31
                have hwall := afTube_wall_X_hi hu_b ⟨hW0, hW1⟩ ⟨hdWp_lo_star, hdWp_hi⟩ hdsig.2
                  (Real.sqrt_nonneg _) hrho2
                dsimp only at hwall
                rw [← hXhi_u, ← hX1_eq, ← hsig_u] at hwall
                set Xp := s * ((afSigma tStar - 3) * T + s * (3 * s * T + afSigma tStar - 2 + 4 * rho)) -
                  X * ((1 - W) + dWp) / (2 * W)
                set dXhi := (-(326 / 1000 : ℝ) + (80 / 1000 : ℝ) * u) * deriv afSigma tStar
                have h2W_id : 2 * W * (Xp - dXhi) =
                    -2 * W * dXhi + 2 * W * (afSigma tStar - 3) * X +
                      2 * (3 * X + afSigma tStar - 2 + 4 * rho) - X * ((1 - W) + dWp) := by
                  dsimp only [Xp]
                  have h3 : 3 * s * T = 3 * X := by dsimp only [X]; ring
                  have hX_def : s * T = X := rfl
                  have hs2 : s * s = W⁻¹ := by
                    dsimp only [s]; rw [← mul_inv, ← sq, Real.sq_sqrt (le_of_lt hW_pos)]
                  rw [h3]
                  calc 2 * W * (s * ((afSigma tStar - 3) * T + s * (3 * X + afSigma tStar - 2 + 4 * rho)) -
                        X * ((1 - W) + dWp) / (2 * W) - dXhi)
                      = 2 * W * ((afSigma tStar - 3) * (s * T) +
                          (s * s) * (3 * X + afSigma tStar - 2 + 4 * rho)) -
                          (2 * W) * (X * ((1 - W) + dWp) / (2 * W)) - 2 * W * dXhi := by ring
                    _ = 2 * W * ((afSigma tStar - 3) * X + W⁻¹ * (3 * X + afSigma tStar - 2 + 4 * rho)) -
                          X * ((1 - W) + dWp) - 2 * W * dXhi := by
                        rw [hX_def, hs2, mul_div_cancel₀ _ (ne_of_gt (by linarith : 0 < 2 * W))]
                    _ = -2 * W * dXhi + 2 * W * (afSigma tStar - 3) * X +
                          2 * (W * W⁻¹) * (3 * X + afSigma tStar - 2 + 4 * rho) -
                          X * ((1 - W) + dWp) := by ring
                    _ = -2 * W * dXhi + 2 * W * (afSigma tStar - 3) * X +
                          2 * (3 * X + afSigma tStar - 2 + 4 * rho) - X * ((1 - W) + dWp) := by
                        rw [mul_inv_cancel₀ (ne_of_gt hW_pos)]; ring
                have hXp_lt : Xp - dXhi < 0 := by
                  by_contra hnn
                  have : 0 ≤ 2 * W * (Xp - dXhi) := mul_nonneg (by linarith) (le_of_not_gt hnn)
                  linarith
                linarith
            · -- Face 5: X = afXlo
              exfalso
              have hev_X : Xcl =ᶠ[𝓝 tStar] (fun τ => (Real.sqrt (afW τ))⁻¹ * afT τ) := by
                have ho : IsOpen {τ : ℝ | (1 / 2 : ℝ) < afW τ} := isOpen_lt continuous_const hcW
                refine Filter.eventually_of_mem
                  (ho.mem_nhds (show (1 / 2 : ℝ) < afW tStar by linarith [hW0])) fun τ hτ => ?_
                dsimp only [Xcl, afClampedS]
                rw [clampPos_eq_self (by norm_num) (by linarith [show (1 / 2 : ℝ) < afW τ from hτ])]
              have hdX := (hasDerivAt_inv_sqrt_mul hW_pos hdW hdT).congr_of_eventuallyEq hev_X
              have hd_diff := hdX.sub (hasDerivAt_afXlo tStar)
              refine not_hasDerivAt_pos_of_gt_on_Ico htStar.1
                (fun τ hτ => by
                  dsimp only [_root_.Pi.sub_apply]
                  have hb := (hbefore τ hτ).2.2.2.2.1
                  rw [hX_eq_star, ← hX0_eq]; linarith) hd_diff ?_
              set u := afSigma tStar - (5 / 4 : ℝ)
              have hsig_u : afSigma tStar = (5 / 4 : ℝ) + u := by dsimp only [u]; ring
              have hXlo_u : afXlo tStar =
                  (65 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2 := by
                unfold afXlo afXc; dsimp only [u]; ring
              have hrho2 : rho ^ 2 =
                  W * ((65 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2) ^ 2 +
                    (1 / 2 : ℝ) * ((3 / 2 : ℝ) - ((5 / 4 : ℝ) + u) -
                      3 * ((65 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2)) := by
                dsimp only [rho]
                rw [Real.sq_sqrt (le_trans (by norm_num) hR_ge)]
                unfold seedDiscRRaw
                have h3 : 3 * s * T = 3 * X := by dsimp only [X]; ring
                rw [h3, hT2_id, ← hX0_eq, hXlo_u, hsig_u]
              have hdsig := deriv_afSigma_bounds_on_ramp ht_ge31
              have hwall := afTube_wall_X_lo hu_b ⟨hW0, hW1⟩ ⟨hdWp_lo_star, hdWp_hi⟩ hdsig.1
                (Real.sqrt_nonneg _) hrho2
              dsimp only at hwall
              rw [← hXlo_u, hX0_eq, ← hsig_u] at hwall
              set Xp := s * ((afSigma tStar - 3) * T + s * (3 * s * T + afSigma tStar - 2 + 4 * rho)) -
                X * ((1 - W) + dWp) / (2 * W)
              set dXlo := (-(326 / 1000 : ℝ) + (80 / 1000 : ℝ) * u) * deriv afSigma tStar
              have h2W_id : 2 * W * (Xp - dXlo) =
                  -2 * W * dXlo + 2 * W * (afSigma tStar - 3) * X +
                    2 * (3 * X + afSigma tStar - 2 + 4 * rho) - X * ((1 - W) + dWp) := by
                dsimp only [Xp]
                have h3 : 3 * s * T = 3 * X := by dsimp only [X]; ring
                have hX_def : s * T = X := rfl
                have hs2 : s * s = W⁻¹ := by
                  dsimp only [s]; rw [← mul_inv, ← sq, Real.sq_sqrt (le_of_lt hW_pos)]
                rw [h3]
                calc 2 * W * (s * ((afSigma tStar - 3) * T + s * (3 * X + afSigma tStar - 2 + 4 * rho)) -
                      X * ((1 - W) + dWp) / (2 * W) - dXlo)
                    = 2 * W * ((afSigma tStar - 3) * (s * T) +
                        (s * s) * (3 * X + afSigma tStar - 2 + 4 * rho)) -
                        (2 * W) * (X * ((1 - W) + dWp) / (2 * W)) - 2 * W * dXlo := by ring
                  _ = 2 * W * ((afSigma tStar - 3) * X + W⁻¹ * (3 * X + afSigma tStar - 2 + 4 * rho)) -
                        X * ((1 - W) + dWp) - 2 * W * dXlo := by
                      rw [hX_def, hs2, mul_div_cancel₀ _ (ne_of_gt (by linarith : 0 < 2 * W))]
                  _ = -2 * W * dXlo + 2 * W * (afSigma tStar - 3) * X +
                        2 * (W * W⁻¹) * (3 * X + afSigma tStar - 2 + 4 * rho) -
                        X * ((1 - W) + dWp) := by ring
                  _ = -2 * W * dXlo + 2 * W * (afSigma tStar - 3) * X +
                        2 * (3 * X + afSigma tStar - 2 + 4 * rho) - X * ((1 - W) + dWp) := by
                      rw [mul_inv_cancel₀ (ne_of_gt hW_pos)]; ring
              have hXp_gt : 0 < Xp - dXlo :=
                (mul_pos_iff_of_pos_left (by linarith : 0 < 2 * W)).mp (by linarith)
              exact hXp_gt
          · -- Face 4: Pi = 23/20
            exfalso
            have hdg := hdPi.const_sub (23 / 20 : ℝ)
            refine not_hasDerivAt_pos_of_gt_on_Ico htStar.1
              (fun τ hτ => by have hb := (hbefore τ hτ).2.2.2.1; rw [show afPi tStar = 23 / 20 from hPi1_eq]; linarith)
              hdg ?_
            set u := afSigma tStar - (5 / 4 : ℝ)
            have hsig_u : afSigma tStar = (5 / 4 : ℝ) + u := by dsimp only [u]; ring
            have hXhi_u : X ≤ (71 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2 := by
              have : afXhi tStar = (71 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2 := by
                unfold afXhi afXc; dsimp only [u]; ring
              linarith [hX1_cl]
            have h3 : 3 * s * T = 3 * X := by dsimp only [X]; ring
            have h2 : 2 * s * T = 2 * X := by dsimp only [X]; ring
            rw [h3, h2, show Pi = (23 / 20 : ℝ) from hPi1_eq, hsig_u]
            linarith [afTube_wall_Pi_hi (T := T) hu_b hW0 hXhi_u]
        · -- Face 3: Pi = Pilo
          exfalso
          exact hPilo_face tStar htStar (fun τ hτ => (hbefore τ hτ).2.2.1)
            hW0 hW1 hPi0_eq.symm hX0_cl hX1_cl
      · -- Face 2: W = 21/20
        exfalso
        have hdg := hdW.const_sub (21 / 20 : ℝ)
        refine not_hasDerivAt_pos_of_gt_on_Ico htStar.1
          (fun τ hτ => by have hb := (hbefore τ hτ).2.1; rw [show afW tStar = 21 / 20 from hW1_eq]; linarith)
          hdg ?_
        rw [show W = (21 / 20 : ℝ) from hW1_eq]
        linarith [hdWp_hi]
    · -- Face 1: W = 4/5
      exfalso
      have hdg := hdW.sub_const (4 / 5 : ℝ)
      refine not_hasDerivAt_pos_of_gt_on_Ico htStar.1
        (fun τ hτ => by have hb := (hbefore τ hτ).1; rw [show afW tStar = 4 / 5 from hW0_eq.symm]; linarith)
        hdg ?_
      rw [show W = (4 / 5 : ℝ) from hW0_eq.symm]
      linarith [hdWp_lo_star]

/-- Sub-interval A (`[31/4, 137/8]`): `afXlo t > 0`, `0 < afPi t < 23/20`, `4/5 < afW t < 21/20`. -/
private lemma afTube_on_subA :
    ∀ t ∈ Icc (31 / 4 : ℝ) (137 / 8 : ℝ),
      (4 / 5 : ℝ) < afW t ∧ afW t < (21 / 20 : ℝ) ∧
      0 < afPi t ∧ afPi t < (23 / 20 : ℝ) ∧
      afXlo t < (Real.sqrt (afW t))⁻¹ * afT t ∧
      (Real.sqrt (afW t))⁻¹ * afT t < afXhi t := by
  have hhand := seed_handoff_at_eleven_halves
  have heq0 := af_eq_seed_of_le (le_rfl : (31 / 4 : ℝ) ≤ (31 / 4 : ℝ))
  have hW0 := seedW_phase1_bounds
  have hX0 := seedX_at_thirty_one_fourths
  have hsig0 : afSigma (31 / 4 : ℝ) = (5 / 4 : ℝ) := by
    rw [afSigma_eq_seedSigma_of_le le_rfl]; exact hhand.1 (31 / 4 : ℝ) (by norm_num)
  have hXlo0 : afXlo (31 / 4 : ℝ) = (65 / 1000 : ℝ) := by
    unfold afXlo afXc; rw [hsig0]; norm_num
  have hXhi0 : afXhi (31 / 4 : ℝ) = (71 / 1000 : ℝ) := by
    unfold afXhi afXc; rw [hsig0]; norm_num
  have hXlo_pos_on_A : ∀ t ∈ Icc (31 / 4 : ℝ) (137 / 8 : ℝ), 0 < afXlo t := by
    intro t ht
    set u := afSigma t - (5 / 4 : ℝ)
    have hsig_eq := afSigma_eq_of_ge_one (by linarith [ht.1] : (1 : ℝ) ≤ t)
    have hu0 : 0 ≤ u := by
      dsimp only [u]; rw [hsig_eq]
      linarith [(afEta_bounds ((t - (31 / 4 : ℝ)) / (15 / 2 : ℝ))).1]
    have hu1 : u ≤ (81 / 400 : ℝ) := by
      dsimp only [u]; rw [hsig_eq]
      have harg : (t - (31 / 4 : ℝ)) / (15 / 2 : ℝ) ≤ (5 / 4 : ℝ) := by linarith [ht.2]
      have heta_le : afEta ((t - (31 / 4 : ℝ)) / (15 / 2 : ℝ)) ≤ (3 / 4 : ℝ) :=
        (afEta_monotone harg).trans afEta_five_fourths_bounds.2
      linarith
    set vA := (81 / 400 : ℝ) - u
    have hvA : 0 ≤ vA := by dsimp only [vA]; linarith
    have huvA : u + vA = (81 / 400 : ℝ) := by dsimp only [vA]; ring
    have hbern : afXlo t =
        (10400 / 6561 : ℝ) * vA ^ 2 + (51188 / 32805 : ℝ) * u * vA + (2501 / 164025 : ℝ) * u ^ 2 := by
      unfold afXlo afXc; dsimp only [u, vA]; ring
    rw [hbern]
    exact pos_bernstein_deg2 (by norm_num) (by norm_num) (by norm_num) hu0 hvA huvA (by norm_num)
  apply afTube_invariant_on_Icc (Pilo := fun _ => (0 : ℝ)) le_rfl continuous_const
    (fun _ _ => by norm_num)
  · rw [heq0.1, heq0.2.1, heq0.2.2, hXlo0, hXhi0]
    exact ⟨hW0.2, by linarith [(hW0.1 (31 / 4 : ℝ) (by norm_num)).2.1],
      by linarith [(hhand.2.2.2.2.2.1 (31 / 4 : ℝ) (by norm_num)).1],
      seedPi_lt_twenty_three_twentieths (by norm_num), hX0.1, hX0.2⟩
  · intro t ht hW_lo hW_hi hPi_lo hPi_hi hX_lo hX_hi
    have ht_ge : (31 / 4 : ℝ) ≤ t := le_of_lt ht.1
    obtain ⟨_, hX_b, hT_b, ha_b, _⟩ := afTube_basic_estimates ht_ge ⟨hW_lo, hW_hi⟩ ⟨hX_lo, hX_hi⟩
    have hq_b := afQS1Sq_ramp_decay_bounds.1 t ht_ge
    have hq_le : afQS1Sq t ≤ (12 / 5 : ℝ) := by
      have hexp1 : Real.exp (-(1 / 2 : ℝ) * (t - (31 / 4 : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      calc afQS1Sq t ≤ (12 / 5 : ℝ) * Real.exp (-(1 / 2 : ℝ) * (t - (31 / 4 : ℝ))) := hq_b.2
        _ ≤ (12 / 5 : ℝ) * 1 := mul_le_mul_of_nonneg_left hexp1 (by norm_num)
        _ = (12 / 5 : ℝ) := mul_one _
    set X := (Real.sqrt (afW t))⁻¹ * afT t
    have h6 : 6 * (Real.sqrt (afW t))⁻¹ * afT t = 6 * X := by ring
    rw [h6]
    have hT2 : (afT t) ^ 2 ≤ (1 / 100 : ℝ) := by
      have : |afT t| ≤ (1 / 10 : ℝ) := abs_le.mpr hT_b
      have hsq := pow_le_pow_left₀ (abs_nonneg (afT t)) this 2
      rw [sq_abs] at hsq; linarith
    have ha_pi : (-(11 / 100 : ℝ)) * (23 / 20 : ℝ) ≤ (2 * afSigma t - 3 + 6 * X) * afPi t := by
      have : (-(2 * afSigma t - 3 + 6 * X)) * afPi t ≤ (11 / 100 : ℝ) * (23 / 20 : ℝ) :=
        mul_le_mul (by linarith [ha_b.1]) hPi_hi hPi_lo (by norm_num)
      linarith
    have hbrk : -(2 / 10 : ℝ) ≤ (2 * afSigma t - 3 + 6 * X) * afPi t - 4 * (afT t) ^ 2 := by
      linarith
    have h1 : (-(1 / 4 : ℝ) * afPi t * ((2 * afSigma t - 3 + 6 * X) * afPi t - 4 * (afT t) ^ 2)) ≤
        (1 / 4 : ℝ) * (23 / 20 : ℝ) * (2 / 10 : ℝ) := by
      have : (-( (2 * afSigma t - 3 + 6 * X) * afPi t - 4 * (afT t) ^ 2)) * ((1 / 4 : ℝ) * afPi t) ≤
          (2 / 10 : ℝ) * ((1 / 4 : ℝ) * (23 / 20 : ℝ)) := by
        rcases le_or_gt (-((2 * afSigma t - 3 + 6 * X) * afPi t - 4 * (afT t) ^ 2)) 0 with hnp | hpos
        · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hnp (by linarith)) (by norm_num)
        · exact mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      linarith
    have h2 : (-(1 / 4 : ℝ) * afPi t * ((2 * afSigma t - 3 + 6 * X) * afPi t - 4 * (afT t) ^ 2)) *
        afQS1Sq t ≤ ((1 / 4 : ℝ) * (23 / 20 : ℝ) * (2 / 10 : ℝ)) * (12 / 5 : ℝ) := by
      rcases le_or_gt (-(1 / 4 : ℝ) * afPi t * ((2 * afSigma t - 3 + 6 * X) * afPi t - 4 * (afT t) ^ 2)) 0 with hnp | hpos
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hnp (le_of_lt hq_b.1)) (by norm_num)
      · exact mul_le_mul h1 hq_le (le_of_lt hq_b.1) (by norm_num)
    linarith
  · intro tStar htStar hbefore hW0 hW1 hPi0_eq hX0_cl hX1_cl
    have ht_ge : (31 / 4 : ℝ) ≤ tStar := le_of_lt htStar.1
    obtain ⟨_, hX_b, hT_b, _, hR_ge⟩ := afTube_basic_estimates ht_ge ⟨hW0, hW1⟩ ⟨hX0_cl, hX1_cl⟩
    have hK1 : AfK1 tStar (afY tStar) := by
      unfold AfK1
      change (1 / 2 : ℝ) ≤ afW tStar ∧ afW tStar ≤ 8 ∧
        (-21 : ℝ) ≤ afPi tStar ∧ afPi tStar ≤ 3 ∧
        (-1 / 2 : ℝ) ≤ afT tStar ∧ afT tStar ≤ 11 / 10 ∧
        (1 / 100 : ℝ) ≤ seedDiscRRaw (afSigma tStar) ((Real.sqrt (afW tStar))⁻¹) (afT tStar)
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith [hT_b.1],
        by linarith [hT_b.2], hR_ge⟩
    have hdY := hasDerivAt_afY tStar
    rw [afVecField_eq_raw_of_AfK1 hK1] at hdY
    have hdPi : HasDerivAt afPi
        ((2 * afSigma tStar - 3 + 3 * (Real.sqrt (afW tStar))⁻¹ * afT tStar) * afPi tStar +
          2 * (Real.sqrt (afW tStar))⁻¹ * afT tStar - 2 * (afT tStar) ^ 2) tStar := by
      unfold afW afPi afT
      simpa only [afRawFWith, vec3Mk_apply_one] using hasDerivAt_vec3_apply hdY 1
    refine not_hasDerivAt_pos_of_gt_on_Ico htStar.1
      (fun τ hτ => by rw [hPi0_eq]; exact hbefore τ hτ) hdPi ?_
    rw [hPi0_eq]
    set X := (Real.sqrt (afW tStar))⁻¹ * afT tStar
    have hX_pos : 0 < X := lt_of_lt_of_le (hXlo_pos_on_A tStar ⟨le_of_lt htStar.1, htStar.2⟩) hX0_cl
    have hT2_id : (afT tStar) ^ 2 = afW tStar * X ^ 2 := by
      dsimp only [X]
      rw [mul_pow, inv_pow, Real.sq_sqrt (by linarith), ← mul_assoc,
        mul_inv_cancel₀ (by linarith), one_mul]
    have h2 : 2 * (Real.sqrt (afW tStar))⁻¹ * afT tStar = 2 * X := by dsimp only [X]; ring
    rw [h2, hT2_id]
    have hWX_lt1 : afW tStar * X < 1 := by
      calc afW tStar * X ≤ (21 / 20 : ℝ) * (71 / 1000 : ℝ) :=
            mul_le_mul hW1 hX_b.2 (le_of_lt hX_pos) (by norm_num)
        _ < 1 := by norm_num
    have hid : (2 * afSigma tStar - 3 + 3 * (Real.sqrt (afW tStar))⁻¹ * afT tStar) * 0 +
        2 * X - 2 * (afW tStar * X ^ 2) = 2 * X * (1 - afW tStar * X) := by ring
    rw [hid]
    exact mul_pos (by linarith) (by linarith)

/-- Pointwise estimates specific to `[137/8, ∞)`: `u ∈ [27/160, 27/100]`,
`2 σ - 3 + 3 X ≤ -1/500`, `|X| ≤ 101/5000`, and `Π'(-20) > 0`. -/
private lemma afTube_subB_estimates {t W T : ℝ}
    (ht : (137 / 8 : ℝ) ≤ t)
    (hW : (4 / 5 : ℝ) ≤ W ∧ W ≤ (21 / 20 : ℝ))
    (hX : afXlo t ≤ (Real.sqrt W)⁻¹ * T ∧ (Real.sqrt W)⁻¹ * T ≤ afXhi t) :
    let X := (Real.sqrt W)⁻¹ * T
    2 * afSigma t - 3 + 3 * X ≤ -(1 / 500 : ℝ) ∧
    |X| ≤ (101 / 5000 : ℝ) ∧
    -(1 / 20 : ℝ) < 2 * X - 2 * T ^ 2 ∧
    0 < (2 * afSigma t - 3 + 3 * X) * (-20 : ℝ) + 2 * X - 2 * T ^ 2 := by
  dsimp only
  set u := afSigma t - (5 / 4 : ℝ)
  set uB := u - (27 / 160 : ℝ)
  set v := (27 / 100 : ℝ) - u
  set X := (Real.sqrt W)⁻¹ * T
  have hsig_eq := afSigma_eq_of_ge_one (by linarith : (1 : ℝ) ≤ t)
  have hu_lo : (27 / 160 : ℝ) ≤ u := by
    dsimp only [u]; rw [hsig_eq]
    have harg : (5 / 4 : ℝ) ≤ (t - (31 / 4 : ℝ)) / (15 / 2 : ℝ) := by linarith
    have heta_ge : (5 / 8 : ℝ) ≤ afEta ((t - (31 / 4 : ℝ)) / (15 / 2 : ℝ)) :=
      afEta_five_fourths_bounds.1.trans (afEta_monotone harg)
    linarith
  have hu_hi : u ≤ (27 / 100 : ℝ) := by
    dsimp only [u]; rw [hsig_eq]
    linarith [(afEta_bounds ((t - (31 / 4 : ℝ)) / (15 / 2 : ℝ))).2]
  have huB : 0 ≤ uB := by dsimp only [uB]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hsum : uB + v = (81 / 800 : ℝ) := by dsimp only [uB, v]; ring
  have hsig_u : afSigma t = (5 / 4 : ℝ) + u := by dsimp only [u]; ring
  have hXlo_def : afXlo t = (65 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2 := by
    unfold afXlo afXc; dsimp only [u]; ring
  have hXhi_def : afXhi t = (71 / 1000 : ℝ) - (326 / 1000 : ℝ) * u + (40 / 1000 : ℝ) * u ^ 2 := by
    unfold afXhi afXc; dsimp only [u]; ring
  have h1_neg : 2 * afSigma t - 3 + 3 * X ≤ -(1 / 500 : ℝ) := by
    have hb : -(1 / 500 : ℝ) - (2 * ((5 / 4 : ℝ) + u) - 3 + 3 * afXhi t) =
        (23279 / 2187 : ℝ) * v ^ 2 + (23608 / 2187 : ℝ) * uB * v + (1664 / 54675 : ℝ) * uB ^ 2 := by
      rw [hXhi_def]; ring
    have hp : 0 < (23279 / 2187 : ℝ) * v ^ 2 + (23608 / 2187 : ℝ) * uB * v +
        (1664 / 54675 : ℝ) * uB ^ 2 :=
      pos_bernstein_deg2 (by norm_num) (by norm_num) (by norm_num) huB hv hsum (by norm_num)
    rw [hsig_u]; linarith [hX.2, hb, hp]
  have hX_abs : |X| ≤ (101 / 5000 : ℝ) := by
    have hb1 : afXlo t + (101 / 5000 : ℝ) =
        (6683 / 2187 : ℝ) * v ^ 2 + (6616 / 2187 : ℝ) * uB * v + (512 / 54675 : ℝ) * uB ^ 2 := by
      rw [hXlo_def]; ring
    have hb2 : (101 / 5000 : ℝ) - afXhi t =
        (1967 / 6561 : ℝ) * v ^ 2 + (24184 / 6561 : ℝ) * uB * v + (548864 / 164025 : ℝ) * uB ^ 2 := by
      rw [hXhi_def]; ring
    have hp1 : 0 < (6683 / 2187 : ℝ) * v ^ 2 + (6616 / 2187 : ℝ) * uB * v +
        (512 / 54675 : ℝ) * uB ^ 2 :=
      pos_bernstein_deg2 (by norm_num) (by norm_num) (by norm_num) huB hv hsum (by norm_num)
    have hp2 : 0 < (1967 / 6561 : ℝ) * v ^ 2 + (24184 / 6561 : ℝ) * uB * v +
        (548864 / 164025 : ℝ) * uB ^ 2 :=
      pos_bernstein_deg2 (by norm_num) (by norm_num) (by norm_num) huB hv hsum (by norm_num)
    exact abs_le.mpr ⟨by linarith [hX.1, hb1, hp1], by linarith [hX.2, hb2, hp2]⟩
  have hW_pos : 0 < W := by linarith [hW.1]
  have hT2_id : T ^ 2 = W * X ^ 2 := by
    dsimp only [X]
    rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hW_pos), ← mul_assoc,
      mul_inv_cancel₀ (ne_of_gt hW_pos), one_mul]
  have hX2 : X ^ 2 ≤ (101 / 5000 : ℝ) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg X) hX_abs 2
  have hT2_le : T ^ 2 ≤ (21 / 20 : ℝ) * (22 / 1000 : ℝ) ^ 2 := by
    rw [hT2_id]
    calc W * X ^ 2 ≤ (21 / 20 : ℝ) * (101 / 5000 : ℝ) ^ 2 :=
          mul_le_mul hW.2 hX2 (sq_nonneg X) (by norm_num)
      _ ≤ (21 / 20 : ℝ) * (22 / 1000 : ℝ) ^ 2 := by norm_num
  have hrhs_lo : -(1 / 20 : ℝ) < 2 * X - 2 * T ^ 2 := by
    have hX_ge := (abs_le.mp hX_abs).1
    linarith
  have hpip20 : 0 < (2 * afSigma t - 3 + 3 * X) * (-20 : ℝ) + 2 * X - 2 * T ^ 2 := by
    have hb : ((2 * ((5 / 4 : ℝ) + u) - 3 + 3 * afXhi t) * (-20 : ℝ) + 2 * afXlo t -
        2 * (21 / 20 : ℝ) * (22 / 1000 : ℝ) ^ 2) =
        (179491438 / 820125 : ℝ) * v ^ 2 + (181795376 / 820125 : ℝ) * uB * v +
          (401248 / 820125 : ℝ) * uB ^ 2 := by
      rw [hXhi_def, hXlo_def]; ring
    have hp : 0 < (179491438 / 820125 : ℝ) * v ^ 2 + (181795376 / 820125 : ℝ) * uB * v +
        (401248 / 820125 : ℝ) * uB ^ 2 :=
      pos_bernstein_deg2 (by norm_num) (by norm_num) (by norm_num) huB hv hsum (by norm_num)
    rw [hsig_u]; linarith [hX.1, hX.2, hT2_le, hb, hp]
  exact ⟨h1_neg, hX_abs, hrhs_lo, hpip20⟩

/-- Sub-interval B1 (`[137/8, 91/4]`): `-1 < afPi t < 23/20`, `4/5 < afW t < 21/20`. -/
private lemma afTube_on_subB1 :
    ∀ t ∈ Icc (137 / 8 : ℝ) (91 / 4 : ℝ),
      (4 / 5 : ℝ) < afW t ∧ afW t < (21 / 20 : ℝ) ∧
      (-1 : ℝ) < afPi t ∧ afPi t < (23 / 20 : ℝ) ∧
      afXlo t < (Real.sqrt (afW t))⁻¹ * afT t ∧
      (Real.sqrt (afW t))⁻¹ * afT t < afXhi t := by
  have hA := afTube_on_subA (137 / 8 : ℝ) (by norm_num)
  set Pilo : ℝ → ℝ := fun s => -(1 / 10 : ℝ) - (1 / 10 : ℝ) * (s - (137 / 8 : ℝ))
  have hall : ∀ t ∈ Icc (137 / 8 : ℝ) (91 / 4 : ℝ),
      (4 / 5 : ℝ) < afW t ∧ afW t < (21 / 20 : ℝ) ∧
      Pilo t < afPi t ∧ afPi t < (23 / 20 : ℝ) ∧
      afXlo t < (Real.sqrt (afW t))⁻¹ * afT t ∧
      (Real.sqrt (afW t))⁻¹ * afT t < afXhi t := by
    apply afTube_invariant_on_Icc (Pilo := Pilo) (by norm_num)
      (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const)))
      (fun s hs => by dsimp only [Pilo]; linarith [hs.2])
    · exact ⟨hA.1, hA.2.1, by dsimp only [Pilo]; linarith [hA.2.2.1], hA.2.2.2.1,
        hA.2.2.2.2.1, hA.2.2.2.2.2⟩
    · intro t ht hW_lo hW_hi hPi_lo hPi_hi hX_lo hX_hi
      have ht_ge : (137 / 8 : ℝ) ≤ t := le_of_lt ht.1
      obtain ⟨_, _, hT_b, ha_b, _⟩ :=
        afTube_basic_estimates (by linarith : (31 / 4 : ℝ) ≤ t) ⟨hW_lo, hW_hi⟩ ⟨hX_lo, hX_hi⟩
      have hq_pos := (afQS1Sq_ramp_decay_bounds.1 t (by linarith)).1
      have hq_le := afQS1Sq_ramp_decay_bounds.2.1 t ht_ge
      have hPi_abs : |afPi t| ≤ (23 / 20 : ℝ) := by
        have hPilo_ge1 : (-1 : ℝ) ≤ Pilo t := by dsimp only [Pilo]; linarith [ht.2]
        exact abs_le.mpr ⟨by linarith, hPi_hi⟩
      have hPi2 : (afPi t) ^ 2 ≤ (23 / 20 : ℝ) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (afPi t)) hPi_abs 2
      have hT2 : (afT t) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
        have : |afT t| ≤ (1 / 10 : ℝ) := abs_le.mpr hT_b
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (afT t)) this 2
      set X := (Real.sqrt (afW t))⁻¹ * afT t
      have h6 : 6 * (Real.sqrt (afW t))⁻¹ * afT t = 6 * X := by dsimp only [X]; ring
      rw [h6]
      have hquad_abs : |((2 * afSigma t - 3 + 6 * X) * (afPi t) ^ 2 - 4 * (afT t) ^ 2 * afPi t)| ≤ 1 := by
        have h1 : |(2 * afSigma t - 3 + 6 * X) * (afPi t) ^ 2| ≤ (11 / 100 : ℝ) * (23 / 20 : ℝ) ^ 2 := by
          rw [abs_mul, abs_sq]
          exact mul_le_mul (abs_le.mpr ⟨ha_b.1, by linarith [ha_b.2]⟩) hPi2 (sq_nonneg _) (by norm_num)
        have h2 : |4 * (afT t) ^ 2 * afPi t| ≤ 4 * (1 / 10 : ℝ) ^ 2 * (23 / 20 : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_sq]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hT2 (by norm_num)) hPi_abs (abs_nonneg _) (by norm_num)
        have h3 := abs_sub ((2 * afSigma t - 3 + 6 * X) * (afPi t) ^ 2) (4 * (afT t) ^ 2 * afPi t)
        linarith
      have hid_q : (1 / 4 : ℝ) * afQS1Sq t * afPi t * ((2 * afSigma t - 3 + 6 * X) * afPi t - 4 * (afT t) ^ 2) =
          (1 / 4 : ℝ) * afQS1Sq t * ((2 * afSigma t - 3 + 6 * X) * (afPi t) ^ 2 - 4 * (afT t) ^ 2 * afPi t) := by
        ring
      rw [hid_q]
      have habs_tot : |(1 / 4 : ℝ) * afQS1Sq t *
          ((2 * afSigma t - 3 + 6 * X) * (afPi t) ^ 2 - 4 * (afT t) ^ 2 * afPi t)| ≤
          (1 / 4 : ℝ) * (1 / 20 : ℝ) * 1 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos hq_pos]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hq_le (by norm_num)) hquad_abs (abs_nonneg _) (by norm_num)
      linarith [(abs_le.mp habs_tot).1]
    · intro tStar htStar hbefore hW0 hW1 hPi0_eq hX0_cl hX1_cl
      have ht_ge : (137 / 8 : ℝ) ≤ tStar := le_of_lt htStar.1
      obtain ⟨_, _, hT_b, _, hR_ge⟩ :=
        afTube_basic_estimates (by linarith : (31 / 4 : ℝ) ≤ tStar) ⟨hW0, hW1⟩ ⟨hX0_cl, hX1_cl⟩
      obtain ⟨h3X_neg, _, hrhs_lo, _⟩ :=
        afTube_subB_estimates ht_ge ⟨hW0, hW1⟩ ⟨hX0_cl, hX1_cl⟩
      have hPilo_val : afPi tStar = -(1 / 10 : ℝ) - (1 / 10 : ℝ) * (tStar - (137 / 8 : ℝ)) :=
        hPi0_eq
      have hK1 : AfK1 tStar (afY tStar) := by
        unfold AfK1
        change (1 / 2 : ℝ) ≤ afW tStar ∧ afW tStar ≤ 8 ∧
          (-21 : ℝ) ≤ afPi tStar ∧ afPi tStar ≤ 3 ∧
          (-1 / 2 : ℝ) ≤ afT tStar ∧ afT tStar ≤ 11 / 10 ∧
          (1 / 100 : ℝ) ≤ seedDiscRRaw (afSigma tStar) ((Real.sqrt (afW tStar))⁻¹) (afT tStar)
        exact ⟨by linarith, by linarith, by linarith [hPilo_val, htStar.2],
          by linarith [hPilo_val, htStar.1], by linarith [hT_b.1],
          by linarith [hT_b.2], hR_ge⟩
      have hdY := hasDerivAt_afY tStar
      rw [afVecField_eq_raw_of_AfK1 hK1] at hdY
      have hdPi : HasDerivAt afPi
          ((2 * afSigma tStar - 3 + 3 * (Real.sqrt (afW tStar))⁻¹ * afT tStar) * afPi tStar +
            2 * (Real.sqrt (afW tStar))⁻¹ * afT tStar - 2 * (afT tStar) ^ 2) tStar := by
        unfold afW afPi afT
        simpa only [afRawFWith, vec3Mk_apply_one] using hasDerivAt_vec3_apply hdY 1
      have hdPilo : HasDerivAt Pilo (-(1 / 10 : ℝ)) tStar := by
        have h1 := (((hasDerivAt_id tStar).sub_const (137 / 8 : ℝ)).const_mul (1 / 10 : ℝ)).const_sub
          (-(1 / 10 : ℝ))
        exact h1.congr_deriv (by ring)
      have hdg := hdPi.sub hdPilo
      refine not_hasDerivAt_pos_of_gt_on_Ico htStar.1
        (fun τ hτ => by
          dsimp only [Pi.sub_apply]
          have hb := hbefore τ hτ
          linarith [hPi0_eq, htStar.1, hτ.2]) hdg ?_
      have hPi_neg : afPi tStar < 0 := by rw [hPi0_eq]; dsimp only [Pilo]; linarith [htStar.1]
      set X := (Real.sqrt (afW tStar))⁻¹ * afT tStar
      have h3 : 3 * (Real.sqrt (afW tStar))⁻¹ * afT tStar = 3 * X := by dsimp only [X]; ring
      have h2 : 2 * (Real.sqrt (afW tStar))⁻¹ * afT tStar = 2 * X := by dsimp only [X]; ring
      rw [h3, h2]
      have hprod_pos : 0 < (2 * afSigma tStar - 3 + 3 * X) * afPi tStar :=
        mul_pos_of_neg_of_neg (by linarith) hPi_neg
      linarith
  intro t ht
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall t ht
  have hPilo_gt : (-1 : ℝ) < Pilo t := by dsimp only [Pilo]; linarith [ht.2]
  exact ⟨h1, h2, lt_trans hPilo_gt h3, h4, h5, h6⟩

/-- Sub-interval B2 (`[91/4, ∞)`): `-20 < afPi t < 23/20`, `4/5 < afW t < 21/20`. -/
private lemma afTube_on_subB2 :
    ∀ t : ℝ, (91 / 4 : ℝ) ≤ t →
      (4 / 5 : ℝ) < afW t ∧ afW t < (21 / 20 : ℝ) ∧
      (-20 : ℝ) < afPi t ∧ afPi t < (23 / 20 : ℝ) ∧
      afXlo t < (Real.sqrt (afW t))⁻¹ * afT t ∧
      (Real.sqrt (afW t))⁻¹ * afT t < afXhi t := by
  have hB1 := afTube_on_subB1 (91 / 4 : ℝ) (by norm_num)
  intro t ht
  refine afTube_invariant_on_Icc (t0 := (91 / 4 : ℝ)) (t1 := t) (Pilo := fun _ => (-20 : ℝ))
    (by norm_num) continuous_const (fun _ _ => le_rfl)
    ⟨hB1.1, hB1.2.1, by linarith [hB1.2.2.1], hB1.2.2.2.1, hB1.2.2.2.2.1, hB1.2.2.2.2.2⟩
    ?_ ?_ t ⟨ht, le_rfl⟩
  · intro s hs hW_lo hW_hi hPi_lo hPi_hi hX_lo hX_hi
    have hs_ge : (91 / 4 : ℝ) ≤ s := le_of_lt hs.1
    obtain ⟨_, _, hT_b, ha_b, _⟩ :=
      afTube_basic_estimates (by linarith : (31 / 4 : ℝ) ≤ s) ⟨hW_lo, hW_hi⟩ ⟨hX_lo, hX_hi⟩
    have hq_pos := (afQS1Sq_ramp_decay_bounds.1 s (by linarith)).1
    have hq_le := afQS1Sq_ramp_decay_bounds.2.2 s hs_ge
    have hPi_abs : |afPi s| ≤ 20 := abs_le.mpr ⟨hPi_lo, by linarith⟩
    have hPi2 : (afPi s) ^ 2 ≤ 400 := by
      have := pow_le_pow_left₀ (abs_nonneg (afPi s)) hPi_abs 2
      rw [sq_abs] at this; linarith
    have hT2 : (afT s) ^ 2 ≤ (1 / 100 : ℝ) := by
      have : |afT s| ≤ (1 / 10 : ℝ) := abs_le.mpr hT_b
      have hsq := pow_le_pow_left₀ (abs_nonneg (afT s)) this 2
      rw [sq_abs] at hsq; linarith
    set X := (Real.sqrt (afW s))⁻¹ * afT s
    have h6 : 6 * (Real.sqrt (afW s))⁻¹ * afT s = 6 * X := by dsimp only [X]; ring
    rw [h6]
    have hquad_abs : |((2 * afSigma s - 3 + 6 * X) * (afPi s) ^ 2 - 4 * (afT s) ^ 2 * afPi s)| ≤ 45 := by
      have h1 : |(2 * afSigma s - 3 + 6 * X) * (afPi s) ^ 2| ≤ (11 / 100 : ℝ) * 400 := by
        rw [abs_mul, abs_sq]
        exact mul_le_mul (abs_le.mpr ⟨ha_b.1, by linarith [ha_b.2]⟩) hPi2 (sq_nonneg _) (by norm_num)
      have h2 : |4 * (afT s) ^ 2 * afPi s| ≤ 4 * (1 / 100 : ℝ) * 20 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_sq]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hT2 (by norm_num)) hPi_abs (abs_nonneg _) (by norm_num)
      have h3 := abs_sub ((2 * afSigma s - 3 + 6 * X) * (afPi s) ^ 2) (4 * (afT s) ^ 2 * afPi s)
      linarith
    have hid_q : (1 / 4 : ℝ) * afQS1Sq s * afPi s * ((2 * afSigma s - 3 + 6 * X) * afPi s - 4 * (afT s) ^ 2) =
        (1 / 4 : ℝ) * afQS1Sq s * ((2 * afSigma s - 3 + 6 * X) * (afPi s) ^ 2 - 4 * (afT s) ^ 2 * afPi s) := by
      ring
    rw [hid_q]
    have habs_tot : |(1 / 4 : ℝ) * afQS1Sq s *
        ((2 * afSigma s - 3 + 6 * X) * (afPi s) ^ 2 - 4 * (afT s) ^ 2 * afPi s)| ≤
        (1 / 4 : ℝ) * (1 / 200 : ℝ) * 45 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_of_pos hq_pos]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hq_le (by norm_num)) hquad_abs (abs_nonneg _) (by norm_num)
    linarith [(abs_le.mp habs_tot).1]
  · intro tStar htStar hbefore hW0 hW1 hPi0_eq hX0_cl hX1_cl
    have ht_ge : (137 / 8 : ℝ) ≤ tStar := by linarith [htStar.1]
    obtain ⟨_, _, hT_b, _, hR_ge⟩ :=
      afTube_basic_estimates (by linarith : (31 / 4 : ℝ) ≤ tStar) ⟨hW0, hW1⟩ ⟨hX0_cl, hX1_cl⟩
    obtain ⟨_, _, _, hpip20⟩ := afTube_subB_estimates ht_ge ⟨hW0, hW1⟩ ⟨hX0_cl, hX1_cl⟩
    have hK1 : AfK1 tStar (afY tStar) := by
      unfold AfK1
      change (1 / 2 : ℝ) ≤ afW tStar ∧ afW tStar ≤ 8 ∧
        (-21 : ℝ) ≤ afPi tStar ∧ afPi tStar ≤ 3 ∧
        (-1 / 2 : ℝ) ≤ afT tStar ∧ afT tStar ≤ 11 / 10 ∧
        (1 / 100 : ℝ) ≤ seedDiscRRaw (afSigma tStar) ((Real.sqrt (afW tStar))⁻¹) (afT tStar)
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith [hT_b.1],
        by linarith [hT_b.2], hR_ge⟩
    have hdY := hasDerivAt_afY tStar
    rw [afVecField_eq_raw_of_AfK1 hK1] at hdY
    have hdPi : HasDerivAt afPi
        ((2 * afSigma tStar - 3 + 3 * (Real.sqrt (afW tStar))⁻¹ * afT tStar) * afPi tStar +
          2 * (Real.sqrt (afW tStar))⁻¹ * afT tStar - 2 * (afT tStar) ^ 2) tStar := by
      unfold afW afPi afT
      simpa only [afRawFWith, vec3Mk_apply_one] using hasDerivAt_vec3_apply hdY 1
    have hdg := hdPi.sub_const (-20 : ℝ)
    refine not_hasDerivAt_pos_of_gt_on_Ico htStar.1
      (fun τ hτ => by have hb := hbefore τ hτ; rw [hPi0_eq]; linarith) hdg ?_
    rw [hPi0_eq]
    set X := (Real.sqrt (afW tStar))⁻¹ * afT tStar
    have h3 : 3 * (Real.sqrt (afW tStar))⁻¹ * afT tStar = 3 * X := by dsimp only [X]; ring
    have h2 : 2 * (Real.sqrt (afW tStar))⁻¹ * afT tStar = 2 * X := by dsimp only [X]; ring
    rw [h3, h2]
    exact hpip20

/-- Unified moving-tube enclosure for all `t ≥ 31/4`. -/
private lemma afTube_all_of_ge {t : ℝ} (ht : (31 / 4 : ℝ) ≤ t) :
    (4 / 5 : ℝ) < afW t ∧ afW t < (21 / 20 : ℝ) ∧
    (-20 : ℝ) < afPi t ∧ afPi t < (23 / 20 : ℝ) ∧
    afXlo t < (Real.sqrt (afW t))⁻¹ * afT t ∧
    (Real.sqrt (afW t))⁻¹ * afT t < afXhi t := by
  rcases le_or_gt t (137 / 8 : ℝ) with h1 | h1
  · obtain ⟨w0, w1, p0, p1, x0, x1⟩ := afTube_on_subA t ⟨ht, h1⟩
    exact ⟨w0, w1, by linarith, p1, x0, x1⟩
  · rcases le_or_gt t (91 / 4 : ℝ) with h2 | h2
    · obtain ⟨w0, w1, p0, p1, x0, x1⟩ := afTube_on_subB1 t ⟨le_of_lt h1, h2⟩
      exact ⟨w0, w1, by linarith, p1, x0, x1⟩
    · exact afTube_on_subB2 t (le_of_lt h2)

/-- Every point `t ∈ ℝ` along `afY` lies in the uncutoff region `AfK1`. -/
private lemma afK1_all (t : ℝ) : AfK1 t (afY t) := by
  rcases le_or_gt t (31 / 4 : ℝ) with hle | hgt
  · unfold AfK1
    change (1 / 2 : ℝ) ≤ afW t ∧ afW t ≤ 8 ∧
      (-21 : ℝ) ≤ afPi t ∧ afPi t ≤ 3 ∧
      (-1 / 2 : ℝ) ≤ afT t ∧ afT t ≤ 11 / 10 ∧
      (1 / 100 : ℝ) ≤ seedDiscRRaw (afSigma t) ((Real.sqrt (afW t))⁻¹) (afT t)
    obtain ⟨hw, hpi, hT⟩ := af_eq_seed_of_le hle
    rw [hw, hpi, hT, afSigma_eq_seedSigma_of_le hle]
    exact ⟨(seedW_bounds t).1, (seedW_bounds t).2,
      by linarith [(seedPi_bounds t).1], (seedPi_bounds t).2,
      by linarith [(seedT_bounds t).1], (seedT_bounds t).2,
      seed_handoff_at_eleven_halves.2.2.2.2.2.2 t⟩
  · obtain ⟨w0, w1, p0, p1, x0, x1⟩ := afTube_all_of_ge (le_of_lt hgt)
    obtain ⟨_, _, hT_b, _, hR_ge⟩ :=
      afTube_basic_estimates (le_of_lt hgt) ⟨le_of_lt w0, le_of_lt w1⟩ ⟨le_of_lt x0, le_of_lt x1⟩
    unfold AfK1
    change (1 / 2 : ℝ) ≤ afW t ∧ afW t ≤ 8 ∧
      (-21 : ℝ) ≤ afPi t ∧ afPi t ≤ 3 ∧
      (-1 / 2 : ℝ) ≤ afT t ∧ afT t ≤ 11 / 10 ∧
      (1 / 100 : ℝ) ≤ seedDiscRRaw (afSigma t) ((Real.sqrt (afW t))⁻¹) (afT t)
    exact ⟨by linarith, by linarith, by linarith, by linarith,
      by linarith [hT_b.1], by linarith [hT_b.2], hR_ge⟩

/-- Exact discriminant square root `ρ_af(t) = √(R(σ_af(t), W_af(t)^{-1/2}, T_af(t)))`. -/
def afRho (t : ℝ) : ℝ :=
  Real.sqrt (seedDiscRRaw (afSigma t) ((Real.sqrt (afW t))⁻¹) (afT t))

lemma contDiff_afW : ContDiff ℝ (⊤ : ℕ∞) afW :=
  contDiff_vec3_apply contDiff_afY 0

lemma contDiff_afPi : ContDiff ℝ (⊤ : ℕ∞) afPi :=
  contDiff_vec3_apply contDiff_afY 1

lemma contDiff_afT : ContDiff ℝ (⊤ : ℕ∞) afT :=
  contDiff_vec3_apply contDiff_afY 2

lemma afW_bounds (t : ℝ) : (1 / 2 : ℝ) ≤ afW t ∧ afW t ≤ 8 :=
  ⟨(afK1_all t).1, (afK1_all t).2.1⟩

lemma afPi_bounds (t : ℝ) : (-21 : ℝ) ≤ afPi t ∧ afPi t ≤ 3 :=
  ⟨(afK1_all t).2.2.1, (afK1_all t).2.2.2.1⟩

lemma afT_bounds (t : ℝ) : (-1 / 2 : ℝ) ≤ afT t ∧ afT t ≤ 11 / 10 :=
  ⟨(afK1_all t).2.2.2.2.1, (afK1_all t).2.2.2.2.2.1⟩

private lemma afDiscR_ge_one_hundredth (t : ℝ) :
    (1 / 100 : ℝ) ≤ seedDiscRRaw (afSigma t) ((Real.sqrt (afW t))⁻¹) (afT t) :=
  (afK1_all t).2.2.2.2.2.2

lemma afRho_sq (t : ℝ) :
    (afRho t) ^ 2 = seedDiscRRaw (afSigma t) ((Real.sqrt (afW t))⁻¹) (afT t) :=
  Real.sq_sqrt (le_trans (by norm_num) (afDiscR_ge_one_hundredth t))

lemma afRho_bounds (t : ℝ) : (1 / 10 : ℝ) ≤ afRho t ∧ afRho t ≤ 2 := by
  constructor
  · unfold afRho
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    exact Real.sqrt_le_sqrt (by have := afDiscR_ge_one_hundredth t; norm_num; linarith)
  · unfold afRho
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    unfold seedDiscRRaw
    have hT := afT_bounds t
    have hW := afW_bounds t
    have hs_pos : 0 < (Real.sqrt (afW t))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) hW.1))
    have hs_le : (Real.sqrt (afW t))⁻¹ ≤ 2 := by
      have hsq : (1 / 2 : ℝ) ≤ Real.sqrt (afW t) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_le_sqrt (by linarith [hW.1])
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; exact hsq
    have hsig_nn := (afSigma_bounds t).1
    have hsT_lo : -1 ≤ (Real.sqrt (afW t))⁻¹ * afT t := by nlinarith [hT.1]
    have hT2 : (afT t) ^ 2 ≤ (121 / 100 : ℝ) := by
      have : |afT t| ≤ (11 / 10 : ℝ) := abs_le.mpr ⟨by linarith [hT.1], hT.2⟩
      have hsq := pow_le_pow_left₀ (abs_nonneg (afT t)) this 2
      rw [sq_abs] at hsq; linarith
    linarith

lemma contDiff_afRho : ContDiff ℝ (⊤ : ℕ∞) afRho := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (Real.sqrt (afW t))⁻¹) := by
    have hsqrt : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.sqrt (afW t)) := by
      rw [contDiff_iff_contDiffAt]
      intro t
      exact contDiff_afW.contDiffAt.sqrt
        (ne_of_gt (lt_of_lt_of_le (by norm_num) (afW_bounds t).1))
    rw [contDiff_iff_contDiffAt]
    intro t
    exact hsqrt.contDiffAt.inv
      (ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (afW_bounds t).1)))
  have hR : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ => seedDiscRRaw (afSigma t) ((Real.sqrt (afW t))⁻¹) (afT t)) := by
    unfold seedDiscRRaw
    exact (contDiff_afT.pow 2).add
      (contDiff_const.mul ((contDiff_const.sub contDiff_afSigma).sub
        ((contDiff_const.mul hs).mul contDiff_afT)))
  unfold afRho
  rw [contDiff_iff_contDiffAt]
  intro t
  exact hR.contDiffAt.sqrt
    (ne_of_gt (lt_of_lt_of_le (by norm_num) (afDiscR_ge_one_hundredth t)))

lemma af_eq_kasner_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    afSigma t = 0 ∧ afS1 t = -3 ∧
    afW t = 1 ∧ afPi t = 4 / 3 ∧ afT t = 1 ∧ afRho t = 1 / 2 := by
  have hle : t ≤ (31 / 4 : ℝ) := by linarith
  obtain ⟨hw, hpi, hT⟩ := af_eq_seed_of_le hle
  obtain ⟨hsig0, hs10, hw0, hpi0, hT0, _⟩ := seed_eq_kasner_of_nonpos ht
  have hsig : afSigma t = 0 := by rw [afSigma_eq_seedSigma_of_le hle, hsig0]
  have hs1 : afS1 t = -3 := by rw [(afS1_eq_seedS1_of_le hle).1, hs10]
  have hw' : afW t = 1 := by rw [hw, hw0]
  have hpi' : afPi t = 4 / 3 := by rw [hpi, hpi0]
  have hT' : afT t = 1 := by rw [hT, hT0]
  have hrho : afRho t = 1 / 2 := by
    unfold afRho seedDiscRRaw
    rw [hsig, hw', hT', Real.sqrt_one, inv_one]
    have : (1 : ℝ) ^ 2 + 1 / 2 * (3 / 2 - 0 - 3 * 1 * 1) = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  exact ⟨hsig, hs1, hw', hpi', hT', hrho⟩

lemma hasDerivAt_afW (t : ℝ) :
    HasDerivAt afW
      ((1 - afW t) + (1 / 4 : ℝ) * afQS1Sq t * afPi t *
        ((2 * afSigma t - 3 + 6 * (Real.sqrt (afW t))⁻¹ * afT t) * afPi t -
          4 * (afT t) ^ 2)) t := by
  unfold afW afPi afT
  have hd := hasDerivAt_afY t
  rw [afVecField_eq_raw_of_AfK1 (afK1_all t)] at hd
  simpa only [afRawFWith, vec3Mk_apply_zero] using hasDerivAt_vec3_apply hd 0

lemma hasDerivAt_afPi (t : ℝ) :
    HasDerivAt afPi
      ((2 * afSigma t - 3 + 3 * (Real.sqrt (afW t))⁻¹ * afT t) * afPi t +
        2 * (Real.sqrt (afW t))⁻¹ * afT t - 2 * (afT t) ^ 2) t := by
  unfold afW afPi afT
  have hd := hasDerivAt_afY t
  rw [afVecField_eq_raw_of_AfK1 (afK1_all t)] at hd
  simpa only [afRawFWith, vec3Mk_apply_one] using hasDerivAt_vec3_apply hd 1

lemma hasDerivAt_afT (t : ℝ) :
    HasDerivAt afT
      ((afSigma t - 3) * afT t +
        (Real.sqrt (afW t))⁻¹ *
          (3 * (Real.sqrt (afW t))⁻¹ * afT t + afSigma t - 2 + 4 * afRho t)) t := by
  unfold afRho afW afT
  have hd := hasDerivAt_afY t
  rw [afVecField_eq_raw_of_AfK1 (afK1_all t)] at hd
  simpa only [afRawFWith, vec3Mk_apply_two] using hasDerivAt_vec3_apply hd 2

/-! ### 5. Positive Schwarzschild ADM mass `afMassConst > 0` and global `O(e^{-t})` / `O(e^{-38t/25})` decay -/

private lemma afIsig_diff_eleven_halves_ninety_one_fourths :
    afIsig (91 / 4 : ℝ) - afIsig (11 / 2 : ℝ) = (1887 / 80 : ℝ) := by
  have hcont : Continuous afSigma := contDiff_afSigma.continuous
  have hdiff_int : afIsig (91 / 4 : ℝ) - afIsig (11 / 2 : ℝ) =
      ∫ s in (11 / 2 : ℝ)..(91 / 4 : ℝ), afSigma s := by
    unfold afIsig
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (hcont.intervalIntegrable 0 (11 / 2)) (hcont.intervalIntegrable (11 / 2) (91 / 4))
    linarith
  rw [hdiff_int]
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (hcont.intervalIntegrable (11 / 2) (31 / 4)) (hcont.intervalIntegrable (31 / 4) (91 / 4))
  rw [← hsplit2]
  have hint1 : ∫ s in (11 / 2 : ℝ)..(31 / 4 : ℝ), afSigma s = (45 / 16 : ℝ) := by
    have h1 : ∀ s ∈ Set.uIcc (11 / 2 : ℝ) (31 / 4 : ℝ), afSigma s = (5 / 4 : ℝ) := by
      intro s hs
      rw [Set.uIcc_of_le (by norm_num)] at hs
      rw [afSigma_eq_seedSigma_of_le hs.2]
      exact seed_handoff_at_eleven_halves.1 s (by linarith [hs.1])
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hint2 : ∫ s in (31 / 4 : ℝ)..(91 / 4 : ℝ), afSigma s = (831 / 40 : ℝ) := by
    have h2 : ∀ s ∈ Set.uIcc (31 / 4 : ℝ) (91 / 4 : ℝ),
        afSigma s = (5 / 4 : ℝ) + (27 / 100 : ℝ) * afEta ((s - (31 / 4 : ℝ)) / (15 / 2 : ℝ)) := by
      intro s hs
      rw [Set.uIcc_of_le (by norm_num)] at hs
      exact afSigma_eq_of_ge_one (by linarith [hs.1])
    rw [intervalIntegral.integral_congr h2]
    have hcont_eta : Continuous (fun s : ℝ => (27 / 100 : ℝ) * afEta ((s - (31 / 4 : ℝ)) / (15 / 2 : ℝ))) :=
      continuous_const.mul (contDiff_afEta.continuous.comp ((continuous_id.sub continuous_const).div_const _))
    rw [intervalIntegral.integral_add (intervalIntegrable_const) (hcont_eta.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul]
    -- Change of variable u = (s - 31/4) / (15/2) via Fundamental Theorem of Calculus:
    let G : ℝ → ℝ := fun s => (15 / 2 : ℝ) * ∫ u in (0 : ℝ)..((s - (31 / 4 : ℝ)) / (15 / 2 : ℝ)), afEta u
    have hGd : ∀ s : ℝ, HasDerivAt G (afEta ((s - (31 / 4 : ℝ)) / (15 / 2 : ℝ))) s := by
      intro s
      set u := (s - (31 / 4 : ℝ)) / (15 / 2 : ℝ)
      have hF : HasDerivAt (fun x : ℝ => ∫ v in (0 : ℝ)..x, afEta v) (afEta u) u :=
        intervalIntegral.integral_hasDerivAt_right
          (contDiff_afEta.continuous.intervalIntegrable 0 u)
          (contDiff_afEta.continuous.stronglyMeasurableAtFilter volume (𝓝 u))
          contDiff_afEta.continuous.continuousAt
      have hu : HasDerivAt (fun τ : ℝ => (τ - (31 / 4 : ℝ)) / (15 / 2 : ℝ)) (2 / 15 : ℝ) s :=
        (((hasDerivAt_id s).sub_const (31 / 4 : ℝ)).div_const (15 / 2 : ℝ)).congr_deriv (by norm_num)
      have hc : HasDerivAt (fun τ : ℝ => ∫ v in (0 : ℝ)..((τ - (31 / 4 : ℝ)) / (15 / 2 : ℝ)), afEta v)
          ((2 / 15 : ℝ) * afEta u) s := by
        have hcomp := hF.comp s hu
        exact hcomp.congr_deriv (mul_comm _ _)
      exact (hc.const_mul (15 / 2 : ℝ)).congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (31 / 4 : ℝ)) (b := (91 / 4 : ℝ))
      (fun s _ => hGd s)
      ((contDiff_afEta.continuous.comp
        ((continuous_id.sub continuous_const).div_const _)).intervalIntegrable (31 / 4) (91 / 4))
    rw [hftc]
    dsimp only [G]
    have ha0 : ((31 / 4 : ℝ) - (31 / 4 : ℝ)) / (15 / 2 : ℝ) = 0 := by norm_num
    have hb2 : ((91 / 4 : ℝ) - (31 / 4 : ℝ)) / (15 / 2 : ℝ) = 2 := by norm_num
    rw [ha0, hb2, intervalIntegral.integral_same, afEta_integral_zero_two]
    norm_num
  rw [hint1, hint2]
  norm_num

private lemma afIsig_linear_on_top {t : ℝ} (ht : (91 / 4 : ℝ) ≤ t) :
    afIsig t = afIsig (91 / 4 : ℝ) + (38 / 25 : ℝ) * (t - (91 / 4 : ℝ)) := by
  set g : ℝ → ℝ := fun s => afIsig s - (afIsig (91 / 4 : ℝ) + (38 / 25 : ℝ) * (s - (91 / 4 : ℝ)))
  have hgd : ∀ s : ℝ, HasDerivAt g (afSigma s - (38 / 25 : ℝ)) s := by
    intro s
    have hlin : HasDerivAt (fun τ : ℝ => afIsig (91 / 4 : ℝ) + (38 / 25 : ℝ) * (τ - (91 / 4 : ℝ)))
        (38 / 25 : ℝ) s := by
      simpa using (((hasDerivAt_id s).sub_const (91 / 4 : ℝ)).const_mul (38 / 25 : ℝ)).const_add
        (afIsig (91 / 4 : ℝ))
    exact (hasDerivAt_afIsig s).sub hlin
  have hmono : MonotoneOn g (Icc (91 / 4 : ℝ) t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (91 / 4 : ℝ) t)
    · exact (show Differentiable ℝ g from fun s => (hgd s).differentiableAt).continuous.continuousOn
    · exact (show Differentiable ℝ g from fun s => (hgd s).differentiableAt).differentiableOn
    · intro s hs
      rw [(hgd s).deriv, afSigma_eq_top_of_ge (interior_subset hs).1, sub_self]
  have hanti : AntitoneOn g (Icc (91 / 4 : ℝ) t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc (91 / 4 : ℝ) t)
    · exact (show Differentiable ℝ g from fun s => (hgd s).differentiableAt).continuous.continuousOn
    · exact (show Differentiable ℝ g from fun s => (hgd s).differentiableAt).differentiableOn
    · intro s hs
      rw [(hgd s).deriv, afSigma_eq_top_of_ge (interior_subset hs).1, sub_self]
  have hg0 : g (91 / 4 : ℝ) = 0 := by dsimp only [g]; ring
  have h1 := hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have h2 := hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hgt : g t = 0 := by linarith
  dsimp only [g] at hgt
  linarith

private lemma exp_twenty_four_fifths_le :
    Real.exp (24 / 5 : ℝ) ≤ (10 / 9 : ℝ) ^ 48 := by
  have h1 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 10 : ℝ))
    linarith
  have hmul : (9 / 10 : ℝ) * Real.exp (1 / 10 : ℝ) ≤ 1 := by
    calc (9 / 10 : ℝ) * Real.exp (1 / 10 : ℝ)
        ≤ Real.exp (-(1 / 10 : ℝ)) * Real.exp (1 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have he10 : Real.exp (1 / 10 : ℝ) ≤ (10 / 9 : ℝ) := by linarith
  have h48 : Real.exp (24 / 5 : ℝ) = (Real.exp (1 / 10 : ℝ)) ^ 48 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [h48]
  exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he10 48

private def afPhiTail (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * afPi t *
    ((2 * afSigma t - 3 + 6 * (Real.sqrt (afW t))⁻¹ * afT t) * afPi t - 4 * (afT t) ^ 2)

private lemma af_top_core_deriv_bounds {t : ℝ} (ht : (91 / 4 : ℝ) ≤ t) :
    deriv afSigma t = 0 ∧
    (4 / 5 : ℝ) < afW t ∧ afW t < (21 / 20 : ℝ) ∧
    (-20 : ℝ) < afPi t ∧ afPi t < (23 / 20 : ℝ) ∧
    |afT t| ≤ (1 / 10 : ℝ) ∧
    |(Real.sqrt (afW t))⁻¹ * afT t| ≤ (101 / 5000 : ℝ) ∧
    (4 / 5 : ℝ) ≤ Real.sqrt (afW t) ∧
    (Real.sqrt (afW t))⁻¹ ≤ (5 / 4 : ℝ) ∧
    |afPhiTail t| ≤ 15 ∧
    |deriv afW t| ≤ 2 ∧
    |deriv afPi t| ≤ 5 ∧
    |deriv afT t| ≤ 12 ∧
    |deriv afRho t| ≤ 200 ∧
    |deriv afPhiTail t| ≤ 10000 := by
  have hds : deriv afSigma t = 0 := by
    have hev : afSigma =ᶠ[𝓝 t]
        (fun s => (5 / 4 : ℝ) + (27 / 100 : ℝ) * afEta ((s - (31 / 4 : ℝ)) / (15 / 2 : ℝ))) :=
      Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : (1 : ℝ) < t)) fun s hs =>
        afSigma_eq_of_ge_one (le_of_lt hs)
    set u : ℝ := (t - (31 / 4 : ℝ)) / (15 / 2 : ℝ)
    have hu_ge2 : (2 : ℝ) ≤ u := by dsimp only [u]; linarith
    have hdeta0 : deriv afEta u = 0 := by
      rw [(hasDerivAt_afEta u).deriv,
        Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith), sub_self]
    have hu_d : HasDerivAt (fun s : ℝ => (s - (31 / 4 : ℝ)) / (15 / 2 : ℝ)) (2 / 15 : ℝ) t :=
      (((hasDerivAt_id t).sub_const (31 / 4 : ℝ)).div_const (15 / 2 : ℝ)).congr_deriv (by norm_num)
    have hcomp : HasDerivAt (fun s => afEta ((s - (31 / 4 : ℝ)) / (15 / 2 : ℝ))) 0 t := by
      have ha : HasDerivAt afEta 0 u := by
        rw [← hdeta0]; exact (contDiff_afEta.differentiable (by simp) u).hasDerivAt
      exact (ha.comp t hu_d).congr_deriv (zero_mul _)
    have hlin : HasDerivAt
        (fun s => (5 / 4 : ℝ) + (27 / 100 : ℝ) * afEta ((s - (31 / 4 : ℝ)) / (15 / 2 : ℝ))) 0 t := by
      simpa using (hcomp.const_mul (27 / 100 : ℝ)).const_add (5 / 4 : ℝ)
    exact (hlin.congr_of_eventuallyEq hev).deriv
  obtain ⟨w0, w1, p0, p1, x0, x1⟩ := afTube_all_of_ge (by linarith : (31 / 4 : ℝ) ≤ t)
  obtain ⟨_, _, hT_b, ha_b, _⟩ :=
    afTube_basic_estimates (by linarith : (31 / 4 : ℝ) ≤ t) ⟨le_of_lt w0, le_of_lt w1⟩ ⟨le_of_lt x0, le_of_lt x1⟩
  obtain ⟨_, hX_abs, _, _⟩ :=
    afTube_subB_estimates (by linarith : (137 / 8 : ℝ) ≤ t) ⟨le_of_lt w0, le_of_lt w1⟩ ⟨le_of_lt x0, le_of_lt x1⟩
  have hT_abs : |afT t| ≤ (1 / 10 : ℝ) := abs_le.mpr hT_b
  have hW_pos : 0 < afW t := by linarith
  have hsqW_ge : (4 / 5 : ℝ) ≤ Real.sqrt (afW t) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs_pos : 0 < (Real.sqrt (afW t))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hW_pos)
  have hs_le : (Real.sqrt (afW t))⁻¹ ≤ (5 / 4 : ℝ) := by
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr hW_pos) (by norm_num)]; norm_num; exact hsqW_ge
  have hPi_abs : |afPi t| ≤ 20 := abs_le.mpr ⟨le_of_lt p0, by linarith⟩
  have hPi2 : (afPi t) ^ 2 ≤ 400 := by
    have := pow_le_pow_left₀ (abs_nonneg (afPi t)) hPi_abs 2
    rw [sq_abs] at this; linarith
  have hT2 : (afT t) ^ 2 ≤ (1 / 100 : ℝ) := by
    have := pow_le_pow_left₀ (abs_nonneg (afT t)) hT_abs 2
    rw [sq_abs] at this; linarith
  set X := (Real.sqrt (afW t))⁻¹ * afT t
  have ha_abs : |2 * afSigma t - 3 + 6 * X| ≤ (11 / 100 : ℝ) :=
    abs_le.mpr ⟨ha_b.1, by linarith [ha_b.2]⟩
  have hPhi : |afPhiTail t| ≤ 15 := by
    unfold afPhiTail
    have hid : (1 / 4 : ℝ) * afPi t *
        ((2 * afSigma t - 3 + 6 * (Real.sqrt (afW t))⁻¹ * afT t) * afPi t - 4 * (afT t) ^ 2) =
        (1 / 4 : ℝ) * ((2 * afSigma t - 3 + 6 * X) * (afPi t) ^ 2 - 4 * (afT t) ^ 2 * afPi t) := by
      ring
    rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have h1 : |(2 * afSigma t - 3 + 6 * X) * (afPi t) ^ 2| ≤ (11 / 100 : ℝ) * 400 := by
      rw [abs_mul, abs_sq]
      exact mul_le_mul ha_abs hPi2 (sq_nonneg _) (by norm_num)
    have h2 : |4 * (afT t) ^ 2 * afPi t| ≤ 4 * (1 / 100 : ℝ) * 20 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_sq]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hT2 (by norm_num)) hPi_abs (abs_nonneg _) (by norm_num)
    have h3 := abs_sub ((2 * afSigma t - 3 + 6 * X) * (afPi t) ^ 2) (4 * (afT t) ^ 2 * afPi t)
    linarith
  have hq_pos := (afQS1Sq_ramp_decay_bounds.1 t (by linarith)).1
  have hq_le := afQS1Sq_ramp_decay_bounds.2.2 t ht
  have hdW : |deriv afW t| ≤ 2 := by
    have heq : deriv afW t = (1 - afW t) + afQS1Sq t * afPhiTail t := by
      rw [(hasDerivAt_afW t).deriv]; unfold afPhiTail; ring
    rw [heq]
    have h1 : |1 - afW t| ≤ (1 / 4 : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |afQS1Sq t * afPhiTail t| ≤ (1 / 200 : ℝ) * 15 := by
      rw [abs_mul, abs_of_pos hq_pos]
      exact mul_le_mul hq_le hPhi (abs_nonneg _) (by norm_num)
    linarith [abs_add_le (1 - afW t) (afQS1Sq t * afPhiTail t)]
  have hsig_top : afSigma t = (38 / 25 : ℝ) := afSigma_eq_top_of_ge ht
  have hdPi : |deriv afPi t| ≤ 5 := by
    rw [(hasDerivAt_afPi t).deriv, hsig_top]
    have h3 : 3 * (Real.sqrt (afW t))⁻¹ * afT t = 3 * X := by ring
    have h2 : 2 * (Real.sqrt (afW t))⁻¹ * afT t = 2 * X := by ring
    rw [h3, h2]
    have hX_b := abs_le.mp hX_abs
    have hPi_b := abs_le.mp hPi_abs
    have hc_abs : |(2 * (38 / 25 : ℝ) - 3 + 3 * X)| ≤ (1 / 5 : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have h1 : |(2 * (38 / 25 : ℝ) - 3 + 3 * X) * afPi t| ≤ (1 / 5 : ℝ) * 20 := by
      rw [abs_mul]; exact mul_le_mul hc_abs hPi_abs (abs_nonneg _) (by norm_num)
    have h2' : |2 * X - 2 * (afT t) ^ 2| ≤ (1 / 5 : ℝ) :=
      abs_le.mpr ⟨by linarith [sq_nonneg (afT t)], by linarith [sq_nonneg (afT t)]⟩
    have htri := abs_add_le ((2 * (38 / 25 : ℝ) - 3 + 3 * X) * afPi t) (2 * X - 2 * (afT t) ^ 2)
    have heq_add : (2 * (38 / 25 : ℝ) - 3 + 3 * X) * afPi t + 2 * X - 2 * (afT t) ^ 2 =
        (2 * (38 / 25 : ℝ) - 3 + 3 * X) * afPi t + (2 * X - 2 * (afT t) ^ 2) := by ring
    rw [heq_add]; linarith
  have hrho_b := afRho_bounds t
  have hdT : |deriv afT t| ≤ 12 := by
    rw [(hasDerivAt_afT t).deriv, hsig_top]
    have h3 : 3 * (Real.sqrt (afW t))⁻¹ * afT t = 3 * X := by ring
    rw [h3]
    have hX_b := abs_le.mp hX_abs
    have hT_b' := abs_le.mp hT_abs
    have h1 : |((38 / 25 : ℝ) - 3) * afT t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hin : |3 * X + (38 / 25 : ℝ) - 2 + 4 * afRho t| ≤ 8 :=
      abs_le.mpr ⟨by linarith [hrho_b.1], by linarith [hrho_b.2]⟩
    have h2 : |(Real.sqrt (afW t))⁻¹ * (3 * X + (38 / 25 : ℝ) - 2 + 4 * afRho t)| ≤ (5 / 4 : ℝ) * 8 := by
      rw [abs_mul, abs_of_pos hs_pos]
      exact mul_le_mul hs_le hin (abs_nonneg _) (by norm_num)
    linarith [abs_add_le (((38 / 25 : ℝ) - 3) * afT t)
      ((Real.sqrt (afW t))⁻¹ * (3 * X + (38 / 25 : ℝ) - 2 + 4 * afRho t))]
  have hW_d : HasDerivAt afW (deriv afW t) t := (contDiff_afW.differentiable (by simp) t).hasDerivAt
  have hPi_d : HasDerivAt afPi (deriv afPi t) t := (contDiff_afPi.differentiable (by simp) t).hasDerivAt
  have hT_d : HasDerivAt afT (deriv afT t) t := (contDiff_afT.differentiable (by simp) t).hasDerivAt
  have hsig_d : HasDerivAt afSigma (deriv afSigma t) t :=
    (contDiff_afSigma.differentiable (by simp) t).hasDerivAt
  set ds : ℝ := -(deriv afW t / (2 * Real.sqrt (afW t))) / (Real.sqrt (afW t)) ^ 2
  have hs_d : HasDerivAt (fun τ => (Real.sqrt (afW τ))⁻¹) ds t :=
    (hW_d.sqrt (ne_of_gt hW_pos)).fun_inv (ne_of_gt (Real.sqrt_pos.mpr hW_pos))
  have hds_abs : |ds| ≤ 2 := by
    dsimp only [ds]
    rw [Real.sq_sqrt (le_of_lt hW_pos), abs_div, abs_neg, abs_div,
      abs_of_pos (by linarith : 0 < 2 * Real.sqrt (afW t)), abs_of_pos hW_pos]
    have hd1 : |deriv afW t| / (2 * Real.sqrt (afW t)) ≤ (5 / 4 : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [div_le_iff₀ hW_pos]; linarith
  have hst_d : HasDerivAt (fun τ => (Real.sqrt (afW τ))⁻¹ * afT τ)
      (ds * afT t + (Real.sqrt (afW t))⁻¹ * deriv afT t) t := hs_d.fun_mul hT_d
  have hst_abs : |ds * afT t + (Real.sqrt (afW t))⁻¹ * deriv afT t| ≤ 16 := by
    have h1 : |ds * afT t| ≤ 2 * (1 / 10 : ℝ) := by
      rw [abs_mul]; exact mul_le_mul hds_abs hT_abs (abs_nonneg _) (by norm_num)
    have h2 : |(Real.sqrt (afW t))⁻¹ * deriv afT t| ≤ (5 / 4 : ℝ) * 12 := by
      rw [abs_mul, abs_of_pos hs_pos]; exact mul_le_mul hs_le hdT (abs_nonneg _) (by norm_num)
    linarith [abs_add_le (ds * afT t) ((Real.sqrt (afW t))⁻¹ * deriv afT t)]
  have hT2_d : HasDerivAt (fun τ => (afT τ) ^ 2) (2 * afT t * deriv afT t) t := by
    convert hT_d.pow 2 using 1; ring
  have h2TdT_abs : |2 * afT t * deriv afT t| ≤ 3 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := mul_le_mul hT_abs hdT (abs_nonneg _) (by norm_num)
    linarith
  have hdrho : |deriv afRho t| ≤ 200 := by
    set dR : ℝ := 2 * afT t * deriv afT t +
      (1 / 2 : ℝ) * (-deriv afSigma t - 3 * (ds * afT t + (Real.sqrt (afW t))⁻¹ * deriv afT t))
    have h3st_d : HasDerivAt (fun τ => 3 * (Real.sqrt (afW τ))⁻¹ * afT τ)
        (3 * (ds * afT t + (Real.sqrt (afW t))⁻¹ * deriv afT t)) t := by
      have hp := hst_d.const_mul (3 : ℝ)
      have hfn : (fun τ => (3 : ℝ) * ((Real.sqrt (afW τ))⁻¹ * afT τ)) =
          (fun τ => 3 * (Real.sqrt (afW τ))⁻¹ * afT τ) := funext fun _ => by ring
      rwa [hfn] at hp
    have hR_d : HasDerivAt
        (fun τ => seedDiscRRaw (afSigma τ) ((Real.sqrt (afW τ))⁻¹) (afT τ)) dR t := by
      unfold seedDiscRRaw
      exact hT2_d.add (((hsig_d.const_sub (3 / 2 : ℝ)).sub h3st_d).const_mul (1 / 2 : ℝ))
    have hrho_d : HasDerivAt afRho (dR / (2 * afRho t)) t := by
      unfold afRho
      exact hR_d.sqrt (ne_of_gt (lt_of_lt_of_le (by norm_num) (afDiscR_ge_one_hundredth t)))
    rw [hrho_d.deriv, abs_div, abs_of_pos (by linarith [hrho_b.1] : 0 < 2 * afRho t),
      div_le_iff₀ (by linarith [hrho_b.1] : 0 < 2 * afRho t)]
    have hdR : |dR| ≤ 28 := by
      dsimp only [dR]; rw [hds]
      have hhalf : |(1 / 2 : ℝ) * (-0 - 3 * (ds * afT t + (Real.sqrt (afW t))⁻¹ * deriv afT t))| ≤ 24 := by
        have hrew : (1 / 2 : ℝ) * (-0 - 3 * (ds * afT t + (Real.sqrt (afW t))⁻¹ * deriv afT t)) =
            (-(3 / 2 : ℝ)) * (ds * afT t + (Real.sqrt (afW t))⁻¹ * deriv afT t) := by ring
        rw [hrew, abs_mul]; norm_num; linarith
      linarith [abs_add_le (2 * afT t * deriv afT t)
        ((1 / 2 : ℝ) * (-0 - 3 * (ds * afT t + (Real.sqrt (afW t))⁻¹ * deriv afT t)))]
    linarith [hrho_b.1]
  have hdPhi : |deriv afPhiTail t| ≤ 10000 := by
    set brk : ℝ → ℝ := fun τ =>
      (2 * afSigma τ - 3 + 6 * ((Real.sqrt (afW τ))⁻¹ * afT τ)) * afPi τ - 4 * (afT τ) ^ 2
    have hphi_eq : afPhiTail = fun τ => ((1 / 4 : ℝ) * afPi τ) * brk τ := by
      ext τ; unfold afPhiTail; dsimp only [brk]; ring
    have ha_d : HasDerivAt (fun τ => 2 * afSigma τ - 3 + 6 * ((Real.sqrt (afW τ))⁻¹ * afT τ))
        (2 * deriv afSigma t + 6 * (ds * afT t + (Real.sqrt (afW t))⁻¹ * deriv afT t)) t :=
      ((hsig_d.const_mul (2 : ℝ)).sub_const 3).add (hst_d.const_mul (6 : ℝ))
    have hbrk_d : HasDerivAt brk
        ((2 * deriv afSigma t + 6 * (ds * afT t + (Real.sqrt (afW t))⁻¹ * deriv afT t)) * afPi t +
          (2 * afSigma t - 3 + 6 * X) * deriv afPi t - 4 * (2 * afT t * deriv afT t)) t :=
      (ha_d.mul hPi_d).sub (hT2_d.const_mul (4 : ℝ))
    have hphi_d : HasDerivAt afPhiTail
        (((1 / 4 : ℝ) * deriv afPi t) * brk t +
          ((1 / 4 : ℝ) * afPi t) *
            ((2 * deriv afSigma t + 6 * (ds * afT t + (Real.sqrt (afW t))⁻¹ * deriv afT t)) * afPi t +
              (2 * afSigma t - 3 + 6 * X) * deriv afPi t - 4 * (2 * afT t * deriv afT t))) t := by
      rw [hphi_eq]; exact (hPi_d.const_mul (1 / 4 : ℝ)).mul hbrk_d
    rw [hphi_d.deriv, hds]
    have hbrk_abs : |brk t| ≤ 3 := by
      dsimp only [brk]
      have h1 : |(2 * afSigma t - 3 + 6 * X) * afPi t| ≤ (11 / 100 : ℝ) * 20 := by
        rw [abs_mul]; exact mul_le_mul ha_abs hPi_abs (abs_nonneg _) (by norm_num)
      have h2 : |4 * (afT t) ^ 2| ≤ 4 * (1 / 100 : ℝ) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_sq]
        linarith
      linarith [abs_sub ((2 * afSigma t - 3 + 6 * X) * afPi t) (4 * (afT t) ^ 2)]
    have hdbrk_abs : |(2 * 0 + 6 * (ds * afT t + (Real.sqrt (afW t))⁻¹ * deriv afT t)) * afPi t +
        (2 * afSigma t - 3 + 6 * X) * deriv afPi t - 4 * (2 * afT t * deriv afT t)| ≤ 1950 := by
      have h1 : |(2 * 0 + 6 * (ds * afT t + (Real.sqrt (afW t))⁻¹ * deriv afT t)) * afPi t| ≤
          (6 * 16) * 20 := by
        have h20 : (2 : ℝ) * 0 + 6 * (ds * afT t + (Real.sqrt (afW t))⁻¹ * deriv afT t) =
            6 * (ds * afT t + (Real.sqrt (afW t))⁻¹ * deriv afT t) := by ring
        rw [h20, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hst_abs (by norm_num)) hPi_abs (abs_nonneg _) (by norm_num)
      have h2 : |(2 * afSigma t - 3 + 6 * X) * deriv afPi t| ≤ (11 / 100 : ℝ) * 5 := by
        rw [abs_mul]; exact mul_le_mul ha_abs hdPi (abs_nonneg _) (by norm_num)
      have h3 : |4 * (2 * afT t * deriv afT t)| ≤ 4 * 3 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        exact mul_le_mul_of_nonneg_left h2TdT_abs (by norm_num)
      have ht1 := abs_add_le
        ((2 * 0 + 6 * (ds * afT t + (Real.sqrt (afW t))⁻¹ * deriv afT t)) * afPi t)
        ((2 * afSigma t - 3 + 6 * X) * deriv afPi t)
      have ht2 := abs_sub
        ((2 * 0 + 6 * (ds * afT t + (Real.sqrt (afW t))⁻¹ * deriv afT t)) * afPi t +
          (2 * afSigma t - 3 + 6 * X) * deriv afPi t)
        (4 * (2 * afT t * deriv afT t))
      linarith
    have hp1 : |((1 / 4 : ℝ) * deriv afPi t) * brk t| ≤ (5 / 4 : ℝ) * 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact mul_le_mul (by linarith) hbrk_abs (abs_nonneg _) (by norm_num)
    have hp2 : |((1 / 4 : ℝ) * afPi t) *
        ((2 * 0 + 6 * (ds * afT t + (Real.sqrt (afW t))⁻¹ * deriv afT t)) * afPi t +
          (2 * afSigma t - 3 + 6 * X) * deriv afPi t - 4 * (2 * afT t * deriv afT t))| ≤
        5 * 1950 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact mul_le_mul (by linarith) hdbrk_abs (abs_nonneg _) (by norm_num)
    have htri := abs_add_le (((1 / 4 : ℝ) * deriv afPi t) * brk t)
      (((1 / 4 : ℝ) * afPi t) *
        ((2 * 0 + 6 * (ds * afT t + (Real.sqrt (afW t))⁻¹ * deriv afT t)) * afPi t +
          (2 * afSigma t - 3 + 6 * X) * deriv afPi t - 4 * (2 * afT t * deriv afT t)))
    linarith
  exact ⟨hds, w0, w1, p0, p1, hT_abs, hX_abs, hsqW_ge, hs_le, hPhi, hdW, hdPi, hdT, hdrho, hdPhi⟩

private lemma extend_af_exp_decay {f : ℝ → ℝ} {α C_tail : ℝ}
    (hf : Continuous f)
    (htail : ∀ t : ℝ, (91 / 4 : ℝ) ≤ t → |f t| ≤ C_tail * Real.exp (-α * t)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, (-1 : ℝ) ≤ t → |f t| ≤ C * Real.exp (-α * t) := by
  have hcont : Continuous (fun t : ℝ => Real.exp (α * t) * |f t|) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hf.abs
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) (91 / 4 : ℝ)) hcont.continuousOn
  let C : ℝ := max 1 (max M C_tail)
  refine ⟨C, le_max_left _ _, fun t ht => ?_⟩
  rcases le_or_gt (91 / 4 : ℝ) t with hge | hlt
  · calc |f t| ≤ C_tail * Real.exp (-α * t) := htail t hge
      _ ≤ C * Real.exp (-α * t) :=
          mul_le_mul_of_nonneg_right
            ((le_max_right M C_tail).trans (le_max_right 1 _)) (le_of_lt (Real.exp_pos _))
  · have hb := hM t ⟨ht, le_of_lt hlt⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (abs_nonneg _))] at hb
    have hmul := mul_le_mul_of_nonneg_right hb (le_of_lt (Real.exp_pos (-α * t)))
    have hl : (Real.exp (α * t) * |f t|) * Real.exp (-α * t) = |f t| := by
      calc (Real.exp (α * t) * |f t|) * Real.exp (-α * t)
          = |f t| * (Real.exp (α * t) * Real.exp (-α * t)) := by ring
        _ = |f t| := by rw [← Real.exp_add]; norm_num
    rw [hl] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right
      ((le_max_left M C_tail).trans (le_max_right 1 _)) (le_of_lt (Real.exp_pos _)))

private lemma extend_af_global_bound {f : ℝ → ℝ} {C_tail : ℝ}
    (hf : Continuous f)
    (hzero : ∀ t : ℝ, t < 0 → f t = 0)
    (htail : ∀ t : ℝ, (91 / 4 : ℝ) ≤ t → |f t| ≤ C_tail) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, |f t| ≤ C := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (91 / 4 : ℝ)) hf.continuousOn
  let C : ℝ := max 1 (max M C_tail)
  refine ⟨C, le_max_left _ _, fun t => ?_⟩
  rcases lt_or_ge t 0 with hneg | hnn
  · rw [hzero t hneg, abs_zero]
    exact le_trans zero_le_one (le_max_left _ _)
  · rcases le_or_gt (91 / 4 : ℝ) t with hge | hlt
    · exact (htail t hge).trans ((le_max_right M C_tail).trans (le_max_right 1 _))
    · have hb := hM t ⟨hnn, le_of_lt hlt⟩
      rw [Real.norm_eq_abs] at hb
      exact hb.trans ((le_max_left M C_tail).trans (le_max_right 1 _))

private lemma af_tail_asymptotics :
    ∃ (afMassConst KM CW0 CW1 CW2 CS0 CS1 : ℝ),
      0 < afMassConst ∧
      (∀ t : ℝ, (91 / 4 : ℝ) ≤ t →
        |Real.exp t * (1 - afW t) - afMassConst| ≤ KM * Real.exp (-(1 / 25 : ℝ) * t)) ∧
      (∀ t : ℝ, (91 / 4 : ℝ) ≤ t → |afW t - 1| ≤ CW0 * Real.exp (-t)) ∧
      (∀ t : ℝ, (91 / 4 : ℝ) ≤ t → |deriv afW t| ≤ CW1 * Real.exp (-t)) ∧
      (∀ t : ℝ, (91 / 4 : ℝ) ≤ t → |deriv (deriv afW) t| ≤ CW2 * Real.exp (-t)) ∧
      (∀ t : ℝ, (91 / 4 : ℝ) ≤ t → |afS1 t| ≤ CS0 * Real.exp (-(38 / 25 : ℝ) * t)) ∧
      (∀ t : ℝ, (91 / 4 : ℝ) ≤ t → |deriv afS1 t| ≤ CS1 * Real.exp (-(38 / 25 : ℝ) * t)) := by
  have hhand := seed_handoff_at_eleven_halves
  -- Step 1: Exact value of `e^{91/4} * afQS1Sq(91/4)` and `O(e^{-t/25})` law on `[91/4, ∞)`.
  have hq91_lt : Real.exp (91 / 4 : ℝ) * afQS1Sq (91 / 4 : ℝ) <
      7 * Real.exp (403 / 40 : ℝ) := by
    have h11 : afQS1Sq (11 / 2 : ℝ) = seedQS1Sq (11 / 2 : ℝ) :=
      (afS1_eq_seedS1_of_le (by norm_num)).2
    have hid_q : Real.exp (91 / 4 : ℝ) * afQS1Sq (91 / 4 : ℝ) =
        afQS1Sq (11 / 2 : ℝ) *
          Real.exp ((91 / 4 : ℝ) + 2 * ((91 / 4 : ℝ) - (11 / 2 : ℝ)) -
            2 * (afIsig (91 / 4 : ℝ) - afIsig (11 / 2 : ℝ))) := by
      unfold afQS1Sq
      rw [mul_comm (Real.exp (91 / 4 : ℝ)), mul_assoc, ← Real.exp_add,
        mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hid_q, afIsig_diff_eleven_halves_ninety_one_fourths, h11]
    have harg : (91 / 4 : ℝ) + 2 * ((91 / 4 : ℝ) - (11 / 2 : ℝ)) - 2 * (1887 / 80 : ℝ) =
        (403 / 40 : ℝ) := by norm_num
    rw [harg]
    exact mul_lt_mul_of_pos_right hhand.2.2.2.1.2 (Real.exp_pos _)
  have heq_top_eq : ∀ t : ℝ, (91 / 4 : ℝ) ≤ t →
      Real.exp t * afQS1Sq t =
        (Real.exp (91 / 4 : ℝ) * afQS1Sq (91 / 4 : ℝ)) *
          Real.exp (-(1 / 25 : ℝ) * (t - (91 / 4 : ℝ))) := by
    intro t ht
    unfold afQS1Sq
    rw [afIsig_linear_on_top ht]
    have hl : Real.exp t * ((3969 / 100 : ℝ) *
        Real.exp (2 * t - 2 * (afIsig (91 / 4 : ℝ) + (38 / 25 : ℝ) * (t - (91 / 4 : ℝ))))) =
        (3969 / 100 : ℝ) *
          Real.exp (3 * t - 2 * (afIsig (91 / 4 : ℝ) + (38 / 25 : ℝ) * (t - (91 / 4 : ℝ)))) := by
      rw [← mul_assoc, mul_comm (Real.exp t), mul_assoc, ← Real.exp_add]; congr 2; ring
    have hr : (Real.exp (91 / 4 : ℝ) * ((3969 / 100 : ℝ) *
        Real.exp (2 * (91 / 4 : ℝ) - 2 * afIsig (91 / 4 : ℝ)))) *
        Real.exp (-(1 / 25 : ℝ) * (t - (91 / 4 : ℝ))) =
        (3969 / 100 : ℝ) *
          Real.exp (3 * (91 / 4 : ℝ) - 2 * afIsig (91 / 4 : ℝ) +
            (-(1 / 25 : ℝ) * (t - (91 / 4 : ℝ)))) := by
      calc (Real.exp (91 / 4 : ℝ) * ((3969 / 100 : ℝ) *
              Real.exp (2 * (91 / 4 : ℝ) - 2 * afIsig (91 / 4 : ℝ)))) *
              Real.exp (-(1 / 25 : ℝ) * (t - (91 / 4 : ℝ)))
          = (3969 / 100 : ℝ) * (Real.exp (91 / 4 : ℝ) *
              Real.exp (2 * (91 / 4 : ℝ) - 2 * afIsig (91 / 4 : ℝ)) *
              Real.exp (-(1 / 25 : ℝ) * (t - (91 / 4 : ℝ)))) := by ring
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    rw [hl, hr]; congr 2; ring
  have heq_subB1_le : ∀ t ∈ Icc (137 / 8 : ℝ) (91 / 4 : ℝ),
      Real.exp t * afQS1Sq t ≤ 7 * Real.exp (103 / 10 : ℝ) := by
    set h : ℝ → ℝ := fun s => 3 * s - 2 * afIsig s + (1 / 25 : ℝ) * s
    have hhd : ∀ s : ℝ, HasDerivAt h ((76 / 25 : ℝ) - 2 * afSigma s) s := by
      intro s
      have h1 : HasDerivAt (fun τ : ℝ => 3 * τ) 3 s :=
        ((hasDerivAt_id s).const_mul (3 : ℝ)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun τ : ℝ => (1 / 25 : ℝ) * τ) (1 / 25 : ℝ) s :=
        ((hasDerivAt_id s).const_mul (1 / 25 : ℝ)).congr_deriv (by ring)
      exact ((h1.sub ((hasDerivAt_afIsig s).const_mul (2 : ℝ))).add h2).congr_deriv (by ring)
    have hmono : Monotone h := monotone_of_deriv_nonneg
      (fun s => (hhd s).differentiableAt)
      (fun s => by rw [(hhd s).deriv]; linarith [(afSigma_bounds s).2])
    intro t ht
    have hle : 3 * t - 2 * afIsig t + (1 / 25 : ℝ) * t ≤
        3 * (91 / 4 : ℝ) - 2 * afIsig (91 / 4 : ℝ) + (1 / 25 : ℝ) * (91 / 4 : ℝ) :=
      hmono ht.2
    have hexp_le : Real.exp (3 * t - 2 * afIsig t) ≤
        Real.exp ((3 * (91 / 4 : ℝ) - 2 * afIsig (91 / 4 : ℝ)) + (9 / 40 : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith [ht.1])
    rw [Real.exp_add] at hexp_le
    have hl : Real.exp t * afQS1Sq t = (3969 / 100 : ℝ) * Real.exp (3 * t - 2 * afIsig t) := by
      unfold afQS1Sq
      rw [← mul_assoc, mul_comm (Real.exp t), mul_assoc, ← Real.exp_add]; congr 2; ring
    have hr : Real.exp (91 / 4 : ℝ) * afQS1Sq (91 / 4 : ℝ) =
        (3969 / 100 : ℝ) * Real.exp (3 * (91 / 4 : ℝ) - 2 * afIsig (91 / 4 : ℝ)) := by
      unfold afQS1Sq
      rw [← mul_assoc, mul_comm (Real.exp (91 / 4 : ℝ)), mul_assoc, ← Real.exp_add]; congr 2; ring
    calc Real.exp t * afQS1Sq t
        ≤ ((3969 / 100 : ℝ) * Real.exp (3 * (91 / 4 : ℝ) - 2 * afIsig (91 / 4 : ℝ))) *
            Real.exp (9 / 40 : ℝ) := by
          rw [hl]; calc _ ≤ (3969 / 100 : ℝ) *
              (Real.exp (3 * (91 / 4 : ℝ) - 2 * afIsig (91 / 4 : ℝ)) * Real.exp (9 / 40 : ℝ)) :=
                mul_le_mul_of_nonneg_left hexp_le (by norm_num)
            _ = _ := by ring
      _ = (Real.exp (91 / 4 : ℝ) * afQS1Sq (91 / 4 : ℝ)) * Real.exp (9 / 40 : ℝ) := by rw [← hr]
      _ ≤ (7 * Real.exp (403 / 40 : ℝ)) * Real.exp (9 / 40 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_of_lt hq91_lt) (le_of_lt (Real.exp_pos _))
      _ = 7 * Real.exp (103 / 10 : ℝ) := by rw [mul_assoc, ← Real.exp_add]; congr 2; norm_num
  -- Step 2: Mass function `afM(t) = e^t (1 - afW(t))`:
  -- nondecreasing on `[11/2, 137/8]`, controlled decrease on `[137/8, 91/4]`, and exponential
  -- Cauchy convergence to `afMassConst > 0` on `[91/4, ∞)`.
  set afM : ℝ → ℝ := fun s => Real.exp s * (1 - afW s)
  have hafM_d : ∀ s : ℝ, HasDerivAt afM (-Real.exp s * afQS1Sq s * afPhiTail s) s := by
    intro s
    have h1W := (hasDerivAt_afW s).const_sub (1 : ℝ)
    convert (Real.hasDerivAt_exp s).mul h1W using 1
    unfold afPhiTail; ring
  have hafM_31 : (1 / 5 : ℝ) * Real.exp (11 / 2 : ℝ) ≤ afM (31 / 4 : ℝ) := by
    dsimp only [afM]
    rw [(af_eq_seed_of_le le_rfl).1]
    exact (seedW_phase1_bounds.1 (31 / 4 : ℝ) (by norm_num)).2.2
  have hafM_mono_A : MonotoneOn afM (Icc (31 / 4 : ℝ) (137 / 8 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (31 / 4 : ℝ) (137 / 8 : ℝ))
    · exact (show Differentiable ℝ afM from fun s => (hafM_d s).differentiableAt).continuous.continuousOn
    · exact (show Differentiable ℝ afM from fun s => (hafM_d s).differentiableAt).differentiableOn
    · intro s hs
      rw [(hafM_d s).deriv]
      have hmem := interior_subset hs
      obtain ⟨w0, w1, p0, p1, x0, x1⟩ := afTube_on_subA s hmem
      obtain ⟨_, _, _, ha_b, _⟩ :=
        afTube_basic_estimates hmem.1 ⟨le_of_lt w0, le_of_lt w1⟩ ⟨le_of_lt x0, le_of_lt x1⟩
      have hq_pos := (afQS1Sq_ramp_decay_bounds.1 s hmem.1).1
      unfold afPhiTail
      set X := (Real.sqrt (afW s))⁻¹ * afT s
      have h6 : 6 * (Real.sqrt (afW s))⁻¹ * afT s = 6 * X := by dsimp only [X]; ring
      rw [h6]
      have hbrk_neg : (2 * afSigma s - 3 + 6 * X) * afPi s - 4 * (afT s) ^ 2 < 0 := by
        have hp : (2 * afSigma s - 3 + 6 * X) * afPi s < 0 :=
          mul_neg_of_neg_of_pos (by linarith [ha_b.2]) p0
        linarith [sq_nonneg (afT s)]
      have hphi_neg : (1 / 4 : ℝ) * afPi s *
          ((2 * afSigma s - 3 + 6 * X) * afPi s - 4 * (afT s) ^ 2) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hbrk_neg
      have heq_pos : 0 < Real.exp s * afQS1Sq s := mul_pos (Real.exp_pos s) hq_pos
      have hprod_neg : (Real.exp s * afQS1Sq s) *
          ((1 / 4 : ℝ) * afPi s * ((2 * afSigma s - 3 + 6 * X) * afPi s - 4 * (afT s) ^ 2)) < 0 :=
        mul_neg_of_pos_of_neg heq_pos hphi_neg
      linarith
  have hafM_137 : (1 / 5 : ℝ) * Real.exp (11 / 2 : ℝ) ≤ afM (137 / 8 : ℝ) :=
    hafM_31.trans (hafM_mono_A (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num))
  -- Sharp upper bound `afPhiTail s ≤ 1 / 235000` for all `s ≥ 137/8`:
  have hPhi_sharp : ∀ s : ℝ, (137 / 8 : ℝ) ≤ s → afPhiTail s ≤ (1 / 235000 : ℝ) := by
    intro s hs
    obtain ⟨w0, w1, _, _, x0, x1⟩ := afTube_all_of_ge (by linarith : (31 / 4 : ℝ) ≤ s)
    obtain ⟨_, _, _, ha_b, _⟩ :=
      afTube_basic_estimates (by linarith : (31 / 4 : ℝ) ≤ s) ⟨le_of_lt w0, le_of_lt w1⟩ ⟨le_of_lt x0, le_of_lt x1⟩
    obtain ⟨_, hX_abs, _, _⟩ :=
      afTube_subB_estimates hs ⟨le_of_lt w0, le_of_lt w1⟩ ⟨le_of_lt x0, le_of_lt x1⟩
    unfold afPhiTail
    set X := (Real.sqrt (afW s))⁻¹ * afT s
    have h6 : 6 * (Real.sqrt (afW s))⁻¹ * afT s = 6 * X := by dsimp only [X]; ring
    rw [h6]
    have hW_pos : 0 < afW s := by linarith
    have hT2_id : (afT s) ^ 2 = afW s * X ^ 2 := by
      dsimp only [X]
      rw [mul_pow, inv_pow, Real.sq_sqrt (le_of_lt hW_pos), ← mul_assoc,
        mul_inv_cancel₀ (ne_of_gt hW_pos), one_mul]
    set a := 2 * afSigma s - 3 + 6 * X
    have hquad := quad_pi_upper_bound (Pi := afPi s)
      (show a < 0 by change 2 * afSigma s - 3 + 6 * X < 0; linarith [ha_b.2]) hT2_id
    have hW2 : (afW s) ^ 2 ≤ (21 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hW_pos) (le_of_lt w1) 2
    have hX2 : X ^ 2 ≤ (101 / 5000 : ℝ) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg X) hX_abs 2
    have hX4 : X ^ 4 ≤ (101 / 5000 : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (sq_nonneg X) hX2 2
      linarith
    have hnum : (afW s) ^ 2 * X ^ 4 ≤ (21 / 20 : ℝ) ^ 2 * (101 / 5000 : ℝ) ^ 4 :=
      mul_le_mul hW2 hX4 (by positivity) (by norm_num)
    have hna : (11 / 250 : ℝ) ≤ -a := by
      change (11 / 250 : ℝ) ≤ -(2 * afSigma s - 3 + 6 * X); linarith [ha_b.2]
    calc (1 / 4 : ℝ) * afPi s * (a * afPi s - 4 * (afT s) ^ 2)
        ≤ (afW s) ^ 2 * X ^ 4 / (-a) := hquad
      _ ≤ ((21 / 20 : ℝ) ^ 2 * (101 / 5000 : ℝ) ^ 4) / (-a) :=
          div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ ((21 / 20 : ℝ) ^ 2 * (101 / 5000 : ℝ) ^ 4) / (11 / 250 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hna
      _ ≤ (1 / 235000 : ℝ) := by norm_num
  -- Mass drop on `[137/8, 91/4]`:
  have hafM_91 : afM (137 / 8 : ℝ) - (45 / 8 : ℝ) * (7 * Real.exp (103 / 10 : ℝ)) * (1 / 235000 : ℝ) ≤
      afM (91 / 4 : ℝ) := by
    let cDrop : ℝ := (7 * Real.exp (103 / 10 : ℝ)) * (1 / 235000 : ℝ)
    set g : ℝ → ℝ := fun s => afM s + cDrop * (s - (137 / 8 : ℝ))
    have hgd : ∀ s : ℝ, HasDerivAt g (-Real.exp s * afQS1Sq s * afPhiTail s + cDrop) s := by
      intro s
      have hl : HasDerivAt (fun τ : ℝ => cDrop * (τ - (137 / 8 : ℝ))) cDrop s := by
        simpa using ((hasDerivAt_id s).sub_const (137 / 8 : ℝ)).const_mul cDrop
      exact (hafM_d s).add hl
    have hmono_g : MonotoneOn g (Icc (137 / 8 : ℝ) (91 / 4 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc (137 / 8 : ℝ) (91 / 4 : ℝ))
      · exact (show Differentiable ℝ g from fun s => (hgd s).differentiableAt).continuous.continuousOn
      · exact (show Differentiable ℝ g from fun s => (hgd s).differentiableAt).differentiableOn
      · intro s hs
        rw [(hgd s).deriv]
        have hmem := interior_subset hs
        have hq_nn : 0 ≤ Real.exp s * afQS1Sq s := by unfold afQS1Sq; positivity
        have hq_hi := heq_subB1_le s hmem
        have hp_hi := hPhi_sharp s hmem.1
        have hprod : (Real.exp s * afQS1Sq s) * afPhiTail s ≤ cDrop := by
          dsimp only [cDrop]
          rcases le_or_gt (afPhiTail s) 0 with hnp | hpos
          · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hq_nn hnp) (by positivity)
          · exact mul_le_mul hq_hi hp_hi (le_of_lt hpos) (by positivity)
        linarith
    have hle := hmono_g (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num)
    dsimp only [g, cDrop] at hle
    linarith
  -- Step 3: Two-sided `O(e^{-t/25})` sandwich and `afMassConst := sSup (uLo '' Ici (91/4))` on `[91/4, ∞)`.
  let Cq1 : ℝ := (Real.exp (91 / 4 : ℝ) * afQS1Sq (91 / 4 : ℝ)) * Real.exp ((1 / 25 : ℝ) * (91 / 4 : ℝ))
  have hCq1_pos : 0 < Cq1 := by dsimp only [Cq1]; unfold afQS1Sq; positivity
  have heq_top_Cq1 : ∀ s : ℝ, (91 / 4 : ℝ) ≤ s →
      Real.exp s * afQS1Sq s = Cq1 * Real.exp (-(1 / 25 : ℝ) * s) := by
    intro s hs
    rw [heq_top_eq s hs]
    dsimp only [Cq1]
    calc (Real.exp (91 / 4 : ℝ) * afQS1Sq (91 / 4 : ℝ)) *
          Real.exp (-(1 / 25 : ℝ) * (s - (91 / 4 : ℝ)))
        = (Real.exp (91 / 4 : ℝ) * afQS1Sq (91 / 4 : ℝ)) *
            (Real.exp ((1 / 25 : ℝ) * (91 / 4 : ℝ)) * Real.exp (-(1 / 25 : ℝ) * s)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = ((Real.exp (91 / 4 : ℝ) * afQS1Sq (91 / 4 : ℝ)) *
            Real.exp ((1 / 25 : ℝ) * (91 / 4 : ℝ))) * Real.exp (-(1 / 25 : ℝ) * s) := by ring
  let KM : ℝ := 375 * Cq1
  have hKM_pos : 0 < KM := by dsimp only [KM]; positivity
  set uLo : ℝ → ℝ := fun s => afM s - KM * Real.exp (-(1 / 25 : ℝ) * s)
  set uHi : ℝ → ℝ := fun s => afM s + KM * Real.exp (-(1 / 25 : ℝ) * s)
  have hexp25_d : ∀ s : ℝ,
      HasDerivAt (fun τ => KM * Real.exp (-(1 / 25 : ℝ) * τ))
        (-15 * Cq1 * Real.exp (-(1 / 25 : ℝ) * s)) s := by
    intro s
    have hlin : HasDerivAt (fun τ : ℝ => -(1 / 25 : ℝ) * τ) (-(1 / 25 : ℝ)) s :=
      ((hasDerivAt_id s).const_mul (-(1 / 25 : ℝ))).congr_deriv (by ring)
    convert (hlin.exp).const_mul KM using 1
    dsimp only [KM]; ring
  have huLo_d : ∀ s : ℝ,
      HasDerivAt uLo (-Real.exp s * afQS1Sq s * afPhiTail s + 15 * Cq1 * Real.exp (-(1 / 25 : ℝ) * s)) s := by
    intro s; convert (hafM_d s).sub (hexp25_d s) using 1; ring
  have huHi_d : ∀ s : ℝ,
      HasDerivAt uHi (-Real.exp s * afQS1Sq s * afPhiTail s - 15 * Cq1 * Real.exp (-(1 / 25 : ℝ) * s)) s := by
    intro s; convert (hafM_d s).add (hexp25_d s) using 1; ring
  have hderivM_abs_top : ∀ s : ℝ, (91 / 4 : ℝ) ≤ s →
      |Real.exp s * afQS1Sq s * afPhiTail s| ≤ 15 * Cq1 * Real.exp (-(1 / 25 : ℝ) * s) := by
    intro s hs
    have hPhi_b := (af_top_core_deriv_bounds hs).2.2.2.2.2.2.2.2.2.1
    rw [heq_top_Cq1 s hs, abs_mul, abs_of_pos (mul_pos hCq1_pos (Real.exp_pos _))]
    calc (Cq1 * Real.exp (-(1 / 25 : ℝ) * s)) * |afPhiTail s|
        ≤ (Cq1 * Real.exp (-(1 / 25 : ℝ) * s)) * 15 :=
          mul_le_mul_of_nonneg_left hPhi_b (by positivity)
      _ = 15 * Cq1 * Real.exp (-(1 / 25 : ℝ) * s) := by ring
  have hmono_uLo : MonotoneOn uLo (Ici (91 / 4 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (91 / 4 : ℝ))
    · exact (show Differentiable ℝ uLo from fun s => (huLo_d s).differentiableAt).continuous.continuousOn
    · exact (show Differentiable ℝ uLo from fun s => (huLo_d s).differentiableAt).differentiableOn
    · intro s hs
      rw [(huLo_d s).deriv]
      have habs := hderivM_abs_top s (interior_subset hs)
      have hrew : -Real.exp s * afQS1Sq s * afPhiTail s = -(Real.exp s * afQS1Sq s * afPhiTail s) := by ring
      rw [hrew]; linarith [(abs_le.mp habs).2]
  have hanti_uHi : AntitoneOn uHi (Ici (91 / 4 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (91 / 4 : ℝ))
    · exact (show Differentiable ℝ uHi from fun s => (huHi_d s).differentiableAt).continuous.continuousOn
    · exact (show Differentiable ℝ uHi from fun s => (huHi_d s).differentiableAt).differentiableOn
    · intro s hs
      rw [(huHi_d s).deriv]
      have habs := hderivM_abs_top s (interior_subset hs)
      have hrew : -Real.exp s * afQS1Sq s * afPhiTail s = -(Real.exp s * afQS1Sq s * afPhiTail s) := by ring
      rw [hrew]; linarith [(abs_le.mp habs).1]
  have huLo_le_uHi : ∀ s t : ℝ, (91 / 4 : ℝ) ≤ s → (91 / 4 : ℝ) ≤ t → uLo s ≤ uHi t := by
    intro s t hs ht
    let m : ℝ := max s t
    have hm : (91 / 4 : ℝ) ≤ m := le_trans hs (le_max_left s t)
    have h1 : uLo s ≤ uLo m := hmono_uLo hs hm (le_max_left s t)
    have h2 : uLo m ≤ uHi m := by
      dsimp only [uLo, uHi]
      have : 0 < KM * Real.exp (-(1 / 25 : ℝ) * m) := by positivity
      linarith
    have h3 : uHi m ≤ uHi t := hanti_uHi ht hm (le_max_right s t)
    linarith
  let afMassConst : ℝ := sSup (uLo '' Ici (91 / 4 : ℝ))
  have hbdd_uLo : BddAbove (uLo '' Ici (91 / 4 : ℝ)) := by
    refine ⟨uHi (91 / 4 : ℝ), ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact huLo_le_uHi s (91 / 4 : ℝ) hs le_rfl
  have hne_uLo : (uLo '' Ici (91 / 4 : ℝ)).Nonempty :=
    ⟨uLo (91 / 4 : ℝ), ⟨91 / 4, le_rfl, rfl⟩⟩
  have hafM_conv : ∀ t : ℝ, (91 / 4 : ℝ) ≤ t →
      |afM t - afMassConst| ≤ KM * Real.exp (-(1 / 25 : ℝ) * t) := by
    intro t ht
    have hlo : uLo t ≤ afMassConst := le_csSup hbdd_uLo ⟨t, ht, rfl⟩
    have hhi : afMassConst ≤ uHi t := by
      apply csSup_le hne_uLo
      rintro _ ⟨s, hs, rfl⟩
      exact huLo_le_uHi s t hs ht
    dsimp only [uLo, uHi] at hlo hhi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Sharp lower bound proving `0 < afMassConst`:
  have hafMassConst_pos : 0 < afMassConst := by
    let Ksharp : ℝ := (25 / 235000 : ℝ) * Cq1
    set uSharp : ℝ → ℝ := fun s => afM s - Ksharp * Real.exp (-(1 / 25 : ℝ) * s)
    have huSharp_d : ∀ s : ℝ, HasDerivAt uSharp
        (-Real.exp s * afQS1Sq s * afPhiTail s + (1 / 235000 : ℝ) * Cq1 * Real.exp (-(1 / 25 : ℝ) * s)) s := by
      intro s
      have hlin : HasDerivAt (fun τ : ℝ => -(1 / 25 : ℝ) * τ) (-(1 / 25 : ℝ)) s :=
        ((hasDerivAt_id s).const_mul (-(1 / 25 : ℝ))).congr_deriv (by ring)
      have hexp_s : HasDerivAt (fun τ => Ksharp * Real.exp (-(1 / 25 : ℝ) * τ))
          (-(1 / 235000 : ℝ) * Cq1 * Real.exp (-(1 / 25 : ℝ) * s)) s := by
        convert (hlin.exp).const_mul Ksharp using 1
        dsimp only [Ksharp]; ring
      convert (hafM_d s).sub hexp_s using 1; ring
    have hmono_sharp : MonotoneOn uSharp (Ici (91 / 4 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici (91 / 4 : ℝ))
      · exact (show Differentiable ℝ uSharp from fun s => (huSharp_d s).differentiableAt).continuous.continuousOn
      · exact (show Differentiable ℝ uSharp from fun s => (huSharp_d s).differentiableAt).differentiableOn
      · intro s hs
        rw [(huSharp_d s).deriv]
        have hge : (91 / 4 : ℝ) ≤ s := interior_subset hs
        have hrew : -Real.exp s * afQS1Sq s * afPhiTail s = -((Real.exp s * afQS1Sq s) * afPhiTail s) := by ring
        rw [hrew, heq_top_Cq1 s hge]
        have hp := hPhi_sharp s (by linarith)
        have hmul : (Cq1 * Real.exp (-(1 / 25 : ℝ) * s)) * afPhiTail s ≤
            (Cq1 * Real.exp (-(1 / 25 : ℝ) * s)) * (1 / 235000 : ℝ) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
        linarith
    have huSharp_91 : (1 / 25 : ℝ) * Real.exp (11 / 2 : ℝ) ≤ uSharp (91 / 4 : ℝ) := by
      dsimp only [uSharp, Ksharp, Cq1]
      have hexp_cancel : ((Real.exp (91 / 4 : ℝ) * afQS1Sq (91 / 4 : ℝ)) *
          Real.exp ((1 / 25 : ℝ) * (91 / 4 : ℝ))) * Real.exp (-(1 / 25 : ℝ) * (91 / 4 : ℝ)) =
          Real.exp (91 / 4 : ℝ) * afQS1Sq (91 / 4 : ℝ) := by
        rw [mul_assoc, ← Real.exp_add]; norm_num
      have hterm2 : ((25 / 235000 : ℝ) * ((Real.exp (91 / 4 : ℝ) * afQS1Sq (91 / 4 : ℝ)) *
          Real.exp ((1 / 25 : ℝ) * (91 / 4 : ℝ)))) * Real.exp (-(1 / 25 : ℝ) * (91 / 4 : ℝ)) ≤
          (25 / 235000 : ℝ) * (7 * Real.exp (103 / 10 : ℝ)) := by
        have hrew : ((25 / 235000 : ℝ) * ((Real.exp (91 / 4 : ℝ) * afQS1Sq (91 / 4 : ℝ)) *
            Real.exp ((1 / 25 : ℝ) * (91 / 4 : ℝ)))) * Real.exp (-(1 / 25 : ℝ) * (91 / 4 : ℝ)) =
            (25 / 235000 : ℝ) *
              (((Real.exp (91 / 4 : ℝ) * afQS1Sq (91 / 4 : ℝ)) *
                Real.exp ((1 / 25 : ℝ) * (91 / 4 : ℝ))) * Real.exp (-(1 / 25 : ℝ) * (91 / 4 : ℝ))) := by
          ring
        rw [hrew, hexp_cancel]
        have h403 : Real.exp (403 / 40 : ℝ) ≤ Real.exp (103 / 10 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
        calc (25 / 235000 : ℝ) * (Real.exp (91 / 4 : ℝ) * afQS1Sq (91 / 4 : ℝ))
            ≤ (25 / 235000 : ℝ) * (7 * Real.exp (403 / 40 : ℝ)) :=
              mul_le_mul_of_nonneg_left (le_of_lt hq91_lt) (by norm_num)
          _ ≤ (25 / 235000 : ℝ) * (7 * Real.exp (103 / 10 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h403 (by norm_num)) (by norm_num)
      have hexp_split : Real.exp (103 / 10 : ℝ) = Real.exp (11 / 2 : ℝ) * Real.exp (24 / 5 : ℝ) := by
        rw [← Real.exp_add]; congr 1; norm_num
      have hexp_rat : Real.exp (103 / 10 : ℝ) ≤ Real.exp (11 / 2 : ℝ) * (10 / 9 : ℝ) ^ 48 := by
        rw [hexp_split]
        exact mul_le_mul_of_nonneg_left exp_twenty_four_fifths_le (le_of_lt (Real.exp_pos _))
      have hdrop_tot : (45 / 8 : ℝ) * (7 * Real.exp (103 / 10 : ℝ)) * (1 / 235000 : ℝ) +
          (25 / 235000 : ℝ) * (7 * Real.exp (103 / 10 : ℝ)) ≤
          (4 / 25 : ℝ) * Real.exp (11 / 2 : ℝ) := by
        calc (45 / 8 : ℝ) * (7 * Real.exp (103 / 10 : ℝ)) * (1 / 235000 : ℝ) +
              (25 / 235000 : ℝ) * (7 * Real.exp (103 / 10 : ℝ))
            = (((45 / 8 : ℝ) + 25) * 7 / 235000) * Real.exp (103 / 10 : ℝ) := by ring
          _ ≤ (((45 / 8 : ℝ) + 25) * 7 / 235000) * (Real.exp (11 / 2 : ℝ) * (10 / 9 : ℝ) ^ 48) :=
              mul_le_mul_of_nonneg_left hexp_rat (by norm_num)
          _ = ((((45 / 8 : ℝ) + 25) * 7 / 235000) * (10 / 9 : ℝ) ^ 48) * Real.exp (11 / 2 : ℝ) := by ring
          _ ≤ (4 / 25 : ℝ) * Real.exp (11 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt (Real.exp_pos _))
      linarith [hafM_137, hafM_91, hterm2, hdrop_tot]
    -- Evaluate at `tBig = 91/4 + 25 * (KM + 1)`:
    let tBig : ℝ := (91 / 4 : ℝ) + 25 * (KM + 1)
    have htBig_ge : (91 / 4 : ℝ) ≤ tBig := by dsimp only [tBig]; linarith [hKM_pos]
    have hsharp_tBig : (1 / 25 : ℝ) * Real.exp (11 / 2 : ℝ) ≤ afM tBig := by
      have h1 := huSharp_91.trans (hmono_sharp (le_rfl : (91 / 4 : ℝ) ∈ Ici (91 / 4 : ℝ)) htBig_ge htBig_ge)
      dsimp only [uSharp] at h1
      have hpos_k : 0 < Ksharp * Real.exp (-(1 / 25 : ℝ) * tBig) := by dsimp only [Ksharp]; positivity
      linarith
    have he11_gt25 : (25 : ℝ) < Real.exp (11 / 2 : ℝ) := by
      have h1 : (2 : ℝ) ≤ Real.exp (1 : ℝ) := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have h5 : (32 : ℝ) ≤ Real.exp (5 : ℝ) := by
        have : Real.exp (5 : ℝ) = (Real.exp (1 : ℝ)) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
          _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
      have h55 : Real.exp (5 : ℝ) ≤ Real.exp (11 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      linarith
    have hafM_gt1 : (1 : ℝ) < afM tBig := by linarith [hsharp_tBig, he11_gt25]
    have hKM_decay : KM * Real.exp (-(1 / 25 : ℝ) * tBig) ≤ 1 := by
      have h1 : KM + 1 ≤ Real.exp (KM + 1) := by
        have := Real.add_one_le_exp (KM + 1); linarith
      have h2 : KM * Real.exp (-(KM + 1)) ≤ 1 := by
        calc KM * Real.exp (-(KM + 1))
            ≤ (KM + 1) * Real.exp (-(KM + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (Real.exp_pos _))
          _ ≤ Real.exp (KM + 1) * Real.exp (-(KM + 1)) :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
          _ = 1 := by rw [← Real.exp_add]; norm_num
      have hexp_le : Real.exp (-(1 / 25 : ℝ) * tBig) ≤ Real.exp (-(KM + 1)) := by
        apply Real.exp_le_exp.mpr
        dsimp only [tBig]; linarith
      exact (mul_le_mul_of_nonneg_left hexp_le (le_of_lt hKM_pos)).trans h2
    have huLo_pos : 0 < uLo tBig := by dsimp only [uLo]; linarith
    exact lt_of_lt_of_le huLo_pos (le_csSup hbdd_uLo ⟨tBig, htBig_ge, rfl⟩)
  -- Step 4: Tail bounds on `[91/4, ∞)` for `W - 1, W', W'', S₁, S₁'`.
  let Cq0 : ℝ := afQS1Sq (91 / 4 : ℝ) * Real.exp ((26 / 25 : ℝ) * (91 / 4 : ℝ))
  have hCq0_pos : 0 < Cq0 := by dsimp only [Cq0]; unfold afQS1Sq; positivity
  have hq_le_exp1 : ∀ t : ℝ, (91 / 4 : ℝ) ≤ t → afQS1Sq t ≤ Cq0 * Real.exp (-t) := by
    intro t ht
    have hmul := congr_arg (fun z => Real.exp (-t) * z) (heq_top_eq t ht)
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
    have hr : Real.exp (-t) * ((Real.exp (91 / 4 : ℝ) * afQS1Sq (91 / 4 : ℝ)) *
        Real.exp (-(1 / 25 : ℝ) * (t - (91 / 4 : ℝ)))) =
        Cq0 * Real.exp (-(26 / 25 : ℝ) * t) := by
      dsimp only [Cq0]
      calc Real.exp (-t) * ((Real.exp (91 / 4 : ℝ) * afQS1Sq (91 / 4 : ℝ)) *
              Real.exp (-(1 / 25 : ℝ) * (t - (91 / 4 : ℝ))))
          = afQS1Sq (91 / 4 : ℝ) *
              (Real.exp (-t) * (Real.exp (91 / 4 : ℝ) * Real.exp (-(1 / 25 : ℝ) * (t - (91 / 4 : ℝ))))) := by
            ring
        _ = afQS1Sq (91 / 4 : ℝ) * Real.exp ((26 / 25 : ℝ) * (91 / 4 : ℝ) + (-(26 / 25 : ℝ) * t)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
        _ = Cq0 * Real.exp (-(26 / 25 : ℝ) * t) := by
            dsimp only [Cq0]; rw [Real.exp_add, ← mul_assoc]
    rw [hmul, hr]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (le_of_lt hCq0_pos)
  let CW0 : ℝ := afMassConst + KM
  have hW0_tail : ∀ t : ℝ, (91 / 4 : ℝ) ≤ t → |afW t - 1| ≤ CW0 * Real.exp (-t) := by
    intro t ht
    have hconv := hafM_conv t ht
    have hM_abs : |afM t| ≤ CW0 := by
      have hexp1 : Real.exp (-(1 / 25 : ℝ) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h1 : |afM t| ≤ afMassConst + KM * Real.exp (-(1 / 25 : ℝ) * t) := by
        have := (abs_le.mp hconv).2
        have := (abs_le.mp hconv).1
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : KM * Real.exp (-(1 / 25 : ℝ) * t) ≤ KM := by
        calc KM * Real.exp (-(1 / 25 : ℝ) * t) ≤ KM * 1 :=
              mul_le_mul_of_nonneg_left hexp1 (le_of_lt hKM_pos)
          _ = KM := mul_one _
      dsimp only [CW0]; linarith
    have hl : |afW t - 1| = Real.exp (-t) * |afM t| := by
      dsimp only [afM]
      rw [abs_mul, abs_of_pos (Real.exp_pos t), abs_sub_comm 1 (afW t),
        ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hl, mul_comm]
    exact mul_le_mul_of_nonneg_right hM_abs (le_of_lt (Real.exp_pos _))
  let CW1 : ℝ := CW0 + 15 * Cq0
  have hW1_tail : ∀ t : ℝ, (91 / 4 : ℝ) ≤ t → |deriv afW t| ≤ CW1 * Real.exp (-t) := by
    intro t ht
    have heq : deriv afW t = -(afW t - 1) + afQS1Sq t * afPhiTail t := by
      rw [(hasDerivAt_afW t).deriv]; unfold afPhiTail; ring
    rw [heq]
    have hPhi_b := (af_top_core_deriv_bounds ht).2.2.2.2.2.2.2.2.2.1
    have hq_pos := (afQS1Sq_ramp_decay_bounds.1 t (by linarith)).1
    have h1 : |-(afW t - 1)| ≤ CW0 * Real.exp (-t) := by rw [abs_neg]; exact hW0_tail t ht
    have h2 : |afQS1Sq t * afPhiTail t| ≤ (15 * Cq0) * Real.exp (-t) := by
      rw [abs_mul, abs_of_pos hq_pos]
      calc afQS1Sq t * |afPhiTail t|
          ≤ (Cq0 * Real.exp (-t)) * 15 :=
            mul_le_mul (hq_le_exp1 t ht) hPhi_b (abs_nonneg _) (by positivity)
        _ = (15 * Cq0) * Real.exp (-t) := by ring
    have htri := abs_add_le (-(afW t - 1)) (afQS1Sq t * afPhiTail t)
    dsimp only [CW1]; linarith
  let CW2 : ℝ := CW1 + 10020 * Cq0
  have hW2_tail : ∀ t : ℝ, (91 / 4 : ℝ) ≤ t → |deriv (deriv afW) t| ≤ CW2 * Real.exp (-t) := by
    intro t ht
    have hev : deriv afW =ᶠ[𝓝 t] (fun s => (1 - afW s) + afQS1Sq s * afPhiTail s) :=
      Filter.eventually_of_mem univ_mem fun s _ => by
        rw [(hasDerivAt_afW s).deriv]; unfold afPhiTail; ring
    have hsig_top : afSigma t = (38 / 25 : ℝ) := afSigma_eq_top_of_ge ht
    have hq_d : HasDerivAt afQS1Sq (-(26 / 25 : ℝ) * afQS1Sq t) t := by
      unfold afQS1Sq
      have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t :=
        ((hasDerivAt_id t).const_mul (2 : ℝ)).congr_deriv (by ring)
      have hlin : HasDerivAt (fun s => 2 * s - 2 * afIsig s) (2 - 2 * afSigma t) t :=
        h1.sub ((hasDerivAt_afIsig t).const_mul (2 : ℝ))
      convert (hlin.exp).const_mul (3969 / 100 : ℝ) using 1
      rw [hsig_top]; ring
    have hW_d : HasDerivAt (fun s => 1 - afW s) (-deriv afW t) t :=
      ((contDiff_afW.differentiable (by simp) t).hasDerivAt).const_sub 1 |>.congr_deriv (by ring)
    have hcd_phi : ContDiff ℝ (⊤ : ℕ∞) afPhiTail := by
      unfold afPhiTail
      have hs : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (Real.sqrt (afW s))⁻¹) := by
        have hsq : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => Real.sqrt (afW s)) := by
          rw [contDiff_iff_contDiffAt]; intro s
          exact contDiff_afW.contDiffAt.sqrt (ne_of_gt (lt_of_lt_of_le (by norm_num) (afW_bounds s).1))
        rw [contDiff_iff_contDiffAt]; intro s
        exact hsq.contDiffAt.inv (ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) (afW_bounds s).1)))
      exact (contDiff_const.mul contDiff_afPi).mul
        (((((contDiff_const.mul contDiff_afSigma).sub contDiff_const).add
          ((contDiff_const.mul hs).mul contDiff_afT)).mul contDiff_afPi).sub
            (contDiff_const.mul (contDiff_afT.pow 2)))
    have hphi_d : HasDerivAt afPhiTail (deriv afPhiTail t) t :=
      (hcd_phi.differentiable (by simp) t).hasDerivAt
    have hddW : HasDerivAt (deriv afW)
        (-deriv afW t + ((-(26 / 25 : ℝ) * afQS1Sq t) * afPhiTail t + afQS1Sq t * deriv afPhiTail t)) t :=
      (hW_d.add (hq_d.mul hphi_d)).congr_of_eventuallyEq hev
    rw [hddW.deriv]
    have hcore := af_top_core_deriv_bounds ht
    have hPhi_b := hcore.2.2.2.2.2.2.2.2.2.1
    have hdPhi_b := hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hq_pos := (afQS1Sq_ramp_decay_bounds.1 t (by linarith)).1
    have hq_exp := hq_le_exp1 t ht
    have h1 : |-deriv afW t| ≤ CW1 * Real.exp (-t) := by rw [abs_neg]; exact hW1_tail t ht
    have h2 : |(-(26 / 25 : ℝ) * afQS1Sq t) * afPhiTail t| ≤ (20 * Cq0) * Real.exp (-t) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 26 / 25), abs_of_pos hq_pos]
      calc ((26 / 25 : ℝ) * afQS1Sq t) * |afPhiTail t|
          ≤ ((26 / 25 : ℝ) * (Cq0 * Real.exp (-t))) * 15 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hq_exp (by norm_num)) hPhi_b (abs_nonneg _) (by positivity)
        _ = (78 / 5 : ℝ) * (Cq0 * Real.exp (-t)) := by ring
        _ ≤ (20 : ℝ) * (Cq0 * Real.exp (-t)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (le_of_lt hCq0_pos) (le_of_lt (Real.exp_pos _)))
        _ = (20 * Cq0) * Real.exp (-t) := by ring
    have h3 : |afQS1Sq t * deriv afPhiTail t| ≤ (10000 * Cq0) * Real.exp (-t) := by
      rw [abs_mul, abs_of_pos hq_pos]
      calc afQS1Sq t * |deriv afPhiTail t|
          ≤ (Cq0 * Real.exp (-t)) * 10000 :=
            mul_le_mul hq_exp hdPhi_b (abs_nonneg _) (by positivity)
        _ = (10000 * Cq0) * Real.exp (-t) := by ring
    have ht1 := abs_add_le (-deriv afW t)
      ((-(26 / 25 : ℝ) * afQS1Sq t) * afPhiTail t + afQS1Sq t * deriv afPhiTail t)
    have ht2 := abs_add_le ((-(26 / 25 : ℝ) * afQS1Sq t) * afPhiTail t) (afQS1Sq t * deriv afPhiTail t)
    dsimp only [CW2]; linarith
  let CS0 : ℝ := 3 * Real.exp (-afIsig (91 / 4 : ℝ) + (38 / 25 : ℝ) * (91 / 4 : ℝ))
  have hS0_tail : ∀ t : ℝ, (91 / 4 : ℝ) ≤ t → |afS1 t| ≤ CS0 * Real.exp (-(38 / 25 : ℝ) * t) := by
    intro t ht
    unfold afS1
    rw [afIsig_linear_on_top ht, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (Real.exp_pos _)]
    dsimp only [CS0]
    rw [mul_assoc, ← Real.exp_add]
    apply le_of_eq; congr 2; ring
  let CS1 : ℝ := (38 / 25 : ℝ) * CS0
  have hS1_tail : ∀ t : ℝ, (91 / 4 : ℝ) ≤ t → |deriv afS1 t| ≤ CS1 * Real.exp (-(38 / 25 : ℝ) * t) := by
    intro t ht
    rw [(hasDerivAt_afS1 t).deriv, afSigma_eq_top_of_ge ht, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 38 / 25)]
    calc (38 / 25 : ℝ) * |afS1 t|
        ≤ (38 / 25 : ℝ) * (CS0 * Real.exp (-(38 / 25 : ℝ) * t)) :=
          mul_le_mul_of_nonneg_left (hS0_tail t ht) (by norm_num)
      _ = CS1 * Real.exp (-(38 / 25 : ℝ) * t) := by dsimp only [CS1]; ring
  exact ⟨afMassConst, KM, CW0, CW1, CW2, CS0, CS1,
    hafMassConst_pos, hafM_conv, hW0_tail, hW1_tail, hW2_tail, hS0_tail, hS1_tail⟩

/-- Strictly positive Schwarzschild ADM mass constant `afMassConst > 0`, `O(e^{-t/25})`
convergence of `e^t (1 - afW(t)) → afMassConst`, `O(e^{-t})` decay of `afW - 1, afW', afW''`,
`O(e^{-(38/25) t})` decay of `afS1, afS1'`, and global first-derivative bounds on `ℝ`. -/
theorem exists_afSeed_global_asymptotics :
    ∃ (afMassConst C_af : ℝ),
      0 < afMassConst ∧ 1 ≤ C_af ∧
      (∀ t : ℝ, (-1 : ℝ) ≤ t →
        |Real.exp t * (1 - afW t) - afMassConst| ≤ C_af * Real.exp (-(1 / 25 : ℝ) * t) ∧
        |afW t - 1| ≤ C_af * Real.exp (-t) ∧
        |deriv afW t| ≤ C_af * Real.exp (-t) ∧
        |deriv (deriv afW) t| ≤ C_af * Real.exp (-t) ∧
        |afS1 t| ≤ C_af * Real.exp (-(38 / 25 : ℝ) * t) ∧
        |deriv afS1 t| ≤ C_af * Real.exp (-(38 / 25 : ℝ) * t)) ∧
      (∀ t : ℝ,
        |deriv afSigma t| ≤ C_af ∧
        |deriv afW t| ≤ C_af ∧
        |deriv afPi t| ≤ C_af ∧
        |deriv afT t| ≤ C_af ∧
        |deriv afRho t| ≤ C_af) := by
  obtain ⟨afMassConst, KM, CW0, CW1, CW2, CS0, CS1,
    hafMassConst_pos, hafM_conv, hW0_tail, hW1_tail, hW2_tail, hS0_tail, hS1_tail⟩ :=
    af_tail_asymptotics
  -- Step 5: Extend from `[91/4, ∞)` to `[-1, ∞)` and global derivative bounds on `ℝ`.
  have hcM : Continuous (fun t => Real.exp t * (1 - afW t) - afMassConst) :=
    (Real.continuous_exp.mul (continuous_const.sub contDiff_afW.continuous)).sub continuous_const
  have hcW0 : Continuous (fun t => afW t - 1) := contDiff_afW.continuous.sub continuous_const
  have hcW1 : Continuous (deriv afW) :=
    (contDiff_afW.of_le (by simp)).continuous_deriv le_rfl
  have hcW2 : Continuous (deriv (deriv afW)) := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (deriv afW) := (contDiff_infty_iff_deriv.mp contDiff_afW).2
    exact (h1.of_le (by simp)).continuous_deriv le_rfl
  have hcS0 : Continuous afS1 := contDiff_afS1.continuous
  have hcS1 : Continuous (deriv afS1) :=
    (contDiff_afS1.of_le (by simp)).continuous_deriv le_rfl
  have hcSig1 : Continuous (deriv afSigma) :=
    (contDiff_afSigma.of_le (by simp)).continuous_deriv le_rfl
  have hcPi1 : Continuous (deriv afPi) :=
    (contDiff_afPi.of_le (by simp)).continuous_deriv le_rfl
  have hcT1 : Continuous (deriv afT) :=
    (contDiff_afT.of_le (by simp)).continuous_deriv le_rfl
  have hcRho1 : Continuous (deriv afRho) :=
    (contDiff_afRho.of_le (by simp)).continuous_deriv le_rfl
  obtain ⟨C0, hC0, hb0⟩ := extend_af_exp_decay (α := 1 / 25) hcM hafM_conv
  obtain ⟨C1, hC1, hb1⟩ := extend_af_exp_decay (α := 1) hcW0
    (fun t ht => by simpa using hW0_tail t ht)
  obtain ⟨C2, hC2, hb2⟩ := extend_af_exp_decay (α := 1) hcW1
    (fun t ht => by simpa using hW1_tail t ht)
  obtain ⟨C3, hC3, hb3⟩ := extend_af_exp_decay (α := 1) hcW2
    (fun t ht => by simpa using hW2_tail t ht)
  obtain ⟨C4, hC4, hb4⟩ := extend_af_exp_decay (α := 38 / 25) hcS0 hS0_tail
  obtain ⟨C5, hC5, hb5⟩ := extend_af_exp_decay (α := 38 / 25) hcS1 hS1_tail
  have hzero_neg : ∀ (f : ℝ → ℝ) (c : ℝ), (∀ s ≤ 0, f s = c) → ∀ t < 0, deriv f t = 0 := by
    intro f c hfc t ht
    have hev : f =ᶠ[𝓝 t] (fun _ => c) :=
      Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs => hfc s (le_of_lt hs)
    exact ((hasDerivAt_const t c).congr_of_eventuallyEq hev).deriv
  obtain ⟨C6, hC6, hb6⟩ := extend_af_global_bound hcSig1
    (hzero_neg afSigma 0 fun _ hs => (af_eq_kasner_of_nonpos hs).1)
    (fun t ht => by rw [(af_top_core_deriv_bounds ht).1, abs_zero])
  obtain ⟨C7, hC7, hb7⟩ := extend_af_global_bound hcW1
    (hzero_neg afW 1 fun _ hs => (af_eq_kasner_of_nonpos hs).2.2.1)
    (fun t ht => (af_top_core_deriv_bounds ht).2.2.2.2.2.2.2.2.2.2.1)
  obtain ⟨C8, hC8, hb8⟩ := extend_af_global_bound hcPi1
    (hzero_neg afPi (4 / 3) fun _ hs => (af_eq_kasner_of_nonpos hs).2.2.2.1)
    (fun t ht => (af_top_core_deriv_bounds ht).2.2.2.2.2.2.2.2.2.2.2.1)
  obtain ⟨C9, hC9, hb9⟩ := extend_af_global_bound hcT1
    (hzero_neg afT 1 fun _ hs => (af_eq_kasner_of_nonpos hs).2.2.2.2.1)
    (fun t ht => (af_top_core_deriv_bounds ht).2.2.2.2.2.2.2.2.2.2.2.2.1)
  obtain ⟨C10, hC10, hb10⟩ := extend_af_global_bound hcRho1
    (hzero_neg afRho (1 / 2) fun _ hs => (af_eq_kasner_of_nonpos hs).2.2.2.2.2)
    (fun t ht => (af_top_core_deriv_bounds ht).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  let C_af : ℝ := C0 + C1 + C2 + C3 + C4 + C5 + C6 + C7 + C8 + C9 + C10
  refine ⟨afMassConst, C_af, hafMassConst_pos, by dsimp only [C_af]; linarith,
    fun t ht => ?_, fun t => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hb0 t ht).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [C_af]; linarith) (le_of_lt (Real.exp_pos _)))
    · simpa using (hb1 t ht).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [C_af]; linarith) (le_of_lt (Real.exp_pos _)))
    · simpa using (hb2 t ht).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [C_af]; linarith) (le_of_lt (Real.exp_pos _)))
    · simpa using (hb3 t ht).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [C_af]; linarith) (le_of_lt (Real.exp_pos _)))
    · exact (hb4 t ht).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [C_af]; linarith) (le_of_lt (Real.exp_pos _)))
    · exact (hb5 t ht).trans
        (mul_le_mul_of_nonneg_right (by dsimp only [C_af]; linarith) (le_of_lt (Real.exp_pos _)))
  · exact ⟨(hb6 t).trans (by dsimp only [C_af]; linarith),
      (hb7 t).trans (by dsimp only [C_af]; linarith),
      (hb8 t).trans (by dsimp only [C_af]; linarith),
      (hb9 t).trans (by dsimp only [C_af]; linarith),
      (hb10 t).trans (by dsimp only [C_af]; linarith)⟩

end TruthMines.VacuumTrappedSurfaces
