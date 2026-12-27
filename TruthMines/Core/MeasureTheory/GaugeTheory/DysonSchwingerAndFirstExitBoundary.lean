module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TruthMines.Core.MeasureTheory.GaugeTheory.WindowPercolationAndFirstExit

/-!
# 4D `SU(2)` Dyson–Schwinger Specific-Heat Identity, Center-Vortex Pinch Non-Exclusion & First-Exit Structural Boundary

This module establishes the exact non-perturbative Dyson–Schwinger action-force and specific-heat
identities on `wilsonMeasure 2 L β` (`Lattice4DWilson`), audits their interaction with the
Tomboulis–Yaffe / eight-sector center-vortex pinch along the dynamic first-exit crossing strip, and
proves the decisive structural boundary theorem for the dynamic first-exit method:

1. **Exact `SU(2)` Haar & 4D `wilsonMeasure 2 L β` Dyson–Schwinger Action-Force and Variance Suite**:
   - `su2_pythagorean_lieDir_sq` & `su2_haar_dysonSchwinger_master`: differentiating left-Haar
     invariance on `sunHaar 2` along the three explicit `SU(2)` one-parameter subgroups yields the
     exact master identity
     `∫ [((Φ'(u) + K Φ(u))(1 - u²) - 3 u Φ(u)) exp(K u)] ∂(sunHaar 2) = 0`.
   - `su2_wilsonMeasure_dysonSchwinger_link`, `su2_wilsonMeasure_dysonSchwinger_global`,
     `totalForceSq_le_48_wilsonAction`, & `su2_wilsonMeasure_action_ge`: on every 4D periodic torus
     with `∀ μ, 2 ≤ L μ` and every `β : ℝ`,
     `12 * ∫ totalPlaquetteTrace ∂μ = β * ∫ totalForceSq ∂μ`, `0 ≤ totalForceSq U ≤ 48 * S₁(U)`,
     and `|𝒫| / (1 + 4 β) ≤ ∫ S₁ ∂μ` for all `β ≥ 0`.
   - `su2_wilsonMeasure_dysonSchwinger_variance` & `su2_wilsonMeasure_var_action_le_of_nonpos_cov`:
     `12 * Var_μ(S₁) = ∫ totalForceSq ∂μ + β * Cov_μ(U_tot, totalForceSq)`. Whenever
     `β * Cov_μ(U_tot, totalForceSq) ≤ 0`, `Var_μ(S₁) ≤ |𝒫| / β = O(L⁴)` strictly excludes
     `Θ(L⁸)` latent-heat coexistence; conversely (`dysonSchwinger_mixture_forceCov_eq`), any
     two-phase mixture satisfying first-order Dyson–Schwinger automatically acquires a positive
     inter-phase covariance jump `+12 p(1 - p)(ΔU)²` absorbing `12 Var_mix(S₁)` identically.

2. **Center-Vortex Pinch (`4 F_V < 1/8`) Non-Exclusion on the Eight-Sector Crossing Strip**:
   - `eightSector_strip_vortexPinch_and_blowup`: in an eight-sector electric-flux deconfining
     crossing (`1` neutral ground state + `7` non-neutral sectors of gap `V Δs (c - β)`), the
     sub-strip `[c - (log 400)/(V Δs), c - (log 240)/(V Δs)]` lies strictly inside the shape-4
     dyadic crossing strip `1/100 < A_V(β) < ½ log(17/16)` and satisfies the Tomboulis–Yaffe
     center-vortex pinch `4 F_V(β) < 1/8` everywhere, while its average squared secant slope
     exceeds `(V Δs) / 6000 → +∞`.

3. **Decisive First-Exit Structural Boundary & Relative Gap-Slope Sufficiency**:
   - `critGap_subextensive_excessVar_and_strip_blowup`: for a neutral-sector (`F_L ≡ 0`) transfer
     family `Z_L(β) = Λ₀(β)^L (1 + exp(-L κ (c - β)))` (`ν = 1`, Josephson exponent `α = -2 < 0`),
     the non-bulk excess variance satisfies `0 ≤ L² G_L^diag(β) ≤ (κ² / 4) L² = o(L⁴)` uniformly
     for **all** `β ∈ ℝ` (zero latent heat, zero specific-heat divergence, `Var(S₁) = O(L⁴)`
     everywhere), yet `[c - (log 80)/(κ L), c - (log 34)/(κ L)]` lies strictly inside
     `1/100 < A_L(β) < ½ log(17/16)` with average squared secant slope `> (κ L) / 4096 → +∞`.
   - `shapeFour_to_shapeTwo_diagVar_le_of_relSlope`: conversely, uniform relative gap-slope control
     `|Δ'_k(β)| ≤ B_max Δ_k(β)` (`|∂_β log ξ_k| ≤ B_max`) on `Σ₁(L) ≤ d` bounds the doubled-period
     diagonal variance `(2 L)² G_{2L}^diag(β) ≤ 4 B_max² d` with **zero** volume or mode-count
     prefactor.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Filter Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 1: Exact `SU(2)` Haar & 4D `wilsonMeasure 2 L β` Dyson–Schwinger Suite -/

section SU2DysonSchwinger

/-- Anti-Hermitian `su(2)` basis matrices `X₀ = quatMatrix2 0 (i/2)`, `X₁ = quatMatrix2 0 (1/2)`,
`X₂ = quatMatrix2 (i/2) 0` satisfying `X_a² = -(1/4) I₂`. -/
noncomputable def su2Gen (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  match a with
  | 0 => quatMatrix2 0 (Complex.I / 2)
  | 1 => quatMatrix2 0 (1 / 2)
  | 2 => quatMatrix2 (Complex.I / 2) 0

private theorem su2Gen_sq (a : Fin 3) :
    su2Gen a * su2Gen a = (-(1 / 4 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [su2Gen, quatMatrix2, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-- Explicit one-parameter `SU(2)` subgroups `R_a(t) = cos(t/2) I₂ + 2 sin(t/2) X_a ∈ SUN 2`. -/
noncomputable def su2Rot (a : Fin 3) (t : ℝ) : SUN 2 :=
  match a with
  | 0 => quatToSUN2 (Real.cos (t / 2)) (Complex.I * Real.sin (t / 2)) (by
      rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq (t / 2))
  | 1 => quatToSUN2 (Real.cos (t / 2)) (Real.sin (t / 2)) (by
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq (t / 2))
  | 2 => quatToSUN2 ((Real.cos (t / 2) : ℂ) + (Real.sin (t / 2) : ℂ) * Complex.I) 0 (by
      rw [← Complex.normSq_eq_norm_sq, norm_zero]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      have hcs := Real.cos_sq_add_sin_sq (t / 2)
      nlinarith)

private theorem su2Rot_val_eq (a : Fin 3) (t : ℝ) :
    (su2Rot a t).1 = (Real.cos (t / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (2 * Real.sin (t / 2) : ℂ) • su2Gen a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [su2Rot, su2Gen, quatToSUN2, quatMatrix2, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    ring

/-- Directional Lie-derivative trace observable `½ Re Tr(X_a M)` on `SUN 2`. -/
noncomputable def su2LieDir (a : Fin 3) (M : SUN 2) : ℝ :=
  (su2Gen a * M.1).trace.re / 2

theorem continuous_su2LieDir (a : Fin 3) : Continuous (su2LieDir a) := by
  unfold su2LieDir
  have hentry (i j : Fin 2) : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) := by
    change Continuous (fun M : Fin 2 → Fin 2 → ℂ => M i j)
    exact (continuous_apply j).comp (continuous_apply i)
  have hmul_c : Continuous (fun M : SUN 2 => su2Gen a * M.1) := by
    refine continuous_matrix fun i j => ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((continuous_const.mul ((hentry 0 j).comp continuous_subtype_val)).add
      (continuous_const.mul ((hentry 1 j).comp continuous_subtype_val)))
  have htr : Continuous (fun M : SUN 2 => (su2Gen a * M.1).trace.re) := by
    have hsum : (fun M : SUN 2 => (su2Gen a * M.1).trace.re) =
        fun M => ((su2Gen a * M.1) 0 0).re + ((su2Gen a * M.1) 1 1).re := by
      funext M; simp [Matrix.trace, Fin.sum_univ_two]
    rw [hsum]
    exact (Complex.continuous_re.comp ((hentry 0 0).comp hmul_c)).add
      (Complex.continuous_re.comp ((hentry 1 1).comp hmul_c))
  exact htr.div_const 2

private theorem su2HalfReTr_su2Rot_mul (a : Fin 3) (t : ℝ) (M : SUN 2) :
    su2HalfReTr (su2Rot a t * M) =
      Real.cos (t / 2) * su2HalfReTr M + 2 * Real.sin (t / 2) * su2LieDir a M := by
  unfold su2HalfReTr su2LieDir
  change ((su2Rot a t).1 * M.1).trace.re / 2 = _
  rw [su2Rot_val_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
  have h2 : (2 * (Real.sin (t / 2) : ℂ)) = ((2 * Real.sin (t / 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h2]
  simp only [Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

private theorem su2LieDir_su2Rot_mul (a : Fin 3) (t : ℝ) (M : SUN 2) :
    su2LieDir a (su2Rot a t * M) =
      Real.cos (t / 2) * su2LieDir a M - (1 / 2) * Real.sin (t / 2) * su2HalfReTr M := by
  unfold su2HalfReTr su2LieDir
  change (su2Gen a * ((su2Rot a t).1 * M.1)).trace.re / 2 = _
  rw [su2Rot_val_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    ← Matrix.mul_assoc (su2Gen a) (su2Gen a) M.1, su2Gen_sq a, Matrix.smul_mul, Matrix.one_mul,
    smul_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
  have hcoef : (2 * (Real.sin (t / 2) : ℂ)) * (-(1 / 4 : ℂ)) =
      ((-(1 / 2 * Real.sin (t / 2)) : ℝ) : ℂ) := by push_cast; ring
  rw [hcoef]
  simp only [Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

/-- **Exact Quaternion Pythagorean Force Identity on `SU(2)`**:
For every `M : SUN 2`, `4 * ∑ a : Fin 3, (su2LieDir a M) ^ 2 = 1 - (su2HalfReTr M) ^ 2`. -/
theorem su2_pythagorean_lieDir_sq (M : SUN 2) :
    4 * ∑ a : Fin 3, (su2LieDir a M) ^ 2 = 1 - (su2HalfReTr M) ^ 2 := by
  obtain ⟨h11, h10, hnorm⟩ := sun2_entries_eq M
  have hnorm_re : (M.1 0 0).re ^ 2 + (M.1 0 0).im ^ 2 +
      ((M.1 0 1).re ^ 2 + (M.1 0 1).im ^ 2) = 1 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply] at hnorm
    nlinarith
  have htr : su2HalfReTr M = (M.1 0 0).re := by
    unfold su2HalfReTr
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, h11, Complex.star_def,
      Complex.add_re, Complex.conj_re]
    ring
  have hd0 : su2LieDir 0 M = -(M.1 0 1).im / 2 := by
    unfold su2LieDir
    simp only [su2Gen, quatMatrix2, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      h10, Complex.star_def, zero_mul, zero_add, Complex.add_re, Complex.mul_re,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
      Complex.zero_re, Complex.zero_im]
    ring
  have hd1 : su2LieDir 1 M = -(M.1 0 1).re / 2 := by
    unfold su2LieDir
    simp only [su2Gen, quatMatrix2, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      h10, Complex.star_def, zero_mul, zero_add, Complex.add_re, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
      Complex.zero_re, Complex.zero_im]
    norm_num
    ring
  have hd2 : su2LieDir 2 M = -(M.1 0 0).im / 2 := by
    unfold su2LieDir
    simp only [su2Gen, quatMatrix2, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      h11, Complex.star_def, zero_mul, add_zero, Complex.add_re, Complex.mul_re,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
      Complex.zero_re, Complex.zero_im]
    ring
  rw [Fin.sum_univ_three, hd0, hd1, hd2, htr]
  nlinarith [hnorm_re]

/-- **Exact `SU(2)` Haar Dyson–Schwinger Master Identity**:
For any coupling concentration `K : ℝ`, orientation `V : SUN 2`, and `C¹` test function `Φ : ℝ → ℝ`
with continuous derivative `Φ'`,
`∫ g, ((Φ'(u g) + K * Φ(u g)) * (1 - (u g)²) - 3 * (u g) * Φ(u g)) * exp(K * u g) ∂(sunHaar 2) = 0`,
where `u g = su2HalfReTr (g * V⁻¹)`. -/
theorem su2_haar_dysonSchwinger_master (K : ℝ) (V : SUN 2)
    {Φ Φ' : ℝ → ℝ} (hΦ_cont : Continuous Φ) (hΦ'_cont : Continuous Φ')
    (hΦ_deriv : ∀ x : ℝ, HasDerivAt Φ (Φ' x) x) :
    (∫ g : SUN 2,
        ((Φ' (su2HalfReTr (g * V⁻¹)) + K * Φ (su2HalfReTr (g * V⁻¹))) *
            (1 - (su2HalfReTr (g * V⁻¹)) ^ 2) -
          3 * su2HalfReTr (g * V⁻¹) * Φ (su2HalfReTr (g * V⁻¹))) *
          Real.exp (K * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2)) = 0 := by
  -- Differentiate left-Haar invariance along each `su2Rot a t` (`a : Fin 3`) at `t = 0`:
  have hdir (a : Fin 3) :
      (∫ g : SUN 2,
          ((Φ' (su2HalfReTr (g * V⁻¹)) + K * Φ (su2HalfReTr (g * V⁻¹))) *
              (su2LieDir a (g * V⁻¹)) ^ 2 -
            (1 / 4 : ℝ) * su2HalfReTr (g * V⁻¹) * Φ (su2HalfReTr (g * V⁻¹))) *
            Real.exp (K * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2)) = 0 := by
    let u0 : SUN 2 → ℝ := fun g => su2HalfReTr (g * V⁻¹)
    let v0 : SUN 2 → ℝ := fun g => su2LieDir a (g * V⁻¹)
    let u_t : ℝ → SUN 2 → ℝ := fun t g => Real.cos (t / 2) * u0 g + 2 * Real.sin (t / 2) * v0 g
    let v_t : ℝ → SUN 2 → ℝ := fun t g =>
      Real.cos (t / 2) * v0 g - (1 / 2) * Real.sin (t / 2) * u0 g
    let F : ℝ → SUN 2 → ℝ := fun t g => Φ (u_t t g) * v_t t g * Real.exp (K * u_t t g)
    let F' : ℝ → SUN 2 → ℝ := fun t g =>
      ((Φ' (u_t t g) + K * Φ (u_t t g)) * (v_t t g) ^ 2 -
        (1 / 4 : ℝ) * u_t t g * Φ (u_t t g)) * Real.exp (K * u_t t g)
    have hu0_c : Continuous u0 := continuous_su2HalfReTr.comp (continuous_mul_const V⁻¹)
    have hv0_c : Continuous v0 := (continuous_su2LieDir a).comp (continuous_mul_const V⁻¹)
    have hut_c : Continuous (fun p : ℝ × SUN 2 => u_t p.1 p.2) :=
      ((Real.continuous_cos.comp (continuous_fst.div_const 2)).mul (hu0_c.comp continuous_snd)).add
        ((continuous_const.mul (Real.continuous_sin.comp (continuous_fst.div_const 2))).mul
          (hv0_c.comp continuous_snd))
    have hvt_c : Continuous (fun p : ℝ × SUN 2 => v_t p.1 p.2) :=
      ((Real.continuous_cos.comp (continuous_fst.div_const 2)).mul (hv0_c.comp continuous_snd)).sub
        ((continuous_const.mul (Real.continuous_sin.comp (continuous_fst.div_const 2))).mul
          (hu0_c.comp continuous_snd))
    have hF_c (t : ℝ) : Continuous (F t) := by
      have hut1 : Continuous (u_t t) := hut_c.comp (continuous_const.prodMk continuous_id)
      have hvt1 : Continuous (v_t t) := hvt_c.comp (continuous_const.prodMk continuous_id)
      exact ((hΦ_cont.comp hut1).mul hvt1).mul (Real.continuous_exp.comp (continuous_const.mul hut1))
    have hF'_joint : Continuous (fun p : ℝ × SUN 2 => F' p.1 p.2) := by
      exact ((((hΦ'_cont.comp hut_c).add (continuous_const.mul (hΦ_cont.comp hut_c))).mul
        (hvt_c.pow 2)).sub ((continuous_const.mul hut_c).mul (hΦ_cont.comp hut_c))).mul
        (Real.continuous_exp.comp (continuous_const.mul hut_c))
    have hDF (g : SUN 2) (t : ℝ) : HasDerivAt (fun s => F s g) (F' t g) t := by
      have h_half : HasDerivAt (fun s : ℝ => s / 2) (1 / 2 : ℝ) t := by
        simpa using (hasDerivAt_id t).div_const (2 : ℝ)
      have hcos : HasDerivAt (fun s : ℝ => Real.cos (s / 2)) (-Real.sin (t / 2) * (1 / 2)) t := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_cos (t / 2)).comp t h_half
      have hsin : HasDerivAt (fun s : ℝ => Real.sin (s / 2)) (Real.cos (t / 2) * (1 / 2)) t := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_sin (t / 2)).comp t h_half
      have hu_d : HasDerivAt (fun s => u_t s g) (v_t t g) t := by
        have h1 := (hcos.mul_const (u0 g)).fun_add ((hsin.const_mul 2).mul_const (v0 g))
        convert h1 using 1
        dsimp only [v_t]; ring
      have hv_d : HasDerivAt (fun s => v_t s g) (-(1 / 4 : ℝ) * u_t t g) t := by
        have h1 := (hcos.mul_const (v0 g)).fun_sub ((hsin.const_mul (1 / 2 : ℝ)).mul_const (u0 g))
        convert h1 using 1
        dsimp only [u_t]; ring
      have hΦ_d : HasDerivAt (fun s => Φ (u_t s g)) (Φ' (u_t t g) * v_t t g) t := by
        simpa only [Function.comp_def] using (hΦ_deriv (u_t t g)).comp t hu_d
      have hexp_d : HasDerivAt (fun s => Real.exp (K * u_t s g))
          (Real.exp (K * u_t t g) * (K * v_t t g)) t := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_exp (K * u_t t g)).comp t (hu_d.const_mul K)
      have hprod := (hΦ_d.fun_mul hv_d).fun_mul hexp_d
      convert hprod using 1
      dsimp only [F']
      ring
    have hCpt := (isCompact_closedBall (0 : ℝ) 1).prod
      (isCompact_univ : IsCompact (Set.univ : Set (SUN 2)))
    obtain ⟨C, hC⟩ := hCpt.exists_bound_of_continuousOn hF'_joint.continuousOn
    have hInt := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := sunHaar 2) (F := F) (F' := F') (s := Metric.ball (0 : ℝ) 1) (bound := fun _ => C)
      (Metric.ball_mem_nhds 0 zero_lt_one)
      (Eventually.of_forall fun t => (hF_c t).aestronglyMeasurable)
      ((hF_c 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hF'_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun g t ht => hC (t, g) ⟨Metric.ball_subset_closedBall ht, mem_univ g⟩)
      (integrable_const C)
      (Eventually.of_forall fun g t _ => hDF g t)).2
    have hConst (t : ℝ) : (∫ g : SUN 2, F t g ∂(sunHaar 2)) = ∫ g : SUN 2, F 0 g ∂(sunHaar 2) := by
      have hrot_eq : F t = fun g : SUN 2 => F 0 (su2Rot a t * g) := by
        funext g
        have hu_eq : u_t t g = u_t 0 (su2Rot a t * g) := by
          dsimp only [u_t, u0, v0]
          rw [mul_assoc (su2Rot a t) g V⁻¹, su2HalfReTr_su2Rot_mul]
          simp [Real.cos_zero, Real.sin_zero]
        have hv_eq : v_t t g = v_t 0 (su2Rot a t * g) := by
          dsimp only [v_t, u0, v0]
          rw [mul_assoc (su2Rot a t) g V⁻¹, su2LieDir_su2Rot_mul]
          simp [Real.cos_zero, Real.sin_zero]
        dsimp only [F]
        rw [hu_eq, hv_eq]
      rw [hrot_eq]
      exact integral_mul_left_eq_self (F 0) (su2Rot a t)
    simp_rw [hConst] at hInt
    have hz := hInt.unique (hasDerivAt_const (0 : ℝ) (∫ g : SUN 2, F 0 g ∂(sunHaar 2)))
    have hF'0 : F' 0 = fun g : SUN 2 =>
        ((Φ' (u0 g) + K * Φ (u0 g)) * (v0 g) ^ 2 -
          (1 / 4 : ℝ) * u0 g * Φ (u0 g)) * Real.exp (K * u0 g) := by
      funext g
      dsimp only [F', u_t, v_t]
      simp [Real.cos_zero, Real.sin_zero]
    rw [hF'0] at hz
    dsimp only [u0, v0] at hz
    exact hz
  -- Sum `4 * hdir a` over `a : Fin 3` and apply `su2_pythagorean_lieDir_sq`:
  have hsum_zero : ∑ a : Fin 3, 4 * (∫ g : SUN 2,
      ((Φ' (su2HalfReTr (g * V⁻¹)) + K * Φ (su2HalfReTr (g * V⁻¹))) *
          (su2LieDir a (g * V⁻¹)) ^ 2 -
        (1 / 4 : ℝ) * su2HalfReTr (g * V⁻¹) * Φ (su2HalfReTr (g * V⁻¹))) *
        Real.exp (K * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2)) = 0 :=
    Finset.sum_eq_zero fun a _ => by rw [hdir a, mul_zero]
  have hint_a (a : Fin 3) : Integrable (fun g : SUN 2 =>
      4 * (((Φ' (su2HalfReTr (g * V⁻¹)) + K * Φ (su2HalfReTr (g * V⁻¹))) *
          (su2LieDir a (g * V⁻¹)) ^ 2 -
        (1 / 4 : ℝ) * su2HalfReTr (g * V⁻¹) * Φ (su2HalfReTr (g * V⁻¹))) *
        Real.exp (K * su2HalfReTr (g * V⁻¹)))) (sunHaar 2) := by
    have hu_c : Continuous (fun g : SUN 2 => su2HalfReTr (g * V⁻¹)) :=
      continuous_su2HalfReTr.comp (continuous_mul_const V⁻¹)
    have hv_c : Continuous (fun g : SUN 2 => su2LieDir a (g * V⁻¹)) :=
      (continuous_su2LieDir a).comp (continuous_mul_const V⁻¹)
    exact (continuous_const.mul (((((hΦ'_cont.comp hu_c).add
      (continuous_const.mul (hΦ_cont.comp hu_c))).mul (hv_c.pow 2)).sub
      ((continuous_const.mul hu_c).mul (hΦ_cont.comp hu_c))).mul
      (Real.continuous_exp.comp (continuous_const.mul hu_c)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [← integral_const_mul] at hsum_zero
  rw [← integral_finsetSum Finset.univ fun a _ => hint_a a] at hsum_zero
  have hpoint_eq : (fun g : SUN 2 => ∑ a : Fin 3,
        4 * (((Φ' (su2HalfReTr (g * V⁻¹)) + K * Φ (su2HalfReTr (g * V⁻¹))) *
            (su2LieDir a (g * V⁻¹)) ^ 2 -
          (1 / 4 : ℝ) * su2HalfReTr (g * V⁻¹) * Φ (su2HalfReTr (g * V⁻¹))) *
          Real.exp (K * su2HalfReTr (g * V⁻¹)))) =
      fun g : SUN 2 =>
        ((Φ' (su2HalfReTr (g * V⁻¹)) + K * Φ (su2HalfReTr (g * V⁻¹))) *
            (1 - (su2HalfReTr (g * V⁻¹)) ^ 2) -
          3 * su2HalfReTr (g * V⁻¹) * Φ (su2HalfReTr (g * V⁻¹))) *
          Real.exp (K * su2HalfReTr (g * V⁻¹)) := by
    funext g
    have hpyth := su2_pythagorean_lieDir_sq (g * V⁻¹)
    calc
      ∑ a : Fin 3,
          4 * (((Φ' (su2HalfReTr (g * V⁻¹)) + K * Φ (su2HalfReTr (g * V⁻¹))) *
              (su2LieDir a (g * V⁻¹)) ^ 2 -
            (1 / 4 : ℝ) * su2HalfReTr (g * V⁻¹) * Φ (su2HalfReTr (g * V⁻¹))) *
            Real.exp (K * su2HalfReTr (g * V⁻¹)))
          = ((Φ' (su2HalfReTr (g * V⁻¹)) + K * Φ (su2HalfReTr (g * V⁻¹))) *
                (4 * ∑ a : Fin 3, (su2LieDir a (g * V⁻¹)) ^ 2) -
              3 * su2HalfReTr (g * V⁻¹) * Φ (su2HalfReTr (g * V⁻¹))) *
              Real.exp (K * su2HalfReTr (g * V⁻¹)) := by
                rw [Fin.sum_univ_three, Fin.sum_univ_three]; ring
      _ = ((Φ' (su2HalfReTr (g * V⁻¹)) + K * Φ (su2HalfReTr (g * V⁻¹))) *
              (1 - (su2HalfReTr (g * V⁻¹)) ^ 2) -
            3 * su2HalfReTr (g * V⁻¹) * Φ (su2HalfReTr (g * V⁻¹))) *
            Real.exp (K * su2HalfReTr (g * V⁻¹)) := by rw [hpyth]
  rwa [hpoint_eq] at hsum_zero

/-- Master single-link Dyson–Schwinger consequence for affine profiles `Φ(u) = c₀ + c₁ * u`:
`∫ ((c₁ + K * (c₀ + c₁ * u)) * (1 - u²) - 3 * u * (c₀ + c₁ * u)) * exp(K * u) ∂(sunHaar 2) = 0`. -/
theorem su2_haar_dysonSchwinger_affine (K c₀ c₁ : ℝ) (V : SUN 2) :
    (∫ g : SUN 2,
        ((c₁ + K * (c₀ + c₁ * su2HalfReTr (g * V⁻¹))) *
            (1 - (su2HalfReTr (g * V⁻¹)) ^ 2) -
          3 * su2HalfReTr (g * V⁻¹) * (c₀ + c₁ * su2HalfReTr (g * V⁻¹))) *
          Real.exp (K * su2HalfReTr (g * V⁻¹)) ∂(sunHaar 2)) = 0 := by
  refine su2_haar_dysonSchwinger_master K V
    (Φ := fun x => c₀ + c₁ * x) (Φ' := fun _ => c₁)
    (continuous_const.add (continuous_const.mul continuous_id))
    continuous_const (fun x => ?_)
  have hd := (hasDerivAt_const x c₀).fun_add ((hasDerivAt_id x).const_mul c₁)
  simpa using hd

private theorem shiftSite_ne_self_of_ge2 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (z : Site4D L) (ρ : Fin 4) :
    shiftSite z ρ ≠ z := by
  intro h
  have h1 := congrFun h ρ
  simp only [shiftSite, Function.update_self] at h1
  have h0 : (1 : ZMod (L ρ)) = 0 := by linear_combination h1
  have hv := congrArg ZMod.val h0
  have hlt : 1 < L ρ := lt_of_lt_of_le (by decide : 1 < 2) (hge2 ρ)
  rw [ZMod.val_one'' (ne_of_gt hlt), ZMod.val_zero] at hv
  omega

/-- Every elementary 4D plaquette has `4` distinct boundary links when `∀ μ, 2 ≤ L μ`. -/
theorem card_plaquetteEdgeSet_eq_four {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (p : Plaquette4D L) :
    (plaquetteEdgeSet p).card = 4 := by
  rcases p with ⟨⟨z, α, γ⟩, hlt⟩
  have hαγ : α ≠ γ := ne_of_lt hlt
  have hsh_α : shiftSite z α ≠ z := shiftSite_ne_self_of_ge2 hge2 z α
  have hsh_γ : shiftSite z γ ≠ z := shiftSite_ne_self_of_ge2 hge2 z γ
  have h12 : ((z, α) : Link4D L) ≠ (shiftSite z α, γ) := fun h => hαγ (Prod.mk.inj h).2
  have h13 : ((z, α) : Link4D L) ≠ (shiftSite z γ, α) := fun h => hsh_γ (Prod.mk.inj h).1.symm
  have h14 : ((z, α) : Link4D L) ≠ (z, γ) := fun h => hαγ (Prod.mk.inj h).2
  have h23 : ((shiftSite z α, γ) : Link4D L) ≠ (shiftSite z γ, α) :=
    fun h => hαγ.symm (Prod.mk.inj h).2
  have h24 : ((shiftSite z α, γ) : Link4D L) ≠ (z, γ) := fun h => hsh_α (Prod.mk.inj h).1
  have h34 : ((shiftSite z γ, α) : Link4D L) ≠ (z, γ) := fun h => hαγ (Prod.mk.inj h).2
  unfold plaquetteEdgeSet
  dsimp only
  have nm1 : ((z, α) : Link4D L) ∉
      ({(shiftSite z α, γ), (shiftSite z γ, α), (z, γ)} : Finset (Link4D L)) := by
    simp [h12, h13, h14]
  have nm2 : ((shiftSite z α, γ) : Link4D L) ∉
      ({(shiftSite z γ, α), (z, γ)} : Finset (Link4D L)) := by
    simp [h23, h24]
  have nm3 : ((shiftSite z γ, α) : Link4D L) ∉ ({(z, γ)} : Finset (Link4D L)) := by
    simp [h34]
  rw [Finset.card_insert_of_notMem nm1, Finset.card_insert_of_notMem nm2,
    Finset.card_insert_of_notMem nm3, Finset.card_singleton]

/-- Double counting over link-plaquette incidence on a 4D periodic torus (`∀ μ, 2 ≤ L μ`):
`∑ e : Link4D L, ∑ p ∈ incidentPlaquettes e, f p = 4 * ∑ p : Plaquette4D L, f p`. -/
theorem sum_incidentPlaquettes_eq_four_mul {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (f : Plaquette4D L → ℝ) :
    (∑ e : Link4D L, ∑ p ∈ incidentPlaquettes e, f p) =
      4 * ∑ p : Plaquette4D L, f p := by
  have hrew : ∀ e : Link4D L,
      (∑ p ∈ incidentPlaquettes e, f p) =
        ∑ p : Plaquette4D L, if e ∈ plaquetteEdgeSet p then f p else 0 := by
    intro e
    unfold incidentPlaquettes
    rw [Finset.sum_filter]
  simp_rw [hrew]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_filter]
  have hfeq : Finset.univ.filter (fun e : Link4D L => e ∈ plaquetteEdgeSet p) =
      plaquetteEdgeSet p := by
    ext e; simp
  rw [hfeq, Finset.sum_const, nsmul_eq_mul, card_plaquetteEdgeSet_eq_four hge2 p]
  norm_num

/-- Total normalized plaquette trace `U_tot(U) = ∑ p, ½ Re Tr(U_p)`, satisfying
`wilsonAction 1 U = |𝒫| - totalPlaquetteTrace U`. -/
noncomputable def totalPlaquetteTrace {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig 2 L) : ℝ :=
  ∑ p : Plaquette4D L, su2HalfReTr (plaquetteHolonomy U p)

theorem wilsonAction_one_eq_card_sub_totalPlaquetteTrace {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig 2 L) :
    wilsonAction 1 U = (Fintype.card (Plaquette4D L) : ℝ) - totalPlaquetteTrace U := by
  unfold wilsonAction totalPlaquetteTrace su2HalfReTr
  simp only [Nat.cast_ofNat, one_mul, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

theorem continuous_totalPlaquetteTrace {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] :
    Continuous (totalPlaquetteTrace (L := L)) :=
  continuous_finsetSum _ fun p _ =>
    continuous_su2HalfReTr.comp (continuous_plaquetteHolonomy p)

/-- Incident plaquette projection `X_e(U) = ∑_{p ∋ e} ½ Re Tr(U_p)` at link `e`. -/
noncomputable def linkStapleProj {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig 2 L) (e : Link4D L) : ℝ :=
  ∑ p ∈ incidentPlaquettes e, su2HalfReTr (plaquetteHolonomy U p)

theorem continuous_linkStapleProj {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (e : Link4D L) :
    Continuous (fun U : GaugeConfig 2 L => linkStapleProj U e) :=
  continuous_finsetSum _ fun p _ =>
    continuous_su2HalfReTr.comp (continuous_plaquetteHolonomy p)

theorem sum_linkStapleProj_eq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (U : GaugeConfig 2 L) :
    (∑ e : Link4D L, linkStapleProj U e) = 4 * totalPlaquetteTrace U :=
  sum_incidentPlaquettes_eq_four_mul hge2 (fun p => su2HalfReTr (plaquetteHolonomy U p))

/-- Matrix staple sum `∑_{p ∋ e} stapleOfPlaquette U e p` and its squared quaternion norm
`κ_e(U)² = ‖M₀₀‖² + ‖M₀₁‖²`. -/
noncomputable def linkStapleMatrix {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig 2 L) (e : Link4D L) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ p ∈ incidentPlaquettes e, (stapleOfPlaquette U e p).1

noncomputable def linkStapleNormSq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig 2 L) (e : Link4D L) : ℝ :=
  ‖(linkStapleMatrix U e) 0 0‖ ^ 2 + ‖(linkStapleMatrix U e) 0 1‖ ^ 2

/-- Squared `SU(2)` link color-force `4 ‖F̂_e(U)‖² = κ_e(U)² - X_e(U)²` and global force sum
`D_force(U) = ∑_e (κ_e(U)² - X_e(U)²)`. -/
noncomputable def linkForceSq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig 2 L) (e : Link4D L) : ℝ :=
  linkStapleNormSq U e - (linkStapleProj U e) ^ 2

noncomputable def totalForceSq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (U : GaugeConfig 2 L) : ℝ :=
  ∑ e : Link4D L, linkForceSq U e

private theorem continuous_eval_link {L : Fin 4 → ℕ} (e' : Link4D L) :
    Continuous (fun U : GaugeConfig 2 L => U e') := by
  change Continuous (fun U : Link4D L → SUN 2 => U e')
  exact continuous_apply e'

private theorem continuous_stapleOfPlaquette {L : Fin 4 → ℕ}
    (e : Link4D L) (p : Plaquette4D L) :
    Continuous (fun U : GaugeConfig 2 L => stapleOfPlaquette U e p) := by
  let z := p.1.1
  let α := p.1.2.1
  let γ := p.1.2.2
  by_cases h1 : e = (z, α)
  · have heq : (fun U : GaugeConfig 2 L => stapleOfPlaquette U e p) =
        fun U => U (shiftSite z α, γ) * (U (shiftSite z γ, α))⁻¹ * (U (z, γ))⁻¹ := by
      funext U; unfold stapleOfPlaquette; dsimp only
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    rw [heq]
    exact (((continuous_eval_link (shiftSite z α, γ)).mul
      (continuous_eval_link (shiftSite z γ, α)).inv).mul
      (continuous_eval_link (z, γ)).inv)
  · by_cases h2 : e = (shiftSite z α, γ)
    · have heq : (fun U : GaugeConfig 2 L => stapleOfPlaquette U e p) =
          fun U => (U (shiftSite z γ, α))⁻¹ * (U (z, γ))⁻¹ * U (z, α) := by
        funext U; unfold stapleOfPlaquette; dsimp only
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
      rw [heq]
      exact (((continuous_eval_link (shiftSite z γ, α)).inv.mul
        (continuous_eval_link (z, γ)).inv).mul
        (continuous_eval_link (z, α)))
    · by_cases h3 : e = (shiftSite z γ, α)
      · have heq : (fun U : GaugeConfig 2 L => stapleOfPlaquette U e p) =
            fun U => (U (shiftSite z α, γ))⁻¹ * (U (z, α))⁻¹ * U (z, γ) := by
          funext U; unfold stapleOfPlaquette; dsimp only
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false h2),
            ite_eq_left_of_eq_true _ _ (eq_true h3)]
        rw [heq]
        exact (((continuous_eval_link (shiftSite z α, γ)).inv.mul
          (continuous_eval_link (z, α)).inv).mul
          (continuous_eval_link (z, γ)))
      · have heq : (fun U : GaugeConfig 2 L => stapleOfPlaquette U e p) =
            fun U => U (shiftSite z γ, α) * (U (shiftSite z α, γ))⁻¹ * (U (z, α))⁻¹ := by
          funext U; unfold stapleOfPlaquette; dsimp only
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false h2),
            ite_eq_right_of_eq_false _ _ (eq_false h3)]
        rw [heq]
        exact (((continuous_eval_link (shiftSite z γ, α)).mul
          (continuous_eval_link (shiftSite z α, γ)).inv).mul
          (continuous_eval_link (z, α)).inv)

theorem continuous_linkStapleNormSq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (e : Link4D L) :
    Continuous (fun U : GaugeConfig 2 L => linkStapleNormSq U e) := by
  unfold linkStapleNormSq linkStapleMatrix
  have hentry (j : Fin 2) : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 j) := by
    change Continuous (fun M : Fin 2 → Fin 2 → ℂ => M 0 j)
    exact (continuous_apply j).comp (continuous_apply 0)
  have hmat : Continuous (fun U : GaugeConfig 2 L =>
      ∑ p ∈ incidentPlaquettes e, (stapleOfPlaquette U e p).1) :=
    continuous_finsetSum _ fun p _ =>
      continuous_subtype_val.comp (continuous_stapleOfPlaquette e p)
  exact ((continuous_norm.comp ((hentry 0).comp hmat)).pow 2).add
    ((continuous_norm.comp ((hentry 1).comp hmat)).pow 2)

theorem continuous_linkForceSq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (e : Link4D L) :
    Continuous (fun U : GaugeConfig 2 L => linkForceSq U e) :=
  (continuous_linkStapleNormSq e).sub ((continuous_linkStapleProj e).pow 2)

theorem continuous_totalForceSq {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] :
    Continuous (totalForceSq (L := L)) :=
  continuous_finsetSum _ fun e _ => continuous_linkForceSq e

private theorem stapleOfPlaquette_update_self {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (U : GaugeConfig 2 L) (e : Link4D L) (g : SUN 2)
    {p : Plaquette4D L} (hp : p ∈ incidentPlaquettes e) :
    stapleOfPlaquette (Function.update U e g) e p = stapleOfPlaquette U e p := by
  rw [incidentPlaquettes, Finset.mem_filter] at hp
  have hp_mem := hp.2
  rcases p with ⟨⟨z, α, γ⟩, hlt⟩
  have hαγ : α ≠ γ := ne_of_lt hlt
  have hsh_α : shiftSite z α ≠ z := shiftSite_ne_self_of_ge2 hge2 z α
  have hsh_γ : shiftSite z γ ≠ z := shiftSite_ne_self_of_ge2 hge2 z γ
  have h12 : ((z, α) : Link4D L) ≠ (shiftSite z α, γ) := fun h => hαγ (Prod.mk.inj h).2
  have h13 : ((z, α) : Link4D L) ≠ (shiftSite z γ, α) := fun h => hsh_γ (Prod.mk.inj h).1.symm
  have h14 : ((z, α) : Link4D L) ≠ (z, γ) := fun h => hαγ (Prod.mk.inj h).2
  have h23 : ((shiftSite z α, γ) : Link4D L) ≠ (shiftSite z γ, α) :=
    fun h => hαγ.symm (Prod.mk.inj h).2
  have h24 : ((shiftSite z α, γ) : Link4D L) ≠ (z, γ) := fun h => hsh_α (Prod.mk.inj h).1
  have h34 : ((shiftSite z γ, α) : Link4D L) ≠ (z, γ) := fun h => hαγ (Prod.mk.inj h).2
  simp only [plaquetteEdgeSet, Finset.mem_insert, Finset.mem_singleton] at hp_mem
  rcases hp_mem with rfl | rfl | rfl | rfl
  · unfold stapleOfPlaquette; dsimp only; simp only [↓reduceIte]
    rw [Function.update_of_ne h12.symm, Function.update_of_ne h13.symm,
      Function.update_of_ne h14.symm]
  · unfold stapleOfPlaquette; dsimp only; simp only [h12.symm, ↓reduceIte]
    rw [Function.update_of_ne h23.symm, Function.update_of_ne h24.symm, Function.update_of_ne h12]
  · unfold stapleOfPlaquette; dsimp only; simp only [h13.symm, h23.symm, ↓reduceIte]
    rw [Function.update_of_ne h23, Function.update_of_ne h13, Function.update_of_ne h34.symm]
  · unfold stapleOfPlaquette; dsimp only; simp only [h14.symm, h24.symm, h34.symm, ↓reduceIte]
    rw [Function.update_of_ne h34, Function.update_of_ne h24, Function.update_of_ne h14]

/-- Exact single-link staple decomposition: for any `U : GaugeConfig 2 L` and `e : Link4D L`
(`∀ μ, 2 ≤ L μ`), there exist `0 ≤ κ ≤ (incidentPlaquettes e).card` and `V_mode : SUN 2` such that
for **every** `g : SUN 2`,
`linkStapleNormSq (update U e g) e = κ²` and
`linkStapleProj (update U e g) e = κ * su2HalfReTr (g * V_mode⁻¹)`. -/
private theorem linkStaple_decomp_update {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (U : GaugeConfig 2 L) (e : Link4D L) :
    ∃ (κ : ℝ) (V_mode : SUN 2),
      0 ≤ κ ∧ κ ≤ ((incidentPlaquettes e).card : ℝ) ∧
        (∀ g : SUN 2, linkStapleNormSq (Function.update U e g) e = κ ^ 2) ∧
        (∀ g : SUN 2,
          linkStapleProj (Function.update U e g) e = κ * su2HalfReTr (g * V_mode⁻¹)) := by
  obtain ⟨κ, M_dir, hκ_nn, hκ_le, hsum⟩ :=
    su2_sum_eq_norm_smul (incidentPlaquettes e) (stapleOfPlaquette U e)
  let V_mode : SUN 2 := M_dir⁻¹
  refine ⟨κ, V_mode, hκ_nn, hκ_le, ?_, ?_⟩
  · intro g
    unfold linkStapleNormSq linkStapleMatrix
    have hmat_eq : (∑ p ∈ incidentPlaquettes e, (stapleOfPlaquette (Function.update U e g) e p).1) =
        (κ : ℂ) • M_dir.1 := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [stapleOfPlaquette_update_self hge2 U e g hp]
    rw [hmat_eq]
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hκ_nn, mul_pow, ← mul_add, (sun2_entries_eq M_dir).2.2, mul_one]
  · intro g
    unfold linkStapleProj su2HalfReTr
    rw [← Finset.sum_div]
    have htr_eq : (∑ p ∈ incidentPlaquettes e,
        (plaquetteHolonomy (Function.update U e g) p).1.trace.re) =
        (g.1 * ∑ p ∈ incidentPlaquettes e, (stapleOfPlaquette U e p).1).trace.re := by
      calc
        (∑ p ∈ incidentPlaquettes e,
            (plaquetteHolonomy (Function.update U e g) p).1.trace.re)
            = ∑ p ∈ incidentPlaquettes e, (g.1 * (stapleOfPlaquette U e p).1).trace.re :=
              Finset.sum_congr rfl fun p hp => trace_re_plaquetteHolonomy_update hge2 U e g hp
        _ = (g.1 * ∑ p ∈ incidentPlaquettes e, (stapleOfPlaquette U e p).1).trace.re := by
              rw [Matrix.mul_sum]
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply, Complex.re_sum]
              rw [Finset.sum_comm]
    rw [htr_eq, hsum]
    have hvm : M_dir = V_mode⁻¹ := by simp [V_mode]
    rw [hvm, Matrix.mul_smul, Matrix.trace_smul]
    change ((κ : ℂ) * ((g * V_mode⁻¹).1).trace).re / 2 = κ * (((g * V_mode⁻¹).1).trace.re / 2)
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring

/-- **Pointwise Nonnegativity and Linear Action Bound on the Global Color-Force Sum
(`0 ≤ totalForceSq U ≤ 48 * wilsonAction 1 U`)**:
At **every** gauge configuration `U : GaugeConfig 2 L` on any 4D periodic torus (`∀ μ, 2 ≤ L μ`),
`0 ≤ linkForceSq U e` for every link `e`, and `0 ≤ totalForceSq U ≤ 48 * wilsonAction 1 U`. -/
theorem totalForceSq_bounds_wilsonAction {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (U : GaugeConfig 2 L) :
    (∀ e : Link4D L, 0 ≤ linkForceSq U e) ∧
      0 ≤ totalForceSq U ∧ totalForceSq U ≤ 48 * wilsonAction 1 U := by
  have hlink : ∀ e : Link4D L,
      0 ≤ linkForceSq U e ∧
        linkForceSq U e ≤ 12 * (∑ p ∈ incidentPlaquettes e,
          (1 - su2HalfReTr (plaquetteHolonomy U p))) := by
    intro e
    obtain ⟨κ, V_mode, hκ_nn, hκ_le, hnorm, hproj⟩ := linkStaple_decomp_update hge2 U e
    have hU : Function.update U e (U e) = U := Function.update_eq_self e U
    have hn_eq : linkStapleNormSq U e = κ ^ 2 := by simpa [hU] using hnorm (U e)
    have hp_eq : linkStapleProj U e = κ * su2HalfReTr (U e * V_mode⁻¹) := by
      simpa [hU] using hproj (U e)
    have hu_abs : |su2HalfReTr (U e * V_mode⁻¹)| ≤ 1 := abs_su2HalfReTr_le_one _
    have hu_sq : (su2HalfReTr (U e * V_mode⁻¹)) ^ 2 ≤ 1 := by
      nlinarith [abs_le.mp hu_abs]
    have hnn : 0 ≤ linkForceSq U e := by
      unfold linkForceSq
      rw [hn_eq, hp_eq]
      nlinarith [sq_nonneg κ]
    let m : ℝ := ((incidentPlaquettes e).card : ℝ)
    have hm_le6 : m ≤ 6 := Nat.cast_le.mpr (card_incidentPlaquettes_le_six e)
    have hsum_def : ∑ p ∈ incidentPlaquettes e, (1 - su2HalfReTr (plaquetteHolonomy U p)) =
        m - linkStapleProj U e := by
      unfold linkStapleProj
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hm_sub_nn : 0 ≤ m - linkStapleProj U e := by
      rw [← hsum_def]
      refine Finset.sum_nonneg fun p _ => ?_
      have hb := abs_le.mp (abs_su2HalfReTr_le_one (plaquetteHolonomy U p))
      linarith
    have hub : linkForceSq U e ≤ 12 * (m - linkStapleProj U e) := by
      unfold linkForceSq
      rw [hn_eq]
      have h1 : κ ^ 2 - (linkStapleProj U e) ^ 2 ≤ 2 * m * (m - linkStapleProj U e) := by
        have hκ_sq : κ ^ 2 ≤ m ^ 2 := by nlinarith
        nlinarith [sq_nonneg (m - linkStapleProj U e)]
      nlinarith
    rw [hsum_def]
    exact ⟨hnn, hub⟩
  refine ⟨fun e => (hlink e).1, Finset.sum_nonneg fun e _ => (hlink e).1, ?_⟩
  calc
    totalForceSq U = ∑ e : Link4D L, linkForceSq U e := rfl
    _ ≤ ∑ e : Link4D L, 12 * ∑ p ∈ incidentPlaquettes e,
          (1 - su2HalfReTr (plaquetteHolonomy U p)) :=
        Finset.sum_le_sum fun e _ => (hlink e).2
    _ = 12 * ∑ e : Link4D L, ∑ p ∈ incidentPlaquettes e,
          (1 - su2HalfReTr (plaquetteHolonomy U p)) := by rw [← Finset.mul_sum]
    _ = 12 * (4 * ∑ p : Plaquette4D L, (1 - su2HalfReTr (plaquetteHolonomy U p))) := by
        rw [sum_incidentPlaquettes_eq_four_mul hge2]
    _ = 48 * wilsonAction 1 U := by
        rw [wilsonAction_one_eq_card_sub_totalPlaquetteTrace]
        unfold totalPlaquetteTrace
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        ring

/-- Unified single-link conditional Dyson–Schwinger identity on `blockHeatBath 2 β {e}` (`∀ μ, 2 ≤ L μ`,
arbitrary `β a₀ a₁ : ℝ`):
`blockHeatBath 2 β {e} (fun X => (a₁ + β * (a₀ + a₁ * U_tot X)) * linkForceSq X e - 3 * linkStapleProj X e * (a₀ + a₁ * U_tot X)) U = 0`. -/
theorem su2_blockHeatBath_dysonSchwinger_affine {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (β a₀ a₁ : ℝ) (e : Link4D L) (U : GaugeConfig 2 L) :
    blockHeatBath 2 β {e}
      (fun X =>
        (a₁ + β * (a₀ + a₁ * totalPlaquetteTrace X)) * linkForceSq X e -
          3 * linkStapleProj X e * (a₀ + a₁ * totalPlaquetteTrace X)) U = 0 := by
  obtain ⟨κ, V_mode, _hκ_nn, _hκ_le, hnorm, hproj⟩ := linkStaple_decomp_update hge2 U e
  let U_ext : ℝ :=
    ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D L => p ∉ incidentPlaquettes e),
      su2HalfReTr (plaquetteHolonomy U p)
  let S_ext : ℝ := -β * ∑ p ∈ Finset.univ.filter (fun p : Plaquette4D L => p ∉ incidentPlaquettes e),
    (1 - su2HalfReTr (plaquetteHolonomy U p)) - β * ((incidentPlaquettes e).card : ℝ)
  have hsplice_eq : ∀ W : GaugeConfig 2 L, spliceConfig {e} W U = Function.update U e (W e) := by
    intro W; funext e'
    by_cases h : e' = e
    · subst h; simp [spliceConfig]
    · simp [spliceConfig, h]
  have hUtot_upd : ∀ g : SUN 2,
      totalPlaquetteTrace (Function.update U e g) = U_ext + κ * su2HalfReTr (g * V_mode⁻¹) := by
    intro g
    unfold totalPlaquetteTrace
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Plaquette4D L)))
      (p := fun p => p ∈ incidentPlaquettes e)
      (f := fun p => su2HalfReTr (plaquetteHolonomy (Function.update U e g) p))).symm
    have hfilt : Finset.univ.filter (fun p => p ∈ incidentPlaquettes e) = incidentPlaquettes e := by
      ext p; simp
    rw [hfilt] at hsplit
    rw [hsplit]
    have hnon_inc : ∑ p ∈ Finset.univ.filter (fun p => p ∉ incidentPlaquettes e),
        su2HalfReTr (plaquetteHolonomy (Function.update U e g) p) = U_ext := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_filter] at hp
      have hnot : e ∉ plaquetteEdgeSet p := fun he =>
        hp.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ p, he⟩)
      have hph : plaquetteHolonomy (Function.update U e g) p = plaquetteHolonomy U p :=
        plaquetteHolonomy_congr p fun e' he' => by
          have hne : e' ≠ e := fun h => hnot (h ▸ he')
          simp [Function.update_of_ne hne]
      rw [hph]
    have hinc : ∑ p ∈ incidentPlaquettes e,
        su2HalfReTr (plaquetteHolonomy (Function.update U e g) p) =
        κ * su2HalfReTr (g * V_mode⁻¹) := hproj g
    rw [hnon_inc, hinc]; ring
  have hboltz : ∀ g : SUN 2,
      boltzmannWeight β (Function.update U e g) =
        Real.exp S_ext * Real.exp ((β * κ) * su2HalfReTr (g * V_mode⁻¹)) := by
    intro g
    have hw_mul : wilsonAction β (Function.update U e g) =
        β * wilsonAction 1 (Function.update U e g) := by
      unfold wilsonAction; simp [one_mul]
    unfold boltzmannWeight
    rw [hw_mul, wilsonAction_one_eq_card_sub_totalPlaquetteTrace, hUtot_upd g,
      ← Real.exp_add]
    congr 1
    have hcard_split : (Fintype.card (Plaquette4D L) : ℝ) =
        ((incidentPlaquettes e).card : ℝ) +
          ((Finset.univ.filter (fun p : Plaquette4D L => p ∉ incidentPlaquettes e)).card : ℝ) := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Plaquette4D L))) (p := fun p => p ∈ incidentPlaquettes e)
      have hf : Finset.univ.filter (fun p => p ∈ incidentPlaquettes e) = incidentPlaquettes e := by
        ext p; simp
      rw [hf, Finset.card_univ] at h
      exact_mod_cast h.symm
    dsimp only [S_ext, U_ext]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_split]
    ring
  have hmp_ev : MeasurePreserving (fun W : GaugeConfig 2 L => W e) (configHaar 2 L) (sunHaar 2) :=
    MeasureTheory.measurePreserving_eval (fun _ : Link4D L => sunHaar 2) e
  unfold blockHeatBath
  simp_rw [hsplice_eq]
  suffices hnum_zero :
      (∫ W : GaugeConfig 2 L,
        boltzmannWeight β (Function.update U e (W e)) *
          ((a₁ + β * (a₀ + a₁ * totalPlaquetteTrace (Function.update U e (W e)))) *
              linkForceSq (Function.update U e (W e)) e -
            3 * linkStapleProj (Function.update U e (W e)) e *
              (a₀ + a₁ * totalPlaquetteTrace (Function.update U e (W e))))
          ∂(configHaar 2 L)) = 0 by
    rw [hnum_zero, zero_div]
  let c₀ : ℝ := κ * (a₀ + a₁ * U_ext)
  let c₁ : ℝ := a₁ * κ ^ 2
  let K : ℝ := β * κ
  have hrew_int : ∀ g : SUN 2,
      boltzmannWeight β (Function.update U e g) *
        ((a₁ + β * (a₀ + a₁ * totalPlaquetteTrace (Function.update U e g))) *
            linkForceSq (Function.update U e g) e -
          3 * linkStapleProj (Function.update U e g) e *
            (a₀ + a₁ * totalPlaquetteTrace (Function.update U e g))) =
      Real.exp S_ext *
        (((c₁ + K * (c₀ + c₁ * su2HalfReTr (g * V_mode⁻¹))) *
            (1 - (su2HalfReTr (g * V_mode⁻¹)) ^ 2) -
          3 * su2HalfReTr (g * V_mode⁻¹) * (c₀ + c₁ * su2HalfReTr (g * V_mode⁻¹))) *
          Real.exp (K * su2HalfReTr (g * V_mode⁻¹))) := by
    intro g
    unfold linkForceSq
    rw [hboltz g, hUtot_upd g, hnorm g, hproj g]
    dsimp only [c₀, c₁, K]
    ring
  simp_rw [hrew_int]
  rw [integral_const_mul]
  have hc_g : Continuous (fun g : SUN 2 =>
      ((c₁ + K * (c₀ + c₁ * su2HalfReTr (g * V_mode⁻¹))) *
          (1 - (su2HalfReTr (g * V_mode⁻¹)) ^ 2) -
        3 * su2HalfReTr (g * V_mode⁻¹) * (c₀ + c₁ * su2HalfReTr (g * V_mode⁻¹))) *
        Real.exp (K * su2HalfReTr (g * V_mode⁻¹))) := by
    have hu : Continuous (fun g : SUN 2 => su2HalfReTr (g * V_mode⁻¹)) :=
      continuous_su2HalfReTr.comp (continuous_mul_const V_mode⁻¹)
    exact ((((continuous_const.add (continuous_const.mul
      (continuous_const.add (continuous_const.mul hu)))).mul
      (continuous_const.sub (hu.pow 2))).sub
      ((continuous_const.mul hu).mul (continuous_const.add (continuous_const.mul hu)))).mul
      (Real.continuous_exp.comp (continuous_const.mul hu)))
  have hev_eq : (∫ W : GaugeConfig 2 L,
        ((c₁ + K * (c₀ + c₁ * su2HalfReTr (W e * V_mode⁻¹))) *
            (1 - (su2HalfReTr (W e * V_mode⁻¹)) ^ 2) -
          3 * su2HalfReTr (W e * V_mode⁻¹) * (c₀ + c₁ * su2HalfReTr (W e * V_mode⁻¹))) *
          Real.exp (K * su2HalfReTr (W e * V_mode⁻¹)) ∂(configHaar 2 L)) =
      ∫ g : SUN 2,
        ((c₁ + K * (c₀ + c₁ * su2HalfReTr (g * V_mode⁻¹))) *
            (1 - (su2HalfReTr (g * V_mode⁻¹)) ^ 2) -
          3 * su2HalfReTr (g * V_mode⁻¹) * (c₀ + c₁ * su2HalfReTr (g * V_mode⁻¹))) *
          Real.exp (K * su2HalfReTr (g * V_mode⁻¹)) ∂(sunHaar 2) := by
    rw [← hmp_ev.map_eq, integral_map (measurable_pi_apply e).aemeasurable
      hc_g.aestronglyMeasurable]
  rw [hev_eq, su2_haar_dysonSchwinger_affine K c₀ c₁ V_mode, mul_zero]

/-- **Exact Single-Link 4D `SU(2)` Dyson–Schwinger Equation of State on `wilsonMeasure 2 L β`**:
For every `β : ℝ` and every link `e : Link4D L` on a 4D periodic torus (`∀ μ, 2 ≤ L μ`),
`3 * ∫ U, linkStapleProj U e ∂(wilsonMeasure 2 L β) = β * ∫ U, linkForceSq U e ∂(wilsonMeasure 2 L β)`. -/
theorem su2_wilsonMeasure_dysonSchwinger_link {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (β : ℝ) (e : Link4D L) :
    3 * (∫ U, linkStapleProj U e ∂(wilsonMeasure 2 L β)) =
      β * (∫ U, linkForceSq U e ∂(wilsonMeasure 2 L β)) := by
  let F : GaugeConfig 2 L → ℝ := fun X =>
    (0 + β * (1 + 0 * totalPlaquetteTrace X)) * linkForceSq X e -
      3 * linkStapleProj X e * (1 + 0 * totalPlaquetteTrace X)
  have hF_c : Continuous F := by
    dsimp only [F]
    exact (((continuous_const.add (continuous_const.mul
      (continuous_const.add (continuous_const.mul continuous_totalPlaquetteTrace)))).mul
      (continuous_linkForceSq e)).sub
      ((continuous_const.mul (continuous_linkStapleProj e)).mul
        (continuous_const.add (continuous_const.mul continuous_totalPlaquetteTrace))))
  have hzero : ∫ U, F U ∂(wilsonMeasure 2 L β) = 0 := by
    rw [← integral_wilsonMeasure_blockHeatBath 2 β {e} hF_c]
    dsimp only [F]
    simp_rw [su2_blockHeatBath_dysonSchwinger_affine hge2 β 1 0 e]
    simp only [integral_zero]
  have hF_simp : F = fun X : GaugeConfig 2 L => β * linkForceSq X e - 3 * linkStapleProj X e := by
    funext X; dsimp only [F]; ring
  rw [hF_simp] at hzero
  have hi1 : Integrable (fun X : GaugeConfig 2 L => β * linkForceSq X e) (wilsonMeasure 2 L β) :=
    (continuous_const.mul (continuous_linkForceSq e)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun X : GaugeConfig 2 L => 3 * linkStapleProj X e) (wilsonMeasure 2 L β) :=
    (continuous_const.mul (continuous_linkStapleProj e)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul] at hzero
  linarith

/-- **Exact Global 4D `SU(2)` Dyson–Schwinger Equation of State on `wilsonMeasure 2 L β`**:
For every `β : ℝ` on any 4D periodic torus (`∀ μ, 2 ≤ L μ`),
`12 * ∫ U, totalPlaquetteTrace U ∂(wilsonMeasure 2 L β) = β * ∫ U, totalForceSq U ∂(wilsonMeasure 2 L β)`. -/
theorem su2_wilsonMeasure_dysonSchwinger_global {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (β : ℝ) :
    12 * (∫ U, totalPlaquetteTrace U ∂(wilsonMeasure 2 L β)) =
      β * (∫ U, totalForceSq U ∂(wilsonMeasure 2 L β)) := by
  have hsum_links : ∑ e : Link4D L, (3 * ∫ U, linkStapleProj U e ∂(wilsonMeasure 2 L β)) =
      ∑ e : Link4D L, (β * ∫ U, linkForceSq U e ∂(wilsonMeasure 2 L β)) :=
    Finset.sum_congr rfl fun e _ => su2_wilsonMeasure_dysonSchwinger_link hge2 β e
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_links
  have hi_proj (e : Link4D L) : Integrable (fun U => linkStapleProj U e) (wilsonMeasure 2 L β) :=
    (continuous_linkStapleProj e).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_force (e : Link4D L) : Integrable (fun U => linkForceSq U e) (wilsonMeasure 2 L β) :=
    (continuous_linkForceSq e).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum Finset.univ fun e _ => hi_proj e,
    ← integral_finsetSum Finset.univ fun e _ => hi_force e] at hsum_links
  have hproj_eq : (fun U : GaugeConfig 2 L => ∑ e : Link4D L, linkStapleProj U e) =
      fun U => 4 * totalPlaquetteTrace U := by
    funext U; exact sum_linkStapleProj_eq hge2 U
  have hforce_eq : (fun U : GaugeConfig 2 L => ∑ e : Link4D L, linkForceSq U e) =
      totalForceSq := rfl
  rw [hproj_eq, hforce_eq, integral_const_mul] at hsum_links
  linarith

/-- **Unconditional Non-Perturbative 4D `SU(2)` Wilson Action Lower Bound (`≥ |𝒫| / (1 + 4 β)`)**:
Combining the global Dyson–Schwinger equation of state with `totalForceSq U ≤ 48 * wilsonAction 1 U`
proves that for every `0 ≤ β` and every 4D periodic torus (`∀ μ, 2 ≤ L μ`),
`(Fintype.card (Plaquette4D L) : ℝ) / (1 + 4 * β) ≤ ∫ U, wilsonAction 1 U ∂(wilsonMeasure 2 L β)`. -/
theorem su2_wilsonMeasure_action_ge {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 ≤ β) :
    (Fintype.card (Plaquette4D L) : ℝ) / (1 + 4 * β) ≤
      ∫ U, wilsonAction 1 U ∂(wilsonMeasure 2 L β) := by
  have hds := su2_wilsonMeasure_dysonSchwinger_global hge2 β
  have hi_act : Integrable (fun U : GaugeConfig 2 L => wilsonAction 1 U) (wilsonMeasure 2 L β) :=
    (continuous_wilsonAction 1).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_utot : Integrable (totalPlaquetteTrace (L := L)) (wilsonMeasure 2 L β) :=
    continuous_totalPlaquetteTrace.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_force : Integrable (totalForceSq (L := L)) (wilsonMeasure 2 L β) :=
    continuous_totalForceSq.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hforce_le : ∫ U, totalForceSq U ∂(wilsonMeasure 2 L β) ≤
      48 * ∫ U, wilsonAction 1 U ∂(wilsonMeasure 2 L β) := by
    rw [← integral_const_mul]
    exact integral_mono hi_force (hi_act.const_mul 48) fun U =>
      (totalForceSq_bounds_wilsonAction hge2 U).2.2
  have hutot_eq : ∫ U, totalPlaquetteTrace U ∂(wilsonMeasure 2 L β) =
      (Fintype.card (Plaquette4D L) : ℝ) - ∫ U, wilsonAction 1 U ∂(wilsonMeasure 2 L β) := by
    have hpt : (fun U : GaugeConfig 2 L => wilsonAction 1 U) =
        fun U => (Fintype.card (Plaquette4D L) : ℝ) - totalPlaquetteTrace U :=
      funext wilsonAction_one_eq_card_sub_totalPlaquetteTrace
    have hint := congrArg (fun f => ∫ U, f U ∂(wilsonMeasure 2 L β)) hpt
    dsimp only at hint
    rw [integral_sub (integrable_const _) hi_utot] at hint
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul] at hint
    linarith
  have hmul : β * ∫ U, totalForceSq U ∂(wilsonMeasure 2 L β) ≤
      48 * β * ∫ U, wilsonAction 1 U ∂(wilsonMeasure 2 L β) := by
    nlinarith
  have hden : 0 < 1 + 4 * β := by linarith
  rw [div_le_iff₀ hden]
  nlinarith [hds, hutot_eq, hmul]

/-- **Exact Second-Order 4D `SU(2)` Dyson–Schwinger Specific-Heat / Action-Variance Identity**:
On any 4D periodic torus (`∀ μ, 2 ≤ L μ`) and at every coupling `β : ℝ`,
`12 * Var_μ(S₁) = ∫ totalForceSq ∂μ + β * Cov_μ(totalPlaquetteTrace, totalForceSq)`. -/
theorem su2_wilsonMeasure_dysonSchwinger_variance {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) (β : ℝ) :
    let μ := wilsonMeasure 2 L β
    let s_mean := ∫ V, wilsonAction 1 V ∂μ
    let u_mean := ∫ V, totalPlaquetteTrace V ∂μ
    12 * (∫ U, (wilsonAction 1 U - s_mean) ^ 2 ∂μ) =
      (∫ U, totalForceSq U ∂μ) +
        β * (∫ U, (totalPlaquetteTrace U - u_mean) * totalForceSq U ∂μ) := by
  intro μ s_mean u_mean
  have hlink (e : Link4D L) :
      3 * (∫ U, linkStapleProj U e * (totalPlaquetteTrace U - u_mean) ∂μ) =
        ∫ U, (1 + β * (totalPlaquetteTrace U - u_mean)) * linkForceSq U e ∂μ := by
    let F : GaugeConfig 2 L → ℝ := fun X =>
      (1 + β * (-u_mean + 1 * totalPlaquetteTrace X)) * linkForceSq X e -
        3 * linkStapleProj X e * (-u_mean + 1 * totalPlaquetteTrace X)
    have hF_c : Continuous F := by
      dsimp only [F]
      exact (((continuous_const.add (continuous_const.mul
        (continuous_const.add (continuous_const.mul continuous_totalPlaquetteTrace)))).mul
        (continuous_linkForceSq e)).sub
        ((continuous_const.mul (continuous_linkStapleProj e)).mul
          (continuous_const.add (continuous_const.mul continuous_totalPlaquetteTrace))))
    have hzero : ∫ U, F U ∂μ = 0 := by
      dsimp only [μ]
      rw [← integral_wilsonMeasure_blockHeatBath 2 β {e} hF_c]
      dsimp only [F]
      simp_rw [su2_blockHeatBath_dysonSchwinger_affine hge2 β (-u_mean) 1 e]
      simp only [integral_zero]
    have hF_eq : F = fun X : GaugeConfig 2 L =>
        (1 + β * (totalPlaquetteTrace X - u_mean)) * linkForceSq X e -
          3 * (linkStapleProj X e * (totalPlaquetteTrace X - u_mean)) := by
      funext X; dsimp only [F]; ring
    rw [hF_eq] at hzero
    have hi1 : Integrable (fun X : GaugeConfig 2 L =>
        (1 + β * (totalPlaquetteTrace X - u_mean)) * linkForceSq X e) μ :=
      ((continuous_const.add (continuous_const.mul
        (continuous_totalPlaquetteTrace.sub continuous_const))).mul
        (continuous_linkForceSq e)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun X : GaugeConfig 2 L =>
        3 * (linkStapleProj X e * (totalPlaquetteTrace X - u_mean))) μ :=
      (continuous_const.mul ((continuous_linkStapleProj e).mul
        (continuous_totalPlaquetteTrace.sub continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub hi1 hi2, integral_const_mul] at hzero
    linarith
  have hsum : ∑ e : Link4D L,
        (3 * ∫ U, linkStapleProj U e * (totalPlaquetteTrace U - u_mean) ∂μ) =
      ∑ e : Link4D L,
        ∫ U, (1 + β * (totalPlaquetteTrace U - u_mean)) * linkForceSq U e ∂μ :=
    Finset.sum_congr rfl fun e _ => hlink e
  rw [← Finset.mul_sum] at hsum
  have hi_L (e : Link4D L) : Integrable (fun U : GaugeConfig 2 L =>
      linkStapleProj U e * (totalPlaquetteTrace U - u_mean)) μ :=
    ((continuous_linkStapleProj e).mul
      (continuous_totalPlaquetteTrace.sub continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_R (e : Link4D L) : Integrable (fun U : GaugeConfig 2 L =>
      (1 + β * (totalPlaquetteTrace U - u_mean)) * linkForceSq U e) μ :=
    ((continuous_const.add (continuous_const.mul
      (continuous_totalPlaquetteTrace.sub continuous_const))).mul
      (continuous_linkForceSq e)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum Finset.univ fun e _ => hi_L e,
    ← integral_finsetSum Finset.univ fun e _ => hi_R e] at hsum
  have hL_eq : (fun U : GaugeConfig 2 L =>
        ∑ e : Link4D L, linkStapleProj U e * (totalPlaquetteTrace U - u_mean)) =
      fun U => 4 * totalPlaquetteTrace U * (totalPlaquetteTrace U - u_mean) := by
    funext U
    rw [← Finset.sum_mul, sum_linkStapleProj_eq hge2 U]
  have hR_eq : (fun U : GaugeConfig 2 L =>
        ∑ e : Link4D L, (1 + β * (totalPlaquetteTrace U - u_mean)) * linkForceSq U e) =
      fun U => totalForceSq U + β * ((totalPlaquetteTrace U - u_mean) * totalForceSq U) := by
    funext U
    rw [← Finset.mul_sum]
    change (1 + β * (totalPlaquetteTrace U - u_mean)) * totalForceSq U = _
    ring
  rw [hL_eq, hR_eq] at hsum
  have hi_utot : Integrable (totalPlaquetteTrace (L := L)) μ :=
    continuous_totalPlaquetteTrace.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_force : Integrable (totalForceSq (L := L)) μ :=
    continuous_totalForceSq.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi_cov : Integrable (fun U : GaugeConfig 2 L =>
      (totalPlaquetteTrace U - u_mean) * totalForceSq U) μ :=
    ((continuous_totalPlaquetteTrace.sub continuous_const).mul
      continuous_totalForceSq).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add hi_force (hi_cov.const_mul β), integral_const_mul] at hsum
  -- Relate `∫ 4 * U_tot * (U_tot - u_mean)` to `4 * ∫ (S₁ - s_mean)²`:
  have hmean_rel : s_mean = (Fintype.card (Plaquette4D L) : ℝ) - u_mean := by
    dsimp only [s_mean, u_mean]
    have hpt : (fun V : GaugeConfig 2 L => wilsonAction 1 V) =
        fun V => (Fintype.card (Plaquette4D L) : ℝ) - totalPlaquetteTrace V :=
      funext wilsonAction_one_eq_card_sub_totalPlaquetteTrace
    rw [hpt, integral_sub (integrable_const _) hi_utot]
    have : IsProbabilityMeasure μ := instIsProbabilityMeasureWilsonMeasure 2 L β
    simp
  have hvar_eq : (∫ U, 4 * totalPlaquetteTrace U * (totalPlaquetteTrace U - u_mean) ∂μ) =
      4 * ∫ U, (wilsonAction 1 U - s_mean) ^ 2 ∂μ := by
    have hsq_pt : (fun U : GaugeConfig 2 L => (wilsonAction 1 U - s_mean) ^ 2) =
        fun U => totalPlaquetteTrace U * (totalPlaquetteTrace U - u_mean) -
          u_mean * (totalPlaquetteTrace U - u_mean) := by
      funext U
      rw [wilsonAction_one_eq_card_sub_totalPlaquetteTrace U, hmean_rel]
      ring
    have hi_term1 : Integrable (fun U : GaugeConfig 2 L =>
        totalPlaquetteTrace U * (totalPlaquetteTrace U - u_mean)) μ :=
      (continuous_totalPlaquetteTrace.mul
        (continuous_totalPlaquetteTrace.sub continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi_term2 : Integrable (fun U : GaugeConfig 2 L =>
        u_mean * (totalPlaquetteTrace U - u_mean)) μ :=
      (continuous_const.mul
        (continuous_totalPlaquetteTrace.sub continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsub_zero : ∫ U, (totalPlaquetteTrace U - u_mean) ∂μ = 0 := by
      rw [integral_sub hi_utot (integrable_const u_mean)]
      have : IsProbabilityMeasure μ := instIsProbabilityMeasureWilsonMeasure 2 L β
      simp [u_mean]
    rw [hsq_pt, integral_sub hi_term1 hi_term2, integral_const_mul, hsub_zero, mul_zero, sub_zero,
      ← integral_const_mul]
    congr 1; funext U; ring
  rw [hvar_eq] at hsum
  linarith

/-- **Conditional Exclusion of `Θ(L⁸)` Latent-Heat Specific-Heat Blowup Under Nonpositive Force-Trace
Covariance**:
Whenever `0 < β` and `β * Cov_μ(totalPlaquetteTrace, totalForceSq) ≤ 0` (the weak-coupling /
negative action-force correlation regime), the total action variance satisfies
`Var_μ(S₁) ≤ (1 / 12) * ∫ totalForceSq ∂μ ≤ |𝒫| / β = O(L⁴)`. -/
theorem su2_wilsonMeasure_var_action_le_of_nonpos_cov {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hge2 : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 < β)
    (hcov : β * (∫ U, (totalPlaquetteTrace U -
        ∫ V, totalPlaquetteTrace V ∂(wilsonMeasure 2 L β)) *
        totalForceSq U ∂(wilsonMeasure 2 L β)) ≤ 0) :
    let μ := wilsonMeasure 2 L β
    let s_mean := ∫ V, wilsonAction 1 V ∂μ
    (∫ U, (wilsonAction 1 U - s_mean) ^ 2 ∂μ) ≤ (1 / 12 : ℝ) * (∫ U, totalForceSq U ∂μ) ∧
      (∫ U, (wilsonAction 1 U - s_mean) ^ 2 ∂μ) ≤ (Fintype.card (Plaquette4D L) : ℝ) / β := by
  intro μ s_mean
  have hvar := su2_wilsonMeasure_dysonSchwinger_variance hge2 β
  dsimp only at hvar
  have h1 : (∫ U, (wilsonAction 1 U - s_mean) ^ 2 ∂μ) ≤
      (1 / 12 : ℝ) * (∫ U, totalForceSq U ∂μ) := by
    linarith
  refine ⟨h1, h1.trans ?_⟩
  have hds := su2_wilsonMeasure_dysonSchwinger_global hge2 β
  have hi_utot : Integrable (totalPlaquetteTrace (L := L)) μ :=
    continuous_totalPlaquetteTrace.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hutot_le : ∫ U, totalPlaquetteTrace U ∂μ ≤ (Fintype.card (Plaquette4D L) : ℝ) := by
    have : IsProbabilityMeasure μ := instIsProbabilityMeasureWilsonMeasure 2 L β
    calc
      ∫ U, totalPlaquetteTrace U ∂μ
          ≤ ∫ _U, (Fintype.card (Plaquette4D L) : ℝ) ∂μ := by
            refine integral_mono hi_utot (integrable_const _) fun U => ?_
            unfold totalPlaquetteTrace
            calc
              ∑ p : Plaquette4D L, su2HalfReTr (plaquetteHolonomy U p)
                  ≤ ∑ _p : Plaquette4D L, (1 : ℝ) :=
                    Finset.sum_le_sum fun p _ => (abs_le.mp (abs_su2HalfReTr_le_one _)).2
              _ = (Fintype.card (Plaquette4D L) : ℝ) := by simp
      _ = (Fintype.card (Plaquette4D L) : ℝ) := by simp
  rw [le_div_iff₀ hβ]
  nlinarith [hds, hutot_le]

/-- **Converse Two-Phase Mixture Non-Exclusion Identity for Dyson–Schwinger Variance**:
If two pure-phase expectation triples `(u₋, d₋, cov₋)` and `(u₊, d₊, cov₊)` both satisfy the
first-order Dyson–Schwinger relation `12 u_± = β d_±` (`β ≠ 0`), then for any mixture weight
`p ∈ ℝ`, their convex mixture `u_mix = (1 - p) u₋ + p u₊`, `d_mix = (1 - p) d₋ + p d₊` also
satisfies `12 u_mix = β d_mix`, and its total force-trace covariance decomposes identically as
`β * cov_mix = 12 * p * (1 - p) * (u₊ - u₋)² + (1 - p) * β * cov₋ + p * β * cov₊` — proving that
the inter-phase covariance jump `+12 p(1 - p)(u₊ - u₋)²` automatically matches `12 Var_mix(U)`
without violating any first- or second-order Dyson–Schwinger identity. -/
theorem dysonSchwinger_mixture_forceCov_eq {β p u_minus u_plus d_minus d_plus cov_minus cov_plus : ℝ}
    (hds_minus : 12 * u_minus = β * d_minus) (hds_plus : 12 * u_plus = β * d_plus) :
    let u_mix := (1 - p) * u_minus + p * u_plus
    let d_mix := (1 - p) * d_minus + p * d_plus
    let cov_mix := (1 - p) * cov_minus + p * cov_plus +
      p * (1 - p) * (u_plus - u_minus) * (d_plus - d_minus)
    12 * u_mix = β * d_mix ∧
      β * cov_mix = 12 * p * (1 - p) * (u_plus - u_minus) ^ 2 +
        (1 - p) * (β * cov_minus) + p * (β * cov_plus) := by
  intro u_mix d_mix cov_mix
  have hdiff : β * (d_plus - d_minus) = 12 * (u_plus - u_minus) := by linarith
  constructor
  · dsimp only [u_mix, d_mix]
    linear_combination (1 - p) * hds_minus + p * hds_plus
  · dsimp only [cov_mix]
    calc
      β * ((1 - p) * cov_minus + p * cov_plus +
          p * (1 - p) * (u_plus - u_minus) * (d_plus - d_minus))
          = p * (1 - p) * (u_plus - u_minus) * (β * (d_plus - d_minus)) +
              (1 - p) * (β * cov_minus) + p * (β * cov_plus) := by ring
      _ = 12 * p * (1 - p) * (u_plus - u_minus) ^ 2 +
            (1 - p) * (β * cov_minus) + p * (β * cov_plus) := by rw [hdiff]; ring

end SU2DysonSchwinger

/-! ## Section 2: Eight-Sector Deconfining Crossing Strip Satisfies Center-Vortex Pinch `4 F_V < 1/8`
While Blowing Up the First-Exit Integral -/

section EightSectorVortexPinch

/-- Eight-sector electric-flux partition functions (`1` neutral ground state of free-energy density
`f₀` plus `7` non-neutral electric-flux sectors of flux gap `σ = Δs * (c - β)`). -/
noncomputable def eightSectorZ1 (V f₀ σ : ℝ) : ℝ :=
  Real.exp (-V * f₀) + 7 * Real.exp (-V * (f₀ + σ))

noncomputable def eightSectorZ2 (V f₀ σ : ℝ) : ℝ :=
  Real.exp (-2 * V * f₀) + 7 * Real.exp (-2 * V * (f₀ + σ))

/-- Tomboulis–Yaffe odd single-axis electric-flux weight `F_V = ½ (1 - Z_V⁻ / Z_V)` in the symmetric
eight-sector model (`4` of the `7` non-neutral sectors are odd under a single center twist). -/
noncomputable def eightSectorOddFlux (V f₀ σ : ℝ) : ℝ :=
  4 * Real.exp (-V * (f₀ + σ)) / eightSectorZ1 V f₀ σ

private theorem exp_inv_le_div {n : ℝ} (hn : 1 < n) :
    Real.exp (1 / n) ≤ n / (n - 1) := by
  have h1 : (n - 1) / n ≤ Real.exp (-(1 / n)) := by
    have h := Real.add_one_le_exp (-(1 / n))
    have heq : -(1 / n) + 1 = (n - 1) / n := by
      have hne : n ≠ 0 := by linarith
      field_simp [hne]; ring
    linarith
  have hpos_nm1 : 0 < n - 1 := by linarith
  have hpos_n : 0 < n := by linarith
  have hmul : ((n - 1) / n) * Real.exp (1 / n) ≤ 1 := by
    calc
      ((n - 1) / n) * Real.exp (1 / n)
          ≤ Real.exp (-(1 / n)) * Real.exp (1 / n) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = Real.exp 0 := by rw [← Real.exp_add]; norm_num
      _ = 1 := Real.exp_zero
  rw [← le_div_iff₀' (div_pos hpos_nm1 hpos_n)] at hmul
  have hdiv : 1 / ((n - 1) / n) = n / (n - 1) := by
    field_simp [hpos_n.ne', hpos_nm1.ne']
  rwa [hdiv] at hmul

private theorem eightSector_ratio_eq (V f₀ σ : ℝ) :
    let r := Real.exp (-V * σ)
    eightSectorZ1 V f₀ σ ^ 2 / eightSectorZ2 V f₀ σ =
      (1 + 7 * r) ^ 2 / (1 + 7 * r ^ 2) ∧
      eightSectorOddFlux V f₀ σ = 4 * r / (1 + 7 * r) := by
  intro r
  unfold eightSectorOddFlux
  unfold eightSectorZ1 eightSectorZ2
  have he0 : 0 < Real.exp (-V * f₀) := Real.exp_pos _
  have he1 : Real.exp (-V * (f₀ + σ)) = Real.exp (-V * f₀) * r := by
    dsimp only [r]; rw [← Real.exp_add]; congr 1; ring
  have he2_0 : Real.exp (-2 * V * f₀) = Real.exp (-V * f₀) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have he2_1 : Real.exp (-2 * V * (f₀ + σ)) = Real.exp (-V * f₀) ^ 2 * r ^ 2 := by
    dsimp only [r]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  rw [he1, he2_0, he2_1]
  have hr : 0 < r := Real.exp_pos _
  have hd1 : 0 < 1 + 7 * r := by positivity
  have hd2 : 0 < 1 + 7 * r ^ 2 := by positivity
  constructor
  · have hn : (Real.exp (-V * f₀) + 7 * (Real.exp (-V * f₀) * r)) ^ 2 =
        Real.exp (-V * f₀) ^ 2 * (1 + 7 * r) ^ 2 := by ring
    have hd : Real.exp (-V * f₀) ^ 2 + 7 * (Real.exp (-V * f₀) ^ 2 * r ^ 2) =
        Real.exp (-V * f₀) ^ 2 * (1 + 7 * r ^ 2) := by ring
    rw [hn, hd, mul_div_mul_left _ _ (pow_ne_zero 2 he0.ne')]
  · have hd : Real.exp (-V * f₀) + 7 * (Real.exp (-V * f₀) * r) =
        Real.exp (-V * f₀) * (1 + 7 * r) := by ring
    have hn : 4 * (Real.exp (-V * f₀) * r) = Real.exp (-V * f₀) * (4 * r) := by ring
    rw [hn, hd, mul_div_mul_left _ _ he0.ne']

/-- **Tomboulis–Yaffe Center-Vortex Pinch (`4 F_V < 1/8`) Does Not Exclude Crossing-Strip Blowup**:
In the eight-sector electric-flux crossing family (`σ(β) = Δs * (c - β)`, `V > 0`, `Δs > 0`):
1. For every `β ≤ c`, both `eightSectorZ1² / eightSectorZ2 - 1 ≤ 56 exp(-V Δs (c - β))` and
   `eightSectorOddFlux ≤ 4 exp(-V Δs (c - β))` decay exponentially as `V → ∞` (`β < c`);
2. On `[b₁, b₂] = [c - (log 400)/(V Δs), c - (log 240)/(V Δs)] ⊂ (-∞, c)`, **every** `β ∈ [b₁, b₂]`
   lies strictly inside the shape-4 crossing strip `1/100 < A_8(β) < ½ log(17/16)` **and** satisfies
   the Tomboulis–Yaffe center-vortex pinch `4 * F_8(β) < 1 / 8`;
3. Yet the average squared secant slope across `[b₁, b₂]` satisfies
   `(V * Δs) / 6000 < (A_8(b₂) - A_8(b₁))² / (b₂ - b₁)`. -/
theorem eightSector_strip_vortexPinch_and_blowup {V Δs c f₀ : ℝ} (hV : 0 < V) (hΔs : 0 < Δs) :
    let A₈ : ℝ → ℝ := fun β =>
      Real.log (eightSectorZ1 V f₀ (Δs * (c - β))) -
        Real.log (eightSectorZ2 V f₀ (Δs * (c - β))) / 2
    let F₈ : ℝ → ℝ := fun β => eightSectorOddFlux V f₀ (Δs * (c - β))
    let b₁ := c - Real.log 400 / (V * Δs)
    let b₂ := c - Real.log 240 / (V * Δs)
    (∀ β ≤ c,
      eightSectorZ1 V f₀ (Δs * (c - β)) ^ 2 / eightSectorZ2 V f₀ (Δs * (c - β)) - 1 ≤
        56 * Real.exp (-V * (Δs * (c - β))) ∧
      F₈ β ≤ 4 * Real.exp (-V * (Δs * (c - β)))) ∧
    b₁ < b₂ ∧ b₂ < c ∧
    (∀ β ∈ Set.Icc b₁ b₂,
      (1 : ℝ) / 100 < A₈ β ∧ A₈ β < Real.log (17 / 16 : ℝ) / 2 ∧ 4 * F₈ β < 1 / 8) ∧
    (V * Δs) / 6000 < (A₈ b₂ - A₈ b₁) ^ 2 / (b₂ - b₁) := by
  intro A₈ F₈ b₁ b₂
  have hVΔ : 0 < V * Δs := mul_pos hV hΔs
  have hA₈_eq : ∀ β : ℝ,
      A₈ β = Real.log ((1 + 7 * Real.exp (-V * (Δs * (c - β)))) ^ 2 /
        (1 + 7 * Real.exp (-V * (Δs * (c - β))) ^ 2)) / 2 := by
    intro β
    dsimp only [A₈]
    have hZ1_pos : 0 < eightSectorZ1 V f₀ (Δs * (c - β)) := by
      unfold eightSectorZ1; positivity
    have hZ2_pos : 0 < eightSectorZ2 V f₀ (Δs * (c - β)) := by
      unfold eightSectorZ2; positivity
    have hrat := (eightSector_ratio_eq V f₀ (Δs * (c - β))).1
    rw [← hrat, Real.log_div (pow_ne_zero 2 hZ1_pos.ne') hZ2_pos.ne', Real.log_pow]
    push_cast; ring
  have hdecay : ∀ β ≤ c,
      eightSectorZ1 V f₀ (Δs * (c - β)) ^ 2 / eightSectorZ2 V f₀ (Δs * (c - β)) - 1 ≤
        56 * Real.exp (-V * (Δs * (c - β))) ∧
      F₈ β ≤ 4 * Real.exp (-V * (Δs * (c - β))) := by
    intro β hβc
    obtain ⟨hr1, hr2⟩ := eightSector_ratio_eq V f₀ (Δs * (c - β))
    set r := Real.exp (-V * (Δs * (c - β)))
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_le1 : r ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [hr1]
    dsimp only [F₈]
    rw [hr2]
    constructor
    · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      have hfac : (56 * r + 1) * (1 + 7 * r ^ 2) - (1 + 7 * r) ^ 2 =
          42 * r * (1 - r) + 392 * r ^ 3 := by ring
      have h1 : 0 ≤ 42 * r * (1 - r) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ 392 * r ^ 3 := by positivity
      linarith
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg r]
  have hb12 : b₁ < b₂ := by
    dsimp only [b₁, b₂]
    have hlog : Real.log 240 < Real.log 400 := Real.log_lt_log (by norm_num) (by norm_num)
    linarith [div_lt_div_of_pos_right hlog hVΔ]
  have hb2c : b₂ < c := by
    dsimp only [b₂]
    have hlog : 0 < Real.log 240 := Real.log_pos (by norm_num)
    linarith [div_pos hlog hVΔ]
  have hr_b1 : Real.exp (-V * (Δs * (c - b₁))) = 1 / 400 := by
    dsimp only [b₁]
    have harg : -V * (Δs * (c - (c - Real.log 400 / (V * Δs)))) = -Real.log 400 := by
      field_simp [hVΔ.ne']; ring
    rw [harg, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hr_b2 : Real.exp (-V * (Δs * (c - b₂))) = 1 / 240 := by
    dsimp only [b₂]
    have harg : -V * (Δs * (c - (c - Real.log 240 / (V * Δs)))) = -Real.log 240 := by
      field_simp [hVΔ.ne']; ring
    rw [harg, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hq8_mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ 1 / 7 →
      (1 + 7 * x) ^ 2 / (1 + 7 * x ^ 2) ≤ (1 + 7 * y) ^ 2 / (1 + 7 * y ^ 2) := by
    intro x y hx hxy hy
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hfac : (1 + 7 * y) ^ 2 * (1 + 7 * x ^ 2) - (1 + 7 * x) ^ 2 * (1 + 7 * y ^ 2) =
        14 * (y - x) * (1 + 3 * (x + y) - 7 * x * y) := by ring
    have hxy_prod : 7 * x * y ≤ 1 := by nlinarith
    have hnn : 0 ≤ 14 * (y - x) * (1 + 3 * (x + y) - 7 * x * y) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hstrip : ∀ β ∈ Set.Icc b₁ b₂,
      (1 : ℝ) / 100 < A₈ β ∧ A₈ β < Real.log (17 / 16 : ℝ) / 2 ∧ 4 * F₈ β < 1 / 8 := by
    intro β ⟨h1, h2⟩
    set r := Real.exp (-V * (Δs * (c - β)))
    have hr_ge : (1 / 400 : ℝ) ≤ r := by
      rw [← hr_b1]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hr_le : r ≤ 1 / 240 := by
      rw [← hr_b2]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hq_lo : (165649 / 160007 : ℝ) ≤ (1 + 7 * r) ^ 2 / (1 + 7 * r ^ 2) := by
      have h400 : (1 + 7 * (1 / 400 : ℝ)) ^ 2 / (1 + 7 * (1 / 400 : ℝ) ^ 2) = 165649 / 160007 := by
        norm_num
      rw [← h400]
      exact hq8_mono (by norm_num) hr_ge (by linarith)
    have hq_hi : (1 + 7 * r) ^ 2 / (1 + 7 * r ^ 2) ≤ 61009 / 57607 := by
      have h240 : (1 + 7 * (1 / 240 : ℝ)) ^ 2 / (1 + 7 * (1 / 240 : ℝ) ^ 2) = 61009 / 57607 := by
        norm_num
      rw [← h240]
      exact hq8_mono (by linarith) hr_le (by norm_num)
    rw [hA₈_eq β]
    refine ⟨?_, ?_, ?_⟩
    · have hexp50 : Real.exp (1 / 50 : ℝ) < 165649 / 160007 :=
        lt_of_le_of_lt (exp_inv_le_div (by norm_num : (1 : ℝ) < 50)) (by norm_num)
      have hlog_gt : (1 / 50 : ℝ) < Real.log ((1 + 7 * r) ^ 2 / (1 + 7 * r ^ 2)) := by
        rw [← Real.log_exp (1 / 50 : ℝ)]
        exact Real.log_lt_log (Real.exp_pos _) (lt_of_lt_of_le hexp50 hq_lo)
      linarith
    · have hlt17 : (1 + 7 * r) ^ 2 / (1 + 7 * r ^ 2) < 17 / 16 :=
        lt_of_le_of_lt hq_hi (by norm_num)
      have hlog_lt := Real.log_lt_log (by positivity) hlt17
      linarith
    · dsimp only [F₈]
      rw [(eightSector_ratio_eq V f₀ (Δs * (c - β))).2]
      have hr_pos : 0 < 1 + 7 * r := by linarith
      rw [mul_div_assoc', div_lt_iff₀ hr_pos]
      linarith
  have hdrop : (1 / 92 : ℝ) < A₈ b₂ - A₈ b₁ := by
    rw [hA₈_eq b₂, hA₈_eq b₁, hr_b2, hr_b1]
    have h1 : (1 + 7 * (1 / 240 : ℝ)) ^ 2 / (1 + 7 * (1 / 240 : ℝ) ^ 2) = 61009 / 57607 := by
      norm_num
    have h2 : (1 + 7 * (1 / 400 : ℝ)) ^ 2 / (1 + 7 * (1 / 400 : ℝ) ^ 2) = 165649 / 160007 := by
      norm_num
    rw [h1, h2]
    have hdiff : Real.log (61009 / 57607 : ℝ) / 2 - Real.log (165649 / 160007 : ℝ) / 2 =
        Real.log ((61009 / 57607 : ℝ) / (165649 / 160007 : ℝ)) / 2 := by
      rw [← sub_div, ← Real.log_div (by norm_num : (61009 / 57607 : ℝ) ≠ 0)
        (by norm_num : (165649 / 160007 : ℝ) ≠ 0)]
    rw [hdiff]
    have hexp46 : Real.exp (1 / 46 : ℝ) < (61009 / 57607 : ℝ) / (165649 / 160007 : ℝ) :=
      lt_of_le_of_lt (exp_inv_le_div (by norm_num : (1 : ℝ) < 46)) (by norm_num)
    have hlog46 : (1 / 46 : ℝ) < Real.log ((61009 / 57607 : ℝ) / (165649 / 160007 : ℝ)) := by
      rw [← Real.log_exp (1 / 46 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) hexp46
    linarith
  have hw_le : b₂ - b₁ ≤ (2 / 3 : ℝ) / (V * Δs) := by
    have hsub : b₂ - b₁ = (Real.log 400 - Real.log 240) / (V * Δs) := by
      dsimp only [b₁, b₂]; ring
    rw [hsub]
    refine div_le_div_of_nonneg_right ?_ hVΔ.le
    rw [← Real.log_div (by norm_num) (by norm_num)]
    have h53 : (400 : ℝ) / 240 = 5 / 3 := by norm_num
    rw [h53, ← Real.log_exp (2 / 3 : ℝ)]
    refine Real.log_le_log (by norm_num) ?_
    linarith [Real.add_one_le_exp (2 / 3 : ℝ)]
  have hw_pos : 0 < b₂ - b₁ := sub_pos.mpr hb12
  have hsec : (V * Δs) / 6000 < (A₈ b₂ - A₈ b₁) ^ 2 / (b₂ - b₁) := by
    have hsq : ((1 : ℝ) / 92) ^ 2 < (A₈ b₂ - A₈ b₁) ^ 2 :=
      sq_lt_sq' (by linarith) hdrop
    have h1 : ((1 : ℝ) / 92) ^ 2 / ((2 / 3 : ℝ) / (V * Δs)) ≤
        ((1 : ℝ) / 92) ^ 2 / (b₂ - b₁) :=
      div_le_div_of_nonneg_left (by norm_num) hw_pos hw_le
    have h2 : ((1 : ℝ) / 92) ^ 2 / (b₂ - b₁) < (A₈ b₂ - A₈ b₁) ^ 2 / (b₂ - b₁) :=
      div_lt_div_of_pos_right hsq hw_pos
    have h3 : (V * Δs) / 6000 < ((1 : ℝ) / 92) ^ 2 / ((2 / 3 : ℝ) / (V * Δs)) := by
      have heq : ((1 : ℝ) / 92) ^ 2 / ((2 / 3 : ℝ) / (V * Δs)) = (3 / 16928 : ℝ) * (V * Δs) := by
        field_simp [hVΔ.ne']; ring
      rw [heq]
      nlinarith
    exact lt_of_lt_of_le h3 (le_of_lt (lt_of_le_of_lt h1 h2))
  exact ⟨hdecay, hb12, hb2c, hstrip, hsec⟩

end EightSectorVortexPinch

/-! ## Section 3: Decisive First-Exit Structural Boundary Theorem & Relative Gap-Slope Sufficiency -/

section FirstExitStructuralBoundary

/-- Neutral-sector (`F_L ≡ 0`) continuous critical-gap logarithmic doubling defect
`A_L(β) = log(1 + exp(-L κ (c - β))) - ½ log(1 + exp(-2 L κ (c - β)))` (`ν = 1`, Josephson
specific-heat exponent `α = 2 - 4 ν = -2 < 0`). -/
noncomputable def critGapLogDefect (L κ c β : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-L * κ * (c - β))) -
    Real.log (1 + Real.exp (-2 * L * κ * (c - β))) / 2

/-- Diagonal gap-slope variance `G_L^diag(β) = κ² exp(-L κ (c - β)) / (1 + exp(-L κ (c - β)))²`,
so that `L² * critGapDiagVar L κ c β = (log Z_L)''(β) - L (log Λ₀)''(β)` is the exact non-bulk
excess action variance `ΔVar_L(S₁)`. -/
noncomputable def critGapDiagVar (L κ c β : ℝ) : ℝ :=
  κ ^ 2 * Real.exp (-L * κ * (c - β)) / (1 + Real.exp (-L * κ * (c - β))) ^ 2

/-- **Decisive Structural Boundary Theorem for the Dynamic First-Exit Method
(`ΔVar_L(S₁) = O(L²) = o(L⁴)` & `F_L ≡ 0` Still Blow Up the Crossing-Strip Integral)**:
For every `L > 0`, `κ > 0`, and `c ∈ ℝ`:
1. **Exponential Decay Below `c`**: For every `β : ℝ`,
   `0 < critGapLogDefect L κ c β ≤ exp (-L * κ * (c - β))` (`→ 0` exponentially for `β < c`).
2. **Uniform Sub-Extensive Excess Specific Heat (`o(L⁴)`) Across All `β ∈ ℝ`**:
   For **every** `β ∈ ℝ`, `0 ≤ L ^ 2 * critGapDiagVar L κ c β ≤ (κ ^ 2 / 4) * L ^ 2` — strictly
   excluding both `Θ(L⁸)` latent-heat coexistence and `Θ(L⁴)` excess specific-heat jumps everywhere.
3. **Strict Containment in the Shape-4 Crossing Strip & Linear-in-`L` Divergence**:
   On `[b₁, b₂] = [c - (log 80)/(κ L), c - (log 34)/(κ L)] ⊂ (-∞, c)`, **every** `β ∈ [b₁, b₂]`
   satisfies `1 / 100 < critGapLogDefect L κ c β < ½ log(17 / 16)`, while the average squared
   secant slope exceeds `(κ * L) / 4096 → +∞`. -/
theorem critGap_subextensive_excessVar_and_strip_blowup {L κ : ℝ} (hL : 0 < L) (hκ : 0 < κ)
    (c : ℝ) :
    let b₁ := c - Real.log 80 / (L * κ)
    let b₂ := c - Real.log 34 / (L * κ)
    (∀ β : ℝ, 0 < critGapLogDefect L κ c β ∧
      critGapLogDefect L κ c β ≤ Real.exp (-L * κ * (c - β))) ∧
    (∀ β : ℝ, 0 ≤ L ^ 2 * critGapDiagVar L κ c β ∧
      L ^ 2 * critGapDiagVar L κ c β ≤ (κ ^ 2 / 4) * L ^ 2) ∧
    b₁ < b₂ ∧ b₂ < c ∧
    (∀ β ∈ Set.Icc b₁ b₂,
      (1 : ℝ) / 100 < critGapLogDefect L κ c β ∧
        critGapLogDefect L κ c β < Real.log (17 / 16 : ℝ) / 2) ∧
    (κ * L) / 4096 <
      (critGapLogDefect L κ c b₂ - critGapLogDefect L κ c b₁) ^ 2 / (b₂ - b₁) := by
  intro b₁ b₂
  have hLκ : 0 < L * κ := mul_pos hL hκ
  have hA_eq : ∀ β : ℝ,
      critGapLogDefect L κ c β =
        Real.log ((1 + Real.exp (-L * κ * (c - β))) ^ 2 /
          (1 + Real.exp (-L * κ * (c - β)) ^ 2)) / 2 := by
    intro β
    unfold critGapLogDefect
    set r := Real.exp (-L * κ * (c - β))
    have hr2 : Real.exp (-2 * L * κ * (c - β)) = r ^ 2 := by
      dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hr2]
    have hp1 : 0 < 1 + r := by positivity
    have hp2 : 0 < 1 + r ^ 2 := by positivity
    rw [Real.log_div (pow_ne_zero 2 hp1.ne') hp2.ne', Real.log_pow]
    push_cast; ring
  have hdecay : ∀ β : ℝ, 0 < critGapLogDefect L κ c β ∧
      critGapLogDefect L κ c β ≤ Real.exp (-L * κ * (c - β)) := by
    intro β
    set r := Real.exp (-L * κ * (c - β))
    have hr : 0 < r := Real.exp_pos _
    constructor
    · rw [hA_eq β]
      have hgt1 : 1 < (1 + r) ^ 2 / (1 + r ^ 2) := by
        rw [one_lt_div (by positivity)]
        linarith
      linarith [Real.log_pos hgt1]
    · unfold critGapLogDefect
      have hlog2 : 0 ≤ Real.log (1 + Real.exp (-2 * L * κ * (c - β))) :=
        Real.log_nonneg (by linarith [Real.exp_pos (-2 * L * κ * (c - β))])
      have hlog1 : Real.log (1 + r) ≤ r :=
        calc
          Real.log (1 + r) ≤ Real.log (Real.exp r) :=
            Real.log_le_log (by linarith) (by linarith [Real.add_one_le_exp r])
          _ = r := Real.log_exp r
      linarith
  have hexcess : ∀ β : ℝ, 0 ≤ L ^ 2 * critGapDiagVar L κ c β ∧
      L ^ 2 * critGapDiagVar L κ c β ≤ (κ ^ 2 / 4) * L ^ 2 := by
    intro β
    unfold critGapDiagVar
    set r := Real.exp (-L * κ * (c - β))
    have hr : 0 < r := Real.exp_pos _
    refine ⟨by positivity, ?_⟩
    have h4 : r / (1 + r) ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (1 - r)]
    have hmul : L ^ 2 * (κ ^ 2 * r / (1 + r) ^ 2) = (L ^ 2 * κ ^ 2) * (r / (1 + r) ^ 2) := by ring
    have hbound := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ L ^ 2 * κ ^ 2)
    linarith
  have hb12 : b₁ < b₂ := by
    dsimp only [b₁, b₂]
    have hlog : Real.log 34 < Real.log 80 := Real.log_lt_log (by norm_num) (by norm_num)
    linarith [div_lt_div_of_pos_right hlog hLκ]
  have hb2c : b₂ < c := by
    dsimp only [b₂]
    linarith [div_pos (Real.log_pos (by norm_num : (1 : ℝ) < 34)) hLκ]
  have hr_b1 : Real.exp (-L * κ * (c - b₁)) = 1 / 80 := by
    dsimp only [b₁]
    have harg : -L * κ * (c - (c - Real.log 80 / (L * κ))) = -Real.log 80 := by
      field_simp [hLκ.ne']; ring
    rw [harg, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hr_b2 : Real.exp (-L * κ * (c - b₂)) = 1 / 34 := by
    dsimp only [b₂]
    have harg : -L * κ * (c - (c - Real.log 34 / (L * κ))) = -Real.log 34 := by
      field_simp [hLκ.ne']; ring
    rw [harg, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hq1_mono : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ 1 →
      (1 + x) ^ 2 / (1 + x ^ 2) ≤ (1 + y) ^ 2 / (1 + y ^ 2) := by
    intro x y hx hxy hy
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hfac : (1 + y) ^ 2 * (1 + x ^ 2) - (1 + x) ^ 2 * (1 + y ^ 2) =
        2 * (y - x) * (1 - x * y) := by ring
    have hxy1 : x * y ≤ 1 := by nlinarith
    have hnn : 0 ≤ 2 * (y - x) * (1 - x * y) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hstrip : ∀ β ∈ Set.Icc b₁ b₂,
      (1 : ℝ) / 100 < critGapLogDefect L κ c β ∧
        critGapLogDefect L κ c β < Real.log (17 / 16 : ℝ) / 2 := by
    intro β ⟨h1, h2⟩
    set r := Real.exp (-L * κ * (c - β))
    have hr_ge : (1 / 80 : ℝ) ≤ r := by
      rw [← hr_b1]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hr_le : r ≤ 1 / 34 := by
      rw [← hr_b2]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hq_lo : (6561 / 6401 : ℝ) ≤ (1 + r) ^ 2 / (1 + r ^ 2) := by
      have h80 : (1 + (1 / 80 : ℝ)) ^ 2 / (1 + (1 / 80 : ℝ) ^ 2) = 6561 / 6401 := by norm_num
      rw [← h80]; exact hq1_mono (by norm_num) hr_ge (by linarith)
    have hq_hi : (1 + r) ^ 2 / (1 + r ^ 2) ≤ 1225 / 1157 := by
      have h34 : (1 + (1 / 34 : ℝ)) ^ 2 / (1 + (1 / 34 : ℝ) ^ 2) = 1225 / 1157 := by norm_num
      rw [← h34]; exact hq1_mono (by linarith) hr_le (by norm_num)
    rw [hA_eq β]
    constructor
    · have hexp50 : Real.exp (1 / 50 : ℝ) < 6561 / 6401 :=
        lt_of_le_of_lt (exp_inv_le_div (by norm_num : (1 : ℝ) < 50)) (by norm_num)
      have hlog_gt : (1 / 50 : ℝ) < Real.log ((1 + r) ^ 2 / (1 + r ^ 2)) := by
        rw [← Real.log_exp (1 / 50 : ℝ)]
        exact Real.log_lt_log (Real.exp_pos _) (lt_of_lt_of_le hexp50 hq_lo)
      linarith
    · have hlt17 : (1 + r) ^ 2 / (1 + r ^ 2) < 17 / 16 := lt_of_le_of_lt hq_hi (by norm_num)
      linarith [Real.log_lt_log (by positivity) hlt17]
  have hdrop : (1 / 64 : ℝ) < critGapLogDefect L κ c b₂ - critGapLogDefect L κ c b₁ := by
    rw [hA_eq b₂, hA_eq b₁, hr_b2, hr_b1]
    have h1 : (1 + (1 / 34 : ℝ)) ^ 2 / (1 + (1 / 34 : ℝ) ^ 2) = 1225 / 1157 := by norm_num
    have h2 : (1 + (1 / 80 : ℝ)) ^ 2 / (1 + (1 / 80 : ℝ) ^ 2) = 6561 / 6401 := by norm_num
    rw [h1, h2]
    have hdiff : Real.log (1225 / 1157 : ℝ) / 2 - Real.log (6561 / 6401 : ℝ) / 2 =
        Real.log ((1225 / 1157 : ℝ) / (6561 / 6401 : ℝ)) / 2 := by
      rw [← sub_div, ← Real.log_div (by norm_num : (1225 / 1157 : ℝ) ≠ 0)
        (by norm_num : (6561 / 6401 : ℝ) ≠ 0)]
    rw [hdiff]
    have hexp32 : Real.exp (1 / 32 : ℝ) < (1225 / 1157 : ℝ) / (6561 / 6401 : ℝ) :=
      lt_of_le_of_lt (exp_inv_le_div (by norm_num : (1 : ℝ) < 32)) (by norm_num)
    have hlog32 : (1 / 32 : ℝ) < Real.log ((1225 / 1157 : ℝ) / (6561 / 6401 : ℝ)) := by
      rw [← Real.log_exp (1 / 32 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) hexp32
    linarith
  have hw_le : b₂ - b₁ ≤ 1 / (L * κ) := by
    have hsub : b₂ - b₁ = (Real.log 80 - Real.log 34) / (L * κ) := by
      dsimp only [b₁, b₂]; ring
    rw [hsub]
    refine div_le_div_of_nonneg_right ?_ hLκ.le
    rw [← Real.log_div (by norm_num) (by norm_num), ← Real.log_exp 1]
    refine Real.log_le_log (by norm_num) ?_
    have hexp1_ge : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    linarith
  have hw_pos : 0 < b₂ - b₁ := sub_pos.mpr hb12
  have hsec : (κ * L) / 4096 <
      (critGapLogDefect L κ c b₂ - critGapLogDefect L κ c b₁) ^ 2 / (b₂ - b₁) := by
    have hsq : ((1 : ℝ) / 64) ^ 2 <
        (critGapLogDefect L κ c b₂ - critGapLogDefect L κ c b₁) ^ 2 :=
      sq_lt_sq' (by linarith) hdrop
    have h1 : ((1 : ℝ) / 64) ^ 2 / (1 / (L * κ)) ≤ ((1 : ℝ) / 64) ^ 2 / (b₂ - b₁) :=
      div_le_div_of_nonneg_left (by norm_num) hw_pos hw_le
    have h2 : ((1 : ℝ) / 64) ^ 2 / (b₂ - b₁) <
        (critGapLogDefect L κ c b₂ - critGapLogDefect L κ c b₁) ^ 2 / (b₂ - b₁) :=
      div_lt_div_of_pos_right hsq hw_pos
    have heq : ((1 : ℝ) / 64) ^ 2 / (1 / (L * κ)) = (κ * L) / 4096 := by
      field_simp [hLκ.ne']; ring
    rw [heq] at h1
    exact lt_of_le_of_lt h1 h2
  exact ⟨hdecay, hexcess, hb12, hb2c, hstrip, hsec⟩

/-- **Multiplicity-Free Shape-4 to Shape-2 Diagonal Variance Bound Under Relative Gap-Slope Control**:
For any finite excited spectrum `S : Finset ι` on spatial torus `ℤ_{4L}³` with gaps `0 ≤ Δ k` and
derivatives `|Δ' k| ≤ B_max * Δ k` (`|∂_β log ξ_k| ≤ B_max`), whenever the period-`L` (`shape-4`)
excited spectral sum satisfies `∑ k ∈ S, exp(-L * Δ k) ≤ d`, the doubled-period `2 L` (`shape-2` on
the identical spatial torus `(2L) × (4L)³`) diagonal variance obeys
`(2 * L) ^ 2 * G_{2L}^diag ≤ 4 * B_max ^ 2 * d` with **zero** volume or mode-count prefactor. -/
theorem shapeFour_to_shapeTwo_diagVar_le_of_relSlope {ι : Type*} (S : Finset ι)
    (Δ Δ' : ι → ℝ) {L B_max d : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B_max)
    (hΔ_nn : ∀ k ∈ S, 0 ≤ Δ k)
    (hrel : ∀ k ∈ S, |Δ' k| ≤ B_max * Δ k)
    (hsum_L : ∑ k ∈ S, Real.exp (-L * Δ k) ≤ d) :
    (2 * L) ^ 2 *
      ((∑ k ∈ S, Real.exp (-2 * L * Δ k) * (Δ' k) ^ 2) /
          (1 + ∑ k ∈ S, Real.exp (-2 * L * Δ k)) -
        ((∑ k ∈ S, Real.exp (-2 * L * Δ k) * Δ' k) /
          (1 + ∑ k ∈ S, Real.exp (-2 * L * Δ k))) ^ 2) ≤
      4 * B_max ^ 2 * d := by
  have hu_sq_exp : ∀ u : ℝ, 0 ≤ u → u ^ 2 * Real.exp (-u) ≤ 1 := by
    intro u hu
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : u / 2 ≤ Real.exp (u / 2 - 1) := by
      linarith [Real.add_one_le_exp (u / 2 - 1)]
    have h2 : u ≤ Real.exp (u / 2) := by
      have hmul : 2 * (u / 2) ≤ Real.exp 1 * Real.exp (u / 2 - 1) :=
        mul_le_mul he1 h1 (by positivity) (Real.exp_nonneg 1)
      have hexp_eq : Real.exp 1 * Real.exp (u / 2 - 1) = Real.exp (u / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    have hsq : u ^ 2 ≤ Real.exp u := by
      have hs : u ^ 2 ≤ Real.exp (u / 2) ^ 2 :=
        pow_le_pow_left₀ hu h2 2
      have he2 : Real.exp (u / 2) ^ 2 = Real.exp u := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rwa [he2] at hs
    calc
      u ^ 2 * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)
      _ = Real.exp 0 := by rw [← Real.exp_add]; ring_nf
      _ = 1 := Real.exp_zero
  have hden_ge1 : 1 ≤ 1 + ∑ k ∈ S, Real.exp (-2 * L * Δ k) := by
    have hnn : 0 ≤ ∑ k ∈ S, Real.exp (-2 * L * Δ k) :=
      Finset.sum_nonneg fun k _ => Real.exp_nonneg _
    linarith
  have hdrop_sq :
      (∑ k ∈ S, Real.exp (-2 * L * Δ k) * (Δ' k) ^ 2) /
          (1 + ∑ k ∈ S, Real.exp (-2 * L * Δ k)) -
        ((∑ k ∈ S, Real.exp (-2 * L * Δ k) * Δ' k) /
          (1 + ∑ k ∈ S, Real.exp (-2 * L * Δ k))) ^ 2 ≤
      ∑ k ∈ S, Real.exp (-2 * L * Δ k) * (Δ' k) ^ 2 := by
    have hnum_nn : 0 ≤ ∑ k ∈ S, Real.exp (-2 * L * Δ k) * (Δ' k) ^ 2 :=
      Finset.sum_nonneg fun k _ => by positivity
    have hdiv_le : (∑ k ∈ S, Real.exp (-2 * L * Δ k) * (Δ' k) ^ 2) /
          (1 + ∑ k ∈ S, Real.exp (-2 * L * Δ k)) ≤
        ∑ k ∈ S, Real.exp (-2 * L * Δ k) * (Δ' k) ^ 2 :=
      div_le_self hnum_nn hden_ge1
    linarith [sq_nonneg ((∑ k ∈ S, Real.exp (-2 * L * Δ k) * Δ' k) /
      (1 + ∑ k ∈ S, Real.exp (-2 * L * Δ k)))]
  calc
    (2 * L) ^ 2 *
        ((∑ k ∈ S, Real.exp (-2 * L * Δ k) * (Δ' k) ^ 2) /
            (1 + ∑ k ∈ S, Real.exp (-2 * L * Δ k)) -
          ((∑ k ∈ S, Real.exp (-2 * L * Δ k) * Δ' k) /
            (1 + ∑ k ∈ S, Real.exp (-2 * L * Δ k))) ^ 2)
        ≤ (2 * L) ^ 2 * ∑ k ∈ S, Real.exp (-2 * L * Δ k) * (Δ' k) ^ 2 :=
          mul_le_mul_of_nonneg_left hdrop_sq (sq_nonneg _)
    _ = 4 * ∑ k ∈ S, L ^ 2 * (Δ' k) ^ 2 * Real.exp (-2 * L * Δ k) := by
          rw [show (2 * L) ^ 2 = 4 * L ^ 2 by ring, mul_assoc, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 4 * ∑ k ∈ S, B_max ^ 2 * Real.exp (-L * Δ k) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by norm_num)
          have hrel_sq : (Δ' k) ^ 2 ≤ (B_max * Δ k) ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_nonneg (mul_nonneg hB (hΔ_nn k hk))]; exact hrel k hk)
          have hu_nn : 0 ≤ L * Δ k := mul_nonneg hL (hΔ_nn k hk)
          have hexp_split : Real.exp (-2 * L * Δ k) =
              Real.exp (-(L * Δ k)) * Real.exp (-L * Δ k) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp_split]
          calc
            L ^ 2 * (Δ' k) ^ 2 * (Real.exp (-(L * Δ k)) * Real.exp (-L * Δ k))
                ≤ L ^ 2 * (B_max * Δ k) ^ 2 * (Real.exp (-(L * Δ k)) * Real.exp (-L * Δ k)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hrel_sq (sq_nonneg L)) (by positivity)
            _ = B_max ^ 2 * ((L * Δ k) ^ 2 * Real.exp (-(L * Δ k))) * Real.exp (-L * Δ k) := by
                  ring
            _ ≤ B_max ^ 2 * 1 * Real.exp (-L * Δ k) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (hu_sq_exp (L * Δ k) hu_nn) (sq_nonneg B_max))
                    (Real.exp_nonneg _)
            _ = B_max ^ 2 * Real.exp (-L * Δ k) := by ring
    _ = 4 * B_max ^ 2 * ∑ k ∈ S, Real.exp (-L * Δ k) := by
          rw [← Finset.mul_sum, ← mul_assoc]
    _ ≤ 4 * B_max ^ 2 * d :=
          mul_le_mul_of_nonneg_left hsum_L (by positivity)

end FirstExitStructuralBoundary

end TruthMines.Core.MeasureTheory.GaugeTheory
