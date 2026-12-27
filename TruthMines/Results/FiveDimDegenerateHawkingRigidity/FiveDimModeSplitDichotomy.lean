/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.FiveDimAsymptoticallyFlatNoGo

/-!
# 5D `S³` vs. `S¹ × S²` Mode-Dependent Carleman Dichotomy & Clebsch–Gordan Spin-Ratio Phase Transition

Establishes the sharp topological and microlocal dichotomy between `S³` horizons (5D extremal
Myers–Perry black holes) and `S¹ × S²` horizons (5D extremal Pomeransky–Sen'kov black rings and
boosted extremal Kerr strings) under **mode-dependent, `C^∞`-admissible (`k`-bounded) radial
Carleman weights**:

1. **Global Separability & Non-Trapping on All 5D Extremal Myers–Perry `S³` Horizons
   (`extremal_myers_perry_null_potential_global_separation_and_nontrapping`)**:
   Inverts the exact `3 × 3` `(t, φ, ψ)` Boyer–Lindquist metric block of 5D pure-vacuum extremal
   Myers–Perry (`0 < a, b`, `μ = (a + b)²`, `u = a b + δu`, `s = sin² θ ∈ (0, 1)`), proving:
   * `(mpExtMetricBlock3 a b δu s).det = -δu² s (1 - s) < 0` (`ρ²` cancels identically);
   * exact global separation of `ρ² V_eff(δu, s; m₁, m₂)`;
   * strict global positivity `ρ² V_eff(δu, s; m₁, -m₁) = m₁² / (s(1 - s)) ≥ 4 m₁² > 0` along the
     horizon-generator-orthogonal lattice (`m₁ + m₂ = 0`), contrasting directly with the universal
     `perp_ratio = 4/3 > 1` trapping ratio on `S¹ × S²` extremal Pomeransky–Sen'kov black rings;
   * strict outward monotonicity `∂_{δu} V_eff(δu₁, s; m₁, m₂) > 0` at **every** radial turning
     point `V_eff(δu₁, s; m₁, m₂) = 0` (`(m₁, m₂) ≠ (0, 0)`), ruling out `τ = 0` null trapping.
2. **Exact 1D `S³`-Harmonic Carleman Differential Square Identity
   (`pointwise_s3_radial_carleman_square_identity`)**:
   Algebraic-differential integration-by-parts identity for the `S³`-separated radial conjugated
   operator `P_τ w = w'' - W_eff(t) w + 2 τ q(t) w'`.
3. **Two-Step Banach-Algebra Subadditive `S³`-Harmonic Carleman Schedule (`(a + b)² < 16 a b`)
   (`subadditive_two_step_s3_mode_weight_avoids_resonant_ring`)**:
   For **every** `0 < a, b` in the spin-ratio window `(a + b)² < 16 a b` (`7 - 4√3 < a/b < 7 + 4√3`,
   including unequal spins `a ≠ b` where `unequal_spin_myers_perry_carleman_pseudoconvexity_no_go`
   defeats every mode-independent radial weight), constructs a `k`-bounded (`C^∞`-Hadamard
   admissible, non-analytic) two-step schedule `τ_mode : ℕ → ℝ` (`τ_high < τ_low < 2 τ_high`) with
   arbitrarily large `τ_min ≤ τ_mode k` that:
   * satisfies strict Banach-algebra subadditivity `τ_mode k₃ < τ_mode k₁ + τ_mode k₂` and uniform
     exponential nonlinear product damping `exp((τ_mode k₁ + τ_mode k₂ - τ_mode k₃) ψ(t)) < 1`
     across **all** harmonic triads `k₁, k₂, k₃ ≥ 1` on `t ≤ t₀`; and
   * eliminates the Hörmander resonant ring across **all** `S³` harmonic degrees `k ≥ 1` and all
     `|m₁| + |m₂| ≤ k`, placing `1 ≤ k ≤ Q` in the zero-free regime `W_eff < 0` and `k > Q` in the
     strictly Hörmander-pseudoconvex regime `{Re p, Im p} > 0`.
4. **Sharpness of the `(a + b)² ≤ 16 a b` Spin-Ratio Threshold under `S³` Clebsch–Gordan Triads
   (`clebsch_gordan_degree_subadditive_spin_ratio_obstruction`)**:
   Whenever `16 a b < (a + b)²`, there exists an explicit threshold `τ_crit(a, b, q₀) > 0` above
   which **no** `k`-bounded parity-respecting Clebsch–Gordan subadditive `S³` degree schedule
   `τ_mode : ℕ → ℝ` can avoid the `(m₁, m₂) = (k, 0)` resonant interval for all `k ≥ 1`.
5. **Mode-Dependent Carleman Conjugation No-Go on `S¹ × S²` Intra-Collar Quasimode Families
   (`mode_dependent_carleman_weight_quasimode_conjugation_no_go`)**:
   Whenever intra-collar `τ = 0` potential wells produce quasimodes `‖L_n u_n‖_{L²(a,b)} ≤ C₀ e^{-c₁ k_n} ‖u_n‖_{L²(a,b)}`
   (`c₁ > 0`, `k_n → +∞`, as on extremal Pomeransky–Sen'kov rings and boosted Kerr strings), **no**
   sequence of mode-dependent positive radial weights `w_n` on `[a, b]` with sub-quasimode contrast
   `sup w_n / inf w_n ≤ C_w e^{c₂ k_n}` (`c₂ < c₁`, covering all `k`-bounded subadditive schedules
   where `c₂ = 0`) admits a uniform conjugated `L²` Carleman lower bound `γ > 0`.
-/

@[expose] public section

noncomputable section

open Classical Filter Finset intervalIntegral Matrix MeasureTheory Real Set
open scoped Topology

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

/-! ### 1. Exact 5D Extremal Myers–Perry `3 × 3` Metric Block Inverse, Separation & Non-Trapping -/

/-- Boyer–Lindquist radial-angular function `ρ²(a b + δu, s) = a b + δu + a² (1 - s) + b² s`
on 5D extremal Myers–Perry (`u_h = a b`, `u = a b + δu`, `s = sin² θ ∈ (0, 1)`). -/
def mpExtRhoSq (a b du s : ℝ) : ℝ :=
  a * b + du + a ^ 2 * (1 - s) + b ^ 2 * s

lemma mpExtRhoSq_pos {a b du s : ℝ} (ha : 0 < a) (hb : 0 < b) (hdu : 0 < du)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    0 < mpExtRhoSq a b du s := by
  unfold mpExtRhoSq
  have hs0 : 0 < s := hs.1
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  positivity

/-- Exact `3 × 3` `(t, φ, ψ)` covariant metric block `G₃(a, b, δu, s)` of the 5D pure-vacuum
asymptotically flat extremal Myers–Perry black hole (`μ = (a + b)²`, `u = a b + δu`,
`Ω_φ = Ω_ψ = 1 / (a + b)`). -/
def mpExtMetricBlock3 (a b du s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let u := a * b + du
  let mu := (a + b) ^ 2
  let ρ2 := mpExtRhoSq a b du s
  fun i j =>
    match i, j with
    | 0, 0 => -1 + mu / ρ2
    | 0, 1 => -mu * a * s / ρ2
    | 0, 2 => -mu * b * (1 - s) / ρ2
    | 1, 0 => -mu * a * s / ρ2
    | 1, 1 => (u + a ^ 2) * s + mu * a ^ 2 * s ^ 2 / ρ2
    | 1, 2 => mu * a * b * s * (1 - s) / ρ2
    | 2, 0 => -mu * b * (1 - s) / ρ2
    | 2, 1 => mu * a * b * s * (1 - s) / ρ2
    | 2, 2 => (u + b ^ 2) * (1 - s) + mu * b ^ 2 * (1 - s) ^ 2 / ρ2

/-- Explicit contravariant `3 × 3` inverse `G₃⁻¹(a, b, δu, s)` of `mpExtMetricBlock3`. -/
def mpExtMetricBlock3Inv (a b du s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let u := a * b + du
  let mu := (a + b) ^ 2
  let ρ2 := mpExtRhoSq a b du s
  fun i j =>
    match i, j with
    | 0, 0 => (-ρ2 - mu * (u + a ^ 2) * (u + b ^ 2) / du ^ 2) / ρ2
    | 0, 1 => (-a * mu * (u + b ^ 2) / du ^ 2) / ρ2
    | 0, 2 => (-b * mu * (u + a ^ 2) / du ^ 2) / ρ2
    | 1, 0 => (-a * mu * (u + b ^ 2) / du ^ 2) / ρ2
    | 1, 1 => (1 / s - a * b * mu / du ^ 2 - (a ^ 2 - b ^ 2) / du) / ρ2
    | 1, 2 => (-a * b * mu / du ^ 2) / ρ2
    | 2, 0 => (-b * mu * (u + a ^ 2) / du ^ 2) / ρ2
    | 2, 1 => (-a * b * mu / du ^ 2) / ρ2
    | 2, 2 => (1 / (1 - s) - a * b * mu / du ^ 2 + (a ^ 2 - b ^ 2) / du) / ρ2

/-- Exact `T`-orthogonal (`p_t = 0`) contravariant null effective potential
`V_eff(δu, s; m₁, m₂) = g^{φφ} m₁² + 2 g^{φψ} m₁ m₂ + g^{ψψ} m₂²` defined directly from the matrix
inverse `(mpExtMetricBlock3 a b du s)⁻¹`. -/
def mpExtNullPot (a b du s m₁ m₂ : ℝ) : ℝ :=
  let Ginv := (mpExtMetricBlock3 a b du s)⁻¹
  Ginv 1 1 * m₁ ^ 2 + 2 * Ginv 1 2 * m₁ * m₂ + Ginv 2 2 * m₂ ^ 2

lemma mpExtMetricBlock3_det_and_inv {a b du s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hdu : 0 < du) (hs : s ∈ Ioo (0 : ℝ) 1) :
    (mpExtMetricBlock3 a b du s).det = -du ^ 2 * s * (1 - s) ∧
    (mpExtMetricBlock3 a b du s)⁻¹ = mpExtMetricBlock3Inv a b du s := by
  have hρ : 0 < mpExtRhoSq a b du s := mpExtRhoSq_pos ha hb hdu hs
  have hs0 : s ≠ 0 := hs.1.ne'
  have hs1 : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
  have hdu0 : du ≠ 0 := hdu.ne'
  have hρ0 : mpExtRhoSq a b du s ≠ 0 := hρ.ne'
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_fin_three]
    dsimp [mpExtMetricBlock3]
    field_simp [hρ0]
    unfold mpExtRhoSq
    ring
  · refine Matrix.inv_eq_right_inv (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;>
      · simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, Matrix.one_apply,
          ↓reduceIte]
        dsimp [mpExtMetricBlock3, mpExtMetricBlock3Inv]
        field_simp [hρ0, hdu0, hs0, hs1]
        unfold mpExtRhoSq
        ring

/-- **Global Separability, Orthogonal-Mode Positivity & Non-Trapping on All 5D Extremal
Myers–Perry `S³` Black Holes**:
For all `0 < a, 0 < b`, `0 < δu`, and `s ∈ (0, 1)`:
1. `(mpExtMetricBlock3 a b δu s).det = -δu² s (1 - s) < 0`;
2. `ρ²(a b + δu, s) V_eff(δu, s; m₁, m₂)` separates globally into an angular `S³` barrier plus a
   purely radial potential;
3. Along the horizon-generator-orthogonal lattice `m₁ + m₂ = 0`,
   `4 m₁² ≤ ρ² V_eff(δu, s; m₁, -m₁)` (strictly positive everywhere when `m₁ ≠ 0`, contrasting
   with `perp_ratio = 4/3 > 1` on `S¹ × S²` extremal Pomeransky–Sen'kov black rings); and
4. For every `(m₁, m₂) ≠ (0, 0)`, at **every** exterior radial turning point
   `V_eff(δu, s; m₁, m₂) = 0`, necessarily `m₁ + m₂ ≠ 0` and `0 < ∂_{δu} V_eff(δu, s; m₁, m₂)`
   (zero `τ = 0` trapped null orbits and universal differential pseudoconvexity on `S³`). -/
theorem extremal_myers_perry_null_potential_global_separation_and_nontrapping
    {a b du s : ℝ} (ha : 0 < a) (hb : 0 < b) (hdu : 0 < du) (hs : s ∈ Ioo (0 : ℝ) 1) :
    (mpExtMetricBlock3 a b du s).det = -du ^ 2 * s * (1 - s) ∧
    (mpExtMetricBlock3 a b du s).det < 0 ∧
    (∀ m₁ m₂ : ℝ,
      mpExtRhoSq a b du s * mpExtNullPot a b du s m₁ m₂ =
        (m₁ ^ 2 / s + m₂ ^ 2 / (1 - s)) -
          a * b * (a + b) ^ 2 * (m₁ + m₂) ^ 2 / du ^ 2 -
          (a ^ 2 - b ^ 2) * (m₁ ^ 2 - m₂ ^ 2) / du) ∧
    (∀ m₁ : ℝ,
      4 * m₁ ^ 2 ≤ mpExtRhoSq a b du s * mpExtNullPot a b du s m₁ (-m₁)) ∧
    (∀ m₁ m₂ : ℝ, (m₁ ≠ 0 ∨ m₂ ≠ 0) →
      mpExtNullPot a b du s m₁ m₂ = 0 →
        m₁ + m₂ ≠ 0 ∧ 0 < deriv (fun r => mpExtNullPot a b r s m₁ m₂) du) := by
  obtain ⟨hdet, hinv⟩ := mpExtMetricBlock3_det_and_inv ha hb hdu hs
  have hs0 : 0 < s := hs.1
  have hs1 : 0 < 1 - s := sub_pos.mpr hs.2
  have hρ : 0 < mpExtRhoSq a b du s := mpExtRhoSq_pos ha hb hdu hs
  have hdet_neg : (mpExtMetricBlock3 a b du s).det < 0 := by
    rw [hdet]
    have hpos : 0 < du ^ 2 * s * (1 - s) := by positivity
    linarith
  have hsep_all : ∀ {r : ℝ}, 0 < r → ∀ m₁ m₂ : ℝ,
      mpExtRhoSq a b r s * mpExtNullPot a b r s m₁ m₂ =
        (m₁ ^ 2 / s + m₂ ^ 2 / (1 - s)) -
          a * b * (a + b) ^ 2 * (m₁ + m₂) ^ 2 / r ^ 2 -
          (a ^ 2 - b ^ 2) * (m₁ ^ 2 - m₂ ^ 2) / r := by
    intro r hr m₁ m₂
    have hinv_r := (mpExtMetricBlock3_det_and_inv ha hb hr hs).2
    have hρ_r : 0 < mpExtRhoSq a b r s := mpExtRhoSq_pos ha hb hr hs
    unfold mpExtNullPot
    rw [hinv_r]
    dsimp [mpExtMetricBlock3Inv]
    field_simp [hρ_r.ne', hr.ne', hs0.ne', hs1.ne']
    ring
  have horth : ∀ m₁ : ℝ,
      4 * m₁ ^ 2 ≤ mpExtRhoSq a b du s * mpExtNullPot a b du s m₁ (-m₁) := by
    intro m₁
    rw [hsep_all hdu m₁ (-m₁)]
    have hid :
        (m₁ ^ 2 / s + (-m₁) ^ 2 / (1 - s)) -
            a * b * (a + b) ^ 2 * (m₁ + -m₁) ^ 2 / du ^ 2 -
            (a ^ 2 - b ^ 2) * (m₁ ^ 2 - (-m₁) ^ 2) / du =
          m₁ ^ 2 / (s * (1 - s)) := by
      field_simp [hs0.ne', hs1.ne', hdu.ne']
      ring
    rw [hid]
    have hs_prod_pos : 0 < s * (1 - s) := mul_pos hs0 hs1
    have hs_amgm : 4 * (s * (1 - s)) ≤ 1 := by
      have hsq : 0 ≤ (2 * s - 1) ^ 2 := sq_nonneg (2 * s - 1)
      nlinarith
    rw [le_div_iff₀ hs_prod_pos]
    have hm_nn : 0 ≤ m₁ ^ 2 := sq_nonneg m₁
    nlinarith
  refine ⟨hdet, hdet_neg, hsep_all hdu, horth, ?_⟩
  intro m₁ m₂ hm_ne hV0
  have hsum_ne : m₁ + m₂ ≠ 0 := by
    intro hsum
    have hm2 : m₂ = -m₁ := by linarith
    have hm1_ne : m₁ ≠ 0 := by
      rcases hm_ne with h1 | h2
      · exact h1
      · intro h0; apply h2; linarith
    have h4pos : 0 < 4 * m₁ ^ 2 := by positivity
    have hle := horth m₁
    rw [← hm2, hV0, mul_zero] at hle
    linarith
  refine ⟨hsum_ne, ?_⟩
  let A_ang : ℝ := m₁ ^ 2 / s + m₂ ^ 2 / (1 - s)
  let C_rad : ℝ := a * b * (a + b) ^ 2 * (m₁ + m₂) ^ 2
  let B_rad : ℝ := (a ^ 2 - b ^ 2) * (m₁ ^ 2 - m₂ ^ 2)
  let F : ℝ → ℝ := fun r => A_ang - C_rad / r ^ 2 - B_rad / r
  have hF_du : F du = 0 := by
    have h1 := hsep_all hdu m₁ m₂
    rw [hV0, mul_zero] at h1
    dsimp [F, A_ang, C_rad, B_rad]
    exact h1.symm
  have hd_r2 : HasDerivAt (fun r : ℝ => C_rad / r ^ 2) (-2 * C_rad / du ^ 3) du := by
    have hp : HasDerivAt (fun r : ℝ => r ^ 2) (2 * du) du := by
      convert hasDerivAt_pow 2 du using 1; ring
    convert ((hasDerivAt_const du C_rad).fun_div hp (pow_ne_zero 2 hdu.ne')) using 1
    field_simp [hdu.ne']; ring
  have hd_r1 : HasDerivAt (fun r : ℝ => B_rad / r) (-B_rad / du ^ 2) du := by
    convert ((hasDerivAt_const du B_rad).fun_div (hasDerivAt_id' du) hdu.ne') using 1
    field_simp [hdu.ne']; ring
  have hdF : HasDerivAt F (2 * C_rad / du ^ 3 + B_rad / du ^ 2) du := by
    dsimp [F]
    convert ((hasDerivAt_const du A_ang).sub hd_r2).sub hd_r1 using 1
    ring
  have hdρ : HasDerivAt (fun r : ℝ => mpExtRhoSq a b r s) 1 du := by
    unfold mpExtRhoSq
    have h1 : HasDerivAt (fun r : ℝ => a * b + r) (0 + 1) du :=
      (hasDerivAt_const du (a * b)).add (hasDerivAt_id' du)
    have h2 : HasDerivAt (fun r : ℝ => a * b + r + a ^ 2 * (1 - s)) (0 + 1 + 0) du :=
      h1.add (hasDerivAt_const du (a ^ 2 * (1 - s)))
    exact (h2.add (hasDerivAt_const du (b ^ 2 * s))).congr_deriv (by ring)
  have hev_eq :
      (fun r => mpExtNullPot a b r s m₁ m₂) =ᶠ[𝓝 du]
        (fun r => F r / mpExtRhoSq a b r s) := by
    filter_upwards [Ioi_mem_nhds hdu] with r hr
    have hρ_r : 0 < mpExtRhoSq a b r s := mpExtRhoSq_pos ha hb hr hs
    have h1 := hsep_all hr m₁ m₂
    exact (eq_div_iff hρ_r.ne').mpr (by rw [mul_comm]; exact h1)
  rw [hev_eq.deriv_eq, (hdF.fun_div hdρ hρ.ne').deriv, hF_du, mul_one, sub_zero]
  have hFp_id :
      du * (2 * C_rad / du ^ 3 + B_rad / du ^ 2) + F du = A_ang + C_rad / du ^ 2 := by
    dsimp [F]
    field_simp [hdu.ne']
    ring
  rw [hF_du, add_zero] at hFp_id
  have hA_nn : 0 ≤ A_ang := by dsimp [A_ang]; positivity
  have hC_pos : 0 < C_rad / du ^ 2 := by
    dsimp [C_rad]
    have hsq_pos : 0 < (m₁ + m₂) ^ 2 := sq_pos_of_ne_zero hsum_ne
    positivity
  have hdu_Fp_pos : 0 < du * (2 * C_rad / du ^ 3 + B_rad / du ^ 2) := by
    rw [hFp_id]; linarith
  have hFp_pos : 0 < 2 * C_rad / du ^ 3 + B_rad / du ^ 2 :=
    pos_of_mul_pos_right hdu_Fp_pos hdu.le
  exact div_pos (mul_pos hFp_pos hρ) (sq_pos_of_pos hρ)

/-! ### 2. `S³`-Separated Radial Carleman Operator & Two-Step Subadditive Schedule (`(a + b)² < 16 a b`) -/

/-- Exact 1D `S³`-harmonic Carleman differential integration-by-parts square identity for
`P_τ w(t) = w''(t) - W(t) w(t) + 2 τ q(t) w'(t)`. -/
theorem pointwise_s3_radial_carleman_square_identity
    {w dw q W : ℝ → ℝ} {ddw qp Wp τ t : ℝ}
    (hw : HasDerivAt w (dw t) t)
    (hdw : HasDerivAt dw ddw t)
    (hq : HasDerivAt q qp t)
    (hW : HasDerivAt W Wp t) :
    let fluxDeriv :=
      2 * τ * qp * (dw t) ^ 2 + 4 * τ * q t * dw t * ddw -
        (2 * τ * qp * W t * (w t) ^ 2 + 2 * τ * q t * Wp * (w t) ^ 2 +
          4 * τ * q t * W t * w t * dw t)
    HasDerivAt (fun z => 2 * τ * q z * (dw z) ^ 2 - 2 * τ * q z * W z * (w z) ^ 2)
      fluxDeriv t ∧
    (ddw - W t * w t + 2 * τ * q t * dw t) ^ 2 =
      (ddw - W t * w t) ^ 2 +
        (4 * τ ^ 2 * (q t) ^ 2 - 2 * τ * qp) * (dw t) ^ 2 +
        2 * τ * (qp * W t + q t * Wp) * (w t) ^ 2 +
        fluxDeriv := by
  have hdw2 : HasDerivAt (fun z => (dw z) ^ 2) (2 * dw t * ddw) t := by
    convert hdw.pow 2 using 1; ring
  have hw2 : HasDerivAt (fun z => (w z) ^ 2) (2 * w t * dw t) t := by
    convert hw.pow 2 using 1; ring
  have hterm1 : HasDerivAt (fun z => 2 * τ * q z * (dw z) ^ 2)
      (2 * τ * qp * (dw t) ^ 2 + 4 * τ * q t * dw t * ddw) t :=
    ((hq.const_mul (2 * τ)).fun_mul hdw2).congr_deriv (by ring)
  have hqW : HasDerivAt (fun z => 2 * τ * q z * W z)
      (2 * τ * qp * W t + 2 * τ * q t * Wp) t :=
    ((hq.const_mul (2 * τ)).fun_mul hW).congr_deriv (by ring)
  have hterm2 : HasDerivAt (fun z => 2 * τ * q z * W z * (w z) ^ 2)
      (2 * τ * qp * W t * (w t) ^ 2 + 2 * τ * q t * Wp * (w t) ^ 2 +
        4 * τ * q t * W t * w t * dw t) t :=
    (hqW.fun_mul hw2).congr_deriv (by ring)
  refine ⟨hterm1.sub hterm2, ?_⟩
  ring

/-- `S³`-separated radial Carleman effective potential `W_eff(δu; τ, q, k, m₁, m₂)` on 5D extremal
Myers–Perry for spherical harmonic degree `k` (`-Δ_{S³} Y = k(k + 2) Y`, `(k + 1)² = 1 + k(k + 2)`)
under `e^{-τ ψ(t)} (∂_t² - W₀(e^t)) e^{+τ ψ(t)}`. -/
def mpExtRadialCarlemanWeff (a b du τ q k m₁ m₂ : ℝ) : ℝ :=
  (((k + 1) ^ 2 - 4 * τ ^ 2 * q ^ 2) -
    a * b * (a + b) ^ 2 * (m₁ + m₂) ^ 2 / du ^ 2 -
    (a ^ 2 - b ^ 2) * (m₁ ^ 2 - m₂ ^ 2) / du) / 4

/-- Exact `t`-derivative `d/dt (mpExtRadialCarlemanWeff a b (e^t) τ (q(t)) k m₁ m₂)` along `δu = e^t`
and `q'(t) = qp`. -/
def mpExtRadialCarlemanWeffDerivT (a b du τ q qp m₁ m₂ : ℝ) : ℝ :=
  -2 * τ ^ 2 * q * qp +
    (2 * a * b * (a + b) ^ 2 * (m₁ + m₂) ^ 2 / du ^ 2 +
      (a ^ 2 - b ^ 2) * (m₁ ^ 2 - m₂ ^ 2) / du) / 4

/-- Real part `Re p_τ(t, ξ_t) = -ξ_t² - W_eff` of the `S³`-separated radial Carleman symbol. -/
def mpExtRadialSymbolRe (a b du τ q k m₁ m₂ ξ_t : ℝ) : ℝ :=
  -ξ_t ^ 2 - mpExtRadialCarlemanWeff a b du τ q k m₁ m₂

/-- Imaginary part `Im p_τ(t, ξ_t) = 2 τ q ξ_t` of the `S³`-separated radial Carleman symbol. -/
def mpExtRadialSymbolIm (τ q ξ_t : ℝ) : ℝ :=
  2 * τ * q * ξ_t

/-- Symplectic Poisson bracket `{Re p_τ, Im p_τ} = 2 τ (-2 q'(t) ξ_t² + q(t) W_eff'(t))`. -/
def mpExtRadialHormanderBracket (a b du τ q qp m₁ m₂ ξ_t : ℝ) : ℝ :=
  2 * τ * (-2 * qp * ξ_t ^ 2 + q * mpExtRadialCarlemanWeffDerivT a b du τ q qp m₁ m₂)

lemma hasDerivAt_mpExtRadialCarlemanWeff
    (a b τ k m₁ m₂ t : ℝ) :
    HasDerivAt
      (fun z => mpExtRadialCarlemanWeff a b (Real.exp z) τ (carlemanQ5 z) k m₁ m₂)
      (mpExtRadialCarlemanWeffDerivT a b (Real.exp t) τ (carlemanQ5 t) (carlemanQp5 t) m₁ m₂) t := by
  unfold mpExtRadialCarlemanWeff mpExtRadialCarlemanWeffDerivT
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hq := hasDerivAt_carlemanQ5 t
  have hq2 : HasDerivAt (fun z => (carlemanQ5 z) ^ 2) (2 * carlemanQ5 t * carlemanQp5 t) t := by
    convert hq.pow 2 using 1; ring
  have hd_top : HasDerivAt (fun z => (k + 1) ^ 2 - 4 * τ ^ 2 * (carlemanQ5 z) ^ 2)
      (-8 * τ ^ 2 * carlemanQ5 t * carlemanQp5 t) t := by
    convert (hasDerivAt_const t ((k + 1) ^ 2)).sub (hq2.const_mul (4 * τ ^ 2)) using 1
    ring
  let C_rad : ℝ := a * b * (a + b) ^ 2 * (m₁ + m₂) ^ 2
  let B_rad : ℝ := (a ^ 2 - b ^ 2) * (m₁ ^ 2 - m₂ ^ 2)
  have hexp2 : HasDerivAt (fun z => (Real.exp z) ^ 2) (2 * (Real.exp t) ^ 2) t := by
    convert (Real.hasDerivAt_exp t).pow 2 using 1; ring
  have hd_c : HasDerivAt (fun z => C_rad / (Real.exp z) ^ 2)
      (-2 * C_rad / (Real.exp t) ^ 2) t := by
    convert ((hasDerivAt_const t C_rad).fun_div hexp2 (pow_ne_zero 2 hexp_pos.ne')) using 1
    field_simp [hexp_pos.ne']; ring
  have hd_b : HasDerivAt (fun z => B_rad / Real.exp z) (-B_rad / Real.exp t) t := by
    convert ((hasDerivAt_const t B_rad).fun_div (Real.hasDerivAt_exp t) hexp_pos.ne') using 1
    field_simp [hexp_pos.ne']; ring
  convert ((hd_top.sub hd_c).sub hd_b).div_const (4 : ℝ) using 1
  dsimp [C_rad, B_rad]
  ring

private lemma mpExtRadialCarlemanWeff_complete_sq
    {a b du τ q k m₁ m₂ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hdu : du ≠ 0) :
    4 * du ^ 2 * mpExtRadialCarlemanWeff a b du τ q k m₁ m₂ =
      -(2 * a * b * (a + b) * (m₁ + m₂) + (a - b) * (m₁ - m₂) * du) ^ 2 / (4 * a * b) -
        (4 * τ ^ 2 * q ^ 2 - (k + 1) ^ 2 - (a - b) ^ 2 * (m₁ - m₂) ^ 2 / (4 * a * b)) * du ^ 2 := by
  unfold mpExtRadialCarlemanWeff
  field_simp [ha, hb, hdu]
  ring

private lemma mpExtRadialCarlemanWeff_deriv_add_id
    {a b du τ q k m₁ m₂ : ℝ} (hdu : du ≠ 0) :
    (2 * a * b * (a + b) ^ 2 * (m₁ + m₂) ^ 2 / du ^ 2 +
      (a ^ 2 - b ^ 2) * (m₁ ^ 2 - m₂ ^ 2) / du) / 4 +
      mpExtRadialCarlemanWeff a b du τ q k m₁ m₂ =
    (((k + 1) ^ 2 - 4 * τ ^ 2 * q ^ 2) +
      a * b * (a + b) ^ 2 * (m₁ + m₂) ^ 2 / du ^ 2) / 4 := by
  unfold mpExtRadialCarlemanWeff
  field_simp [hdu]
  ring

/-- **Two-Step Banach-Algebra Subadditive `S³`-Harmonic Carleman Schedule (`(a + b)² < 16 a b`)**:
For **every** 5D extremal Myers–Perry spin pair `0 < a, 0 < b` satisfying `(a + b)² < 16 a b`
(`7 - 4√3 < a/b < 7 + 4√3`, covering unequal spins `a ≠ b` where every mode-independent radial
Carleman weight fails by `unequal_spin_myers_perry_carleman_pseudoconvexity_no_go`) and **every**
target threshold `τ_min > 0`, there exist a collar cutoff `t₀ ≤ 0`, a degree cutoff `Q ≥ 1`, and a
two-step `k`-bounded (`C^∞`-Hadamard admissible) schedule `τ_mode : ℕ → ℝ` (`τ_high < τ_low < 2 τ_high`)
such that:
1. `∀ k ≥ 1, τ_min ≤ τ_mode k ∧ τ_mode k ≤ τ_low` (arbitrarily large and uniformly bounded in `k`);
2. **Strict Banach-algebra subadditivity & uniform exponential nonlinear product damping**:
   for all `k₁ ≥ 1, k₂ ≥ 1, k₃ ≥ 1` and all `t ≤ t₀`,
   `τ_mode k₃ < τ_mode k₁ + τ_mode k₂` and
   `exp((τ_mode k₁ + τ_mode k₂ - τ_mode k₃) * carlemanPsi5 t) < 1`;
3. **Complete elimination of the Hörmander resonant ring across ALL `S³` harmonics `k ≥ 1`**:
   for every `k ≥ 1`, every `(m₁, m₂)` with `|m₁| + |m₂| ≤ k`, and every `t ≤ t₀`:
   * if `k ≤ Q` (Regime 1), `W_eff(e^t; τ_mode k, q(t), k, m₁, m₂) < 0` (the complex characteristic
     set `{Re p = 0 ∧ Im p = 0}` is empty);
   * if `Q < k` (Regime 2), at every `ξ_t ∈ ℝ` with `Re p = 0` and `Im p = 0`, the symplectic
     Poisson bracket satisfies `0 < mpExtRadialHormanderBracket` (strict Hörmander pseudoconvexity);
   * consequently, `Re p = 0 → Im p = 0 → 0 < {Re p, Im p}` holds unconditionally across **all**
     `k ≥ 1`, `|m₁| + |m₂| ≤ k`, `t ≤ t₀`, and `ξ_t ∈ ℝ`. -/
theorem subadditive_two_step_s3_mode_weight_avoids_resonant_ring
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab16 : (a + b) ^ 2 < 16 * a * b)
    {τ_min : ℝ} (hτ_min : 0 < τ_min) :
    ∃ (t₀ : ℝ) (Q : ℕ) (τ_low τ_high : ℝ) (τ_mode : ℕ → ℝ),
      t₀ ≤ 0 ∧
      1 ≤ Q ∧
      τ_min ≤ τ_high ∧
      τ_high < τ_low ∧
      τ_low < 2 * τ_high ∧
      (∀ k : ℕ, τ_mode k = if k ≤ Q then τ_low else τ_high) ∧
      (∀ k ≥ 1, τ_min ≤ τ_mode k ∧ τ_mode k ≤ τ_low) ∧
      (∀ k₁ ≥ 1, ∀ k₂ ≥ 1, ∀ k₃ ≥ 1,
        τ_mode k₃ < τ_mode k₁ + τ_mode k₂ ∧
        ∀ t ≤ t₀, Real.exp ((τ_mode k₁ + τ_mode k₂ - τ_mode k₃) * carlemanPsi5 t) < 1) ∧
      (∀ k : ℕ, 1 ≤ k → ∀ m₁ m₂ : ℝ, |m₁| + |m₂| ≤ (k : ℝ) → ∀ t ≤ t₀,
        let du := Real.exp t
        let q := carlemanQ5 t
        let qp := carlemanQp5 t
        let τ := τ_mode k
        ((k ≤ Q ∧ mpExtRadialCarlemanWeff a b du τ q (k : ℝ) m₁ m₂ < 0) ∨
         (Q < k ∧ ∀ ξ_t : ℝ,
            mpExtRadialSymbolRe a b du τ q (k : ℝ) m₁ m₂ ξ_t = 0 →
            mpExtRadialSymbolIm τ q ξ_t = 0 →
              0 < mpExtRadialHormanderBracket a b du τ q qp m₁ m₂ ξ_t)) ∧
        (∀ ξ_t : ℝ,
          mpExtRadialSymbolRe a b du τ q (k : ℝ) m₁ m₂ ξ_t = 0 →
          mpExtRadialSymbolIm τ q ξ_t = 0 →
            0 < mpExtRadialHormanderBracket a b du τ q qp m₁ m₂ ξ_t)) := by
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hsqrt_pos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr hab_pos
  have h4sqrt_pos : 0 < 4 * Real.sqrt (a * b) := by positivity
  let α : ℝ := (a + b) / (4 * Real.sqrt (a * b))
  have hsqrt_sq : (Real.sqrt (a * b)) ^ 2 = a * b := Real.sq_sqrt hab_pos.le
  have hα_lt1 : α < 1 := by
    dsimp [α]
    rw [div_lt_one h4sqrt_pos]
    have hsq_lt : (a + b) ^ 2 < (4 * Real.sqrt (a * b)) ^ 2 := by
      calc
        (a + b) ^ 2 < 16 * a * b := hab16
        _ = 16 * (a * b) := by ring
        _ = 16 * (Real.sqrt (a * b)) ^ 2 := by rw [hsqrt_sq]
        _ = (4 * Real.sqrt (a * b)) ^ 2 := by ring
    nlinarith [add_pos ha hb, h4sqrt_pos, hsq_lt]
  have hα_ge_half : (1 / 2 : ℝ) ≤ α := by
    dsimp [α]
    rw [le_div_iff₀ h4sqrt_pos]
    have hsq_ge : (2 * Real.sqrt (a * b)) ^ 2 ≤ (a + b) ^ 2 := by
      have h1 : (2 * Real.sqrt (a * b)) ^ 2 = 4 * a * b := by
        calc
          (2 * Real.sqrt (a * b)) ^ 2 = 4 * (Real.sqrt (a * b)) ^ 2 := by ring
          _ = 4 * (a * b) := by rw [hsqrt_sq]
          _ = 4 * a * b := by ring
      have h2 : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
      linarith
    nlinarith [add_pos ha hb, h4sqrt_pos, hsq_ge]
  have h1mα_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
  have h1mα_lt1 : 1 - α < 1 := by linarith [hα_ge_half]
  let t₀ : ℝ := 2 * Real.log (1 - α)
  have ht₀_neg : t₀ < 0 := by
    dsimp [t₀]
    have hlog : Real.log (1 - α) < 0 := Real.log_neg h1mα_pos h1mα_lt1
    linarith
  let q_min : ℝ := (1 + α) / 2
  have hq_min_gt_α : α < q_min := by dsimp [q_min]; linarith
  have hq_min_lt1 : q_min < 1 := by dsimp [q_min]; linarith
  have hq_min_pos : 0 < q_min := by linarith [hα_ge_half, hq_min_gt_α]
  have hq_on_collar : ∀ t ≤ t₀, q_min ≤ carlemanQ5 t ∧ carlemanQ5 t < 1 ∧ carlemanQp5 t < 0 := by
    intro t ht
    have ht0 : t ≤ 0 := le_trans ht ht₀_neg.le
    obtain ⟨_, hq_lt1, hqp_neg⟩ := carlemanQ5_bounds ht0
    have hexp_le : Real.exp (t / 2) ≤ 1 - α := by
      have h1 : t / 2 ≤ Real.log (1 - α) := by dsimp [t₀] at ht; linarith
      rw [← Real.exp_log h1mα_pos]
      exact Real.exp_le_exp.mpr h1
    have hq_ge : q_min ≤ carlemanQ5 t := by
      unfold carlemanQ5
      dsimp [q_min]
      linarith
    exact ⟨hq_ge, hq_lt1, hqp_neg⟩
  obtain ⟨Q, hQ_gt⟩ := exists_nat_gt (max 1 (2 * τ_min))
  have hQ1_real : (1 : ℝ) < (Q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hQ_gt
  have hQ_ge1 : 1 ≤ Q := by exact_mod_cast hQ1_real.le
  have h2τ_lt_Q : 2 * τ_min < (Q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hQ_gt
  let τ_high : ℝ := ((Q : ℝ) + 1) / 2
  let S_lo : ℝ := ((Q : ℝ) + 1) * α / q_min
  let τ_low : ℝ := (S_lo + ((Q : ℝ) + 1)) / 2
  let τ_mode : ℕ → ℝ := fun k => if k ≤ Q then τ_low else τ_high
  have hQ1_pos : (0 : ℝ) < (Q : ℝ) + 1 := by linarith
  have hτ_min_le_high : τ_min ≤ τ_high := by dsimp [τ_high]; linarith
  have hτ_high_pos : 0 < τ_high := lt_of_lt_of_le hτ_min hτ_min_le_high
  have hhigh_lt_Slo : τ_high < S_lo := by
    dsimp [τ_high, S_lo]
    have hhalf_lt : (1 / 2 : ℝ) < α / q_min := by
      rw [div_lt_div_iff₀ two_pos hq_min_pos]
      linarith [hα_ge_half, hq_min_lt1]
    have hid : ((Q : ℝ) + 1) / 2 = ((Q : ℝ) + 1) * (1 / 2) := by ring
    have hid2 : ((Q : ℝ) + 1) * α / q_min = ((Q : ℝ) + 1) * (α / q_min) := by ring
    rw [hid, hid2]
    exact mul_lt_mul_of_pos_left hhalf_lt hQ1_pos
  have hSlo_lt_2high : S_lo < 2 * τ_high := by
    dsimp [S_lo, τ_high]
    have hrat_lt1 : α / q_min < 1 := (div_lt_one hq_min_pos).mpr hq_min_gt_α
    have h1 : ((Q : ℝ) + 1) * (α / q_min) < ((Q : ℝ) + 1) * 1 :=
      mul_lt_mul_of_pos_left hrat_lt1 hQ1_pos
    have hid : ((Q : ℝ) + 1) * α / q_min = ((Q : ℝ) + 1) * (α / q_min) := by ring
    linarith
  have hhigh_lt_low : τ_high < τ_low := by
    dsimp [τ_low]
    have h2 : 2 * τ_high = (Q : ℝ) + 1 := by dsimp [τ_high]; ring
    linarith [hhigh_lt_Slo, h2]
  have hlow_lt_2high : τ_low < 2 * τ_high := by
    dsimp [τ_low]
    have h2 : 2 * τ_high = (Q : ℝ) + 1 := by dsimp [τ_high]; ring
    linarith [hSlo_lt_2high, h2]
  have hSlo_lt_low : S_lo < τ_low := by
    dsimp [τ_low]
    have h2 : 2 * τ_high = (Q : ℝ) + 1 := by dsimp [τ_high]; ring
    linarith [hSlo_lt_2high, h2]
  have hτ_bds : ∀ k : ℕ, τ_high ≤ τ_mode k ∧ τ_mode k ≤ τ_low := by
    intro k
    dsimp [τ_mode]
    split_ifs
    · exact ⟨hhigh_lt_low.le, le_rfl⟩
    · exact ⟨le_rfl, hhigh_lt_low.le⟩
  refine ⟨t₀, Q, τ_low, τ_high, τ_mode, ht₀_neg.le, hQ_ge1, hτ_min_le_high,
    hhigh_lt_low, hlow_lt_2high, fun _ => rfl, ?_, ?_, ?_⟩
  · intro k _
    exact ⟨le_trans hτ_min_le_high (hτ_bds k).1, (hτ_bds k).2⟩
  · intro k₁ _ k₂ _ k₃ _
    have h1 := (hτ_bds k₁).1
    have h2 := (hτ_bds k₂).1
    have h3 := (hτ_bds k₃).2
    have hsub : τ_mode k₃ < τ_mode k₁ + τ_mode k₂ := by linarith [hlow_lt_2high, h1, h2, h3]
    refine ⟨hsub, fun t ht => ?_⟩
    have ht0 : t ≤ 0 := le_trans ht ht₀_neg.le
    have hpsi_neg : carlemanPsi5 t < 0 := by
      unfold carlemanPsi5
      have hexp_pos : 0 < Real.exp (t / 2) := Real.exp_pos _
      linarith
    have hdiff_pos : 0 < τ_mode k₁ + τ_mode k₂ - τ_mode k₃ := sub_pos.mpr hsub
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hdiff_pos hpsi_neg)
  · intro k hk m₁ m₂ hm_sum t ht
    obtain ⟨hq_ge, hq_lt1, hqp_neg⟩ := hq_on_collar t ht
    have hq_pos : 0 < carlemanQ5 t := lt_of_lt_of_le hq_min_pos hq_ge
    have hdu_pos : 0 < Real.exp t := Real.exp_pos t
    by_cases hkQ : k ≤ Q
    · -- Regime 1: 1 ≤ k ≤ Q, τ_mode k = τ_low > S_lo ==> W_eff < 0 everywhere:
      have hτ_eq : τ_mode k = τ_low := by simp [τ_mode, hkQ]
      have hk_le_Q : (k : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hkQ
      have h2τq_gt : ((k : ℝ) + 1) * (a + b) / (2 * Real.sqrt (a * b)) <
          2 * τ_mode k * carlemanQ5 t := by
        rw [hτ_eq]
        have h2 : S_lo * q_min = ((Q : ℝ) + 1) * α := by
          dsimp [S_lo]; exact div_mul_cancel₀ _ hq_min_pos.ne'
        have h3 : 2 * (((Q : ℝ) + 1) * α) =
            ((Q : ℝ) + 1) * (a + b) / (2 * Real.sqrt (a * b)) := by
          dsimp [α]; field_simp [hsqrt_pos.ne']; ring
        have h4 : ((k : ℝ) + 1) * (a + b) / (2 * Real.sqrt (a * b)) ≤
            ((Q : ℝ) + 1) * (a + b) / (2 * Real.sqrt (a * b)) := by
          gcongr
        have h5 : S_lo * q_min < τ_low * carlemanQ5 t := by
          calc
            S_lo * q_min < τ_low * q_min := mul_lt_mul_of_pos_right hSlo_lt_low hq_min_pos
            _ ≤ τ_low * carlemanQ5 t := mul_le_mul_of_nonneg_left hq_ge (by positivity)
        linarith
      have h4τ2q2_gt :
          ((k : ℝ) + 1) ^ 2 + (a - b) ^ 2 * (k : ℝ) ^ 2 / (4 * a * b) <
            4 * (τ_mode k) ^ 2 * (carlemanQ5 t) ^ 2 := by
        have hpos_lhs : 0 < ((k : ℝ) + 1) * (a + b) / (2 * Real.sqrt (a * b)) := by
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          positivity
        have hsq1 :
            (((k : ℝ) + 1) * (a + b) / (2 * Real.sqrt (a * b))) ^ 2 <
              (2 * τ_mode k * carlemanQ5 t) ^ 2 :=
          pow_lt_pow_left₀ h2τq_gt hpos_lhs.le (by decide)
        have hsq_eq :
            (((k : ℝ) + 1) * (a + b) / (2 * Real.sqrt (a * b))) ^ 2 =
              ((k : ℝ) + 1) ^ 2 * (a + b) ^ 2 / (4 * a * b) := by
          rw [div_pow, mul_pow, show (2 * Real.sqrt (a * b)) ^ 2 = 4 * (Real.sqrt (a * b)) ^ 2 by ring,
            hsqrt_sq]
          ring
        have hgap_nn :
            ((k : ℝ) + 1) ^ 2 + (a - b) ^ 2 * (k : ℝ) ^ 2 / (4 * a * b) ≤
              ((k : ℝ) + 1) ^ 2 * (a + b) ^ 2 / (4 * a * b) := by
          have hid :
              ((k : ℝ) + 1) ^ 2 * (a + b) ^ 2 / (4 * a * b) -
                (((k : ℝ) + 1) ^ 2 + (a - b) ^ 2 * (k : ℝ) ^ 2 / (4 * a * b)) =
              (a - b) ^ 2 * (2 * (k : ℝ) + 1) / (4 * a * b) := by
            have h4ab_ne : 4 * a * b ≠ 0 := by positivity
            field_simp [h4ab_ne]; ring
          have hnn : 0 ≤ (a - b) ^ 2 * (2 * (k : ℝ) + 1) / (4 * a * b) := by positivity
          linarith
        have hrhs : (2 * τ_mode k * carlemanQ5 t) ^ 2 = 4 * (τ_mode k) ^ 2 * (carlemanQ5 t) ^ 2 := by
          ring
        linarith
      have hm_diff_sq : (m₁ - m₂) ^ 2 ≤ (k : ℝ) ^ 2 := by
        have h1 : |m₁ - m₂| ≤ (k : ℝ) :=
          le_trans (abs_sub m₁ m₂) hm_sum
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        simpa only [sq_abs] using h2
      have hWeff_neg :
          mpExtRadialCarlemanWeff a b (Real.exp t) (τ_mode k) (carlemanQ5 t) (k : ℝ) m₁ m₂ < 0 := by
        let du := Real.exp t
        have h4du2_pos : 0 < 4 * du ^ 2 := by positivity
        have hid := mpExtRadialCarlemanWeff_complete_sq (τ := τ_mode k) (q := carlemanQ5 t)
          (k := (k : ℝ)) (m₁ := m₁) (m₂ := m₂) ha.ne' hb.ne' hdu_pos.ne'
        have hm_term_le :
            (a - b) ^ 2 * (m₁ - m₂) ^ 2 / (4 * a * b) ≤
              (a - b) ^ 2 * (k : ℝ) ^ 2 / (4 * a * b) := by
          gcongr
        have hrem_pos :
            0 < (4 * (τ_mode k) ^ 2 * (carlemanQ5 t) ^ 2 - ((k : ℝ) + 1) ^ 2 -
              (a - b) ^ 2 * (m₁ - m₂) ^ 2 / (4 * a * b)) * du ^ 2 :=
          mul_pos (by linarith [h4τ2q2_gt, hm_term_le]) (sq_pos_of_pos hdu_pos)
        have hsq_nonpos :
            -(2 * a * b * (a + b) * (m₁ + m₂) + (a - b) * (m₁ - m₂) * du) ^ 2 / (4 * a * b) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
        have hprod_neg :
            4 * du ^ 2 *
              mpExtRadialCarlemanWeff a b du (τ_mode k) (carlemanQ5 t) (k : ℝ) m₁ m₂ < 0 := by
          rw [hid]; linarith
        by_contra hge
        have hge' : 0 ≤ mpExtRadialCarlemanWeff a b du (τ_mode k) (carlemanQ5 t) (k : ℝ) m₁ m₂ :=
          le_of_not_gt hge
        have hnn : 0 ≤ 4 * du ^ 2 *
            mpExtRadialCarlemanWeff a b du (τ_mode k) (carlemanQ5 t) (k : ℝ) m₁ m₂ :=
          mul_nonneg h4du2_pos.le hge'
        linarith
      have hvac : ∀ ξ_t : ℝ,
          mpExtRadialSymbolRe a b (Real.exp t) (τ_mode k) (carlemanQ5 t) (k : ℝ) m₁ m₂ ξ_t = 0 →
          mpExtRadialSymbolIm (τ_mode k) (carlemanQ5 t) ξ_t = 0 →
            0 < mpExtRadialHormanderBracket a b (Real.exp t) (τ_mode k) (carlemanQ5 t)
              (carlemanQp5 t) m₁ m₂ ξ_t := by
        intro ξ_t hRe hIm
        unfold mpExtRadialSymbolIm at hIm
        have hτ_pos : 0 < τ_mode k := lt_of_lt_of_le hτ_high_pos (hτ_bds k).1
        have h2τq_ne : 2 * τ_mode k * carlemanQ5 t ≠ 0 := by positivity
        have hξ0 : ξ_t = 0 := (mul_eq_zero.mp hIm).resolve_left h2τq_ne
        unfold mpExtRadialSymbolRe at hRe
        rw [hξ0] at hRe
        linarith [hWeff_neg, hRe]
      exact ⟨Or.inl ⟨hkQ, hWeff_neg⟩, hvac⟩
    · -- Regime 2: Q < k, τ_mode k = τ_high = (Q + 1)/2 ==> 2 τ q < k + 1, {Re p, Im p} > 0:
      have hk_gt_Q : Q < k := Nat.lt_of_not_le hkQ
      have hτ_eq : τ_mode k = τ_high := by simp [τ_mode, hkQ]
      have hk_ge_Q1 : (Q : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hk_gt_Q)
      have hSdiff_pos : 0 < ((k : ℝ) + 1) ^ 2 - 4 * (τ_mode k) ^ 2 * (carlemanQ5 t) ^ 2 := by
        rw [hτ_eq]
        have h2τq : 2 * τ_high * carlemanQ5 t < (k : ℝ) + 1 := by
          dsimp [τ_high]
          have h1 : ((Q : ℝ) + 1) * carlemanQ5 t < ((Q : ℝ) + 1) * 1 :=
            mul_lt_mul_of_pos_left hq_lt1 hQ1_pos
          linarith
        have hpos : 0 < 2 * τ_high * carlemanQ5 t := by positivity
        have hsq : (2 * τ_high * carlemanQ5 t) ^ 2 < ((k : ℝ) + 1) ^ 2 :=
          pow_lt_pow_left₀ h2τq hpos.le (by decide)
        have hid : (2 * τ_high * carlemanQ5 t) ^ 2 = 4 * τ_high ^ 2 * (carlemanQ5 t) ^ 2 := by ring
        linarith
      have hbr_pos : ∀ ξ_t : ℝ,
          mpExtRadialSymbolRe a b (Real.exp t) (τ_mode k) (carlemanQ5 t) (k : ℝ) m₁ m₂ ξ_t = 0 →
          mpExtRadialSymbolIm (τ_mode k) (carlemanQ5 t) ξ_t = 0 →
            0 < mpExtRadialHormanderBracket a b (Real.exp t) (τ_mode k) (carlemanQ5 t)
              (carlemanQp5 t) m₁ m₂ ξ_t := by
        intro ξ_t hRe hIm
        have hτ_pos : 0 < τ_mode k := lt_of_lt_of_le hτ_high_pos (hτ_bds k).1
        unfold mpExtRadialSymbolIm at hIm
        have hξ0 : ξ_t = 0 := (mul_eq_zero.mp hIm).resolve_left (by positivity)
        unfold mpExtRadialSymbolRe at hRe
        rw [hξ0] at hRe
        have hW0 : mpExtRadialCarlemanWeff a b (Real.exp t) (τ_mode k) (carlemanQ5 t)
            (k : ℝ) m₁ m₂ = 0 := by linarith
        have hrad_id := mpExtRadialCarlemanWeff_deriv_add_id (a := a) (b := b)
          (τ := τ_mode k) (q := carlemanQ5 t) (k := (k : ℝ)) (m₁ := m₁) (m₂ := m₂) hdu_pos.ne'
        rw [hW0, add_zero] at hrad_id
        have hC_nn : 0 ≤ a * b * (a + b) ^ 2 * (m₁ + m₂) ^ 2 / (Real.exp t) ^ 2 := by positivity
        have hrad_pos :
            0 < (2 * a * b * (a + b) ^ 2 * (m₁ + m₂) ^ 2 / (Real.exp t) ^ 2 +
              (a ^ 2 - b ^ 2) * (m₁ ^ 2 - m₂ ^ 2) / Real.exp t) / 4 := by
          rw [hrad_id]; linarith
        have hqqp_pos : 0 < -2 * (τ_mode k) ^ 2 * carlemanQ5 t * carlemanQp5 t := by
          have h1 : 0 < 2 * (τ_mode k) ^ 2 * carlemanQ5 t := by positivity
          have h2 : 0 < -carlemanQp5 t := neg_pos.mpr hqp_neg
          have h3 : 0 < (2 * (τ_mode k) ^ 2 * carlemanQ5 t) * (-carlemanQp5 t) := mul_pos h1 h2
          linarith
        have hWp_pos :
            0 < mpExtRadialCarlemanWeffDerivT a b (Real.exp t) (τ_mode k) (carlemanQ5 t)
              (carlemanQp5 t) m₁ m₂ := by
          unfold mpExtRadialCarlemanWeffDerivT
          linarith
        unfold mpExtRadialHormanderBracket
        rw [hξ0]
        have hinner_pos :
            0 < -2 * carlemanQp5 t * 0 ^ 2 +
              carlemanQ5 t *
                mpExtRadialCarlemanWeffDerivT a b (Real.exp t) (τ_mode k) (carlemanQ5 t)
                  (carlemanQp5 t) m₁ m₂ := by
          simpa using mul_pos hq_pos hWp_pos
        exact mul_pos (by positivity) hinner_pos
      exact ⟨Or.inr ⟨hk_gt_Q, hbr_pos⟩, hbr_pos⟩

/-! ### 3. Sharpness of `(a + b)² ≤ 16 a b` under `S³` Clebsch–Gordan Triads & `S¹ × S²` Quasimode No-Go -/

/-- **Sharpness of the `(a + b)² ≤ 16 a b` Spin-Ratio Threshold for `k`-Bounded Clebsch–Gordan
Subadditive `S³`-Harmonic Carleman Schedules**:
Whenever `0 < a, 0 < b` satisfy `16 a b < (a + b)²` (`a/b > 7 + 4√3` or `a/b < 7 - 4√3`) and
`0 < q₀`, there exists an explicit threshold `τ_crit > 0` such that **no** `k`-bounded (`C^∞`
Hadamard-admissible) parity-respecting Clebsch–Gordan subadditive schedule `τ_mode : ℕ → ℝ`
(`τ_mode k₃ ≤ τ_mode k₁ + τ_mode k₂` whenever `1 ≤ k₁, k₂, k₃`, `|k₁ - k₂| ≤ k₃ ≤ k₁ + k₂`, and
`Even (k₁ + k₂ + k₃)`) with `∀ k ≥ 1, τ_crit ≤ τ_mode k` can place every harmonic `k ≥ 1` outside
the `(m₁, m₂) = (k, 0)` resonant failure interval
`[(k + 1) / (2 q₀), √(4 a b (k + 1)² + (a - b)² k²) / (4 √(a b) q₀)]`. -/
theorem clebsch_gordan_degree_subadditive_spin_ratio_obstruction
    {a b q₀ : ℝ} (ha : 0 < a) (hb : 0 < b) (h16 : 16 * a * b < (a + b) ^ 2) (hq₀ : 0 < q₀) :
    ∃ τ_crit : ℝ,
      0 < τ_crit ∧
      ¬ ∃ τ_mode : ℕ → ℝ,
        (∃ τ_max : ℝ, ∀ k : ℕ, 1 ≤ k → τ_mode k ≤ τ_max) ∧
        (∀ k : ℕ, 1 ≤ k → τ_crit ≤ τ_mode k) ∧
        (∀ k₁ k₂ k₃ : ℕ, 1 ≤ k₁ → 1 ≤ k₂ → 1 ≤ k₃ →
          (k₁ : ℤ) - (k₂ : ℤ) ≤ (k₃ : ℤ) →
          (k₂ : ℤ) - (k₁ : ℤ) ≤ (k₃ : ℤ) →
          k₃ ≤ k₁ + k₂ →
          Even (k₁ + k₂ + k₃) →
          τ_mode k₃ ≤ τ_mode k₁ + τ_mode k₂) ∧
        (∀ k : ℕ, 1 ≤ k →
          Real.sqrt (4 * a * b * ((k : ℝ) + 1) ^ 2 + (a - b) ^ 2 * (k : ℝ) ^ 2) /
              (4 * Real.sqrt (a * b) * q₀) < τ_mode k ∨
            τ_mode k < ((k : ℝ) + 1) / (2 * q₀)) := by
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hsqrt_pos : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr hab_pos
  have hsqrt_sq : (Real.sqrt (a * b)) ^ 2 = a * b := Real.sq_sqrt hab_pos.le
  have h4sqrt_pos : 0 < 4 * Real.sqrt (a * b) := by positivity
  let α : ℝ := (a + b) / (4 * Real.sqrt (a * b))
  have h1_lt_α : 1 < α := by
    dsimp [α]
    rw [one_lt_div h4sqrt_pos]
    have hsq : (4 * Real.sqrt (a * b)) ^ 2 < (a + b) ^ 2 := by
      calc
        (4 * Real.sqrt (a * b)) ^ 2 = 16 * (Real.sqrt (a * b)) ^ 2 := by ring
        _ = 16 * (a * b) := by rw [hsqrt_sq]
        _ = 16 * a * b := by ring
        _ < (a + b) ^ 2 := h16
    nlinarith [add_pos ha hb, h4sqrt_pos, hsq]
  have hαm1_pos : 0 < α - 1 := sub_pos.mpr h1_lt_α
  let τ_crit : ℝ := ((5 / 2 : ℝ) / (α - 1) + 3) / (2 * q₀)
  have hτ_crit_pos : 0 < τ_crit := by dsimp [τ_crit]; positivity
  refine ⟨τ_crit, hτ_crit_pos, ?_⟩
  rintro ⟨τ_mode, ⟨τ_max, h_max⟩, h_min, h_cg, h_avoid⟩
  -- Pick k_low ≥ 1 with (5/2)/(α - 1) < k_low and (k_low + 1)/(2 q₀) < τ_crit:
  let k_low : ℕ := Nat.floor ((5 / 2 : ℝ) / (α - 1)) + 1
  have hk_low_ge1 : 1 ≤ k_low := Nat.le_add_left 1 _
  have hk_low_gt : (5 / 2 : ℝ) / (α - 1) < (k_low : ℝ) := by
    dsimp [k_low]
    push_cast
    exact Nat.lt_floor_add_one _
  have hk_low_le : (k_low : ℝ) ≤ (5 / 2 : ℝ) / (α - 1) + 1 := by
    dsimp [k_low]
    push_cast
    have hfl_nn : (0 : ℝ) ≤ (5 / 2 : ℝ) / (α - 1) := div_nonneg (by norm_num) hαm1_pos.le
    linarith [Nat.floor_le hfl_nn]
  have hk_low_not_reg2 : ¬ (τ_mode k_low < ((k_low : ℝ) + 1) / (2 * q₀)) := by
    have h1 : ((k_low : ℝ) + 1) / (2 * q₀) < τ_crit := by
      dsimp [τ_crit]
      exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)
    have h2 : τ_crit ≤ τ_mode k_low := h_min k_low hk_low_ge1
    linarith
  -- Find smallest Q such that ∀ m > Q, m is in Regime 2:
  obtain ⟨K_hi, hK_gt⟩ := exists_nat_gt (max 1 (2 * q₀ * max τ_max 0))
  have hP_ex : ∃ n : ℕ, ∀ m : ℕ, n < m → τ_mode m < ((m : ℝ) + 1) / (2 * q₀) := by
    refine ⟨K_hi, fun m hm => ?_⟩
    have hm1 : 1 ≤ m := by
      have h1 : (1 : ℝ) < (K_hi : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK_gt
      have h2 : 1 < K_hi := by exact_mod_cast h1
      omega
    have h2qτ : 2 * q₀ * τ_max < (K_hi : ℝ) := by
      have h1 : 2 * q₀ * max τ_max 0 < (K_hi : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK_gt
      have h2 : 2 * q₀ * τ_max ≤ 2 * q₀ * max τ_max 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
      linarith
    have hm_ge : (K_hi : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hτm : τ_mode m ≤ τ_max := h_max m hm1
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [hq₀]
  let Q : ℕ := Nat.find hP_ex
  have hQ_spec : ∀ m : ℕ, Q < m → τ_mode m < ((m : ℝ) + 1) / (2 * q₀) := Nat.find_spec hP_ex
  have hk_low_le_Q : k_low ≤ Q := by
    by_contra hlt
    exact hk_low_not_reg2 (hQ_spec k_low (Nat.lt_of_not_le hlt))
  have hQ_ge1 : 1 ≤ Q := le_trans hk_low_ge1 hk_low_le_Q
  have hQ_gt_thresh : (5 / 2 : ℝ) / (α - 1) < (Q : ℝ) :=
    lt_of_lt_of_le hk_low_gt (by exact_mod_cast hk_low_le_Q)
  -- Minimality of Q forces Q itself NOT to be in Regime 2:
  have hQ_pred_lt : Q - 1 < Q := Nat.sub_lt (lt_of_lt_of_le zero_lt_one hQ_ge1) zero_lt_one
  have hQ_not_reg2 : ¬ (τ_mode Q < ((Q : ℝ) + 1) / (2 * q₀)) := by
    intro hQ_reg2
    have hmin_fail := Nat.find_min hP_ex hQ_pred_lt
    apply hmin_fail
    intro m hm
    have hm_ge_Q : Q ≤ m := by omega
    rcases eq_or_lt_of_le hm_ge_Q with rfl | hgt
    · exact hQ_reg2
    · exact hQ_spec m hgt
  -- Hence Q is in Regime 1, giving α * Q / q₀ < τ_mode Q:
  have hQ_reg1 :
      Real.sqrt (4 * a * b * ((Q : ℝ) + 1) ^ 2 + (a - b) ^ 2 * (Q : ℝ) ^ 2) /
          (4 * Real.sqrt (a * b) * q₀) < τ_mode Q :=
    (h_avoid Q hQ_ge1).resolve_right hQ_not_reg2
  have hτQ_lower : α * (Q : ℝ) / q₀ < τ_mode Q := by
    have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hQ_ge1)
    have hrad_gt : ((a + b) * (Q : ℝ)) ^ 2 <
        4 * a * b * ((Q : ℝ) + 1) ^ 2 + (a - b) ^ 2 * (Q : ℝ) ^ 2 := by
      have hid :
          4 * a * b * ((Q : ℝ) + 1) ^ 2 + (a - b) ^ 2 * (Q : ℝ) ^ 2 -
            ((a + b) * (Q : ℝ)) ^ 2 =
          4 * a * b * (2 * (Q : ℝ) + 1) := by ring
      have hpos : 0 < 4 * a * b * (2 * (Q : ℝ) + 1) := by positivity
      linarith
    have hsqrt_gt : (a + b) * (Q : ℝ) <
        Real.sqrt (4 * a * b * ((Q : ℝ) + 1) ^ 2 + (a - b) ^ 2 * (Q : ℝ) ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (a + b) * (Q : ℝ))]
      exact Real.sqrt_lt_sqrt (by positivity) hrad_gt
    have hdiv_lt :
        ((a + b) * (Q : ℝ)) / (4 * Real.sqrt (a * b) * q₀) <
          Real.sqrt (4 * a * b * ((Q : ℝ) + 1) ^ 2 + (a - b) ^ 2 * (Q : ℝ) ^ 2) /
            (4 * Real.sqrt (a * b) * q₀) :=
      (div_lt_div_iff_of_pos_right (by positivity)).mpr hsqrt_gt
    have hid_α : α * (Q : ℝ) / q₀ = ((a + b) * (Q : ℝ)) / (4 * Real.sqrt (a * b) * q₀) := by
      dsimp [α]; field_simp [hsqrt_pos.ne', hq₀.ne']
    linarith
  -- Upper bound τ_mode Q < (Q + 5/2) / q₀ via parity-matched Clebsch–Gordan triad above Q:
  have hτQ_upper : τ_mode Q < ((Q : ℝ) + 5 / 2) / q₀ := by
    rcases Nat.even_or_odd Q with ⟨r, hr⟩ | ⟨r, hr⟩
    · -- Q = r + r even: triad (Q + 1, Q + 1) -> Q has sum 3 Q + 2 = 2 (3 r + 1) even!
      have hev : Even ((Q + 1) + (Q + 1) + Q) := ⟨3 * r + 1, by omega⟩
      have hcg := h_cg (Q + 1) (Q + 1) Q (by omega) (by omega) hQ_ge1
        (by omega) (by omega) (by omega) hev
      have h1 := hQ_spec (Q + 1) (by omega)
      have hcast : ((Q + 1 : ℕ) : ℝ) + 1 = (Q : ℝ) + 2 := by push_cast; ring
      rw [hcast] at h1
      have h2 : (((Q : ℝ) + 2) / (2 * q₀)) + (((Q : ℝ) + 2) / (2 * q₀)) <
          ((Q : ℝ) + 5 / 2) / q₀ := by
        have hid : (((Q : ℝ) + 2) / (2 * q₀)) + (((Q : ℝ) + 2) / (2 * q₀)) =
            ((Q : ℝ) + 2) / q₀ := by field_simp [hq₀.ne']; ring
        rw [hid]
        exact (div_lt_div_iff_of_pos_right hq₀).mpr (by linarith)
      linarith
    · -- Q = 2 * r + 1 odd: triad (Q + 1, Q + 2) -> Q has sum 3 Q + 3 = 2 (3 r + 3) even!
      have hev : Even ((Q + 1) + (Q + 2) + Q) := ⟨3 * r + 3, by omega⟩
      have hcg := h_cg (Q + 1) (Q + 2) Q (by omega) (by omega) hQ_ge1
        (by omega) (by omega) (by omega) hev
      have h1 := hQ_spec (Q + 1) (by omega)
      have h2 := hQ_spec (Q + 2) (by omega)
      have hcast1 : ((Q + 1 : ℕ) : ℝ) + 1 = (Q : ℝ) + 2 := by push_cast; ring
      have hcast2 : ((Q + 2 : ℕ) : ℝ) + 1 = (Q : ℝ) + 3 := by push_cast; ring
      rw [hcast1] at h1
      rw [hcast2] at h2
      have hsum : (((Q : ℝ) + 2) / (2 * q₀)) + (((Q : ℝ) + 3) / (2 * q₀)) =
          ((Q : ℝ) + 5 / 2) / q₀ := by
        field_simp [hq₀.ne']; ring
      linarith
  have hlt_q : α * (Q : ℝ) < (Q : ℝ) + 5 / 2 :=
    (div_lt_div_iff_of_pos_right hq₀).mp (lt_trans hτQ_lower hτQ_upper)
  have hQ_ub : (Q : ℝ) < (5 / 2 : ℝ) / (α - 1) := by
    rw [lt_div_iff₀ hαm1_pos]
    linarith
  linarith [hQ_gt_thresh, hQ_ub]

/-- **Mode-Dependent Carleman Weight Conjugation No-Go on `S¹ × S²` Intra-Collar Quasimodes**:
Suppose on a compact radial interval `[a, b]` (`a < b`) a sequence of mode operators `L_n` admits
continuous quasimodes `u_n` (`0 < ∫_a^b u_n(x)² dx`) at frequencies `k_n → +∞` with exponential
Agmon/WKB residual decay
`∫_a^b (L_n u_n(x))² dx ≤ C₀² e^{-2 c₁ k_n} ∫_a^b u_n(x)² dx` (`c₁ > 0`, as generated by the
intra-collar potential wells `0 < r̃₁ < r̃₂ < r̃₃ < ε` on extremal Pomeransky–Sen'kov black rings and
boosted extremal Kerr strings).
Then for **every** sequence of continuous positive radial weights `w_n : ℝ → ℝ` on `[a, b]` whose
contrast ratio obeys `M_n / μ_n ≤ C_w e^{c₂ k_n}` with `c₂ < c₁` (in particular `c₂ = 0` for every
`k`-bounded mode-dependent Carleman schedule `0 < τ_min ≤ τ_n ≤ τ_max`!), **no** uniform Carleman
lower bound `γ > 0` can satisfy
`∀ᶠ n in atTop, γ ∫_a^b (w_n(x) u_n(x))² dx ≤ ∫_a^b (w_n(x) (L_n u_n)(x))² dx`. -/
theorem mode_dependent_carleman_weight_quasimode_conjugation_no_go
    {a b C₀ c₁ C_w c₂ : ℝ} (hab : a < b) (hc₂ : c₂ < c₁)
    {k : ℕ → ℝ} (hk_top : Tendsto k atTop atTop)
    {u Lu w : ℕ → ℝ → ℝ}
    (hu_cont : ∀ n : ℕ, ContinuousOn (u n) (Icc a b))
    (hLu_cont : ∀ n : ℕ, ContinuousOn (Lu n) (Icc a b))
    (hw_cont : ∀ n : ℕ, ContinuousOn (w n) (Icc a b))
    (hu_pos : ∀ n : ℕ, 0 < ∫ x in a..b, (u n x) ^ 2)
    (hquasi : ∀ n : ℕ,
      (∫ x in a..b, (Lu n x) ^ 2) ≤
        C₀ ^ 2 * Real.exp (-2 * c₁ * k n) * ∫ x in a..b, (u n x) ^ 2)
    {μ M : ℕ → ℝ}
    (hw_bds : ∀ n : ℕ, 0 < μ n ∧ ∀ x ∈ Icc a b, μ n ≤ w n x ∧ w n x ≤ M n)
    (hw_contrast : ∀ n : ℕ, M n / μ n ≤ C_w * Real.exp (c₂ * k n)) :
    ¬ ∃ γ : ℝ, 0 < γ ∧
      ∀ᶠ n in atTop,
        γ * (∫ x in a..b, (w n x * u n x) ^ 2) ≤
          ∫ x in a..b, (w n x * Lu n x) ^ 2 := by
  rintro ⟨γ, hγ, hev_carl⟩
  -- For each n, derive γ ≤ (C_w * C₀)² * exp(-2 (c₁ - c₂) k_n) whenever Carleman holds at n:
  have hpoint_bound : ∀ n : ℕ,
      γ * (∫ x in a..b, (w n x * u n x) ^ 2) ≤ (∫ x in a..b, (w n x * Lu n x) ^ 2) →
        γ ≤ (C_w * C₀) ^ 2 * Real.exp (-2 * (c₁ - c₂) * k n) := by
    intro n hcarl_n
    have hμ_pos : 0 < μ n := (hw_bds n).1
    have hIu_pos : 0 < ∫ x in a..b, (u n x) ^ 2 := hu_pos n
    have h_u2_int : IntervalIntegrable (fun x => (u n x) ^ 2) volume a b :=
      ((hu_cont n).pow 2).intervalIntegrable_of_Icc hab.le
    have h_wu2_int : IntervalIntegrable (fun x => (w n x * u n x) ^ 2) volume a b :=
      (((hw_cont n).mul (hu_cont n)).pow 2).intervalIntegrable_of_Icc hab.le
    have h_Lu2_int : IntervalIntegrable (fun x => (Lu n x) ^ 2) volume a b :=
      ((hLu_cont n).pow 2).intervalIntegrable_of_Icc hab.le
    have h_wLu2_int : IntervalIntegrable (fun x => (w n x * Lu n x) ^ 2) volume a b :=
      (((hw_cont n).mul (hLu_cont n)).pow 2).intervalIntegrable_of_Icc hab.le
    have h_lo_int :
        (μ n) ^ 2 * (∫ x in a..b, (u n x) ^ 2) ≤ ∫ x in a..b, (w n x * u n x) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab.le
        (h_u2_int.const_mul ((μ n) ^ 2)) h_wu2_int fun x hx => ?_
      have hwx : μ n ≤ w n x := ((hw_bds n).2 x hx).1
      have hμ2_le : (μ n) ^ 2 ≤ (w n x) ^ 2 := pow_le_pow_left₀ hμ_pos.le hwx 2
      calc
        (μ n) ^ 2 * (u n x) ^ 2 ≤ (w n x) ^ 2 * (u n x) ^ 2 :=
          mul_le_mul_of_nonneg_right hμ2_le (sq_nonneg _)
        _ = (w n x * u n x) ^ 2 := by ring
    have h_hi_int :
        (∫ x in a..b, (w n x * Lu n x) ^ 2) ≤ (M n) ^ 2 * ∫ x in a..b, (Lu n x) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab.le
        h_wLu2_int (h_Lu2_int.const_mul ((M n) ^ 2)) fun x hx => ?_
      have hwx_lo : 0 ≤ w n x := le_trans hμ_pos.le ((hw_bds n).2 x hx).1
      have hwx_hi : w n x ≤ M n := ((hw_bds n).2 x hx).2
      have hM2_ge : (w n x) ^ 2 ≤ (M n) ^ 2 := pow_le_pow_left₀ hwx_lo hwx_hi 2
      calc
        (w n x * Lu n x) ^ 2 = (w n x) ^ 2 * (Lu n x) ^ 2 := by ring
        _ ≤ (M n) ^ 2 * (Lu n x) ^ 2 := mul_le_mul_of_nonneg_right hM2_ge (sq_nonneg _)
    have hM_nn : 0 ≤ M n := by
      have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
      exact le_trans hμ_pos.le (le_trans ((hw_bds n).2 a ha_mem).1 ((hw_bds n).2 a ha_mem).2)
    have hcomb :
        γ * ((μ n) ^ 2 * ∫ x in a..b, (u n x) ^ 2) ≤
          (M n) ^ 2 * (C₀ ^ 2 * Real.exp (-2 * c₁ * k n) * ∫ x in a..b, (u n x) ^ 2) := by
      calc
        γ * ((μ n) ^ 2 * ∫ x in a..b, (u n x) ^ 2)
            ≤ γ * ∫ x in a..b, (w n x * u n x) ^ 2 :=
              mul_le_mul_of_nonneg_left h_lo_int hγ.le
        _ ≤ ∫ x in a..b, (w n x * Lu n x) ^ 2 := hcarl_n
        _ ≤ (M n) ^ 2 * ∫ x in a..b, (Lu n x) ^ 2 := h_hi_int
        _ ≤ (M n) ^ 2 * (C₀ ^ 2 * Real.exp (-2 * c₁ * k n) * ∫ x in a..b, (u n x) ^ 2) :=
              mul_le_mul_of_nonneg_left (hquasi n) (sq_nonneg _)
    have hcancel_Iu :
        γ * (μ n) ^ 2 ≤ (M n) ^ 2 * C₀ ^ 2 * Real.exp (-2 * c₁ * k n) := by
      have h1 : (γ * (μ n) ^ 2) * (∫ x in a..b, (u n x) ^ 2) ≤
          ((M n) ^ 2 * C₀ ^ 2 * Real.exp (-2 * c₁ * k n)) * (∫ x in a..b, (u n x) ^ 2) := by
        linarith
      exact le_of_mul_le_mul_right h1 hIu_pos
    have hγ_le_ratio :
        γ ≤ (M n / μ n) ^ 2 * C₀ ^ 2 * Real.exp (-2 * c₁ * k n) := by
      rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hμ_pos)]
      linarith
    have hrat_sq :
        (M n / μ n) ^ 2 ≤ (C_w * Real.exp (c₂ * k n)) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hM_nn hμ_pos.le) (hw_contrast n) 2
    calc
      γ ≤ (M n / μ n) ^ 2 * (C₀ ^ 2 * Real.exp (-2 * c₁ * k n)) := by linarith
      _ ≤ (C_w * Real.exp (c₂ * k n)) ^ 2 * (C₀ ^ 2 * Real.exp (-2 * c₁ * k n)) :=
            mul_le_mul_of_nonneg_right hrat_sq (by positivity)
      _ = (C_w * C₀) ^ 2 * (Real.exp (2 * c₂ * k n) * Real.exp (-2 * c₁ * k n)) := by
            rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
      _ = (C_w * C₀) ^ 2 * Real.exp (-2 * (c₁ - c₂) * k n) := by
            rw [← Real.exp_add]; congr 2; ring
  -- Send k_n -> +∞ to force (C_w * C₀)² * exp(-2 (c₁ - c₂) k_n) < γ:
  have hgap_pos : 0 < 2 * (c₁ - c₂) := by linarith
  let D : ℝ := (C_w * C₀) ^ 2 + 1
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let K_thresh : ℝ := -Real.log (γ / D) / (2 * (c₁ - c₂)) + 1
  have hev_k : ∀ᶠ n in atTop, K_thresh ≤ k n := hk_top.eventually_ge_atTop K_thresh
  rcases (hev_carl.and hev_k).exists with ⟨n, hcarl_n, hk_n⟩
  have hγ_le := hpoint_bound n hcarl_n
  have hexp_lt : Real.exp (-2 * (c₁ - c₂) * k n) < γ / D := by
    rw [← Real.exp_log (div_pos hγ hD_pos)]
    apply Real.exp_lt_exp.mpr
    have h1 : -Real.log (γ / D) + 2 * (c₁ - c₂) ≤ 2 * (c₁ - c₂) * k n := by
      have h2 := (div_le_iff₀ hgap_pos).mp (show -Real.log (γ / D) / (2 * (c₁ - c₂)) ≤ k n - 1 by
        dsimp [K_thresh] at hk_n; linarith)
      nlinarith
    linarith
  have hstrict : (C_w * C₀) ^ 2 * Real.exp (-2 * (c₁ - c₂) * k n) < γ := by
    calc
      (C_w * C₀) ^ 2 * Real.exp (-2 * (c₁ - c₂) * k n)
          ≤ D * Real.exp (-2 * (c₁ - c₂) * k n) :=
            mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) (Real.exp_pos _).le
      _ < D * (γ / D) := mul_lt_mul_of_pos_left hexp_lt hD_pos
      _ = γ := mul_div_cancel₀ γ hD_pos.ne'
  linarith

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
