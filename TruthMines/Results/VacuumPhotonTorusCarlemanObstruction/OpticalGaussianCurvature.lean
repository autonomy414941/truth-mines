/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TruthMines.Results.VacuumPhotonTorusCarlemanObstruction.VanStockumPhotonBlister

/-!
# Exact Off-Shell 4D Ricci and Pure-Vacuum Optical Gaussian Curvature Identity

Proves **`Claim.offshell_and_vacuum_optical_gaussian_curvature_identity`**:
For every smooth 4D stationary axisymmetric ergoregion metric
`g = X dt² + 2 h dt dφ + Y dφ² + e^{2κ}(dx² + dy²)` (`Y = (h² - ρ_W²) / X`, `X > 0`, `ρ_W > 0`) on
`planarCylinder4 W`, the Gaussian curvature `K_q = -(1 / (2 E)) Δ(ln E)` of the zero-energy quotient
optical metric `q_{opt} = E(dx² + dy²)` (`E = X e^{2κ} / ρ_W²`) satisfies the exact off-shell linear
decomposition in `ricci4 g`:
$$K_q = \frac{\rho_W^2}{X e^{2\kappa}}\left(
  \frac{|\nabla X|^2 + |\nabla\psi|^2}{4 X^2} - \frac{|\nabla\rho_W|^2}{\rho_W^2}
  + \frac{1}{2}(R_{22} + R_{33}) + \frac{e^{2\kappa}}{X} R_{00}
  - \frac{3}{2} e^{2\kappa}(g^{00} R_{00} + 2 g^{01} R_{01} + g^{11} R_{11})\right),$$
where `|∇ψ|² = (X⁴ / ρ_W²)|∇(h / X)|²`, and in pure vacuum (`SatisfiesEinsteinVacuum4 g`) collapses
identically to
$$K_q = \frac{\rho_W^2}{X e^{2\kappa}}\left(
  \frac{|\nabla X|^2 + |\nabla\psi|^2}{4 X^2} - \frac{|\nabla\rho_W|^2}{\rho_W^2}\right).$$
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Matrix Set
open TruthMines.Results.RotatingDegenerateHawkingRigidity
open scoped ContDiff Real

namespace TruthMines.Results.VacuumPhotonTorusCarlemanObstruction

/-! ### 1. Pointwise 2D Calculus Helpers for `exp(2 κ)`, Quotients, and Products -/

private lemma pderiv2_add_at {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    pderiv2_1 (fun q => F q + G q) p = pderiv2_1 F p + pderiv2_1 G p ∧
    pderiv2_2 (fun q => F q + G q) p = pderiv2_2 F p + pderiv2_2 G p := by
  unfold pderiv2_1 pderiv2_2
  rw [(hF.hasFDerivAt.fun_add hG.hasFDerivAt).fderiv]
  exact ⟨rfl, rfl⟩

private lemma pderiv2_sub_at {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    pderiv2_1 (fun q => F q - G q) p = pderiv2_1 F p - pderiv2_1 G p ∧
    pderiv2_2 (fun q => F q - G q) p = pderiv2_2 F p - pderiv2_2 G p := by
  unfold pderiv2_1 pderiv2_2
  rw [(hF.hasFDerivAt.fun_sub hG.hasFDerivAt).fderiv]
  exact ⟨rfl, rfl⟩

private lemma pderiv2_mul_at {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    pderiv2_1 (fun q => F q * G q) p = pderiv2_1 F p * G p + F p * pderiv2_1 G p ∧
    pderiv2_2 (fun q => F q * G q) p = pderiv2_2 F p * G p + F p * pderiv2_2 G p := by
  unfold pderiv2_1 pderiv2_2
  rw [(hF.hasFDerivAt.fun_mul hG.hasFDerivAt).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  exact ⟨by ring, by ring⟩

private lemma pderiv2_neg_at {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) :
    pderiv2_1 (fun q => -F q) p = -pderiv2_1 F p ∧
    pderiv2_2 (fun q => -F q) p = -pderiv2_2 F p := by
  unfold pderiv2_1 pderiv2_2
  rw [hF.hasFDerivAt.fun_neg.fderiv]
  exact ⟨rfl, rfl⟩

private lemma hasFDerivAt_exp_two_mul {κ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hκ : DifferentiableAt ℝ κ p) :
    HasFDerivAt (fun q => Real.exp (2 * κ q))
      ((2 * Real.exp (2 * κ p)) • fderiv ℝ κ p) p := by
  have hc := (Real.hasDerivAt_exp (2 * κ p)).comp_hasFDerivAt p (hκ.hasFDerivAt.const_mul 2)
  refine hc.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

private lemma pderiv2_exp_two_mul {κ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hκ : DifferentiableAt ℝ κ p) :
    pderiv2_1 (fun q => Real.exp (2 * κ q)) p = 2 * Real.exp (2 * κ p) * pderiv2_1 κ p ∧
    pderiv2_2 (fun q => Real.exp (2 * κ q)) p = 2 * Real.exp (2 * κ p) * pderiv2_2 κ p := by
  unfold pderiv2_1 pderiv2_2
  rw [(hasFDerivAt_exp_two_mul hκ).fderiv]
  exact ⟨by simp only [_root_.smul_apply, smul_eq_mul],
    by simp only [_root_.smul_apply, smul_eq_mul]⟩

private lemma pderiv2_neg_div_two_exp {G κ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hG : DifferentiableAt ℝ G p) (hκ : DifferentiableAt ℝ κ p) :
    let C : ℝ × ℝ → ℝ := fun q => Real.exp (2 * κ q)
    pderiv2_1 (fun q => -G q / (2 * C q)) p =
      (-pderiv2_1 G p + 2 * G p * pderiv2_1 κ p) / (2 * C p) ∧
    pderiv2_2 (fun q => -G q / (2 * C q)) p =
      (-pderiv2_2 G p + 2 * G p * pderiv2_2 κ p) / (2 * C p) := by
  intro C
  have hCp_ne : C p ≠ 0 := (Real.exp_pos (2 * κ p)).ne'
  have h2Cp_ne : 2 * C p ≠ 0 := mul_ne_zero two_ne_zero hCp_ne
  have hd2C : DifferentiableAt ℝ (fun q => 2 * C q) p :=
    (hasFDerivAt_exp_two_mul hκ).differentiableAt.const_mul 2
  have hdC := pderiv2_exp_two_mul hκ
  constructor
  · change fderiv ℝ (fun q => -G q / (2 * C q)) p (1, 0) = _
    rw [fderiv_div_real_apply hG.fun_neg hd2C h2Cp_ne (1, 0)]
    change (pderiv2_1 (fun q => -G q) p * (2 * C p) -
      (-G p) * pderiv2_1 (fun q => 2 * C q) p) / (2 * C p) ^ 2 = _
    rw [(pderiv2_neg_at hG).1, (pderiv2_const_mul 2 C p).1, hdC.1]
    field_simp [hCp_ne]
    ring
  · change fderiv ℝ (fun q => -G q / (2 * C q)) p (0, 1) = _
    rw [fderiv_div_real_apply hG.fun_neg hd2C h2Cp_ne (0, 1)]
    change (pderiv2_2 (fun q => -G q) p * (2 * C p) -
      (-G p) * pderiv2_2 (fun q => 2 * C q) p) / (2 * C p) ^ 2 = _
    rw [(pderiv2_neg_at hG).2, (pderiv2_const_mul 2 C p).2, hdC.2]
    field_simp [hCp_ne]
    ring

private lemma pderiv2_div_two_sq {N ρW : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hN : DifferentiableAt ℝ N p) (hρ : DifferentiableAt ℝ ρW p) (hρ_pos : 0 < ρW p) :
    pderiv2_1 (fun q => N q / (2 * (ρW q) ^ 2)) p =
      (pderiv2_1 N p * ρW p - 2 * N p * pderiv2_1 ρW p) / (2 * (ρW p) ^ 3) ∧
    pderiv2_2 (fun q => N q / (2 * (ρW q) ^ 2)) p =
      (pderiv2_2 N p * ρW p - 2 * N p * pderiv2_2 ρW p) / (2 * (ρW p) ^ 3) := by
  have hρ_ne : ρW p ≠ 0 := hρ_pos.ne'
  have hden_ne : 2 * (ρW p) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hρ_ne)
  have hsq_fn : (fun q => 2 * (ρW q) ^ 2) = fun q => 2 * (ρW q * ρW q) := by
    funext q; ring
  have hdden : DifferentiableAt ℝ (fun q => 2 * (ρW q) ^ 2) p := by
    rw [hsq_fn]; exact (hρ.mul hρ).const_mul 2
  constructor
  · change fderiv ℝ (fun q => N q / (2 * (ρW q) ^ 2)) p (1, 0) = _
    rw [fderiv_div_real_apply hN hdden hden_ne (1, 0)]
    change (pderiv2_1 N p * (2 * (ρW p) ^ 2) -
      N p * pderiv2_1 (fun q => 2 * (ρW q) ^ 2) p) / (2 * (ρW p) ^ 2) ^ 2 = _
    rw [hsq_fn, (pderiv2_const_mul 2 (fun q => ρW q * ρW q) p).1, (pderiv2_mul_at hρ hρ).1]
    field_simp [hρ_ne]
    ring
  · change fderiv ℝ (fun q => N q / (2 * (ρW q) ^ 2)) p (0, 1) = _
    rw [fderiv_div_real_apply hN hdden hden_ne (0, 1)]
    change (pderiv2_2 N p * (2 * (ρW p) ^ 2) -
      N p * pderiv2_2 (fun q => 2 * (ρW q) ^ 2) p) / (2 * (ρW p) ^ 2) ^ 2 = _
    rw [hsq_fn, (pderiv2_const_mul 2 (fun q => ρW q * ρW q) p).2, (pderiv2_mul_at hρ hρ).2]
    field_simp [hρ_ne]
    ring

/-! ### 2. Exact Christoffel Formula for General `stationaryAxisymMetric4 X h Y (exp(2 κ))` -/

/-- Exact closed-form Christoffel symbols of `stationaryAxisymMetric4 X h Y C` when
`C q = Real.exp (2 * κ q)` and `(h q)² - X q * Y q = (ρW q)² > 0`. -/
def axisymChristoffelFormula2 (X h Y ρW C κ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (σ μ ν : Fin 4) : ℝ :=
  let Xx := pderiv2_1 X p
  let Xy := pderiv2_2 X p
  let hx := pderiv2_1 h p
  let hy := pderiv2_2 h p
  let Yx := pderiv2_1 Y p
  let Yy := pderiv2_2 Y p
  let kx := pderiv2_1 κ p
  let ky := pderiv2_2 κ p
  if σ = 0 then
    if (μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0) then (-Y p * Xx + h p * hx) / (2 * (ρW p) ^ 2)
    else if (μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0) then (-Y p * Xy + h p * hy) / (2 * (ρW p) ^ 2)
    else if (μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1) then (-Y p * hx + h p * Yx) / (2 * (ρW p) ^ 2)
    else if (μ = 1 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 1) then (-Y p * hy + h p * Yy) / (2 * (ρW p) ^ 2)
    else 0
  else if σ = 1 then
    if (μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0) then (h p * Xx - X p * hx) / (2 * (ρW p) ^ 2)
    else if (μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0) then (h p * Xy - X p * hy) / (2 * (ρW p) ^ 2)
    else if (μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1) then (h p * hx - X p * Yx) / (2 * (ρW p) ^ 2)
    else if (μ = 1 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 1) then (h p * hy - X p * Yy) / (2 * (ρW p) ^ 2)
    else 0
  else if σ = 2 then
    if μ = 0 ∧ ν = 0 then -Xx / (2 * C p)
    else if (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0) then -hx / (2 * C p)
    else if μ = 1 ∧ ν = 1 then -Yx / (2 * C p)
    else if μ = 2 ∧ ν = 2 then kx
    else if (μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2) then ky
    else if μ = 3 ∧ ν = 3 then -kx
    else 0
  else
    if μ = 0 ∧ ν = 0 then -Xy / (2 * C p)
    else if (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0) then -hy / (2 * C p)
    else if μ = 1 ∧ ν = 1 then -Yy / (2 * C p)
    else if μ = 2 ∧ ν = 2 then -ky
    else if (μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2) then kx
    else if μ = 3 ∧ ν = 3 then ky
    else 0

lemma christoffel4_stationaryAxisym_eq {X h ρW κ : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hW : IsOpen W)
    (hX : ContDiffOn ℝ 1 X W) (hh : ContDiffOn ℝ 1 h W)
    (hρW : ContDiffOn ℝ 1 ρW W) (hκ : ContDiffOn ℝ 1 κ W)
    (hpos : ∀ q ∈ W, 0 < X q ∧ 0 < ρW q)
    {z : Vec4} (hz : z ∈ planarCylinder4 W) (σ μ ν : Fin 4) :
    let Y : ℝ × ℝ → ℝ := fun q => ((h q) ^ 2 - (ρW q) ^ 2) / X q
    let C : ℝ × ℝ → ℝ := fun q => Real.exp (2 * κ q)
    christoffel4 (stationaryAxisymMetric4 X h Y C) z σ μ ν =
      axisymChristoffelFormula2 X h Y ρW C κ (z 2, z 3) σ μ ν := by
  intro Y C
  let q : ℝ × ℝ := (z 2, z 3)
  have hq : q ∈ W := hz
  have hXq_pos : 0 < X q := (hpos q hq).1
  have hρq_pos : 0 < ρW q := (hpos q hq).2
  have hCq_pos : 0 < C q := Real.exp_pos (2 * κ q)
  have hY_cd : ContDiffOn ℝ 1 Y W :=
    ((hh.pow 2).sub (hρW.pow 2)).div hX fun r hr => (hpos r hr).1.ne'
  have hC_cd : ContDiffOn ℝ 1 C W := (contDiffOn_const.mul hκ).exp
  have hdX := (hX.contDiffAt (hW.mem_nhds hq)).differentiableAt one_ne_zero
  have hdh := (hh.contDiffAt (hW.mem_nhds hq)).differentiableAt one_ne_zero
  have hdY := (hY_cd.contDiffAt (hW.mem_nhds hq)).differentiableAt one_ne_zero
  have hdC := (hC_cd.contDiffAt (hW.mem_nhds hq)).differentiableAt one_ne_zero
  have hdκ := (hκ.contDiffAt (hW.mem_nhds hq)).differentiableAt one_ne_zero
  have hD_eq : (h q) ^ 2 - X q * Y q = (ρW q) ^ 2 := by
    dsimp only [Y]
    field_simp [hXq_pos.ne']
    ring
  have hD_pos : 0 < (h q) ^ 2 - X q * Y q := by
    rw [hD_eq]; exact sq_pos_of_pos hρq_pos
  have hdC_exp := pderiv2_exp_two_mul hdκ
  have h0_g : ∀ a b : Fin 4,
      pderiv4 0 (fun w => stationaryAxisymMetric4 X h Y C w a b) z = 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        stationaryAxisymMetric4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals
      first
      | exact pderiv4_planarLift4_zero _ z hdX
      | exact pderiv4_planarLift4_zero _ z hdh
      | exact pderiv4_planarLift4_zero _ z hdY
      | exact pderiv4_planarLift4_zero _ z hdC
      | exact pderiv4_const 0 0 z
  have h1_g : ∀ a b : Fin 4,
      pderiv4 1 (fun w => stationaryAxisymMetric4 X h Y C w a b) z = 0 := by
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        stationaryAxisymMetric4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals
      first
      | exact pderiv4_planarLift4_one _ z hdX
      | exact pderiv4_planarLift4_one _ z hdh
      | exact pderiv4_planarLift4_one _ z hdY
      | exact pderiv4_planarLift4_one _ z hdC
      | exact pderiv4_const 1 0 z
  have h2_X : pderiv4 2 (fun w : Vec4 => X (w 2, w 3)) z = pderiv2_1 X q :=
    pderiv4_planarLift4_two X z hdX
  have h3_X : pderiv4 3 (fun w : Vec4 => X (w 2, w 3)) z = pderiv2_2 X q :=
    pderiv4_planarLift4_three X z hdX
  have h2_h : pderiv4 2 (fun w : Vec4 => h (w 2, w 3)) z = pderiv2_1 h q :=
    pderiv4_planarLift4_two h z hdh
  have h3_h : pderiv4 3 (fun w : Vec4 => h (w 2, w 3)) z = pderiv2_2 h q :=
    pderiv4_planarLift4_three h z hdh
  have h2_Y : pderiv4 2 (fun w : Vec4 => Y (w 2, w 3)) z = pderiv2_1 Y q :=
    pderiv4_planarLift4_two Y z hdY
  have h3_Y : pderiv4 3 (fun w : Vec4 => Y (w 2, w 3)) z = pderiv2_2 Y q :=
    pderiv4_planarLift4_three Y z hdY
  have h2_C : pderiv4 2 (fun w : Vec4 => C (w 2, w 3)) z = 2 * C q * pderiv2_1 κ q := by
    rw [pderiv4_planarLift4_two C z hdC]; exact hdC_exp.1
  have h3_C : pderiv4 3 (fun w : Vec4 => C (w 2, w 3)) z = 2 * C q * pderiv2_2 κ q := by
    rw [pderiv4_planarLift4_three C z hdC]; exact hdC_exp.2
  have h2_0 : pderiv4 2 (fun _ : Vec4 => (0 : ℝ)) z = 0 := pderiv4_const 2 0 z
  have h3_0 : pderiv4 3 (fun _ : Vec4 => (0 : ℝ)) z = 0 := pderiv4_const 3 0 z
  unfold christoffel4 axisymChristoffelFormula2
  rw [stationaryAxisymMetric4_eq_axisymMat4 X h Y C z, inv_axisymMat4 hD_pos hCq_pos]
  dsimp only [q] at *
  fin_cases σ <;> fin_cases μ <;> fin_cases ν
  all_goals
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.sum_univ_four,
      h0_g, h1_g]
    simp only [Fin.reduceEq, and_self, and_false, and_true, or_self, or_true, or_false, ↓reduceIte,
      axisymBlockInvMat4, hD_eq, stationaryAxisymMetric4,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      h2_X, h3_X, h2_h, h3_h, h2_Y, h3_Y, h2_C, h3_C, h2_0, h3_0, inv_eq_one_div]
  all_goals
    try field_simp [hρq_pos.ne', hCq_pos.ne']
    try ring

/-! ### 3. Proof of `Claim.offshell_and_vacuum_optical_gaussian_curvature_identity` -/

theorem offshell_and_vacuum_optical_gaussian_curvature_identity_holds :
    Claim.offshell_and_vacuum_optical_gaussian_curvature_identity := by
  intro X h ρW κ W hW hX hh hρW hκ hpos
  let Y : ℝ × ℝ → ℝ := fun q => ((h q) ^ 2 - (ρW q) ^ 2) / X q
  let C : ℝ × ℝ → ℝ := fun q => Real.exp (2 * κ q)
  let g : Sym2Field4 := stationaryAxisymMetric4 X h Y C
  let E : ℝ × ℝ → ℝ := fun q => X q * C q / (ρW q) ^ 2
  let gradPsiSq : ℝ × ℝ → ℝ :=
    fun q => ((X q) ^ 4 / (ρW q) ^ 2) * gradSq2 (fun r => h r / X r) q
  have hoff : ∀ p ∈ W,
      let x : Vec4 := mkVec4 0 0 p.1 p.2
      conformalGaussianCurvature2 E p =
        ((ρW p) ^ 2 / (X p * C p)) *
          ((gradSq2 X p + gradPsiSq p) / (4 * (X p) ^ 2) -
            gradSq2 ρW p / (ρW p) ^ 2 +
            (1 / 2 : ℝ) * (ricci4 g x 2 2 + ricci4 g x 3 3) +
            (C p / X p) * ricci4 g x 0 0 -
            (3 / 2 : ℝ) * C p *
              ((g x)⁻¹ 0 0 * ricci4 g x 0 0 +
                2 * (g x)⁻¹ 0 1 * ricci4 g x 0 1 +
                (g x)⁻¹ 1 1 * ricci4 g x 1 1)) := by
    intro p hp
    let x : Vec4 := mkVec4 0 0 p.1 p.2
    have hx_proj : (x 2, x 3) = p := Prod.ext rfl rfl
    have hx : x ∈ planarCylinder4 W := by change (x 2, x 3) ∈ W; rw [hx_proj]; exact hp
    have hXp : 0 < X p := (hpos p hp).1
    have hρp : 0 < ρW p := (hpos p hp).2
    have hCp : 0 < C p := Real.exp_pos (2 * κ p)
    have hY : ContDiffOn ℝ (⊤ : ℕ∞) Y W :=
      ((hh.pow 2).sub (hρW.pow 2)).div hX fun q hq => (hpos q hq).1.ne'
    have hC : ContDiffOn ℝ (⊤ : ℕ∞) C W := (contDiffOn_const.mul hκ).exp
    -- Step A: Differentiability at `p` of `X, h, Y, ρW, κ, C` and their first partials.
    have hdX := ((hX.contDiffAt (hW.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
    have hdh := ((hh.contDiffAt (hW.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
    have hdY := ((hY.contDiffAt (hW.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
    have hdρ := ((hρW.contDiffAt (hW.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
    have hdκ := ((hκ.contDiffAt (hW.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
    have hdC := ((hC.contDiffAt (hW.mem_nhds hp)).of_le (by simp)).differentiableAt one_ne_zero
    have hdXp := differentiableAt_pderiv2_of_contDiffAt2
      ((hX.contDiffAt (hW.mem_nhds hp)).of_le (by simp))
    have hdhp := differentiableAt_pderiv2_of_contDiffAt2
      ((hh.contDiffAt (hW.mem_nhds hp)).of_le (by simp))
    have hdYp := differentiableAt_pderiv2_of_contDiffAt2
      ((hY.contDiffAt (hW.mem_nhds hp)).of_le (by simp))
    have hdρp := differentiableAt_pderiv2_of_contDiffAt2
      ((hρW.contDiffAt (hW.mem_nhds hp)).of_le (by simp))
    have hdκp := differentiableAt_pderiv2_of_contDiffAt2
      ((hκ.contDiffAt (hW.mem_nhds hp)).of_le (by simp))
    -- Step B: Exact 1st and 2nd derivatives of `Y` from `X * Y = h² - ρW²` on `W`.
    have hXY_ev : (fun q => X q * Y q) =ᶠ[nhds p] fun q => h q * h q - ρW q * ρW q :=
      Filter.eventually_of_mem (hW.mem_nhds hp) fun q hq => by
        dsimp only [Y]
        have hXq_ne : X q ≠ 0 := (hpos q hq).1.ne'
        field_simp [hXq_ne]
    have hXY_1_ev :
        (fun q => pderiv2_1 X q * Y q + X q * pderiv2_1 Y q) =ᶠ[nhds p]
          fun q => 2 * h q * pderiv2_1 h q - 2 * ρW q * pderiv2_1 ρW q :=
      Filter.eventually_of_mem (hW.mem_nhds hp) fun q hq => by
        dsimp only
        have hXY_q : (fun r => X r * Y r) =ᶠ[nhds q] fun r => h r * h r - ρW r * ρW r :=
          Filter.eventually_of_mem (hW.mem_nhds hq) fun r hr => by
            dsimp only [Y]
            have hXr_ne : X r ≠ 0 := (hpos r hr).1.ne'
            field_simp [hXr_ne]
        have hdXq := ((hX.contDiffAt (hW.mem_nhds hq)).of_le (by simp)).differentiableAt one_ne_zero
        have hdhq := ((hh.contDiffAt (hW.mem_nhds hq)).of_le (by simp)).differentiableAt one_ne_zero
        have hdYq := ((hY.contDiffAt (hW.mem_nhds hq)).of_le (by simp)).differentiableAt one_ne_zero
        have hdρq := ((hρW.contDiffAt (hW.mem_nhds hq)).of_le (by simp)).differentiableAt one_ne_zero
        have hl : pderiv2_1 (fun r => X r * Y r) q =
            pderiv2_1 (fun r => h r * h r - ρW r * ρW r) q := by
          unfold pderiv2_1; rw [hXY_q.fderiv_eq]
        rw [(pderiv2_mul_at hdXq hdYq).1,
          (pderiv2_sub_at (hdhq.fun_mul hdhq) (hdρq.fun_mul hdρq)).1,
          (pderiv2_mul_at hdhq hdhq).1, (pderiv2_mul_at hdρq hdρq).1] at hl
        linarith
    have hXY_2_ev :
        (fun q => pderiv2_2 X q * Y q + X q * pderiv2_2 Y q) =ᶠ[nhds p]
          fun q => 2 * h q * pderiv2_2 h q - 2 * ρW q * pderiv2_2 ρW q :=
      Filter.eventually_of_mem (hW.mem_nhds hp) fun q hq => by
        dsimp only
        have hXY_q : (fun r => X r * Y r) =ᶠ[nhds q] fun r => h r * h r - ρW r * ρW r :=
          Filter.eventually_of_mem (hW.mem_nhds hq) fun r hr => by
            dsimp only [Y]
            have hXr_ne : X r ≠ 0 := (hpos r hr).1.ne'
            field_simp [hXr_ne]
        have hdXq := ((hX.contDiffAt (hW.mem_nhds hq)).of_le (by simp)).differentiableAt one_ne_zero
        have hdhq := ((hh.contDiffAt (hW.mem_nhds hq)).of_le (by simp)).differentiableAt one_ne_zero
        have hdYq := ((hY.contDiffAt (hW.mem_nhds hq)).of_le (by simp)).differentiableAt one_ne_zero
        have hdρq := ((hρW.contDiffAt (hW.mem_nhds hq)).of_le (by simp)).differentiableAt one_ne_zero
        have hl : pderiv2_2 (fun r => X r * Y r) q =
            pderiv2_2 (fun r => h r * h r - ρW r * ρW r) q := by
          unfold pderiv2_2; rw [hXY_q.fderiv_eq]
        rw [(pderiv2_mul_at hdXq hdYq).2,
          (pderiv2_sub_at (hdhq.fun_mul hdhq) (hdρq.fun_mul hdρq)).2,
          (pderiv2_mul_at hdhq hdhq).2, (pderiv2_mul_at hdρq hdρq).2] at hl
        linarith
    have hYx_eq :
        pderiv2_1 Y p =
          (2 * h p * pderiv2_1 h p - 2 * ρW p * pderiv2_1 ρW p - pderiv2_1 X p * Y p) / X p := by
      rw [eq_div_iff hXp.ne']
      linarith [hXY_1_ev.self_of_nhds]
    have hYy_eq :
        pderiv2_2 Y p =
          (2 * h p * pderiv2_2 h p - 2 * ρW p * pderiv2_2 ρW p - pderiv2_2 X p * Y p) / X p := by
      rw [eq_div_iff hXp.ne']
      linarith [hXY_2_ev.self_of_nhds]
    have hYxx_eq :
        pderiv2_1 (pderiv2_1 Y) p =
          (2 * (pderiv2_1 h p) ^ 2 + 2 * h p * pderiv2_1 (pderiv2_1 h) p -
            2 * (pderiv2_1 ρW p) ^ 2 - 2 * ρW p * pderiv2_1 (pderiv2_1 ρW) p -
            pderiv2_1 (pderiv2_1 X) p * Y p - 2 * pderiv2_1 X p * pderiv2_1 Y p) / X p := by
      have hl : pderiv2_1 (fun q => pderiv2_1 X q * Y q + X q * pderiv2_1 Y q) p =
          pderiv2_1 (fun q => 2 * h q * pderiv2_1 h q - 2 * ρW q * pderiv2_1 ρW q) p := by
        change fderiv ℝ (fun q => pderiv2_1 X q * Y q + X q * pderiv2_1 Y q) p (1, 0) = _
        rw [hXY_1_ev.fderiv_eq]; rfl
      rw [(pderiv2_add_at (hdXp.1.fun_mul hdY) (hdX.fun_mul hdYp.1)).1,
        (pderiv2_mul_at hdXp.1 hdY).1, (pderiv2_mul_at hdX hdYp.1).1,
        (pderiv2_sub_at ((hdh.const_mul 2).fun_mul hdhp.1) ((hdρ.const_mul 2).fun_mul hdρp.1)).1,
        (pderiv2_mul_at (hdh.const_mul 2) hdhp.1).1,
        (pderiv2_mul_at (hdρ.const_mul 2) hdρp.1).1,
        (pderiv2_const_mul 2 h p).1, (pderiv2_const_mul 2 ρW p).1] at hl
      rw [eq_div_iff hXp.ne']
      linarith
    have hYyy_eq :
        pderiv2_2 (pderiv2_2 Y) p =
          (2 * (pderiv2_2 h p) ^ 2 + 2 * h p * pderiv2_2 (pderiv2_2 h) p -
            2 * (pderiv2_2 ρW p) ^ 2 - 2 * ρW p * pderiv2_2 (pderiv2_2 ρW) p -
            pderiv2_2 (pderiv2_2 X) p * Y p - 2 * pderiv2_2 X p * pderiv2_2 Y p) / X p := by
      have hl : pderiv2_2 (fun q => pderiv2_2 X q * Y q + X q * pderiv2_2 Y q) p =
          pderiv2_2 (fun q => 2 * h q * pderiv2_2 h q - 2 * ρW q * pderiv2_2 ρW q) p := by
        change fderiv ℝ (fun q => pderiv2_2 X q * Y q + X q * pderiv2_2 Y q) p (0, 1) = _
        rw [hXY_2_ev.fderiv_eq]; rfl
      rw [(pderiv2_add_at (hdXp.2.fun_mul hdY) (hdX.fun_mul hdYp.2)).2,
        (pderiv2_mul_at hdXp.2 hdY).2, (pderiv2_mul_at hdX hdYp.2).2,
        (pderiv2_sub_at ((hdh.const_mul 2).fun_mul hdhp.2) ((hdρ.const_mul 2).fun_mul hdρp.2)).2,
        (pderiv2_mul_at (hdh.const_mul 2) hdhp.2).2,
        (pderiv2_mul_at (hdρ.const_mul 2) hdρp.2).2,
        (pderiv2_const_mul 2 h p).2, (pderiv2_const_mul 2 ρW p).2] at hl
      rw [eq_div_iff hXp.ne']
      linarith
    -- Step C: Exact Gaussian curvature `conformalGaussianCurvature2 E p` and `gradPsiSq p`.
    have hpsi_eq :
        gradPsiSq p =
          ((pderiv2_1 h p * X p - h p * pderiv2_1 X p) ^ 2 +
            (pderiv2_2 h p * X p - h p * pderiv2_2 X p) ^ 2) / (ρW p) ^ 2 := by
      dsimp only [gradPsiSq]
      unfold gradSq2
      have h1 : pderiv2_1 (fun r => h r / X r) p =
          (pderiv2_1 h p * X p - h p * pderiv2_1 X p) / (X p) ^ 2 := by
        change fderiv ℝ (fun r => h r / X r) p (1, 0) = _
        rw [fderiv_div_real_apply hdh hdX hXp.ne' (1, 0)]; rfl
      have h2 : pderiv2_2 (fun r => h r / X r) p =
          (pderiv2_2 h p * X p - h p * pderiv2_2 X p) / (X p) ^ 2 := by
        change fderiv ℝ (fun r => h r / X r) p (0, 1) = _
        rw [fderiv_div_real_apply hdh hdX hXp.ne' (0, 1)]; rfl
      rw [h1, h2]
      field_simp [hXp.ne', hρp.ne']
    have hKq_eq :
        conformalGaussianCurvature2 E p =
          -((ρW p) ^ 2 / (2 * X p * C p)) *
            ((X p * (pderiv2_1 (pderiv2_1 X) p + pderiv2_2 (pderiv2_2 X) p) -
                ((pderiv2_1 X p) ^ 2 + (pderiv2_2 X p) ^ 2)) / (X p) ^ 2 +
              2 * (pderiv2_1 (pderiv2_1 κ) p + pderiv2_2 (pderiv2_2 κ) p) -
              2 * ((ρW p * (pderiv2_1 (pderiv2_1 ρW) p + pderiv2_2 (pderiv2_2 ρW) p) -
                ((pderiv2_1 ρW p) ^ 2 + (pderiv2_2 ρW p) ^ 2)) / (ρW p) ^ 2)) := by
      have hlogE_ev :
          (fun q => Real.log (E q)) =ᶠ[nhds p]
            fun q => Real.log (X q) + (2 * κ q + (-2 : ℝ) * Real.log (ρW q)) :=
        Filter.eventually_of_mem (hW.mem_nhds hp) fun q hq => by
          dsimp only [E, C]
          have hXq := (hpos q hq).1
          have hρq := (hpos q hq).2
          have hCq := Real.exp_pos (2 * κ q)
          rw [Real.log_div (mul_pos hXq hCq).ne' (pow_ne_zero 2 hρq.ne'),
            Real.log_mul hXq.ne' hCq.ne', Real.log_exp, Real.log_pow]
          push_cast
          ring
      have hcd_lX : ContDiffOn ℝ 2 (fun q => Real.log (X q)) W :=
        (hX.of_le (by simp)).log fun q hq => (hpos q hq).1.ne'
      have hcd_2κ : ContDiffOn ℝ 2 (fun q => 2 * κ q) W :=
        contDiffOn_const.mul (hκ.of_le (by simp))
      have hcd_lρ : ContDiffOn ℝ 2 (fun q => (-2 : ℝ) * Real.log (ρW q)) W :=
        contDiffOn_const.mul ((hρW.of_le (by simp)).log fun q hq => (hpos q hq).2.ne')
      unfold conformalGaussianCurvature2
      rw [laplacian2_eventuallyEq hlogE_ev,
        laplacian2_add_on hW hcd_lX (hcd_2κ.add hcd_lρ) hp,
        laplacian2_add_on hW hcd_2κ hcd_lρ hp,
        laplacian2_const_mul 2 κ p,
        laplacian2_const_mul (-2 : ℝ) (fun q => Real.log (ρW q)) p,
        laplacian2_log_pos hW (hX.of_le (by simp)) (fun q hq => (hpos q hq).1) hp,
        laplacian2_log_pos hW (hρW.of_le (by simp)) (fun q hq => (hpos q hq).2) hp]
      dsimp only [E]
      unfold laplacian2 gradSq2
      field_simp [hXp.ne', hρp.ne', hCp.ne']
      ring
    -- Step D: Evaluate `(g x)⁻¹` and the 5 Ricci components `R_{00}, R_{01}, R_{11}, R_{22}, R_{33}` at `x`.
    have hD_eq : (h p) ^ 2 - X p * Y p = (ρW p) ^ 2 := by
      dsimp only [Y]; field_simp [hXp.ne']; ring
    have hD_pos : 0 < (h p) ^ 2 - X p * Y p := by
      rw [hD_eq]; exact sq_pos_of_pos hρp
    have hginv : (g x)⁻¹ = axisymBlockInvMat4 (X p) (h p) (Y p) (C p) := by
      dsimp only [g]
      rw [stationaryAxisymMetric4_eq_axisymMat4, hx_proj]
      exact inv_axisymMat4 hD_pos hCp
    have hginv00 : (g x)⁻¹ 0 0 = -Y p / (ρW p) ^ 2 := by
      rw [hginv]; simp [axisymBlockInvMat4, hD_eq]
    have hginv01 : (g x)⁻¹ 0 1 = h p / (ρW p) ^ 2 := by
      rw [hginv]; simp [axisymBlockInvMat4, hD_eq]
    have hginv11 : (g x)⁻¹ 1 1 = -X p / (ρW p) ^ 2 := by
      rw [hginv]; simp [axisymBlockInvMat4, hD_eq]
    have hchr_ev : ∀ σ a b : Fin 4,
        (fun z => christoffel4 g z σ a b) =ᶠ[nhds x]
          fun z => axisymChristoffelFormula2 X h Y ρW C κ (z 2, z 3) σ a b :=
      fun σ a b => Filter.eventually_of_mem ((isOpen_planarCylinder4 hW).mem_nhds hx) fun z hz =>
        christoffel4_stationaryAxisym_eq hW (hX.of_le (by simp)) (hh.of_le (by simp))
          (hρW.of_le (by simp)) (hκ.of_le (by simp)) hpos hz σ a b
    have hpd_chr : ∀ c σ a b : Fin 4,
        pderiv4 c (fun z => christoffel4 g z σ a b) x =
          pderiv4 c (fun z => axisymChristoffelFormula2 X h Y ρW C κ (z 2, z 3) σ a b) x := by
      intro c σ a b; unfold pderiv4; rw [(hchr_ev σ a b).fderiv_eq]
    have hchr_x : ∀ σ a b : Fin 4,
        christoffel4 g x σ a b = axisymChristoffelFormula2 X h Y ρW C κ p σ a b := by
      intro σ a b
      have hself := (hchr_ev σ a b).self_of_nhds
      dsimp only at hself
      rwa [hx_proj] at hself
    have hd_denD : DifferentiableAt ℝ (fun q => 2 * (ρW q) ^ 2) p :=
      (hdρ.pow 2).const_mul 2
    have hdenD_ne : 2 * (ρW p) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hρp.ne')
    have hd_denC : DifferentiableAt ℝ (fun q => 2 * C q) p := hdC.const_mul 2
    have hdenC_ne : 2 * C p ≠ 0 := mul_ne_zero two_ne_zero hCp.ne'
    have hd_f : ∀ σ a b : Fin 4,
        DifferentiableAt ℝ (fun q => axisymChristoffelFormula2 X h Y ρW C κ q σ a b) p := by
      intro σ a b
      fin_cases σ <;> fin_cases a <;> fin_cases b <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
          axisymChristoffelFormula2,
          and_self, and_false, and_true, or_self, or_true, or_false, ↓reduceIte]
      all_goals
        first
        | exact differentiableAt_const _
        | exact hdκp.1
        | exact hdκp.2
        | exact hdκp.1.fun_neg
        | exact hdκp.2.fun_neg
        | exact differentiableAt_div_real hdXp.1.fun_neg hd_denC hdenC_ne
        | exact differentiableAt_div_real hdXp.2.fun_neg hd_denC hdenC_ne
        | exact differentiableAt_div_real hdhp.1.fun_neg hd_denC hdenC_ne
        | exact differentiableAt_div_real hdhp.2.fun_neg hd_denC hdenC_ne
        | exact differentiableAt_div_real hdYp.1.fun_neg hd_denC hdenC_ne
        | exact differentiableAt_div_real hdYp.2.fun_neg hd_denC hdenC_ne
        | exact differentiableAt_div_real ((hdY.fun_neg.mul hdXp.1).add (hdh.mul hdhp.1)) hd_denD hdenD_ne
        | exact differentiableAt_div_real ((hdY.fun_neg.mul hdXp.2).add (hdh.mul hdhp.2)) hd_denD hdenD_ne
        | exact differentiableAt_div_real ((hdY.fun_neg.mul hdhp.1).add (hdh.mul hdYp.1)) hd_denD hdenD_ne
        | exact differentiableAt_div_real ((hdY.fun_neg.mul hdhp.2).add (hdh.mul hdYp.2)) hd_denD hdenD_ne
        | exact differentiableAt_div_real ((hdh.mul hdXp.1).sub (hdX.mul hdhp.1)) hd_denD hdenD_ne
        | exact differentiableAt_div_real ((hdh.mul hdXp.2).sub (hdX.mul hdhp.2)) hd_denD hdenD_ne
        | exact differentiableAt_div_real ((hdh.mul hdhp.1).sub (hdX.mul hdYp.1)) hd_denD hdenD_ne
        | exact differentiableAt_div_real ((hdh.mul hdhp.2).sub (hdX.mul hdYp.2)) hd_denD hdenD_ne
    have h0_chr : ∀ σ a b : Fin 4,
        pderiv4 0 (fun z => axisymChristoffelFormula2 X h Y ρW C κ (z 2, z 3) σ a b) x = 0 :=
      fun σ a b => pderiv4_planarLift4_zero _ x (hx_proj.symm ▸ hd_f σ a b)
    have h1_chr : ∀ σ a b : Fin 4,
        pderiv4 1 (fun z => axisymChristoffelFormula2 X h Y ρW C κ (z 2, z 3) σ a b) x = 0 :=
      fun σ a b => pderiv4_planarLift4_one _ x (hx_proj.symm ▸ hd_f σ a b)
    have h2_chr : ∀ σ a b : Fin 4,
        pderiv4 2 (fun z => axisymChristoffelFormula2 X h Y ρW C κ (z 2, z 3) σ a b) x =
          pderiv2_1 (fun q => axisymChristoffelFormula2 X h Y ρW C κ q σ a b) p := by
      intro σ a b
      rw [pderiv4_planarLift4_two
        (fun q => axisymChristoffelFormula2 X h Y ρW C κ q σ a b) x
        (hx_proj.symm ▸ hd_f σ a b), hx_proj]
    have h3_chr : ∀ σ a b : Fin 4,
        pderiv4 3 (fun z => axisymChristoffelFormula2 X h Y ρW C κ (z 2, z 3) σ a b) x =
          pderiv2_2 (fun q => axisymChristoffelFormula2 X h Y ρW C κ q σ a b) p := by
      intro σ a b
      rw [pderiv4_planarLift4_three
        (fun q => axisymChristoffelFormula2 X h Y ρW C κ q σ a b) x
        (hx_proj.symm ▸ hd_f σ a b), hx_proj]
    -- Derivatives of the individual Christoffel entries needed in `R_{00}, R_{01}, R_{11}, R_{22}, R_{33}`:
    have hd_X_C1 := (pderiv2_neg_div_two_exp hdXp.1 hdκ).1
    have hd_X_C2 := (pderiv2_neg_div_two_exp hdXp.2 hdκ).2
    have hd_h_C1 := (pderiv2_neg_div_two_exp hdhp.1 hdκ).1
    have hd_h_C2 := (pderiv2_neg_div_two_exp hdhp.2 hdκ).2
    have hd_Y_C1 := (pderiv2_neg_div_two_exp hdYp.1 hdκ).1
    have hd_Y_C2 := (pderiv2_neg_div_two_exp hdYp.2 hdκ).2
    have hd_nκ1_1 : pderiv2_1 (fun q => -pderiv2_1 κ q) p = -pderiv2_1 (pderiv2_1 κ) p :=
      (pderiv2_neg_at hdκp.1).1
    have hd_nκ2_2 : pderiv2_2 (fun q => -pderiv2_2 κ q) p = -pderiv2_2 (pderiv2_2 κ) p :=
      (pderiv2_neg_at hdκp.2).2
    have hd_G002_1 :
        pderiv2_1 (fun q => (-Y q * pderiv2_1 X q + h q * pderiv2_1 h q) / (2 * (ρW q) ^ 2)) p =
          ((-pderiv2_1 Y p * pderiv2_1 X p - Y p * pderiv2_1 (pderiv2_1 X) p +
              (pderiv2_1 h p) ^ 2 + h p * pderiv2_1 (pderiv2_1 h) p) * ρW p -
            2 * (-Y p * pderiv2_1 X p + h p * pderiv2_1 h p) * pderiv2_1 ρW p) /
            (2 * (ρW p) ^ 3) := by
      rw [(pderiv2_div_two_sq ((hdY.fun_neg.fun_mul hdXp.1).fun_add (hdh.fun_mul hdhp.1)) hdρ hρp).1]
      have hN : pderiv2_1 (fun q => -Y q * pderiv2_1 X q + h q * pderiv2_1 h q) p =
          -pderiv2_1 Y p * pderiv2_1 X p - Y p * pderiv2_1 (pderiv2_1 X) p +
            (pderiv2_1 h p) ^ 2 + h p * pderiv2_1 (pderiv2_1 h) p := by
        rw [(pderiv2_add_at (hdY.fun_neg.fun_mul hdXp.1) (hdh.fun_mul hdhp.1)).1,
          (pderiv2_mul_at hdY.fun_neg hdXp.1).1, (pderiv2_neg_at hdY).1,
          (pderiv2_mul_at hdh hdhp.1).1]
        ring
      rw [hN]
    have hd_G112_1 :
        pderiv2_1 (fun q => (h q * pderiv2_1 h q - X q * pderiv2_1 Y q) / (2 * (ρW q) ^ 2)) p =
          (((pderiv2_1 h p) ^ 2 + h p * pderiv2_1 (pderiv2_1 h) p -
              pderiv2_1 X p * pderiv2_1 Y p - X p * pderiv2_1 (pderiv2_1 Y) p) * ρW p -
            2 * (h p * pderiv2_1 h p - X p * pderiv2_1 Y p) * pderiv2_1 ρW p) /
            (2 * (ρW p) ^ 3) := by
      rw [(pderiv2_div_two_sq ((hdh.fun_mul hdhp.1).fun_sub (hdX.fun_mul hdYp.1)) hdρ hρp).1]
      have hN : pderiv2_1 (fun q => h q * pderiv2_1 h q - X q * pderiv2_1 Y q) p =
          (pderiv2_1 h p) ^ 2 + h p * pderiv2_1 (pderiv2_1 h) p -
            pderiv2_1 X p * pderiv2_1 Y p - X p * pderiv2_1 (pderiv2_1 Y) p := by
        rw [(pderiv2_sub_at (hdh.fun_mul hdhp.1) (hdX.fun_mul hdYp.1)).1,
          (pderiv2_mul_at hdh hdhp.1).1, (pderiv2_mul_at hdX hdYp.1).1]
        ring
      rw [hN]
    have hd_G003_2 :
        pderiv2_2 (fun q => (-Y q * pderiv2_2 X q + h q * pderiv2_2 h q) / (2 * (ρW q) ^ 2)) p =
          ((-pderiv2_2 Y p * pderiv2_2 X p - Y p * pderiv2_2 (pderiv2_2 X) p +
              (pderiv2_2 h p) ^ 2 + h p * pderiv2_2 (pderiv2_2 h) p) * ρW p -
            2 * (-Y p * pderiv2_2 X p + h p * pderiv2_2 h p) * pderiv2_2 ρW p) /
            (2 * (ρW p) ^ 3) := by
      rw [(pderiv2_div_two_sq ((hdY.fun_neg.fun_mul hdXp.2).fun_add (hdh.fun_mul hdhp.2)) hdρ hρp).2]
      have hN : pderiv2_2 (fun q => -Y q * pderiv2_2 X q + h q * pderiv2_2 h q) p =
          -pderiv2_2 Y p * pderiv2_2 X p - Y p * pderiv2_2 (pderiv2_2 X) p +
            (pderiv2_2 h p) ^ 2 + h p * pderiv2_2 (pderiv2_2 h) p := by
        rw [(pderiv2_add_at (hdY.fun_neg.fun_mul hdXp.2) (hdh.fun_mul hdhp.2)).2,
          (pderiv2_mul_at hdY.fun_neg hdXp.2).2, (pderiv2_neg_at hdY).2,
          (pderiv2_mul_at hdh hdhp.2).2]
        ring
      rw [hN]
    have hd_G113_2 :
        pderiv2_2 (fun q => (h q * pderiv2_2 h q - X q * pderiv2_2 Y q) / (2 * (ρW q) ^ 2)) p =
          (((pderiv2_2 h p) ^ 2 + h p * pderiv2_2 (pderiv2_2 h) p -
              pderiv2_2 X p * pderiv2_2 Y p - X p * pderiv2_2 (pderiv2_2 Y) p) * ρW p -
            2 * (h p * pderiv2_2 h p - X p * pderiv2_2 Y p) * pderiv2_2 ρW p) /
            (2 * (ρW p) ^ 3) := by
      rw [(pderiv2_div_two_sq ((hdh.fun_mul hdhp.2).fun_sub (hdX.fun_mul hdYp.2)) hdρ hρp).2]
      have hN : pderiv2_2 (fun q => h q * pderiv2_2 h q - X q * pderiv2_2 Y q) p =
          (pderiv2_2 h p) ^ 2 + h p * pderiv2_2 (pderiv2_2 h) p -
            pderiv2_2 X p * pderiv2_2 Y p - X p * pderiv2_2 (pderiv2_2 Y) p := by
        rw [(pderiv2_sub_at (hdh.fun_mul hdhp.2) (hdX.fun_mul hdYp.2)).2,
          (pderiv2_mul_at hdh hdhp.2).2, (pderiv2_mul_at hdX hdYp.2).2]
        ring
      rw [hN]
    -- Evaluate the 5 Ricci components separately to keep AST small and fast:
    have hR00 :
        ricci4 g x 0 0 =
          (-(ρW p) ^ 2 * (pderiv2_1 (pderiv2_1 X) p + pderiv2_2 (pderiv2_2 X) p) +
            (1 / 2 : ℝ) * X p *
              (pderiv2_1 X p * pderiv2_1 Y p + pderiv2_2 X p * pderiv2_2 Y p) -
            X p * ((pderiv2_1 h p) ^ 2 + (pderiv2_2 h p) ^ 2) -
            (1 / 2 : ℝ) * Y p * ((pderiv2_1 X p) ^ 2 + (pderiv2_2 X p) ^ 2) +
            h p * (pderiv2_1 X p * pderiv2_1 h p + pderiv2_2 X p * pderiv2_2 h p)) /
            (2 * C p * (ρW p) ^ 2) := by
      unfold ricci4 riemann4
      simp_rw [hpd_chr]
      simp only [Fin.sum_univ_four, Fin.isValue, h0_chr, h1_chr, h2_chr, h3_chr, hchr_x]
      simp only [axisymChristoffelFormula2, Fin.isValue, Fin.reduceEq,
        and_self, and_false, and_true, or_self, or_true, or_false, ↓reduceIte,
        mul_zero, sub_zero, add_zero, zero_add]
      dsimp only [C] at hd_X_C1 hd_X_C2 ⊢
      rw [hd_X_C1, hd_X_C2]
      field_simp [hCp.ne', hρp.ne']
      ring
    have hR01 :
        ricci4 g x 0 1 =
          (-(ρW p) ^ 2 * (pderiv2_1 (pderiv2_1 h) p + pderiv2_2 (pderiv2_2 h) p) -
            (1 / 2 : ℝ) * X p *
              (pderiv2_1 Y p * pderiv2_1 h p + pderiv2_2 Y p * pderiv2_2 h p) -
            (1 / 2 : ℝ) * Y p *
              (pderiv2_1 X p * pderiv2_1 h p + pderiv2_2 X p * pderiv2_2 h p) +
            h p * (pderiv2_1 X p * pderiv2_1 Y p + pderiv2_2 X p * pderiv2_2 Y p)) /
            (2 * C p * (ρW p) ^ 2) := by
      unfold ricci4 riemann4
      simp_rw [hpd_chr]
      simp only [Fin.sum_univ_four, Fin.isValue, h0_chr, h1_chr, h2_chr, h3_chr, hchr_x]
      simp only [axisymChristoffelFormula2, Fin.isValue, Fin.reduceEq,
        and_self, and_false, and_true, or_self, or_true, or_false, ↓reduceIte,
        mul_zero, sub_zero, add_zero, zero_add]
      dsimp only [C] at hd_h_C1 hd_h_C2 ⊢
      rw [hd_h_C1, hd_h_C2]
      field_simp [hCp.ne', hρp.ne']
      ring
    have hR11 :
        ricci4 g x 1 1 =
          (-(ρW p) ^ 2 * (pderiv2_1 (pderiv2_1 Y) p + pderiv2_2 (pderiv2_2 Y) p) -
            (1 / 2 : ℝ) * X p * ((pderiv2_1 Y p) ^ 2 + (pderiv2_2 Y p) ^ 2) +
            (1 / 2 : ℝ) * Y p *
              (pderiv2_1 X p * pderiv2_1 Y p + pderiv2_2 X p * pderiv2_2 Y p) -
            Y p * ((pderiv2_1 h p) ^ 2 + (pderiv2_2 h p) ^ 2) +
            h p * (pderiv2_1 Y p * pderiv2_1 h p + pderiv2_2 Y p * pderiv2_2 h p)) /
            (2 * C p * (ρW p) ^ 2) := by
      unfold ricci4 riemann4
      simp_rw [hpd_chr]
      simp only [Fin.sum_univ_four, Fin.isValue, h0_chr, h1_chr, h2_chr, h3_chr, hchr_x]
      simp only [axisymChristoffelFormula2, Fin.isValue, Fin.reduceEq,
        and_self, and_false, and_true, or_self, or_true, or_false, ↓reduceIte,
        mul_zero, sub_zero, add_zero, zero_add]
      dsimp only [C] at hd_Y_C1 hd_Y_C2 ⊢
      rw [hd_Y_C1, hd_Y_C2]
      field_simp [hCp.ne', hρp.ne']
      ring
    change conformalGaussianCurvature2 E p =
      ((ρW p) ^ 2 / (X p * C p)) *
        ((gradSq2 X p + gradPsiSq p) / (4 * (X p) ^ 2) -
          gradSq2 ρW p / (ρW p) ^ 2 +
          (1 / 2 : ℝ) * (ricci4 g x 2 2 + ricci4 g x 3 3) +
          (C p / X p) * ricci4 g x 0 0 -
          (3 / 2 : ℝ) * C p *
            ((g x)⁻¹ 0 0 * ricci4 g x 0 0 +
              2 * (g x)⁻¹ 0 1 * ricci4 g x 0 1 +
              (g x)⁻¹ 1 1 * ricci4 g x 1 1))
    rw [hKq_eq, hpsi_eq, hginv00, hginv01, hginv11, hR00, hR01, hR11]
    unfold ricci4 riemann4
    simp_rw [hpd_chr]
    simp only [Fin.sum_univ_four, Fin.isValue, h0_chr, h1_chr, h2_chr, h3_chr, hchr_x]
    simp only [axisymChristoffelFormula2, Fin.isValue, Fin.reduceEq,
      and_self, and_false, and_true, or_self, or_true, or_false, ↓reduceIte,
      mul_zero, sub_zero, add_zero, zero_add]
    rw [hd_nκ1_1, hd_nκ2_2, hd_G002_1, hd_G112_1, hd_G003_2, hd_G113_2]
    rw [hYxx_eq, hYyy_eq, hYx_eq, hYy_eq]
    dsimp only [Y]
    unfold gradSq2
    field_simp [hXp.ne', hρp.ne', hCp.ne']
    ring
  refine ⟨hoff, ?_⟩
  intro hvac p hp
  let x : Vec4 := mkVec4 0 0 p.1 p.2
  have hx : x ∈ planarCylinder4 W := hp
  have h00 : ricci4 g x 0 0 = 0 := hvac.ricci_zero x hx 0 0
  have h01 : ricci4 g x 0 1 = 0 := hvac.ricci_zero x hx 0 1
  have h11 : ricci4 g x 1 1 = 0 := hvac.ricci_zero x hx 1 1
  have h22 : ricci4 g x 2 2 = 0 := hvac.ricci_zero x hx 2 2
  have h33 : ricci4 g x 3 3 = 0 := hvac.ricci_zero x hx 3 3
  have hstep := hoff p hp
  dsimp only at hstep
  change conformalGaussianCurvature2 E p =
    ((ρW p) ^ 2 / (X p * C p)) *
      ((gradSq2 X p + gradPsiSq p) / (4 * (X p) ^ 2) -
        gradSq2 ρW p / (ρW p) ^ 2 +
        (1 / 2 : ℝ) * (ricci4 g x 2 2 + ricci4 g x 3 3) +
        (C p / X p) * ricci4 g x 0 0 -
        (3 / 2 : ℝ) * C p *
          ((g x)⁻¹ 0 0 * ricci4 g x 0 0 +
            2 * (g x)⁻¹ 0 1 * ricci4 g x 0 1 +
            (g x)⁻¹ 1 1 * ricci4 g x 1 1)) at hstep
  rw [hstep, h00, h01, h11, h22, h33]
  ring

end TruthMines.Results.VacuumPhotonTorusCarlemanObstruction
