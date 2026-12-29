module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TruthMines.Results.SmoothExtremalKerrUniqueness.GlobalExteriorSymmetry4
public import TruthMines.Results.SmoothExtremalKerrUniqueness.CarlemanTransportHelpers4

/-! # Matrix exponential and coupled wave–transport estimates -/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Matrix Metric Set Topology
open scoped ContDiff

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension

/-! ### 1. Smooth matrix exponential and constant-coefficient linear ODE flow on `Fin m → ℝ` -/

/-- Real matrix exponential flow `t ↦ exp (t • C_mat)` on `Matrix (Fin m) (Fin m) ℝ`. -/
def expMatFin {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  NormedSpace.exp (t • C_mat)

@[simp] lemma expMatFin_zero {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ) :
    expMatFin C_mat 0 = 1 := by
  simp [expMatFin]

lemma expMatFin_add {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ) (t₁ t₂ : ℝ) :
    expMatFin C_mat (t₁ + t₂) = expMatFin C_mat t₁ * expMatFin C_mat t₂ := by
  unfold expMatFin
  rw [add_smul]
  exact Matrix.exp_add_of_commute (t₁ • C_mat) (t₂ • C_mat)
    (((Commute.refl C_mat).smul_left t₁).smul_right t₂)

lemma expMatFin_neg_mul {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    expMatFin C_mat (-t) * expMatFin C_mat t = 1 := by
  rw [← expMatFin_add, neg_add_cancel, expMatFin_zero]

lemma expMatFin_mul_neg {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    expMatFin C_mat t * expMatFin C_mat (-t) = 1 := by
  rw [← expMatFin_add, add_neg_cancel, expMatFin_zero]

set_option backward.isDefEq.respectTransparency false in
lemma hasDerivAt_expMatFin_entry {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ)
    (t : ℝ) (a b : Fin m) :
    HasDerivAt (fun u : ℝ => expMatFin C_mat u a b)
      (∑ c : Fin m, C_mat a c * expMatFin C_mat t c b) t := by
  open scoped Matrix.Norms.Operator in
  have hd_mat : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • C_mat))
      (C_mat * NormedSpace.exp (t • C_mat)) t :=
    hasDerivAt_exp_smul_const' C_mat t
  open scoped Matrix.Norms.Operator in
  let proj_ab : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj b : (Fin m → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj a : (Fin m → Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
  open scoped Matrix.Norms.Operator in
  have hd : HasDerivAt (fun u : ℝ => expMatFin C_mat u a b)
      ((C_mat * NormedSpace.exp (t • C_mat)) a b) t :=
    proj_ab.hasFDerivAt.comp_hasDerivAt t hd_mat
  simpa only [Matrix.mul_apply, expMatFin] using hd

set_option backward.isDefEq.respectTransparency false in
lemma hasDerivAt_expMatFin_entry_right {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ)
    (t : ℝ) (a b : Fin m) :
    HasDerivAt (fun u : ℝ => expMatFin C_mat u a b)
      (∑ c : Fin m, expMatFin C_mat t a c * C_mat c b) t := by
  open scoped Matrix.Norms.Operator in
  have hd_mat : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • C_mat))
      (NormedSpace.exp (t • C_mat) * C_mat) t :=
    hasDerivAt_exp_smul_const C_mat t
  open scoped Matrix.Norms.Operator in
  let proj_ab : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj b : (Fin m → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj a : (Fin m → Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
  open scoped Matrix.Norms.Operator in
  have hd : HasDerivAt (fun u : ℝ => expMatFin C_mat u a b)
      ((NormedSpace.exp (t • C_mat) * C_mat) a b) t :=
    proj_ab.hasFDerivAt.comp_hasDerivAt t hd_mat
  simpa only [Matrix.mul_apply, expMatFin] using hd

lemma contDiff_expMatFin_entry {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => expMatFin C_mat t a b) := by
  suffices hnat : ∀ (n : ℕ) (i j : Fin m),
      ContDiff ℝ (n : ℕ∞) (fun t : ℝ => expMatFin C_mat t i j) by
    exact contDiff_infty.mpr fun n => hnat n a b
  intro n
  induction n with
  | zero =>
    intro i j
    have hz : ((0 : ℕ) : ℕ∞) = 0 := Nat.cast_zero
    exact hz ▸ (contDiff_zero.mpr <| continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_expMatFin_entry C_mat t i j).differentiableAt.continuousAt)
  | succ n ih =>
    intro i j
    have hstep : (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) = ((n : ℕ∞) : WithTop ℕ∞) + 1 := by
      norm_cast
    refine hstep ▸ (contDiff_succ_iff_deriv (n := (n : ℕ∞))).mpr
      ⟨fun t => (hasDerivAt_expMatFin_entry C_mat t i j).differentiableAt, by simp, ?_⟩
    have hderiv_eq : deriv (fun t : ℝ => expMatFin C_mat t i j) =
        fun t : ℝ => ∑ c : Fin m, C_mat i c * expMatFin C_mat t c j := by
      ext t
      exact (hasDerivAt_expMatFin_entry C_mat t i j).deriv
    exact hderiv_eq ▸ ContDiff.sum fun c _ => contDiff_const.mul (ih c j)

/-- Uniqueness of constant-coefficient linear ODE solutions on an open interval `Ioo r₁ r₂`
containing `0`: if `u'(t) = C_mat u(t)` on `Ioo r₁ r₂`, then
`u(t) a = ∑ b, expMatFin C_mat t a b * u(0) b` on `Ioo r₁ r₂`. -/
lemma eq_expMatFin_mul_of_hasDerivAt_Ioo
    {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ)
    {r₁ r₂ : ℝ} (h0 : (0 : ℝ) ∈ Ioo r₁ r₂)
    {u : ℝ → Fin m → ℝ}
    (hu_deriv : ∀ t ∈ Ioo r₁ r₂, ∀ a : Fin m,
      HasDerivAt (fun τ => u τ a) (∑ b : Fin m, C_mat a b * u t b) t) :
    ∀ t ∈ Ioo r₁ r₂, ∀ a : Fin m,
      u t a = ∑ b : Fin m, expMatFin C_mat t a b * u 0 b := by
  let v : ℝ → Fin m → ℝ := fun t a => ∑ b : Fin m, expMatFin C_mat t a b * u 0 b
  have hv0 : u 0 = v 0 := by
    ext a; dsimp [v]; simp [expMatFin_zero, Matrix.one_apply]
  have hv_deriv : ∀ t ∈ Ioo r₁ r₂, ∀ a : Fin m,
      HasDerivAt (fun τ => v τ a) (∑ b : Fin m, C_mat a b * v t b) t := by
    intro t _ a
    dsimp [v]
    have hd : HasDerivAt (fun τ => ∑ b : Fin m, expMatFin C_mat τ a b * u 0 b)
        (∑ b : Fin m, (∑ c : Fin m, C_mat a c * expMatFin C_mat t c b) * u 0 b) t :=
      HasDerivAt.fun_sum fun b _ => (hasDerivAt_expMatFin_entry C_mat t a b).mul_const (u 0 b)
    refine hd.congr_deriv ?_
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
  have heq := linear_ode_fin_unique_on_Ioo h0
    (A := fun _ a b => C_mat a b) (fun _ _ => continuousOn_const) hv0 hu_deriv hv_deriv
  intro t ht a
  exact congr_fun (heq t ht) a

/-! ### 2. Coupled `|∂₀ G_i| ≤ C_p0 ∑_l |G_l|` pointwise and integrated wave–transport Carleman estimate -/

/-- Single-component pointwise wave Carleman inequality at `x ∈ U_ε` allowing a linear `∂₀`-coupling
bound `|pderiv4 0 G_i x| ≤ D_x` (`0 ≤ D_x`). -/
lemma pointwise_coupled_wave_carleman_step_at4
    {g : Sym2Field4} {U_ε : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U_ε)
    {μ₁ c_grad A_T M₀ lam D_x : ℝ} {f_ε w η G_i : Vec4 → ℝ} {x : Vec4}
    (hx_U : x ∈ U_ε) (hA_T : 0 < A_T) (hlam_pos : 0 < lam) (h2AT_le : 2 * A_T ≤ lam)
    (_hD_nn : 0 ≤ D_x) (hη_nn : 0 ≤ η x)
    (hw_def : ∀ y, w y = μ₁ - (1 / 2 : ℝ) * waveOp4 g f_ε y)
    (hf_cd2 : ContDiffAt ℝ 2 f_ε x)
    (hw_cd2 : ContDiffAt ℝ 2 w x)
    (hη_d1 : DifferentiableAt ℝ η x)
    (hdG : DifferentiableAt ℝ G_i x)
    (hG_p0 : |pderiv4 0 G_i x| ≤ D_x)
    (hw_b : |w x| ≤ M₀)
    (hboxw_b : |waveOp4 g w x| ≤ M₀)
    (h0j : 2 ≤ -μ₁ * gradNormSq4 g f_ε x -
        covHessian4 g f_ε x (gradVec4 g f_ε x) (gradVec4 g f_ε x) ∧
      8 * A_T * (pderiv4 0 f_ε x) ^ 2 ≤ 1)
    (h1j : c_grad * (∑ β : Fin 4,
        (pderiv4 β (fun y => Real.exp (-lam * f_ε y) * (η y * G_i y)) x) ^ 2) ≤
      4 * (μ₁ * quadForm4 (g x)
            (gradVec4 g (fun y => Real.exp (-lam * f_ε y) * (η y * G_i y)) x) -
           covHessian4 g f_ε x
            (gradVec4 g (fun y => Real.exp (-lam * f_ε y) * (η y * G_i y)) x)
            (gradVec4 g (fun y => Real.exp (-lam * f_ε y) * (η y * G_i y)) x)) +
      4 * A_T * ((gradPair4 g f_ε (fun y => Real.exp (-lam * f_ε y) * (η y * G_i y)) x) ^ 2 +
                 (pderiv4 0 (fun y => Real.exp (-lam * f_ε y) * (η y * G_i y)) x) ^ 2))
    (hψ_cd2 : ContDiffAt ℝ 2 (fun y => Real.exp (-lam * f_ε y) * (η y * G_i y)) x)
    (hJw_d1 : ∀ α : Fin 4, DifferentiableAt ℝ
      (fun y => carlemanWaveVec4 g f_ε w lam
        (fun z => Real.exp (-lam * f_ε z) * (η z * G_i z)) y α) x) :
    let u_i : Vec4 → ℝ := fun y => η y * G_i y
    let ψ_i : Vec4 → ℝ := fun y => Real.exp (-lam * f_ε y) * (η y * G_i y)
    c_grad * (∑ β : Fin 4, (pderiv4 β ψ_i x) ^ 2) +
      (7 * lam ^ 2 - (4 * M₀ ^ 2 + 8 * μ₁ ^ 2) * lam - 2 * M₀) * (ψ_i x) ^ 2 ≤
    -covDivVec4 g (fun y α => 2 * carlemanWaveVec4 g f_ε w lam ψ_i y α) x +
    (2 / lam) * Real.exp (-2 * lam * f_ε x) * (waveOp4 g u_i x) ^ 2 +
    16 * A_T * Real.exp (-2 * lam * f_ε x) * (pderiv4 0 η x * G_i x) ^ 2 +
    16 * A_T * Real.exp (-2 * lam * f_ε x) * (η x * D_x) ^ 2 := by
  intro u_i ψ_i
  have hlam_nn : 0 ≤ lam := le_of_lt hlam_pos
  have hf_d1 : DifferentiableAt ℝ f_ε x := (hf_cd2.of_le one_le_two).differentiableAt one_ne_zero
  have hu_eq : (fun y => Real.exp (lam * f_ε y) * ψ_i y) = u_i := by
    ext y; dsimp [ψ_i, u_i]; rw [← mul_assoc, ← Real.exp_add]; simp
  have hconj := exp_conj_waveOp4 hg lam hx_U hf_cd2 hψ_cd2
  rw [hu_eq] at hconj
  let A_i : ℝ := waveOp4 g ψ_i x + lam ^ 2 * gradNormSq4 g f_ε x * ψ_i x
  let B_i : ℝ := 2 * gradPair4 g f_ε ψ_i x - 2 * w x * ψ_i x
  have hAB_eq : Real.exp (-lam * f_ε x) * waveOp4 g u_i x - 2 * lam * μ₁ * ψ_i x =
      A_i + lam * B_i := by
    have hw_x : waveOp4 g f_ε x = 2 * μ₁ - 2 * w x := by rw [hw_def x]; ring
    dsimp [A_i, B_i]; rw [hconj, hw_x]; ring
  have hsq_lb : 2 * (A_i * B_i) + lam * B_i ^ 2 ≤
      (1 / lam) * (Real.exp (-lam * f_ε x) * waveOp4 g u_i x - 2 * lam * μ₁ * ψ_i x) ^ 2 := by
    rw [hAB_eq]
    have hAi_nn : 0 ≤ A_i ^ 2 / lam := div_nonneg (sq_nonneg A_i) hlam_nn
    have hid : (1 / lam) * (A_i + lam * B_i) ^ 2 =
        A_i ^ 2 / lam + 2 * (A_i * B_i) + lam * B_i ^ 2 := by
      have hne : lam ≠ 0 := ne_of_gt hlam_pos
      field_simp; ring
    linarith
  have hexp2 : (Real.exp (-lam * f_ε x)) ^ 2 = Real.exp (-2 * lam * f_ε x) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hsq_ub :
      (1 / lam) * (Real.exp (-lam * f_ε x) * waveOp4 g u_i x - 2 * lam * μ₁ * ψ_i x) ^ 2 ≤
      (2 / lam) * Real.exp (-2 * lam * f_ε x) * (waveOp4 g u_i x) ^ 2 +
      8 * μ₁ ^ 2 * lam * (ψ_i x) ^ 2 := by
    have h1 := sq_sub2_le (Real.exp (-lam * f_ε x) * waveOp4 g u_i x) (2 * lam * μ₁ * ψ_i x)
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / lam)
    have hrhs : (1 / lam) * (2 * (Real.exp (-lam * f_ε x) * waveOp4 g u_i x) ^ 2 +
          2 * (2 * lam * μ₁ * ψ_i x) ^ 2) =
        (2 / lam) * Real.exp (-2 * lam * f_ε x) * (waveOp4 g u_i x) ^ 2 +
        8 * μ₁ ^ 2 * lam * (ψ_i x) ^ 2 := by
      have hne : lam ≠ 0 := ne_of_gt hlam_pos
      calc (1 / lam) * (2 * (Real.exp (-lam * f_ε x) * waveOp4 g u_i x) ^ 2 +
            2 * (2 * lam * μ₁ * ψ_i x) ^ 2)
          = (2 / lam) * (Real.exp (-lam * f_ε x)) ^ 2 * (waveOp4 g u_i x) ^ 2 +
            8 * μ₁ ^ 2 * lam * (ψ_i x) ^ 2 := by field_simp; ring
        _ = _ := by rw [hexp2]
    linarith
  have hcarl :=
    waveOp4_carleman_covDiv_identity hg μ₁ lam (fun y _ => hw_def y) hx_U hf_cd2 hw_cd2 hψ_cd2
  change A_i * B_i = _ at hcarl
  have hdiv2 : covDivVec4 g (fun y α => 2 * carlemanWaveVec4 g f_ε w lam ψ_i y α) x =
      2 * covDivVec4 g (carlemanWaveVec4 g f_ε w lam ψ_i) x :=
    covDivVec4_const_mul 2 hJw_d1
  have hB_lb : 2 * lam * (gradPair4 g f_ε ψ_i x) ^ 2 - 4 * M₀ ^ 2 * lam * (ψ_i x) ^ 2 ≤
      lam * B_i ^ 2 := by
    have h1 := two_sub_two_sq_ge (gradPair4 g f_ε ψ_i x) (w x * ψ_i x)
    have hmul := mul_le_mul_of_nonneg_left h1 hlam_nn
    have hw2 : (w x) ^ 2 ≤ M₀ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hw_b 2; simpa [sq_abs] using this
    have hw_term : 4 * lam * (w x * ψ_i x) ^ 2 ≤ 4 * M₀ ^ 2 * lam * (ψ_i x) ^ 2 := by
      calc 4 * lam * (w x * ψ_i x) ^ 2 = (4 * lam * (ψ_i x) ^ 2) * (w x) ^ 2 := by ring
        _ ≤ (4 * lam * (ψ_i x) ^ 2) * M₀ ^ 2 :=
            mul_le_mul_of_nonneg_left hw2 (by positivity)
        _ = 4 * M₀ ^ 2 * lam * (ψ_i x) ^ 2 := by ring
    dsimp [B_i]; linarith
  have h2lam_ge : 4 * A_T * (gradPair4 g f_ε ψ_i x) ^ 2 ≤
      2 * lam * (gradPair4 g f_ε ψ_i x) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hp0_ψ : 4 * A_T * (pderiv4 0 ψ_i x) ^ 2 ≤
      lam ^ 2 * (ψ_i x) ^ 2 +
      16 * A_T * Real.exp (-2 * lam * f_ε x) * (pderiv4 0 η x * G_i x) ^ 2 +
      16 * A_T * Real.exp (-2 * lam * f_ε x) * (η x * D_x) ^ 2 := by
    have hdu : DifferentiableAt ℝ u_i x := hη_d1.mul hdG
    have hpu0 : pderiv4 0 u_i x = pderiv4 0 η x * G_i x + η x * pderiv4 0 G_i x := by
      dsimp [u_i]; exact pderiv4_mul hη_d1 hdG 0
    have hpψ0 : pderiv4 0 ψ_i x =
        -lam * pderiv4 0 f_ε x * ψ_i x +
        Real.exp (-lam * f_ε x) * (pderiv4 0 η x * G_i x + η x * pderiv4 0 G_i x) := by
      have h := pderiv4_exp_neg_mul4 lam hf_d1 hdu 0
      rw [hpu0] at h; exact h
    rw [hpψ0]
    have h2a := sq_add2_le (-lam * pderiv4 0 f_ε x * ψ_i x)
      (Real.exp (-lam * f_ε x) * (pderiv4 0 η x * G_i x + η x * pderiv4 0 G_i x))
    have h2b := sq_add2_le (pderiv4 0 η x * G_i x) (η x * pderiv4 0 G_i x)
    have hD_sq : (η x * pderiv4 0 G_i x) ^ 2 ≤ (η x * D_x) ^ 2 := by
      have habs : |η x * pderiv4 0 G_i x| ≤ η x * D_x := by
        rw [abs_mul, abs_of_nonneg hη_nn]
        exact mul_le_mul_of_nonneg_left hG_p0 hη_nn
      have hp := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs] at hp
    have hexp_mul_sq :
        (Real.exp (-lam * f_ε x) * (pderiv4 0 η x * G_i x + η x * pderiv4 0 G_i x)) ^ 2 ≤
          2 * Real.exp (-2 * lam * f_ε x) * (pderiv4 0 η x * G_i x) ^ 2 +
          2 * Real.exp (-2 * lam * f_ε x) * (η x * D_x) ^ 2 := by
      have h1 : (Real.exp (-lam * f_ε x) * (pderiv4 0 η x * G_i x + η x * pderiv4 0 G_i x)) ^ 2 =
          Real.exp (-2 * lam * f_ε x) *
            (pderiv4 0 η x * G_i x + η x * pderiv4 0 G_i x) ^ 2 := by
        rw [mul_pow, hexp2]
      rw [h1]
      have hcomb : (pderiv4 0 η x * G_i x + η x * pderiv4 0 G_i x) ^ 2 ≤
          2 * (pderiv4 0 η x * G_i x) ^ 2 + 2 * (η x * D_x) ^ 2 := by linarith
      have hm := mul_le_mul_of_nonneg_left hcomb (le_of_lt (Real.exp_pos (-2 * lam * f_ε x)))
      linarith
    have ht1 : 8 * A_T * (-lam * pderiv4 0 f_ε x * ψ_i x) ^ 2 ≤ lam ^ 2 * (ψ_i x) ^ 2 := by
      calc 8 * A_T * (-lam * pderiv4 0 f_ε x * ψ_i x) ^ 2
          = (8 * A_T * (pderiv4 0 f_ε x) ^ 2) * (lam ^ 2 * (ψ_i x) ^ 2) := by ring
        _ ≤ 1 * (lam ^ 2 * (ψ_i x) ^ 2) :=
            mul_le_mul_of_nonneg_right h0j.2 (by positivity)
        _ = lam ^ 2 * (ψ_i x) ^ 2 := one_mul _
    have h4AT_nn : 0 ≤ 4 * A_T := by positivity
    have hmul_tot :
        4 * A_T * (-lam * pderiv4 0 f_ε x * ψ_i x +
          Real.exp (-lam * f_ε x) * (pderiv4 0 η x * G_i x + η x * pderiv4 0 G_i x)) ^ 2 ≤
        4 * A_T * (2 * (-lam * pderiv4 0 f_ε x * ψ_i x) ^ 2 +
          2 * (2 * Real.exp (-2 * lam * f_ε x) * (pderiv4 0 η x * G_i x) ^ 2 +
               2 * Real.exp (-2 * lam * f_ε x) * (η x * D_x) ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) h4AT_nn
    linarith
  have h0j_ψ : 8 * lam ^ 2 * (ψ_i x) ^ 2 - 2 * M₀ * (ψ_i x) ^ 2 ≤
      2 * ((ψ_i x) ^ 2 *
        (2 * lam ^ 2 * (-μ₁ * gradNormSq4 g f_ε x -
          covHessian4 g f_ε x (gradVec4 g f_ε x) (gradVec4 g f_ε x)) -
         waveOp4 g w x)) := by
    have h1 : 4 * lam ^ 2 ≤ 2 * lam ^ 2 * (-μ₁ * gradNormSq4 g f_ε x -
        covHessian4 g f_ε x (gradVec4 g f_ε x) (gradVec4 g f_ε x)) := by
      calc 4 * lam ^ 2 = (2 * lam ^ 2) * 2 := by ring
        _ ≤ (2 * lam ^ 2) * _ := mul_le_mul_of_nonneg_left h0j.1 (by positivity)
    have h2 : waveOp4 g w x ≤ M₀ := (le_abs_self _).trans hboxw_b
    have h3 : 4 * lam ^ 2 - M₀ ≤
        2 * lam ^ 2 * (-μ₁ * gradNormSq4 g f_ε x -
          covHessian4 g f_ε x (gradVec4 g f_ε x) (gradVec4 g f_ε x)) - waveOp4 g w x := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * (ψ_i x) ^ 2)
    linarith
  change A_i * B_i =
    covDivVec4 g (carlemanWaveVec4 g f_ε w lam ψ_i) x +
      2 * (μ₁ * quadForm4 (g x) (gradVec4 g ψ_i x) -
           covHessian4 g f_ε x (gradVec4 g ψ_i x) (gradVec4 g ψ_i x)) +
      (ψ_i x) ^ 2 *
        (2 * lam ^ 2 * (-μ₁ * gradNormSq4 g f_ε x -
          covHessian4 g f_ε x (gradVec4 g f_ε x) (gradVec4 g f_ε x)) -
         waveOp4 g w x) at hcarl
  change c_grad * (∑ β : Fin 4, (pderiv4 β ψ_i x) ^ 2) ≤
    4 * (μ₁ * quadForm4 (g x) (gradVec4 g ψ_i x) -
         covHessian4 g f_ε x (gradVec4 g ψ_i x) (gradVec4 g ψ_i x)) +
    4 * A_T * ((gradPair4 g f_ε ψ_i x) ^ 2 + (pderiv4 0 ψ_i x) ^ 2) at h1j
  linarith

/-- Real-scalar large-`lam` absorption step combining the summed wave and transport Carleman
inequalities in the presence of a linear `∂₀`-coupling term `K_p0 * S_ψ` (`0 ≤ K_p0`). -/
private lemma coupled_carleman_coupling_absorb_algebra4
    {c_grad A_T c_L C_sys M₀ μ₁ N_card K_p0 lam : ℝ}
    {S_ψ S_φ S_dψ JetSq R_cut_x BoxSum LSum P0Sum DivW DivT DivTot exp_f exp_rout : ℝ}
    (hc_grad : 0 < c_grad) (hA_T : 0 < A_T) (hc_L : 0 < c_L)
    (hM₀1 : 1 ≤ M₀) (hN_pos : 0 < N_card) (hKp0_nn : 0 ≤ K_p0)
    (hexp_f_pos : 0 < exp_f) (hRcut_nn : 0 ≤ R_cut_x)
    (hSψ_nn : 0 ≤ S_ψ) (hSφ_nn : 0 ≤ S_φ) (hSdψ_nn : 0 ≤ S_dψ)
    (hlam :
      let K_cpl : ℝ := (2 + 1 / c_L) * (8 * (C_sys ^ 2 + 1) * N_card ^ 2)
      1 + 2 * A_T + (2 * K_cpl + 1) / c_grad + (2 + K_cpl + M₀) / c_L +
        (4 * M₀ ^ 2 + 8 * μ₁ ^ 2 + 8 * K_cpl * M₀ ^ 2 + 2 * M₀ + K_cpl + K_p0 + 2) ≤ lam)
    (hjet_sq : exp_f * JetSq ≤
      4 * N_card * (S_ψ + S_φ + 2 * S_dψ + 8 * M₀ ^ 2 * lam ^ 2 * S_ψ + exp_f * R_cut_x))
    (hbox_u : BoxSum ≤ 2 * N_card * (C_sys ^ 2 + 1) * JetSq + 2 * R_cut_x)
    (hLv : LSum ≤ 2 * N_card * (C_sys ^ 2 + 1) * JetSq + 2 * R_cut_x)
    (hp0_η : P0Sum ≤ R_cut_x)
    (hRcut_exp : exp_f * R_cut_x ≤ M₀ * exp_rout)
    (hwave : c_grad * S_dψ + (7 * lam ^ 2 - (4 * M₀ ^ 2 + 8 * μ₁ ^ 2) * lam - 2 * M₀) * S_ψ ≤
      -DivW + (2 / lam) * exp_f * BoxSum + 16 * A_T * exp_f * P0Sum + K_p0 * S_ψ)
    (htrans : (c_L * lam - M₀) * S_φ ≤ -DivT + (1 / (lam * c_L)) * exp_f * LSum)
    (hdiv_add : DivW + DivT = DivTot) :
    let K_cpl : ℝ := (2 + 1 / c_L) * (8 * (C_sys ^ 2 + 1) * N_card ^ 2)
    let C_ann_raw : ℝ := (16 * A_T + K_cpl + 4 + 2 / c_L) * M₀
    S_ψ + S_φ ≤ -DivTot + C_ann_raw * exp_rout := by
  intro K_cpl C_ann_raw
  have hlam' :
      1 + 2 * A_T + (2 * K_cpl + 1) / c_grad + (2 + K_cpl + M₀) / c_L +
        (4 * M₀ ^ 2 + 8 * μ₁ ^ 2 + 8 * K_cpl * M₀ ^ 2 + 2 * M₀ + K_cpl + K_p0 + 2) ≤ lam := hlam
  have hK_nn : 0 ≤ K_cpl := by dsimp [K_cpl]; positivity
  have hlam_ge1 : 1 ≤ lam := by
    have : 0 ≤ 2 * A_T + (2 * K_cpl + 1) / c_grad + (2 + K_cpl + M₀) / c_L +
        (4 * M₀ ^ 2 + 8 * μ₁ ^ 2 + 8 * K_cpl * M₀ ^ 2 + 2 * M₀ + K_cpl + K_p0 + 2) := by
      positivity
    linarith
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam_ge1
  have hlam_nn : 0 ≤ lam := le_of_lt hlam_pos
  have hinv_lam_le1 : 1 / lam ≤ 1 := div_le_one_of_le₀ hlam_ge1 hlam_nn
  have hexp_f_nn : 0 ≤ exp_f := le_of_lt hexp_f_pos
  have hrhs_cpl :
      (2 / lam) * exp_f * BoxSum + (1 / (lam * c_L)) * exp_f * LSum + 16 * A_T * exp_f * P0Sum ≤
      (K_cpl / lam) * S_ψ + (K_cpl / lam) * S_φ + (2 * K_cpl / lam) * S_dψ +
      (8 * K_cpl * M₀ ^ 2 * lam) * S_ψ + C_ann_raw * exp_rout := by
    have hpre : (2 / lam + 1 / (lam * c_L)) = (2 + 1 / c_L) * (1 / lam) := by
      have hcL_ne : c_L ≠ 0 := ne_of_gt hc_L
      have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
      field_simp
    have h1 :
        (2 / lam) * exp_f * BoxSum + (1 / (lam * c_L)) * exp_f * LSum ≤
        ((2 + 1 / c_L) * (1 / lam)) * exp_f *
          (2 * N_card * (C_sys ^ 2 + 1) * JetSq + 2 * R_cut_x) := by
      have ha := mul_le_mul_of_nonneg_left hbox_u
        (mul_nonneg (by positivity : 0 ≤ 2 / lam) hexp_f_nn)
      have hb := mul_le_mul_of_nonneg_left hLv
        (mul_nonneg (by positivity : 0 ≤ 1 / (lam * c_L)) hexp_f_nn)
      calc (2 / lam) * exp_f * BoxSum + (1 / (lam * c_L)) * exp_f * LSum
          ≤ (2 / lam + 1 / (lam * c_L)) * exp_f *
              (2 * N_card * (C_sys ^ 2 + 1) * JetSq + 2 * R_cut_x) := by linarith
        _ = _ := by rw [hpre]
    have h2 :
        ((2 + 1 / c_L) * (1 / lam)) * exp_f *
          (2 * N_card * (C_sys ^ 2 + 1) * JetSq + 2 * R_cut_x) ≤
        (K_cpl / lam) * (S_ψ + S_φ + 2 * S_dψ + 8 * M₀ ^ 2 * lam ^ 2 * S_ψ + exp_f * R_cut_x) +
        (4 + 2 / c_L) * (exp_f * R_cut_x) := by
      have hjet_mul :
          ((2 + 1 / c_L) * (1 / lam)) * (2 * N_card * (C_sys ^ 2 + 1)) * (exp_f * JetSq) ≤
          (K_cpl / lam) *
            (S_ψ + S_φ + 2 * S_dψ + 8 * M₀ ^ 2 * lam ^ 2 * S_ψ + exp_f * R_cut_x) := by
        have hK_id : ((2 + 1 / c_L) * (1 / lam)) * (2 * N_card * (C_sys ^ 2 + 1)) * (4 * N_card) =
            K_cpl / lam := by dsimp [K_cpl]; ring
        have hm := mul_le_mul_of_nonneg_left hjet_sq
          (by positivity : 0 ≤ ((2 + 1 / c_L) * (1 / lam)) * (2 * N_card * (C_sys ^ 2 + 1)))
        calc ((2 + 1 / c_L) * (1 / lam)) * (2 * N_card * (C_sys ^ 2 + 1)) * (exp_f * JetSq)
            ≤ ((2 + 1 / c_L) * (1 / lam)) * (2 * N_card * (C_sys ^ 2 + 1)) *
              (4 * N_card *
                (S_ψ + S_φ + 2 * S_dψ + 8 * M₀ ^ 2 * lam ^ 2 * S_ψ + exp_f * R_cut_x)) := hm
          _ = (((2 + 1 / c_L) * (1 / lam)) * (2 * N_card * (C_sys ^ 2 + 1)) * (4 * N_card)) *
              (S_ψ + S_φ + 2 * S_dψ + 8 * M₀ ^ 2 * lam ^ 2 * S_ψ + exp_f * R_cut_x) := by ring
          _ = _ := by rw [hK_id]
      have hrcut_mul :
          ((2 + 1 / c_L) * (1 / lam)) * 2 * (exp_f * R_cut_x) ≤
            (4 + 2 / c_L) * (exp_f * R_cut_x) := by
        have h42_nn : 0 ≤ 4 + 2 / c_L := by positivity
        have hle : ((2 + 1 / c_L) * (1 / lam)) * 2 ≤ 4 + 2 / c_L := by
          calc ((2 + 1 / c_L) * (1 / lam)) * 2
              = (4 + 2 / c_L) * (1 / lam) := by ring
            _ ≤ (4 + 2 / c_L) * 1 := mul_le_mul_of_nonneg_left hinv_lam_le1 h42_nn
            _ = 4 + 2 / c_L := mul_one _
        exact mul_le_mul_of_nonneg_right hle (mul_nonneg hexp_f_nn hRcut_nn)
      have hdistr :
          ((2 + 1 / c_L) * (1 / lam)) * exp_f *
            (2 * N_card * (C_sys ^ 2 + 1) * JetSq + 2 * R_cut_x) =
          ((2 + 1 / c_L) * (1 / lam)) * (2 * N_card * (C_sys ^ 2 + 1)) * (exp_f * JetSq) +
          ((2 + 1 / c_L) * (1 / lam)) * 2 * (exp_f * R_cut_x) := by ring
      rw [hdistr]; linarith
    have hp0_mul : 16 * A_T * exp_f * P0Sum ≤ 16 * A_T * (exp_f * R_cut_x) := by
      have h16AT_nn : 0 ≤ 16 * A_T * exp_f := mul_nonneg (by positivity : 0 ≤ 16 * A_T) hexp_f_nn
      calc 16 * A_T * exp_f * P0Sum ≤ 16 * A_T * exp_f * R_cut_x :=
            mul_le_mul_of_nonneg_left hp0_η h16AT_nn
        _ = 16 * A_T * (exp_f * R_cut_x) := by ring
    have hK_over_lam : K_cpl / lam ≤ K_cpl := by
      calc K_cpl / lam = K_cpl * (1 / lam) := by ring
        _ ≤ K_cpl * 1 := mul_le_mul_of_nonneg_left hinv_lam_le1 hK_nn
        _ = K_cpl := mul_one _
    have hrcut_tot :
        (16 * A_T + K_cpl / lam + (4 + 2 / c_L)) * (exp_f * R_cut_x) ≤ C_ann_raw * exp_rout := by
      have hcoeff : 16 * A_T + K_cpl / lam + (4 + 2 / c_L) ≤ 16 * A_T + K_cpl + 4 + 2 / c_L := by
        linarith
      have htop_nn : 0 ≤ 16 * A_T + K_cpl + 4 + 2 / c_L := by positivity
      calc (16 * A_T + K_cpl / lam + (4 + 2 / c_L)) * (exp_f * R_cut_x)
          ≤ (16 * A_T + K_cpl + 4 + 2 / c_L) * (M₀ * exp_rout) :=
            mul_le_mul hcoeff hRcut_exp (mul_nonneg hexp_f_nn hRcut_nn) htop_nn
        _ = C_ann_raw * exp_rout := by dsimp [C_ann_raw]; ring
    have h8K : (K_cpl / lam) * (8 * M₀ ^ 2 * lam ^ 2 * S_ψ) =
        (8 * K_cpl * M₀ ^ 2 * lam) * S_ψ := by
      calc (K_cpl / lam) * (8 * M₀ ^ 2 * lam ^ 2 * S_ψ)
          = (8 * K_cpl * M₀ ^ 2 * S_ψ) * ((lam * lam) / lam) := by ring
        _ = (8 * K_cpl * M₀ ^ 2 * S_ψ) * lam := by
            rw [mul_div_cancel_right₀ lam (ne_of_gt hlam_pos)]
        _ = (8 * K_cpl * M₀ ^ 2 * lam) * S_ψ := by ring
    have hexpand_K :
        (K_cpl / lam) * (S_ψ + S_φ + 2 * S_dψ + 8 * M₀ ^ 2 * lam ^ 2 * S_ψ + exp_f * R_cut_x) =
        (K_cpl / lam) * S_ψ + (K_cpl / lam) * S_φ + (2 * K_cpl / lam) * S_dψ +
        (K_cpl / lam) * (8 * M₀ ^ 2 * lam ^ 2 * S_ψ) +
        (K_cpl / lam) * (exp_f * R_cut_x) := by ring
    rw [hexpand_K, h8K] at h2
    linarith
  have hdψ_absorb : (2 * K_cpl / lam) * S_dψ ≤ c_grad * S_dψ := by
    have h1 : (2 * K_cpl + 1) / c_grad ≤ lam := by
      have : 0 ≤ 1 + 2 * A_T + (2 + K_cpl + M₀) / c_L +
          (4 * M₀ ^ 2 + 8 * μ₁ ^ 2 + 8 * K_cpl * M₀ ^ 2 + 2 * M₀ + K_cpl + K_p0 + 2) := by
        positivity
      linarith
    have h2 : 2 * K_cpl ≤ c_grad * lam := by
      have := (div_le_iff₀ hc_grad).mp h1; linarith
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hlam_pos).mpr h2) hSdψ_nn
  have hφ_absorb : (1 + K_cpl / lam) * S_φ ≤ (c_L * lam - M₀) * S_φ := by
    have h1 : (2 + K_cpl + M₀) / c_L ≤ lam := by
      have : 0 ≤ 1 + 2 * A_T + (2 * K_cpl + 1) / c_grad +
          (4 * M₀ ^ 2 + 8 * μ₁ ^ 2 + 8 * K_cpl * M₀ ^ 2 + 2 * M₀ + K_cpl + K_p0 + 2) := by
        positivity
      linarith
    have h2 : 2 + K_cpl + M₀ ≤ c_L * lam := by
      have := (div_le_iff₀ hc_L).mp h1; linarith
    have hK_le : K_cpl / lam ≤ K_cpl := by
      calc K_cpl / lam = K_cpl * (1 / lam) := by ring
        _ ≤ K_cpl * 1 := mul_le_mul_of_nonneg_left hinv_lam_le1 hK_nn
        _ = K_cpl := mul_one _
    exact mul_le_mul_of_nonneg_right (by linarith) hSφ_nn
  have hψ_absorb :
      (1 + K_cpl / lam + 8 * K_cpl * M₀ ^ 2 * lam + K_p0) * S_ψ ≤
        (7 * lam ^ 2 - (4 * M₀ ^ 2 + 8 * μ₁ ^ 2) * lam - 2 * M₀) * S_ψ := by
    have h1 :
        4 * M₀ ^ 2 + 8 * μ₁ ^ 2 + 8 * K_cpl * M₀ ^ 2 + 2 * M₀ + K_cpl + K_p0 + 2 ≤ lam := by
      have : 0 ≤ 1 + 2 * A_T + (2 * K_cpl + 1) / c_grad + (2 + K_cpl + M₀) / c_L := by positivity
      linarith
    have hmul_lam :
        (4 * M₀ ^ 2 + 8 * μ₁ ^ 2 + 8 * K_cpl * M₀ ^ 2 + 2 * M₀ + K_cpl + K_p0 + 2) * lam ≤
          lam ^ 2 := by
      calc _ ≤ lam * lam := mul_le_mul_of_nonneg_right h1 hlam_nn
        _ = lam ^ 2 := (sq lam).symm
    have hK_le : K_cpl / lam ≤ K_cpl * lam := by
      calc K_cpl / lam = K_cpl * (1 / lam) := by ring
        _ ≤ K_cpl * 1 := mul_le_mul_of_nonneg_left hinv_lam_le1 hK_nn
        _ ≤ K_cpl * lam := mul_le_mul_of_nonneg_left hlam_ge1 hK_nn
    have hKp0_le : K_p0 ≤ K_p0 * lam := by
      calc K_p0 = K_p0 * 1 := (mul_one _).symm
        _ ≤ K_p0 * lam := mul_le_mul_of_nonneg_left hlam_ge1 hKp0_nn
    have h2M_le : 2 * M₀ ≤ 2 * M₀ * lam := by
      have : 0 ≤ 2 * M₀ := by linarith
      calc 2 * M₀ = (2 * M₀) * 1 := (mul_one _).symm
        _ ≤ (2 * M₀) * lam := mul_le_mul_of_nonneg_left hlam_ge1 this
    have h1_le_lam : 1 ≤ 2 * lam := by linarith
    have h7 : lam ^ 2 ≤ 7 * lam ^ 2 := by
      have : 0 ≤ lam ^ 2 := sq_nonneg lam; linarith
    have hcoeff :
        1 + K_cpl / lam + 8 * K_cpl * M₀ ^ 2 * lam + K_p0 ≤
          7 * lam ^ 2 - (4 * M₀ ^ 2 + 8 * μ₁ ^ 2) * lam - 2 * M₀ := by
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff hSψ_nn
  linarith

/-- Pointwise combined wave–transport Carleman inequality on `Q_ε = closedCube4 p₀ (2 * ε^{10})`
under a linear `∂₀`-coupling bound `|pderiv4 0 (G i) x| ≤ C_p0 * ∑ l : ιW, |G l x|`. -/
private lemma exists_pointwise_coupled_carleman_system_bound4
    {ιW ιT : Type*} [Fintype ιW] [Fintype ιT]
    {g : Sym2Field4} {U_ε : Set Vec4} (hg : IsSmoothLorentzianMetric4 g U_ε)
    {p₀ : Vec4} {ε μ₁ c_grad A_T c_L r_outer C_p0 : ℝ}
    (hε_pos : 0 < ε) (hc_grad : 0 < c_grad) (hA_T : 0 < A_T) (hc_L : 0 < c_L)
    (hC_p0 : 0 ≤ C_p0)
    (hQ_sub : closedCube4 p₀ (2 * ε ^ 10) ⊆ U_ε)
    {f f_ε η : Vec4 → ℝ} {L : VecField4}
    {G : ιW → Vec4 → ℝ} {H : ιT → Vec4 → ℝ}
    (hf_cont : ContinuousOn f U_ε)
    (hf_ε_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_ε U_ε)
    (hη_cd : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bounds : ∀ x : Vec4, 0 ≤ η x ∧ η x ≤ 1)
    (hη_deriv_zero : ∀ x : Vec4, euclidDistSq4 p₀ x < (1 / 2 : ℝ) * ε ^ 20 →
      (∀ α : Fin 4, pderiv4 α η x = 0) ∧
      (∀ α β : Fin 4, pderiv4 α (pderiv4 β η) x = 0))
    (hL_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x μ) U_ε)
    (hG_cd : ∀ i : ιW, ContDiffOn ℝ (⊤ : ℕ∞) (G i) U_ε)
    (hH_cd : ∀ j : ιT, ContDiffOn ℝ (⊤ : ℕ∞) (H j) U_ε)
    (hG_p0 : ∀ i : ιW, ∀ x ∈ U_ε,
      |pderiv4 0 (G i) x| ≤ C_p0 * ∑ l : ιW, |G l x|)
    (hGH_sub_zero : ∀ x ∈ U_ε, f x < f p₀ →
      (∀ i : ιW, G i x = 0) ∧ (∀ j : ιT, H j x = 0))
    (houter : ∀ x ∈ closedCube4 p₀ (2 * ε ^ 10),
      (1 / 2 : ℝ) * ε ^ 20 ≤ euclidDistSq4 p₀ x → f p₀ ≤ f x → r_outer ≤ f_ε x)
    (hzeroJet : ∀ x ∈ closedCube4 p₀ (2 * ε ^ 10),
      2 ≤ -μ₁ * gradNormSq4 g f_ε x -
        covHessian4 g f_ε x (gradVec4 g f_ε x) (gradVec4 g f_ε x) ∧
      8 * A_T * (pderiv4 0 f_ε x) ^ 2 ≤ 1)
    (honeJet : ∀ x ∈ closedCube4 p₀ (2 * ε ^ 10), ∀ ψ : Vec4 → ℝ,
      c_grad * (∑ β : Fin 4, (pderiv4 β ψ x) ^ 2) ≤
        4 * (μ₁ * quadForm4 (g x) (gradVec4 g ψ x) -
             covHessian4 g f_ε x (gradVec4 g ψ x) (gradVec4 g ψ x)) +
        4 * A_T * ((gradPair4 g f_ε ψ x) ^ 2 + (pderiv4 0 ψ x) ^ 2))
    (htransPos : ∀ x ∈ closedCube4 p₀ (2 * ε ^ 10), c_L ≤ dirDeriv4 f_ε x (L x))
    {C_sys : ℝ} (_hC_sys : 0 ≤ C_sys)
    (hsys_G : ∀ x ∈ closedCube4 p₀ (2 * ε ^ 10), ∀ i : ιW,
      |waveOp4 g (G i) x| ≤ C_sys *
        ((∑ l : ιW, |G l x|) +
         (∑ l : ιW, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) +
         (∑ m : ιT, |H m x|)))
    (hsys_H : ∀ x ∈ closedCube4 p₀ (2 * ε ^ 10), ∀ j : ιT,
      |dirDeriv4 (H j) x (L x)| ≤ C_sys *
        ((∑ l : ιW, |G l x|) +
         (∑ l : ιW, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) +
         (∑ m : ιT, |H m x|))) :
    let w : Vec4 → ℝ := fun y => μ₁ - (1 / 2 : ℝ) * waveOp4 g f_ε y
    let ψ : ℝ → ιW → Vec4 → ℝ :=
      fun lam i y => Real.exp (-lam * f_ε y) * (η y * G i y)
    let φ : ℝ → ιT → Vec4 → ℝ :=
      fun lam j y => Real.exp (-lam * f_ε y) * (η y * H j y)
    let V_tot : ℝ → VecField4 := fun lam y α =>
      (∑ i : ιW, 2 * carlemanWaveVec4 g f_ε w lam (ψ lam i) y α) +
      (∑ j : ιT, (φ lam j y) ^ 2 * L y α)
    ∃ (lam₀ C_ann : ℝ), 1 ≤ lam₀ ∧ 0 ≤ C_ann ∧
      ∀ ⦃lam : ℝ⦄, lam₀ ≤ lam →
      ∀ x ∈ closedCube4 p₀ (2 * ε ^ 10),
        Real.sqrt (-(g x).det) *
            ((∑ i : ιW, (ψ lam i x) ^ 2) +
             (∑ j : ιT, (φ lam j x) ^ 2)) ≤
          -(∑ α : Fin 4, pderiv4 α (fun y => Real.sqrt (-(g y).det) * V_tot lam y α) x) +
          C_ann * Real.exp (-2 * lam * r_outer) := by
  intro w ψ φ V_tot
  have hU_open : IsOpen U_ε := hg.open_domain
  have hdet_ne : ∀ x ∈ U_ε, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  let Q_ε : Set Vec4 := closedCube4 p₀ (2 * ε ^ 10)
  have h2ε_nn : 0 ≤ 2 * ε ^ 10 := by positivity
  have hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w U_ε :=
    contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_waveOp4 hg hf_ε_cd))
  have hbox_w_cd : ContDiffOn ℝ (⊤ : ℕ∞) (waveOp4 g w) U_ε :=
    contDiffOn_waveOp4 hg hw_cd
  have hdivL_cd : ContDiffOn ℝ (⊤ : ℕ∞) (covDivVec4 g L) U_ε :=
    ContDiffOn.sum fun α _ =>
      (contDiffOn_pderiv4_top α hU_open (hL_cd α)).add
        (ContDiffOn.sum fun τ _ =>
          (contDiffOn_christoffel4 hU_open hg.smooth hdet_ne α α τ).mul (hL_cd τ))
  let R_G : ιW → Vec4 → ℝ :=
    fun i y => 2 * gradPair4 g η (G i) y + waveOp4 g η y * G i y
  let R_H : ιT → Vec4 → ℝ :=
    fun j y => dirDeriv4 η y (L y) * H j y
  let R_cut : Vec4 → ℝ := fun y =>
    (∑ i : ιW, (R_G i y) ^ 2) +
    (∑ j : ιT, (R_H j y) ^ 2) +
    (∑ i : ιW, ∑ μ : Fin 4, (pderiv4 μ η y * G i y) ^ 2)
  have hRG_cd : ∀ i : ιW, ContDiffOn ℝ (⊤ : ℕ∞) (R_G i) U_ε := fun i => by
    have hpair : ContDiffOn ℝ (⊤ : ℕ∞) (gradPair4 g η (G i)) U_ε := by
      unfold gradPair4
      exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
        ((contDiffOn_inv_metric_entry4 hg α β).mul
          (contDiffOn_pderiv4_top α hU_open hη_cd.contDiffOn)).mul
          (contDiffOn_pderiv4_top β hU_open (hG_cd i))
    exact (contDiffOn_const.mul hpair).add
      ((contDiffOn_waveOp4 hg hη_cd.contDiffOn).mul (hG_cd i))
  have hRH_cd : ∀ j : ιT, ContDiffOn ℝ (⊤ : ℕ∞) (R_H j) U_ε := fun j =>
    (ContDiffOn.sum fun μ _ =>
      (hL_cd μ).mul (contDiffOn_pderiv4_top μ hU_open hη_cd.contDiffOn)).mul (hH_cd j)
  have hRcut_cd : ContDiffOn ℝ (⊤ : ℕ∞) R_cut U_ε :=
    ((ContDiffOn.sum fun i _ => (hRG_cd i).pow 2).add
     (ContDiffOn.sum fun j _ => (hRH_cd j).pow 2)).add
    (ContDiffOn.sum fun i _ => ContDiffOn.sum fun μ _ =>
      ((contDiffOn_pderiv4_top μ hU_open hη_cd.contDiffOn).mul (hG_cd i)).pow 2)
  let FamIdx := Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Fin 4
  let Fam : FamIdx → Vec4 → ℝ
    | Sum.inl () => w
    | Sum.inr (Sum.inl ()) => waveOp4 g w
    | Sum.inr (Sum.inr (Sum.inl ())) => covDivVec4 g L
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => fun x => Real.sqrt (-(g x).det)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) => R_cut
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr μ)))) => pderiv4 μ f_ε
  have hFam_cd : ∀ k : FamIdx, ContDiffOn ℝ (⊤ : ℕ∞) (Fam k) U_ε := by
    intro k; rcases k with ⟨⟩ | ⟨⟨⟩ | ⟨⟨⟩ | ⟨⟨⟩ | ⟨⟨⟩ | μ⟩⟩⟩⟩
    · exact hw_cd
    · exact hbox_w_cd
    · exact hdivL_cd
    · exact contDiffOn_sqrt_neg_det4 hg
    · exact hRcut_cd
    · exact contDiffOn_pderiv4_top μ hU_open hf_ε_cd
  obtain ⟨M₀, hM₀1, hFam_b, _⟩ :=
    exists_uniform_lipschitz_family_on_closedCube4 hU_open h2ε_nn hQ_sub Fam hFam_cd
  have hRcut_zero_outside : ∀ x ∈ Q_ε,
      ¬ ((1 / 2 : ℝ) * ε ^ 20 ≤ euclidDistSq4 p₀ x ∧ f p₀ ≤ f x) → R_cut x = 0 := by
    intro x hx hnot
    have hx_U : x ∈ U_ε := hQ_sub hx
    by_cases hdist : euclidDistSq4 p₀ x < (1 / 2 : ℝ) * ε ^ 20
    · obtain ⟨hp1, hp2⟩ := hη_deriv_zero x hdist
      have hgrad_η : ∀ i : ιW, gradPair4 g η (G i) x = 0 := fun i => by
        unfold gradPair4; simp [hp1]
      have hbox_η : waveOp4 g η x = 0 := by
        unfold waveOp4; simp [hp1, hp2]
      have hdir_η : dirDeriv4 η x (L x) = 0 := by
        unfold dirDeriv4; simp [hp1]
      dsimp only [R_cut, R_G, R_H]
      simp [hgrad_η, hbox_η, hdir_η, hp1]
    · have hfx_lt : f x < f p₀ := by
        have hd_ge : (1 / 2 : ℝ) * ε ^ 20 ≤ euclidDistSq4 p₀ x := le_of_not_gt hdist
        by_contra hfg
        exact hnot ⟨hd_ge, le_of_not_gt hfg⟩
      have hopen_sub : IsOpen {z ∈ U_ε | f z < f p₀} :=
        hf_cont.isOpen_inter_preimage hU_open isOpen_Iio
      have hx_sub : x ∈ {z ∈ U_ε | f z < f p₀} := ⟨hx_U, hfx_lt⟩
      have hG_z : ∀ i : ιW, G i x = 0 := fun i => (hGH_sub_zero x hx_U hfx_lt).1 i
      have hH_z : ∀ j : ιT, H j x = 0 := fun j => (hGH_sub_zero x hx_U hfx_lt).2 j
      have hpG_z : ∀ i : ιW, ∀ β : Fin 4, pderiv4 β (G i) x = 0 := fun i β => by
        have hev : G i =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [hopen_sub.mem_nhds hx_sub] with z hz
          exact (hGH_sub_zero z hz.1 hz.2).1 i
        rw [pderiv4_eq_of_eventuallyEq hev β, pderiv4_const]
      have hgrad_G : ∀ i : ιW, gradPair4 g η (G i) x = 0 := fun i => by
        unfold gradPair4; simp [hpG_z i]
      dsimp only [R_cut, R_G, R_H]
      simp [hgrad_G, hG_z, hH_z]
  have hRcut_nn : ∀ x : Vec4, 0 ≤ R_cut x := fun x => by
    dsimp only [R_cut]
    exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hRcut_exp_bound : ∀ {lam : ℝ}, 0 ≤ lam → ∀ x ∈ Q_ε,
      Real.exp (-2 * lam * f_ε x) * R_cut x ≤ M₀ * Real.exp (-2 * lam * r_outer) := by
    intro lam hlam x hx
    by_cases hann : (1 / 2 : ℝ) * ε ^ 20 ≤ euclidDistSq4 p₀ x ∧ f p₀ ≤ f x
    · have hrout : r_outer ≤ f_ε x := houter x hx hann.1 hann.2
      have hexp_le : Real.exp (-2 * lam * f_ε x) ≤ Real.exp (-2 * lam * r_outer) :=
        Real.exp_le_exp.mpr (by
          have : 2 * lam * r_outer ≤ 2 * lam * f_ε x :=
            mul_le_mul_of_nonneg_left hrout (by positivity)
          linarith)
      have hRb : R_cut x ≤ M₀ := (le_abs_self _).trans
        (hFam_b (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) x hx)
      calc Real.exp (-2 * lam * f_ε x) * R_cut x
          ≤ Real.exp (-2 * lam * r_outer) * M₀ :=
            mul_le_mul hexp_le hRb (hRcut_nn x) (le_of_lt (Real.exp_pos _))
        _ = M₀ * Real.exp (-2 * lam * r_outer) := by ring
    · rw [hRcut_zero_outside x hx hann, mul_zero]
      have : 0 ≤ M₀ := by linarith
      positivity
  let N_card : ℝ :=
    (Fintype.card ιW : ℝ) +
    (Fintype.card (ιW × Fin 4) : ℝ) +
    (Fintype.card ιT : ℝ) + 1
  have hN_pos : 0 < N_card := by dsimp [N_card]; positivity
  have hcardW_le_N : (Fintype.card ιW : ℝ) ≤ N_card := by
    have : 0 ≤ (Fintype.card (ιW × Fin 4) : ℝ) + (Fintype.card ιT : ℝ) + 1 := by positivity
    dsimp [N_card]; linarith
  have hcardW4_le_N : (Fintype.card (ιW × Fin 4) : ℝ) ≤ N_card := by
    have : 0 ≤ (Fintype.card ιW : ℝ) + (Fintype.card ιT : ℝ) + 1 := by positivity
    dsimp [N_card]; linarith
  have hcardT_le_N : (Fintype.card ιT : ℝ) ≤ N_card := by
    have : 0 ≤ (Fintype.card ιW : ℝ) + (Fintype.card (ιW × Fin 4) : ℝ) + 1 := by positivity
    dsimp [N_card]; linarith
  let K_cpl : ℝ := (2 + 1 / c_L) * (8 * (C_sys ^ 2 + 1) * N_card ^ 2)
  let K_p0 : ℝ := 16 * A_T * C_p0 ^ 2 * N_card ^ 2
  have hKp0_nn : 0 ≤ K_p0 := by dsimp [K_p0]; positivity
  let lam₀ : ℝ :=
    1 + 2 * A_T + (2 * K_cpl + 1) / c_grad + (2 + K_cpl + M₀) / c_L +
    (4 * M₀ ^ 2 + 8 * μ₁ ^ 2 + 8 * K_cpl * M₀ ^ 2 + 2 * M₀ + K_cpl + K_p0 + 2)
  have hlam₀1 : 1 ≤ lam₀ := by
    have : 0 ≤ 2 * A_T + (2 * K_cpl + 1) / c_grad + (2 + K_cpl + M₀) / c_L +
        (4 * M₀ ^ 2 + 8 * μ₁ ^ 2 + 8 * K_cpl * M₀ ^ 2 + 2 * M₀ + K_cpl + K_p0 + 2) := by
      positivity
    dsimp [lam₀]; linarith
  let C_ann_raw : ℝ := (16 * A_T + K_cpl + 4 + 2 / c_L) * M₀
  have hCann_raw_nn : 0 ≤ C_ann_raw := by
    have : 0 ≤ M₀ := by linarith
    dsimp [C_ann_raw]; positivity
  refine ⟨lam₀, M₀ * C_ann_raw, hlam₀1, by positivity, ?_⟩
  intro lam hlam x hx
  have hx_U : x ∈ U_ε := hQ_sub hx
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (hlam₀1.trans hlam)
  have hlam_nn : 0 ≤ lam := le_of_lt hlam_pos
  let u : ιW → Vec4 → ℝ := fun i y => η y * G i y
  let v : ιT → Vec4 → ℝ := fun j y => η y * H j y
  have hf_cd2 : ContDiffAt ℝ 2 f_ε x :=
    (hf_ε_cd.contDiffAt (hU_open.mem_nhds hx_U)).of_le (by simp)
  have hf_d1 : DifferentiableAt ℝ f_ε x := (hf_cd2.of_le one_le_two).differentiableAt one_ne_zero
  have hw_cd2 : ContDiffAt ℝ 2 w x :=
    (hw_cd.contDiffAt (hU_open.mem_nhds hx_U)).of_le (by simp)
  have hη_cd2 : ContDiffAt ℝ 2 η x := (hη_cd.contDiffAt).of_le (by simp)
  have hη_d1 : DifferentiableAt ℝ η x := (hη_cd2.of_le one_le_two).differentiableAt one_ne_zero
  have hL_d1 : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => L y α) x := fun α =>
    ((((hL_cd α).contDiffAt (hU_open.mem_nhds hx_U) : ContDiffAt ℝ (⊤ : ℕ∞) _ x).of_le
      (by simp) : ContDiffAt ℝ 2 _ x).of_le one_le_two).differentiableAt one_ne_zero
  have hψ_cd : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (ψ lam i) U_ε := fun i =>
    (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hf_ε_cd)).mul
      (hη_cd.contDiffOn.mul (hG_cd i))
  have hφ_cd : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (φ lam j) U_ε := fun j =>
    (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hf_ε_cd)).mul
      (hη_cd.contDiffOn.mul (hH_cd j))
  have hψ_cd2 : ∀ i, ContDiffAt ℝ 2 (ψ lam i) x := fun i =>
    ((hψ_cd i).contDiffAt (hU_open.mem_nhds hx_U)).of_le (by simp)
  have hφ_d1 : ∀ j, DifferentiableAt ℝ (φ lam j) x := fun j =>
    ((((hφ_cd j).contDiffAt (hU_open.mem_nhds hx_U) : ContDiffAt ℝ (⊤ : ℕ∞) _ x).of_le
      (by simp) : ContDiffAt ℝ 2 _ x).of_le one_le_two).differentiableAt one_ne_zero
  have hJw_d1 : ∀ i : ιW, ∀ α : Fin 4,
      DifferentiableAt ℝ (fun y => carlemanWaveVec4 g f_ε w lam (ψ lam i) y α) x := by
    intro i α
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => carlemanWaveVec4 g f_ε w lam (ψ lam i) y α) U_ε := by
      unfold carlemanWaveVec4 gradPair4 gradNormSq4 gradVec4
      have hgi := fun a b => contDiffOn_inv_metric_entry4 hg a b
      have hpf := fun a => contDiffOn_pderiv4_top a hU_open hf_ε_cd
      have hpw := fun a => contDiffOn_pderiv4_top a hU_open hw_cd
      have hpψ := fun a => contDiffOn_pderiv4_top a hU_open (hψ_cd i)
      have hpair_fψ : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => ∑ a : Fin 4, ∑ b : Fin 4, (g y)⁻¹ a b * pderiv4 a f_ε y * pderiv4 b (ψ lam i) y) U_ε :=
        ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ((hgi a b).mul (hpf a)).mul (hpψ b)
      have hnsq_ψ : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => ∑ a : Fin 4, ∑ b : Fin 4, (g y)⁻¹ a b * pderiv4 a (ψ lam i) y * pderiv4 b (ψ lam i) y) U_ε :=
        ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ((hgi a b).mul (hpψ a)).mul (hpψ b)
      have hnsq_f : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun y => ∑ a : Fin 4, ∑ b : Fin 4, (g y)⁻¹ a b * pderiv4 a f_ε y * pderiv4 b f_ε y) U_ε :=
        ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ((hgi a b).mul (hpf a)).mul (hpf b)
      have hgv_ψ : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ b : Fin 4, (g y)⁻¹ α b * pderiv4 b (ψ lam i) y) U_ε :=
        ContDiffOn.sum fun b _ => (hgi α b).mul (hpψ b)
      have hgv_f : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ b : Fin 4, (g y)⁻¹ α b * pderiv4 b f_ε y) U_ε :=
        ContDiffOn.sum fun b _ => (hgi α b).mul (hpf b)
      have hgv_w : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ b : Fin 4, (g y)⁻¹ α b * pderiv4 b w y) U_ε :=
        ContDiffOn.sum fun b _ => (hgi α b).mul (hpw b)
      exact (((((contDiffOn_const.mul hpair_fψ).mul hgv_ψ).sub (hnsq_ψ.mul hgv_f)).sub
        (((contDiffOn_const.mul hw_cd).mul (hψ_cd i)).mul hgv_ψ)).add
        (((hψ_cd i).pow 2).mul hgv_w)).add
        (((contDiffOn_const.mul ((hψ_cd i).pow 2)).mul hnsq_f).mul hgv_f)
    exact (((hcd.contDiffAt (hU_open.mem_nhds hx_U)).of_le
      (by simp) : ContDiffAt ℝ 2 _ x).of_le one_le_two).differentiableAt one_ne_zero
  have hw_b : |w x| ≤ M₀ := hFam_b (Sum.inl ()) x hx
  have hboxw_b : |waveOp4 g w x| ≤ M₀ := hFam_b (Sum.inr (Sum.inl ())) x hx
  have hdivL_b : |covDivVec4 g L x| ≤ M₀ := hFam_b (Sum.inr (Sum.inr (Sum.inl ()))) x hx
  have hvol_b : Real.sqrt (-(g x).det) ≤ M₀ :=
    (le_abs_self _).trans (hFam_b (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))) x hx)
  have hpf_b : ∀ μ : Fin 4, |pderiv4 μ f_ε x| ≤ M₀ :=
    fun μ => hFam_b (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr μ))))) x hx
  have h2AT_le_lam : 2 * A_T ≤ lam := by
    have : 0 ≤ 1 + (2 * K_cpl + 1) / c_grad + (2 + K_cpl + M₀) / c_L +
        (4 * M₀ ^ 2 + 8 * μ₁ ^ 2 + 8 * K_cpl * M₀ ^ 2 + 2 * M₀ + K_cpl + K_p0 + 2) := by
      positivity
    dsimp [lam₀] at hlam; linarith
  let D_x : ℝ := C_p0 * ∑ l : ιW, |G l x|
  have hD_nn : 0 ≤ D_x := mul_nonneg hC_p0 (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hwave_each : ∀ i : ιW,
      c_grad * (∑ β : Fin 4, (pderiv4 β (ψ lam i) x) ^ 2) +
        (7 * lam ^ 2 - (4 * M₀ ^ 2 + 8 * μ₁ ^ 2) * lam - 2 * M₀) * (ψ lam i x) ^ 2 ≤
      -covDivVec4 g (fun y α => 2 * carlemanWaveVec4 g f_ε w lam (ψ lam i) y α) x +
      (2 / lam) * Real.exp (-2 * lam * f_ε x) * (waveOp4 g (u i) x) ^ 2 +
      16 * A_T * Real.exp (-2 * lam * f_ε x) * (pderiv4 0 η x * G i x) ^ 2 +
      16 * A_T * Real.exp (-2 * lam * f_ε x) * (η x * D_x) ^ 2 := fun i =>
    pointwise_coupled_wave_carleman_step_at4 hg hx_U hA_T hlam_pos h2AT_le_lam
      hD_nn (hη_bounds x).1 (fun _ => rfl)
      hf_cd2 hw_cd2 hη_d1
      (((((hG_cd i).contDiffAt (hU_open.mem_nhds hx_U)).of_le
        (by simp) : ContDiffAt ℝ 2 _ x).of_le one_le_two).differentiableAt one_ne_zero)
      (hG_p0 i x hx_U) hw_b hboxw_b (hzeroJet x hx) (honeJet x hx (ψ lam i))
      (hψ_cd2 i) (hJw_d1 i)
  have htrans_each : ∀ j : ιT,
      (c_L * lam - M₀) * (φ lam j x) ^ 2 ≤
        -covDivVec4 g (fun y α => (φ lam j y) ^ 2 * L y α) x +
        (1 / (lam * c_L)) * Real.exp (-2 * lam * f_ε x) * (dirDeriv4 (v j) x (L x)) ^ 2 := fun j =>
    pointwise_transport_carleman_step_at4 hc_L hlam_pos hL_d1 hf_d1 (hφ_d1 j)
      hdivL_b (htransPos x hx)
  let S_ψ : ℝ := ∑ l : ιW, (ψ lam l x) ^ 2
  let S_φ : ℝ := ∑ m : ιT, (φ lam m x) ^ 2
  let S_dψ : ℝ := ∑ l : ιW, ∑ μ : Fin 4, (pderiv4 μ (ψ lam l) x) ^ 2
  have hSψ_nn : 0 ≤ S_ψ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSφ_nn : 0 ≤ S_φ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSdψ_nn : 0 ≤ S_dψ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp2_eq : (Real.exp (-lam * f_ε x)) ^ 2 = Real.exp (-2 * lam * f_ε x) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hdu_sq_sum :
      Real.exp (-2 * lam * f_ε x) * (∑ l : ιW, ∑ μ : Fin 4, (pderiv4 μ (u l) x) ^ 2) ≤
        2 * S_dψ + 8 * M₀ ^ 2 * lam ^ 2 * S_ψ := by
    have ht : ∀ l : ιW, ∀ μ : Fin 4,
        Real.exp (-2 * lam * f_ε x) * (pderiv4 μ (u l) x) ^ 2 ≤
          2 * (pderiv4 μ (ψ lam l) x) ^ 2 + 2 * M₀ ^ 2 * lam ^ 2 * (ψ lam l x) ^ 2 := by
      intro l μ
      have hdG : DifferentiableAt ℝ (G l) x :=
        ((((hG_cd l).contDiffAt (hU_open.mem_nhds hx_U)).of_le
          (by simp) : ContDiffAt ℝ 2 _ x).of_le one_le_two).differentiableAt one_ne_zero
      have hp := pderiv4_exp_neg_mul4 lam hf_d1 (hη_d1.mul hdG) μ
      change pderiv4 μ (ψ lam l) x =
        -lam * pderiv4 μ f_ε x * ψ lam l x + Real.exp (-lam * f_ε x) * pderiv4 μ (u l) x at hp
      have hexp_du : Real.exp (-lam * f_ε x) * pderiv4 μ (u l) x =
          pderiv4 μ (ψ lam l) x + lam * pderiv4 μ f_ε x * ψ lam l x := by linarith
      have hsq := sq_add2_le (pderiv4 μ (ψ lam l) x) (lam * pderiv4 μ f_ε x * ψ lam l x)
      rw [← hexp_du] at hsq
      have hlhs : (Real.exp (-lam * f_ε x) * pderiv4 μ (u l) x) ^ 2 =
          Real.exp (-2 * lam * f_ε x) * (pderiv4 μ (u l) x) ^ 2 := by
        rw [mul_pow, hexp2_eq]
      have hpf2 : (pderiv4 μ f_ε x) ^ 2 ≤ M₀ ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hpf_b μ) 2; simpa [sq_abs] using this
      have hrhs : 2 * (lam * pderiv4 μ f_ε x * ψ lam l x) ^ 2 ≤
          2 * M₀ ^ 2 * lam ^ 2 * (ψ lam l x) ^ 2 := by
        calc 2 * (lam * pderiv4 μ f_ε x * ψ lam l x) ^ 2
            = (2 * lam ^ 2 * (ψ lam l x) ^ 2) * (pderiv4 μ f_ε x) ^ 2 := by ring
          _ ≤ (2 * lam ^ 2 * (ψ lam l x) ^ 2) * M₀ ^ 2 :=
              mul_le_mul_of_nonneg_left hpf2 (by positivity)
          _ = 2 * M₀ ^ 2 * lam ^ 2 * (ψ lam l x) ^ 2 := by ring
      linarith
    rw [Finset.mul_sum]
    calc (∑ l : ιW, Real.exp (-2 * lam * f_ε x) * ∑ μ : Fin 4, (pderiv4 μ (u l) x) ^ 2)
        = ∑ l : ιW, ∑ μ : Fin 4, Real.exp (-2 * lam * f_ε x) * (pderiv4 μ (u l) x) ^ 2 :=
          Finset.sum_congr rfl fun l _ => Finset.mul_sum _ _ _
      _ ≤ ∑ l : ιW, ∑ μ : Fin 4,
            (2 * (pderiv4 μ (ψ lam l) x) ^ 2 + 2 * M₀ ^ 2 * lam ^ 2 * (ψ lam l x) ^ 2) :=
          Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun μ _ => ht l μ
      _ = 2 * S_dψ + 8 * M₀ ^ 2 * lam ^ 2 * S_ψ := by
          dsimp [S_dψ, S_ψ]
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          have h4 : ∀ l : ιW, (∑ _μ : Fin 4, (ψ lam l x) ^ 2) = 4 * (ψ lam l x) ^ 2 :=
            fun _ => by simp
          simp_rw [h4, ← Finset.mul_sum]; ring
  have hjet_sq_bound :
      Real.exp (-2 * lam * f_ε x) *
        (η x * ((∑ l : ιW, |G l x|) +
                (∑ l : ιW, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) +
                (∑ m : ιT, |H m x|))) ^ 2 ≤
      4 * N_card * (S_ψ + S_φ + 2 * S_dψ + 8 * M₀ ^ 2 * lam ^ 2 * S_ψ +
        Real.exp (-2 * lam * f_ε x) * R_cut x) := by
    have hη_nn : 0 ≤ η x := (hη_bounds x).1
    have hη_abs : |η x| = η x := abs_of_nonneg hη_nn
    have h1 : η x * (∑ l : ιW, |G l x|) = ∑ l : ιW, |u l x| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      dsimp [u]; rw [abs_mul, hη_abs]
    have h3 : η x * (∑ m : ιT, |H m x|) = ∑ m : ιT, |v m x| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [v]; rw [abs_mul, hη_abs]
    have h2 : η x * (∑ l : ιW, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) ≤
        (∑ p : ιW × Fin 4, |pderiv4 p.2 (u p.1) x|) +
        (∑ p : ιW × Fin 4, |pderiv4 p.2 η x * G p.1 x|) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun μ _ => ?_
      have hdG : DifferentiableAt ℝ (G l) x :=
        ((((hG_cd l).contDiffAt (hU_open.mem_nhds hx_U)).of_le
          (by simp) : ContDiffAt ℝ 2 _ x).of_le one_le_two).differentiableAt one_ne_zero
      have hpu : η x * pderiv4 μ (G l) x = pderiv4 μ (u l) x - pderiv4 μ η x * G l x := by
        dsimp [u]; rw [pderiv4_mul hη_d1 hdG μ]; ring
      calc η x * |pderiv4 μ (G l) x|
          = |η x * pderiv4 μ (G l) x| := by rw [abs_mul, hη_abs]
        _ = |pderiv4 μ (u l) x - pderiv4 μ η x * G l x| := by rw [hpu]
        _ ≤ |pderiv4 μ (u l) x| + |pderiv4 μ η x * G l x| := abs_sub _ _
    have hlin_nn : 0 ≤ η x * ((∑ l : ιW, |G l x|) +
        (∑ l : ιW, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) +
        (∑ m : ιT, |H m x|)) :=
      mul_nonneg hη_nn (add_nonneg (add_nonneg
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
        (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    have hlin_le :
        η x * ((∑ l : ιW, |G l x|) +
               (∑ l : ιW, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) +
               (∑ m : ιT, |H m x|)) ≤
        (∑ l : ιW, |u l x|) +
        (∑ p : ιW × Fin 4, |pderiv4 p.2 (u p.1) x|) +
        (∑ m : ιT, |v m x|) +
        (∑ p : ιW × Fin 4, |pderiv4 p.2 η x * G p.1 x|) := by
      have hdistr : η x * ((∑ l, |G l x|) + (∑ l, ∑ μ, |pderiv4 μ (G l) x|) + (∑ m, |H m x|)) =
          η x * (∑ l, |G l x|) + η x * (∑ l, ∑ μ, |pderiv4 μ (G l) x|) + η x * (∑ m, |H m x|) := by
        ring
      rw [hdistr, h1, h3]; linarith
    have hsq_4 := (pow_le_pow_left₀ hlin_nn hlin_le 2).trans (sq_add4_le _ _ _ _)
    have hcs1 : (∑ l : ιW, |u l x|) ^ 2 ≤ N_card * ∑ l : ιW, (u l x) ^ 2 :=
      (sq_sum_abs_le_card_mul_sum_sq _).trans
        (mul_le_mul_of_nonneg_right hcardW_le_N
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hcs2 : (∑ p : ιW × Fin 4, |pderiv4 p.2 (u p.1) x|) ^ 2 ≤
        N_card * ∑ l : ιW, ∑ μ : Fin 4, (pderiv4 μ (u l) x) ^ 2 := by
      have h1' := sq_sum_abs_le_card_mul_sum_sq (fun p : ιW × Fin 4 => pderiv4 p.2 (u p.1) x)
      have h2' := h1'.trans
        (mul_le_mul_of_nonneg_right hcardW4_le_N (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      simpa only [Fintype.sum_prod_type] using h2'
    have hcs3 : (∑ m : ιT, |v m x|) ^ 2 ≤ N_card * ∑ m : ιT, (v m x) ^ 2 :=
      (sq_sum_abs_le_card_mul_sum_sq _).trans
        (mul_le_mul_of_nonneg_right hcardT_le_N
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hcs4 : (∑ p : ιW × Fin 4, |pderiv4 p.2 η x * G p.1 x|) ^ 2 ≤ N_card * R_cut x := by
      have h1' := sq_sum_abs_le_card_mul_sum_sq (fun p : ιW × Fin 4 => pderiv4 p.2 η x * G p.1 x)
      have hsum_eq : (∑ p : ιW × Fin 4, (pderiv4 p.2 η x * G p.1 x) ^ 2) =
          ∑ l : ιW, ∑ μ : Fin 4, (pderiv4 μ η x * G l x) ^ 2 := Fintype.sum_prod_type _
      have hsub_R : (∑ p : ιW × Fin 4, (pderiv4 p.2 η x * G p.1 x) ^ 2) ≤ R_cut x := by
        rw [hsum_eq]; dsimp [R_cut]
        have : 0 ≤ (∑ i : ιW, (R_G i x) ^ 2) + (∑ j : ιT, (R_H j x) ^ 2) :=
          add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        linarith
      exact h1'.trans (mul_le_mul hcardW4_le_N hsub_R
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt hN_pos))
    have hexp_u : Real.exp (-2 * lam * f_ε x) * (∑ l : ιW, (u l x) ^ 2) = S_ψ := by
      dsimp [S_ψ, ψ]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
      dsimp [u]; rw [← hexp2_eq]; ring
    have hexp_v : Real.exp (-2 * lam * f_ε x) * (∑ m : ιT, (v m x) ^ 2) = S_φ := by
      dsimp [S_φ, φ]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [v]; rw [← hexp2_eq]; ring
    have hcomb_sq :
        (η x * ((∑ l : ιW, |G l x|) +
                (∑ l : ιW, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) +
                (∑ m : ιT, |H m x|))) ^ 2 ≤
        4 * N_card * ((∑ l : ιW, (u l x) ^ 2) +
          (∑ l : ιW, ∑ μ : Fin 4, (pderiv4 μ (u l) x) ^ 2) +
          (∑ m : ιT, (v m x) ^ 2) + R_cut x) := by linarith
    have hmul_exp :=
      mul_le_mul_of_nonneg_left hcomb_sq (le_of_lt (Real.exp_pos (-2 * lam * f_ε x)))
    have hrhs_exp :
        Real.exp (-2 * lam * f_ε x) *
          (4 * N_card * ((∑ l : ιW, (u l x) ^ 2) +
            (∑ l : ιW, ∑ μ : Fin 4, (pderiv4 μ (u l) x) ^ 2) +
            (∑ m : ιT, (v m x) ^ 2) + R_cut x)) =
        4 * N_card * (Real.exp (-2 * lam * f_ε x) * (∑ l : ιW, (u l x) ^ 2) +
          Real.exp (-2 * lam * f_ε x) * (∑ l : ιW, ∑ μ : Fin 4, (pderiv4 μ (u l) x) ^ 2) +
          Real.exp (-2 * lam * f_ε x) * (∑ m : ιT, (v m x) ^ 2) +
          Real.exp (-2 * lam * f_ε x) * R_cut x) := by ring
    rw [hrhs_exp, hexp_u, hexp_v] at hmul_exp
    have h4N_nn : 0 ≤ 4 * N_card := by positivity
    exact hmul_exp.trans (mul_le_mul_of_nonneg_left (by linarith) h4N_nn)
  let JetSq : ℝ :=
    (η x * ((∑ l : ιW, |G l x|) +
            (∑ l : ιW, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) +
            (∑ m : ιT, |H m x|))) ^ 2
  have hJetSq_nn : 0 ≤ JetSq := sq_nonneg _
  have hbox_u_sum :
      (∑ i : ιW, (waveOp4 g (u i) x) ^ 2) ≤
        2 * N_card * (C_sys ^ 2 + 1) * JetSq + 2 * R_cut x := by
    have ht : ∀ i : ιW,
        (waveOp4 g (u i) x) ^ 2 ≤ 2 * (C_sys ^ 2 + 1) * JetSq + 2 * (R_G i x) ^ 2 := fun i => by
      have hG_cd2 : ContDiffAt ℝ 2 (G i) x :=
        ((hG_cd i).contDiffAt (hU_open.mem_nhds hx_U)).of_le (by simp)
      have hw_mul : waveOp4 g (u i) x = η x * waveOp4 g (G i) x + R_G i x :=
        waveOp4_mul4 hg hx_U hη_cd2 hG_cd2
      rw [hw_mul]
      have h2 := sq_add2_le (η x * waveOp4 g (G i) x) (R_G i x)
      have hη_nn : 0 ≤ η x := (hη_bounds x).1
      have ha : |η x * waveOp4 g (G i) x| ≤ C_sys *
          (η x * ((∑ l, |G l x|) + (∑ l, ∑ μ, |pderiv4 μ (G l) x|) + (∑ m, |H m x|))) := by
        rw [abs_mul, abs_of_nonneg hη_nn]
        calc η x * |waveOp4 g (G i) x|
            ≤ η x * (C_sys * _) := mul_le_mul_of_nonneg_left (hsys_G x hx i) hη_nn
          _ = _ := by ring
      have hsq_a : (η x * waveOp4 g (G i) x) ^ 2 ≤ (C_sys ^ 2 + 1) * JetSq := by
        have hp := pow_le_pow_left₀ (abs_nonneg _) ha 2
        rw [sq_abs, mul_pow C_sys] at hp
        change (η x * waveOp4 g (G i) x) ^ 2 ≤ C_sys ^ 2 * JetSq at hp
        exact hp.trans (mul_le_mul_of_nonneg_right (by linarith) hJetSq_nn)
      linarith
    have h2cs_nn : 0 ≤ 2 * (C_sys ^ 2 + 1) * JetSq :=
      mul_nonneg (by positivity : 0 ≤ 2 * (C_sys ^ 2 + 1)) hJetSq_nn
    calc (∑ i : ιW, (waveOp4 g (u i) x) ^ 2)
        ≤ ∑ i : ιW, (2 * (C_sys ^ 2 + 1) * JetSq + 2 * (R_G i x) ^ 2) :=
          Finset.sum_le_sum fun i _ => ht i
      _ = (Fintype.card ιW : ℝ) * (2 * (C_sys ^ 2 + 1) * JetSq) +
          2 * ∑ i : ιW, (R_G i x) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.mul_sum Finset.univ (fun i : ιW => (R_G i x) ^ 2) 2]
      _ ≤ 2 * N_card * (C_sys ^ 2 + 1) * JetSq + 2 * R_cut x := by
          have h1 : (Fintype.card ιW : ℝ) * (2 * (C_sys ^ 2 + 1) * JetSq) ≤
              N_card * (2 * (C_sys ^ 2 + 1) * JetSq) :=
            mul_le_mul_of_nonneg_right hcardW_le_N h2cs_nn
          have h2 : (∑ i : ιW, (R_G i x) ^ 2) ≤ R_cut x := by
            dsimp [R_cut]
            have : 0 ≤ (∑ j : ιT, (R_H j x) ^ 2) +
                (∑ i : ιW, ∑ μ : Fin 4, (pderiv4 μ η x * G i x) ^ 2) :=
              add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            linarith
          linarith
  have hLv_sum :
      (∑ j : ιT, (dirDeriv4 (v j) x (L x)) ^ 2) ≤
        2 * N_card * (C_sys ^ 2 + 1) * JetSq + 2 * R_cut x := by
    have ht : ∀ j : ιT,
        (dirDeriv4 (v j) x (L x)) ^ 2 ≤ 2 * (C_sys ^ 2 + 1) * JetSq + 2 * (R_H j x) ^ 2 :=
      fun j => by
        have hdH : DifferentiableAt ℝ (H j) x :=
          ((((hH_cd j).contDiffAt (hU_open.mem_nhds hx_U)).of_le
            (by simp) : ContDiffAt ℝ 2 _ x).of_le one_le_two).differentiableAt one_ne_zero
        have hd_mul : dirDeriv4 (v j) x (L x) = η x * dirDeriv4 (H j) x (L x) + R_H j x :=
          dirDeriv4_mul4 hη_d1 hdH (L x)
        rw [hd_mul]
        have h2 := sq_add2_le (η x * dirDeriv4 (H j) x (L x)) (R_H j x)
        have hη_nn : 0 ≤ η x := (hη_bounds x).1
        have ha : |η x * dirDeriv4 (H j) x (L x)| ≤ C_sys *
            (η x * ((∑ l, |G l x|) + (∑ l, ∑ μ, |pderiv4 μ (G l) x|) + (∑ m, |H m x|))) := by
          rw [abs_mul, abs_of_nonneg hη_nn]
          calc η x * |dirDeriv4 (H j) x (L x)|
              ≤ η x * (C_sys * _) := mul_le_mul_of_nonneg_left (hsys_H x hx j) hη_nn
            _ = _ := by ring
        have hsq_a : (η x * dirDeriv4 (H j) x (L x)) ^ 2 ≤ (C_sys ^ 2 + 1) * JetSq := by
          have hp := pow_le_pow_left₀ (abs_nonneg _) ha 2
          rw [sq_abs, mul_pow C_sys] at hp
          change (η x * dirDeriv4 (H j) x (L x)) ^ 2 ≤ C_sys ^ 2 * JetSq at hp
          exact hp.trans (mul_le_mul_of_nonneg_right (by linarith) hJetSq_nn)
        linarith
    have h2cs_nn : 0 ≤ 2 * (C_sys ^ 2 + 1) * JetSq :=
      mul_nonneg (by positivity : 0 ≤ 2 * (C_sys ^ 2 + 1)) hJetSq_nn
    calc (∑ j : ιT, (dirDeriv4 (v j) x (L x)) ^ 2)
        ≤ ∑ j : ιT, (2 * (C_sys ^ 2 + 1) * JetSq + 2 * (R_H j x) ^ 2) :=
          Finset.sum_le_sum fun j _ => ht j
      _ = (Fintype.card ιT : ℝ) * (2 * (C_sys ^ 2 + 1) * JetSq) +
          2 * ∑ j : ιT, (R_H j x) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.mul_sum Finset.univ (fun j : ιT => (R_H j x) ^ 2) 2]
      _ ≤ 2 * N_card * (C_sys ^ 2 + 1) * JetSq + 2 * R_cut x := by
          have h1 : (Fintype.card ιT : ℝ) * (2 * (C_sys ^ 2 + 1) * JetSq) ≤
              N_card * (2 * (C_sys ^ 2 + 1) * JetSq) :=
            mul_le_mul_of_nonneg_right hcardT_le_N h2cs_nn
          have h2 : (∑ j : ιT, (R_H j x) ^ 2) ≤ R_cut x := by
            dsimp [R_cut]
            have : 0 ≤ (∑ i : ιW, (R_G i x) ^ 2) +
                (∑ i : ιW, ∑ μ : Fin 4, (pderiv4 μ η x * G i x) ^ 2) :=
              add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            linarith
          linarith
  -- Bound the summed `∂₀ G` coupling term `∑_i 16 * A_T * exp(-2 lam f_ε) * (η * D_x)² ≤ K_p0 * S_ψ`
  have hp0_G_sum :
      (∑ _i : ιW, 16 * A_T * Real.exp (-2 * lam * f_ε x) * (η x * D_x) ^ 2) ≤ K_p0 * S_ψ := by
    have hη_nn : 0 ≤ η x := (hη_bounds x).1
    have hD_psi : Real.exp (-lam * f_ε x) * (η x * D_x) =
        C_p0 * ∑ l : ιW, |ψ lam l x| := by
      dsimp [D_x, ψ]
      have hexp_pos : 0 ≤ Real.exp (-lam * f_ε x) := le_of_lt (Real.exp_pos _)
      calc Real.exp (-lam * f_ε x) * (η x * (C_p0 * ∑ l : ιW, |G l x|))
          = C_p0 * ((Real.exp (-lam * f_ε x) * η x) * ∑ l : ιW, |G l x|) := by ring
        _ = C_p0 * ∑ l : ιW, (Real.exp (-lam * f_ε x) * η x) * |G l x| := by
            rw [Finset.mul_sum]
        _ = C_p0 * ∑ l : ιW, |Real.exp (-lam * f_ε x) * (η x * G l x)| := by
            congr 1; refine Finset.sum_congr rfl fun l _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hexp_pos, abs_of_nonneg hη_nn, mul_assoc]
    have hsingle : Real.exp (-2 * lam * f_ε x) * (η x * D_x) ^ 2 ≤ C_p0 ^ 2 * N_card * S_ψ := by
      have h1 : Real.exp (-2 * lam * f_ε x) * (η x * D_x) ^ 2 =
          (Real.exp (-lam * f_ε x) * (η x * D_x)) ^ 2 := by
        calc Real.exp (-2 * lam * f_ε x) * (η x * D_x) ^ 2
            = (Real.exp (-lam * f_ε x)) ^ 2 * (η x * D_x) ^ 2 := by rw [hexp2_eq]
          _ = (Real.exp (-lam * f_ε x) * (η x * D_x)) ^ 2 := (mul_pow _ _ 2).symm
      rw [h1, hD_psi, mul_pow]
      have hcs : (∑ l : ιW, |ψ lam l x|) ^ 2 ≤ N_card * S_ψ := by
        have h0 := sq_sum_abs_le_card_mul_sum_sq (fun l : ιW => ψ lam l x)
        exact h0.trans (mul_le_mul_of_nonneg_right hcardW_le_N hSψ_nn)
      calc C_p0 ^ 2 * (∑ l : ιW, |ψ lam l x|) ^ 2
          ≤ C_p0 ^ 2 * (N_card * S_ψ) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg C_p0)
        _ = C_p0 ^ 2 * N_card * S_ψ := by ring
    calc (∑ _i : ιW, 16 * A_T * Real.exp (-2 * lam * f_ε x) * (η x * D_x) ^ 2)
        = (Fintype.card ιW : ℝ) *
            (16 * A_T * (Real.exp (-2 * lam * f_ε x) * (η x * D_x) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ N_card * (16 * A_T * (C_p0 ^ 2 * N_card * S_ψ)) :=
          mul_le_mul hcardW_le_N
            (mul_le_mul_of_nonneg_left hsingle (by positivity : 0 ≤ 16 * A_T))
            (by positivity) (le_of_lt hN_pos)
      _ = K_p0 * S_ψ := by dsimp [K_p0]; ring
  have hwave_sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hwave_each i)
  have htrans_sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => htrans_each j)
  have hp0_η_sum : (∑ i : ιW, (pderiv4 0 η x * G i x) ^ 2) ≤ R_cut x := by
    have h1 : (∑ i : ιW, (pderiv4 0 η x * G i x) ^ 2) ≤
        ∑ i : ιW, ∑ μ : Fin 4, (pderiv4 μ η x * G i x) ^ 2 :=
      Finset.sum_le_sum fun i _ =>
        Finset.single_le_sum (f := fun μ : Fin 4 => (pderiv4 μ η x * G i x) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 4))
    dsimp [R_cut]
    have : 0 ≤ (∑ i : ιW, (R_G i x) ^ 2) + (∑ j : ιT, (R_H j x) ^ 2) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  have hVtot_div :
      (∑ i : ιW, covDivVec4 g (fun y α => 2 * carlemanWaveVec4 g f_ε w lam (ψ lam i) y α) x) +
      (∑ j : ιT, covDivVec4 g (fun y α => (φ lam j y) ^ 2 * L y α) x) =
      covDivVec4 g (V_tot lam) x := by
    have hd1 : ∀ i ∈ (Finset.univ : Finset ιW), ∀ α : Fin 4,
        DifferentiableAt ℝ (fun y => 2 * carlemanWaveVec4 g f_ε w lam (ψ lam i) y α) x :=
      fun i _ α => (hJw_d1 i α).const_mul 2
    have hd2 : ∀ j ∈ (Finset.univ : Finset ιT), ∀ α : Fin 4,
        DifferentiableAt ℝ (fun y => (φ lam j y) ^ 2 * L y α) x :=
      fun j _ α => ((hφ_d1 j).pow 2).fun_mul (hL_d1 α)
    rw [← covDivVec4_finset_sum Finset.univ hd1, ← covDivVec4_finset_sum Finset.univ hd2]
    exact (covDivVec4_add
      (fun α => DifferentiableAt.fun_sum fun i hi => hd1 i hi α)
      (fun α => DifferentiableAt.fun_sum fun j hj => hd2 j hj α)).symm
  have hVtot_d1 : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => V_tot lam y α) x := fun α =>
    (DifferentiableAt.fun_sum fun i _ => (hJw_d1 i α).const_mul 2).fun_add
      (DifferentiableAt.fun_sum fun j _ => ((hφ_d1 j).pow 2).fun_mul (hL_d1 α))
  have hlhs_wave_eq :
      (∑ i : ιW,
        (c_grad * (∑ β : Fin 4, (pderiv4 β (ψ lam i) x) ^ 2) +
         (7 * lam ^ 2 - (4 * M₀ ^ 2 + 8 * μ₁ ^ 2) * lam - 2 * M₀) * (ψ lam i x) ^ 2)) =
      c_grad * S_dψ + (7 * lam ^ 2 - (4 * M₀ ^ 2 + 8 * μ₁ ^ 2) * lam - 2 * M₀) * S_ψ := by
    dsimp only [S_dψ, S_ψ]
    rw [Finset.sum_add_distrib,
        ← Finset.mul_sum Finset.univ (fun i : ιW => ∑ β : Fin 4, (pderiv4 β (ψ lam i) x) ^ 2) c_grad,
        ← Finset.mul_sum Finset.univ (fun i : ιW => (ψ lam i x) ^ 2)
          (7 * lam ^ 2 - (4 * M₀ ^ 2 + 8 * μ₁ ^ 2) * lam - 2 * M₀)]
  have hrhs_wave_eq :
      (∑ i : ιW,
        (-covDivVec4 g (fun y α => 2 * carlemanWaveVec4 g f_ε w lam (ψ lam i) y α) x +
         (2 / lam) * Real.exp (-2 * lam * f_ε x) * (waveOp4 g (u i) x) ^ 2 +
         16 * A_T * Real.exp (-2 * lam * f_ε x) * (pderiv4 0 η x * G i x) ^ 2 +
         16 * A_T * Real.exp (-2 * lam * f_ε x) * (η x * D_x) ^ 2)) =
      -(∑ i : ιW,
          covDivVec4 g (fun y α => 2 * carlemanWaveVec4 g f_ε w lam (ψ lam i) y α) x) +
      (2 / lam) * Real.exp (-2 * lam * f_ε x) * (∑ i : ιW, (waveOp4 g (u i) x) ^ 2) +
      16 * A_T * Real.exp (-2 * lam * f_ε x) *
        (∑ i : ιW, (pderiv4 0 η x * G i x) ^ 2) +
      (∑ _i : ιW, 16 * A_T * Real.exp (-2 * lam * f_ε x) * (η x * D_x) ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_neg_distrib,
        ← Finset.mul_sum Finset.univ (fun i : ιW => (waveOp4 g (u i) x) ^ 2)
          ((2 / lam) * Real.exp (-2 * lam * f_ε x)),
        ← Finset.mul_sum Finset.univ (fun i : ιW => (pderiv4 0 η x * G i x) ^ 2)
          (16 * A_T * Real.exp (-2 * lam * f_ε x))]
  have hlhs_trans_eq :
      (∑ j : ιT, (c_L * lam - M₀) * (φ lam j x) ^ 2) =
      (c_L * lam - M₀) * S_φ := by
    dsimp only [S_φ]
    rw [← Finset.mul_sum Finset.univ (fun j : ιT => (φ lam j x) ^ 2) (c_L * lam - M₀)]
  have hrhs_trans_eq :
      (∑ j : ιT,
        (-covDivVec4 g (fun y α => (φ lam j y) ^ 2 * L y α) x +
         (1 / (lam * c_L)) * Real.exp (-2 * lam * f_ε x) * (dirDeriv4 (v j) x (L x)) ^ 2)) =
      -(∑ j : ιT, covDivVec4 g (fun y α => (φ lam j y) ^ 2 * L y α) x) +
      (1 / (lam * c_L)) * Real.exp (-2 * lam * f_ε x) *
        (∑ j : ιT, (dirDeriv4 (v j) x (L x)) ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum Finset.univ (fun j : ιT => (dirDeriv4 (v j) x (L x)) ^ 2)
          ((1 / (lam * c_L)) * Real.exp (-2 * lam * f_ε x))]
  rw [hlhs_wave_eq, hrhs_wave_eq] at hwave_sum
  rw [hlhs_trans_eq, hrhs_trans_eq] at htrans_sum
  have hwave_sum' :
      c_grad * S_dψ + (7 * lam ^ 2 - (4 * M₀ ^ 2 + 8 * μ₁ ^ 2) * lam - 2 * M₀) * S_ψ ≤
      -(∑ i : ιW,
          covDivVec4 g (fun y α => 2 * carlemanWaveVec4 g f_ε w lam (ψ lam i) y α) x) +
      (2 / lam) * Real.exp (-2 * lam * f_ε x) * (∑ i : ιW, (waveOp4 g (u i) x) ^ 2) +
      16 * A_T * Real.exp (-2 * lam * f_ε x) *
        (∑ i : ιW, (pderiv4 0 η x * G i x) ^ 2) +
      K_p0 * S_ψ := by linarith
  have hscalar_ineq :
      S_ψ + S_φ ≤ -covDivVec4 g (V_tot lam) x + C_ann_raw * Real.exp (-2 * lam * r_outer) :=
    coupled_carleman_coupling_absorb_algebra4 hc_grad hA_T hc_L hM₀1 hN_pos hKp0_nn
      (Real.exp_pos (-2 * lam * f_ε x)) (hRcut_nn x) hSψ_nn hSφ_nn hSdψ_nn hlam
      hjet_sq_bound hbox_u_sum hLv_sum hp0_η_sum (hRcut_exp_bound hlam_nn x hx)
      hwave_sum' htrans_sum hVtot_div
  have hvol_nn : 0 ≤ Real.sqrt (-(g x).det) := Real.sqrt_nonneg _
  have hmul_vol := mul_le_mul_of_nonneg_left hscalar_ineq hvol_nn
  have hdiv_coord := sum_pderiv4_sqrt_neg_det_mul_eq_covDivVec4 hg hx_U hVtot_d1
  have hann_vol :
      Real.sqrt (-(g x).det) * (C_ann_raw * Real.exp (-2 * lam * r_outer)) ≤
        (M₀ * C_ann_raw) * Real.exp (-2 * lam * r_outer) := by
    calc Real.sqrt (-(g x).det) * (C_ann_raw * Real.exp (-2 * lam * r_outer))
        ≤ M₀ * (C_ann_raw * Real.exp (-2 * lam * r_outer)) :=
          mul_le_mul_of_nonneg_right hvol_b
            (mul_nonneg hCann_raw_nn (le_of_lt (Real.exp_pos (-2 * lam * r_outer))))
      _ = (M₀ * C_ann_raw) * Real.exp (-2 * lam * r_outer) := by ring
  have hsplit_vol :
      Real.sqrt (-(g x).det) *
        (-covDivVec4 g (V_tot lam) x + C_ann_raw * Real.exp (-2 * lam * r_outer)) =
      -(Real.sqrt (-(g x).det) * covDivVec4 g (V_tot lam) x) +
      Real.sqrt (-(g x).det) * (C_ann_raw * Real.exp (-2 * lam * r_outer)) := by ring
  rw [hsplit_vol, ← hdiv_coord] at hmul_vol
  dsimp only [S_ψ, S_φ] at hmul_vol
  linarith

/-- Integrated coupled wave–transport Carleman unique-continuation theorem around `p₀ ∈ U_loc`:
if `(G : ιW → Vec4 → ℝ, H : ιT → Vec4 → ℝ)` vanishes on `{x ∈ U_loc | f x < f p₀}`, satisfies
`|pderiv4 0 (G i) x| ≤ C_p0 * ∑_l |G l x|`, and satisfies the compact-subset homogeneous
wave–transport inequality around a strictly `T`-null convex point `p₀`, then `H j = 0` on an open
4-cube `openCube4 p₀ r_cube ⊆ U_loc` (`r_cube > 0`). -/
theorem coupled_wave_transport_carleman_vanish4
    {ιW ιT : Type*} [Fintype ιW] [Fintype ιT]
    {g : Sym2Field4} {U_loc : Set Vec4} (hg_loc : IsSmoothLorentzianMetric4 g U_loc)
    {p₀ : Vec4} (hp₀_loc : p₀ ∈ U_loc)
    {f : Vec4 → ℝ} (hf_cd_loc : ContDiffOn ℝ (⊤ : ℕ∞) f U_loc)
    (hf_p0_zero : ∀ x ∈ U_loc, pderiv4 0 f x = 0)
    (hf_convex : IsStrictlyTNullConvexAt4 g stationaryVec4 f p₀)
    {L : VecField4}
    (hL_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x μ) U_loc)
    (hLf_pos : 0 < dirDeriv4 f p₀ (L p₀))
    {G : ιW → Vec4 → ℝ} {H : ιT → Vec4 → ℝ}
    (hG_cd : ∀ i : ιW, ContDiffOn ℝ (⊤ : ℕ∞) (G i) U_loc)
    (hH_cd : ∀ j : ιT, ContDiffOn ℝ (⊤ : ℕ∞) (H j) U_loc)
    {C_p0 : ℝ} (hC_p0 : 0 ≤ C_p0)
    (hG_p0 : ∀ i : ιW, ∀ x ∈ U_loc,
      |pderiv4 0 (G i) x| ≤ C_p0 * ∑ l : ιW, |G l x|)
    (hGH_sub_zero : ∀ x ∈ U_loc, f x < f p₀ →
      (∀ i : ιW, G i x = 0) ∧ (∀ j : ιT, H j x = 0))
    (hsys_compact : ∀ K : Set Vec4, IsCompact K → K ⊆ U_loc →
      ∃ M : ℝ, 0 ≤ M ∧
        (∀ x ∈ K, ∀ i : ιW,
          |waveOp4 g (G i) x| ≤ M *
            ((∑ l : ιW, |G l x|) +
             (∑ l : ιW, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) +
             (∑ m : ιT, |H m x|))) ∧
        (∀ x ∈ K, ∀ j : ιT,
          |dirDeriv4 (H j) x (L x)| ≤ M *
            ((∑ l : ιW, |G l x|) +
             (∑ l : ιW, ∑ μ : Fin 4, |pderiv4 μ (G l) x|) +
             (∑ m : ιT, |H m x|)))) :
    ∃ r_cube : ℝ, 0 < r_cube ∧ openCube4 p₀ r_cube ⊆ U_loc ∧
      ∀ x ∈ openCube4 p₀ r_cube, ∀ j : ιT, H j x = 0 := by
  obtain ⟨ε, μ₁, c_grad, A_T, c_L, r_inner, r_outer, U_ε,
    hε_pos, hc_grad, hA_T, hc_L, hrin_lt_rout,
    hU_ε_open, hU_ε_sub, hQ_sub_Uε, hpos_Uε,
    hinner_sub_Q, hinner_props, houter_props, hzeroJet, honeJet, htransPos⟩ :=
    exists_carleman_scale_on_cube4 hg_loc hp₀_loc hf_cd_loc hf_p0_zero hf_convex hL_cd hLf_pos
  let Q_ε : Set Vec4 := closedCube4 p₀ (2 * ε ^ 10)
  let f_ε : Vec4 → ℝ := carlemanWeight4 f p₀ ε
  have hf_ε_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_ε U_ε :=
    contDiffOn_carlemanWeight4 (hf_cd_loc.mono hU_ε_sub) p₀ ε hpos_Uε
  have hg_Uε : IsSmoothLorentzianMetric4 g U_ε :=
    ⟨hU_ε_open, fun μ ν => (hg_loc.smooth μ ν).mono hU_ε_sub,
     fun x hx => hg_loc.lorentzian x (hU_ε_sub hx)⟩
  obtain ⟨η, hη_cd, hη_bounds, hη_one, hη_deriv_zero, hη_faces⟩ :=
    exists_cube_radial_cutoff4 p₀ hε_pos
  obtain ⟨C_sys, hC_sys, hsys_G, hsys_H⟩ :=
    hsys_compact Q_ε isCompact_Icc (hQ_sub_Uε.trans hU_ε_sub)
  obtain ⟨lam₀, C_ann, hlam₀1, hCann_nn, hpt_bound⟩ :=
    exists_pointwise_coupled_carleman_system_bound4 hg_Uε hε_pos hc_grad hA_T hc_L hC_p0 hQ_sub_Uε
      (hf_cd_loc.continuousOn.mono hU_ε_sub) hf_ε_cd hη_cd hη_bounds hη_deriv_zero
      (fun μ => (hL_cd μ).mono hU_ε_sub)
      (fun i => (hG_cd i).mono hU_ε_sub)
      (fun j => (hH_cd j).mono hU_ε_sub)
      (fun i x hx => hG_p0 i x (hU_ε_sub hx))
      (fun x hx hfx => hGH_sub_zero x (hU_ε_sub hx) hfx)
      houter_props hzeroJet honeJet htransPos hC_sys hsys_G hsys_H
  let w : Vec4 → ℝ := fun y => μ₁ - (1 / 2 : ℝ) * waveOp4 g f_ε y
  let ψ : ℝ → ιW → Vec4 → ℝ :=
    fun lam i y => Real.exp (-lam * f_ε y) * (η y * G i y)
  let φ : ℝ → ιT → Vec4 → ℝ :=
    fun lam j y => Real.exp (-lam * f_ε y) * (η y * H j y)
  let V_tot : ℝ → VecField4 := fun lam y α =>
    (∑ i : ιW, 2 * carlemanWaveVec4 g f_ε w lam (ψ lam i) y α) +
    (∑ j : ιT, (φ lam j y) ^ 2 * L y α)
  let B_half : Set Vec4 := closedCube4 p₀ (ε ^ 35 / 2)
  have hB_sub_inner : B_half ⊆ openCube4 p₀ (ε ^ 35) :=
    closedCube4_subset_openCube4 p₀ (half_lt_self (by positivity : 0 < ε ^ 35))
  have hB_sub_Q : B_half ⊆ Q_ε := hB_sub_inner.trans hinner_sub_Q
  let E_GH : Vec4 → ℝ := fun x =>
    Real.sqrt (-(g x).det) * ((∑ i : ιW, (G i x) ^ 2) + (∑ j : ιT, (H j x) ^ 2))
  have hE_cd : ContDiffOn ℝ (⊤ : ℕ∞) E_GH U_ε :=
    (contDiffOn_sqrt_neg_det4 hg_Uε).mul
      ((ContDiffOn.sum fun i _ => ((hG_cd i).mono hU_ε_sub).pow 2).add
       (ContDiffOn.sum fun j _ => ((hH_cd j).mono hU_ε_sub).pow 2))
  have hE_cont_B : ContinuousOn E_GH B_half :=
    hE_cd.continuousOn.mono (hB_sub_Q.trans hQ_sub_Uε)
  have hE_nn_B : ∀ x ∈ B_half, 0 ≤ E_GH x := fun x _ =>
    mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  let Vol_Q : ℝ := (volume Q_ε).toReal
  have hint_decay : ∀ ⦃lam : ℝ⦄, lam₀ ≤ lam →
      (∫ x in B_half, E_GH x) ≤
        (Vol_Q * C_ann) * Real.exp (-2 * lam * (r_outer - r_inner)) := by
    intro lam hlam
    have hw_cd : ContDiffOn ℝ (⊤ : ℕ∞) w U_ε :=
      contDiffOn_const.sub (contDiffOn_const.mul (contDiffOn_waveOp4 hg_Uε hf_ε_cd))
    have hψ_cd : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (ψ lam i) U_ε := fun i =>
      (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hf_ε_cd)).mul
        (hη_cd.contDiffOn.mul ((hG_cd i).mono hU_ε_sub))
    have hφ_cd : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (φ lam j) U_ε := fun j =>
      (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hf_ε_cd)).mul
        (hη_cd.contDiffOn.mul ((hH_cd j).mono hU_ε_sub))
    have hVtot_cd : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => V_tot lam y α) U_ε := by
      intro α
      have hJw_cd : ∀ i : ιW,
          ContDiffOn ℝ (⊤ : ℕ∞) (fun y => carlemanWaveVec4 g f_ε w lam (ψ lam i) y α) U_ε := by
        intro i
        unfold carlemanWaveVec4 gradPair4 gradNormSq4 gradVec4
        have hgi := fun a b => contDiffOn_inv_metric_entry4 hg_Uε a b
        have hpf := fun a => contDiffOn_pderiv4_top a hU_ε_open hf_ε_cd
        have hpw := fun a => contDiffOn_pderiv4_top a hU_ε_open hw_cd
        have hpψ := fun a => contDiffOn_pderiv4_top a hU_ε_open (hψ_cd i)
        have hpair_fψ : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun y => ∑ a : Fin 4, ∑ b : Fin 4, (g y)⁻¹ a b * pderiv4 a f_ε y * pderiv4 b (ψ lam i) y) U_ε :=
          ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ((hgi a b).mul (hpf a)).mul (hpψ b)
        have hnsq_ψ : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun y => ∑ a : Fin 4, ∑ b : Fin 4, (g y)⁻¹ a b * pderiv4 a (ψ lam i) y * pderiv4 b (ψ lam i) y) U_ε :=
          ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ((hgi a b).mul (hpψ a)).mul (hpψ b)
        have hnsq_f : ContDiffOn ℝ (⊤ : ℕ∞)
            (fun y => ∑ a : Fin 4, ∑ b : Fin 4, (g y)⁻¹ a b * pderiv4 a f_ε y * pderiv4 b f_ε y) U_ε :=
          ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ((hgi a b).mul (hpf a)).mul (hpf b)
        have hgv_ψ : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ b : Fin 4, (g y)⁻¹ α b * pderiv4 b (ψ lam i) y) U_ε :=
          ContDiffOn.sum fun b _ => (hgi α b).mul (hpψ b)
        have hgv_f : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ b : Fin 4, (g y)⁻¹ α b * pderiv4 b f_ε y) U_ε :=
          ContDiffOn.sum fun b _ => (hgi α b).mul (hpf b)
        have hgv_w : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ∑ b : Fin 4, (g y)⁻¹ α b * pderiv4 b w y) U_ε :=
          ContDiffOn.sum fun b _ => (hgi α b).mul (hpw b)
        exact (((((contDiffOn_const.mul hpair_fψ).mul hgv_ψ).sub (hnsq_ψ.mul hgv_f)).sub
          (((contDiffOn_const.mul hw_cd).mul (hψ_cd i)).mul hgv_ψ)).add
          (((hψ_cd i).pow 2).mul hgv_w)).add
          (((contDiffOn_const.mul ((hψ_cd i).pow 2)).mul hnsq_f).mul hgv_f)
      exact (ContDiffOn.sum fun i _ => contDiffOn_const.mul (hJw_cd i)).add
        (ContDiffOn.sum fun j _ => ((hφ_cd j).pow 2).mul ((hL_cd α).mono hU_ε_sub))
    let J_flux : Vec4 → Vec4 := fun y α => Real.sqrt (-(g y).det) * V_tot lam y α
    have hJ_cd : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => J_flux y α) U_ε :=
      fun α => (contDiffOn_sqrt_neg_det4 hg_Uε).mul (hVtot_cd α)
    have hJ_vanish_of_ev : ∀ z₀ : Vec4, (∀ᶠ z in 𝓝 z₀, η z = 0) → ∀ α : Fin 4, J_flux z₀ α = 0 := by
      intro z₀ hev α
      have hψ_z : ∀ i : ιW, ψ lam i z₀ = 0 := fun i => by
        dsimp [ψ]; rw [hev.self_of_nhds]; ring
      have hpψ_z : ∀ i : ιW, ∀ β : Fin 4, pderiv4 β (ψ lam i) z₀ = 0 := fun i β => by
        have hev_ψ : ψ lam i =ᶠ[𝓝 z₀] fun _ => (0 : ℝ) := by
          filter_upwards [hev] with z hz; dsimp [ψ]; rw [hz]; ring
        rw [pderiv4_eq_of_eventuallyEq hev_ψ β, pderiv4_const]
      have hφ_z : ∀ j : ιT, φ lam j z₀ = 0 := fun j => by
        dsimp [φ]; rw [hev.self_of_nhds]; ring
      have hJw_z : ∀ i : ιW, carlemanWaveVec4 g f_ε w lam (ψ lam i) z₀ α = 0 := fun i => by
        unfold carlemanWaveVec4 gradNormSq4 gradPair4 gradVec4
        simp [hψ_z i, hpψ_z i]
      dsimp [J_flux, V_tot]
      simp [hJw_z, hφ_z]
    have hdiv_int_zero :
        (∫ x in Q_ε, ∑ α : Fin 4, pderiv4 α (fun y => J_flux y α) x) = 0 := by
      apply integral_div_eq_zero_of_vanish_on_box_faces4
        (a := fun μ => p₀ μ - 2 * ε ^ 10) (b := fun μ => p₀ μ + 2 * ε ^ 10)
        (fun μ => by linarith [show 0 < 2 * ε ^ 10 by positivity])
        hU_ε_open hQ_sub_Uε
        (fun α => (hJ_cd α).of_le (by simp))
      intro i y _
      exact ⟨hJ_vanish_of_ev _ (hη_faces i y).1 i, hJ_vanish_of_ev _ (hη_faces i y).2 i⟩
    let F_lhs : Vec4 → ℝ := fun x =>
      Real.sqrt (-(g x).det) *
        ((∑ i : ιW, (ψ lam i x) ^ 2) + (∑ j : ιT, (φ lam j x) ^ 2))
    let F_div : Vec4 → ℝ := fun x => ∑ α : Fin 4, pderiv4 α (fun y => J_flux y α) x
    have hFlhs_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_lhs U_ε :=
      (contDiffOn_sqrt_neg_det4 hg_Uε).mul
        ((ContDiffOn.sum fun i _ => (hψ_cd i).pow 2).add
         (ContDiffOn.sum fun j _ => (hφ_cd j).pow 2))
    have hFdiv_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_div U_ε :=
      ContDiffOn.sum fun α _ => contDiffOn_pderiv4_top α hU_ε_open (hJ_cd α)
    have hFlhs_int : IntegrableOn F_lhs Q_ε :=
      (hFlhs_cd.continuousOn.mono hQ_sub_Uε).integrableOn_Icc
    have hFdiv_int : IntegrableOn F_div Q_ε :=
      (hFdiv_cd.continuousOn.mono hQ_sub_Uε).integrableOn_Icc
    have hconst_int : IntegrableOn (fun _ : Vec4 => C_ann * Real.exp (-2 * lam * r_outer)) Q_ε :=
      continuousOn_const.integrableOn_Icc
    have hint_Q :
        (∫ x in Q_ε, F_lhs x) ≤ Vol_Q * (C_ann * Real.exp (-2 * lam * r_outer)) := by
      have hFdiv_neg_int : IntegrableOn (fun x => -F_div x) Q_ε := hFdiv_int.neg
      have hrhs_int : IntegrableOn (fun x => -F_div x + C_ann * Real.exp (-2 * lam * r_outer)) Q_ε :=
        hFdiv_neg_int.add hconst_int
      have hmono := setIntegral_mono_on hFlhs_int hrhs_int
        measurableSet_Icc (fun x hx => hpt_bound hlam x hx)
      rw [integral_add hFdiv_neg_int hconst_int, integral_neg, hdiv_int_zero, neg_zero,
          zero_add, integral_const] at hmono
      have hvol_eq : (volume.restrict Q_ε).real Set.univ = Vol_Q := by
        simp [Measure.real, Vol_Q]
      rw [hvol_eq, smul_eq_mul] at hmono
      exact hmono
    have hFlhs_nn_ae : 0 ≤ᵐ[volume.restrict Q_ε] F_lhs :=
      Filter.Eventually.of_forall fun x =>
        mul_nonneg (Real.sqrt_nonneg _)
          (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hsub_int : (∫ x in B_half, F_lhs x) ≤ ∫ x in Q_ε, F_lhs x :=
      setIntegral_mono_set hFlhs_int hFlhs_nn_ae (Filter.Eventually.of_forall hB_sub_Q)
    have hinner_pt : ∀ x ∈ B_half, Real.exp (-2 * lam * r_inner) * E_GH x ≤ F_lhs x := by
      intro x hx
      obtain ⟨hdist_x, hf_in⟩ := hinner_props x (hB_sub_inner hx)
      have hη1 : η x = 1 := hη_one x (le_of_lt hdist_x)
      have hlam_nn : 0 ≤ lam := le_trans zero_le_one (hlam₀1.trans hlam)
      have hexp_ge : Real.exp (-2 * lam * r_inner) ≤ Real.exp (-2 * lam * f_ε x) :=
        Real.exp_le_exp.mpr (by
          have : 2 * lam * f_ε x ≤ 2 * lam * r_inner :=
            mul_le_mul_of_nonneg_left hf_in (by positivity)
          linarith)
      have hexp2 : (Real.exp (-lam * f_ε x)) ^ 2 = Real.exp (-2 * lam * f_ε x) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hFlhs_eq : F_lhs x = Real.exp (-2 * lam * f_ε x) * E_GH x := by
        dsimp [F_lhs, E_GH, ψ, φ]
        simp_rw [hη1, one_mul, mul_pow, hexp2, ← Finset.mul_sum]
        ring
      rw [hFlhs_eq]
      exact mul_le_mul_of_nonneg_right hexp_ge (hE_nn_B x hx)
    have hE_int_B : IntegrableOn E_GH B_half := hE_cont_B.integrableOn_Icc
    have hFlhs_int_B : IntegrableOn F_lhs B_half := hFlhs_int.mono_set hB_sub_Q
    have hmono_B := setIntegral_mono_on (hE_int_B.const_mul (Real.exp (-2 * lam * r_inner)))
      hFlhs_int_B measurableSet_Icc hinner_pt
    rw [integral_const_mul] at hmono_B
    have hcomb := hmono_B.trans (hsub_int.trans hint_Q)
    have hmul_rin := mul_le_mul_of_nonneg_left hcomb
      (le_of_lt (Real.exp_pos (2 * lam * r_inner)))
    have hlhs_cancel :
        Real.exp (2 * lam * r_inner) *
          (Real.exp (-2 * lam * r_inner) * ∫ x in B_half, E_GH x) =
        ∫ x in B_half, E_GH x := by
      rw [← mul_assoc, ← Real.exp_add]
      have : 2 * lam * r_inner + -2 * lam * r_inner = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    have hrhs_combine :
        Real.exp (2 * lam * r_inner) *
          (Vol_Q * (C_ann * Real.exp (-2 * lam * r_outer))) =
        (Vol_Q * C_ann) * Real.exp (-2 * lam * (r_outer - r_inner)) := by
      calc Real.exp (2 * lam * r_inner) *
            (Vol_Q * (C_ann * Real.exp (-2 * lam * r_outer)))
          = (Vol_Q * C_ann) * (Real.exp (2 * lam * r_inner) * Real.exp (-2 * lam * r_outer)) := by
            ring
        _ = (Vol_Q * C_ann) * Real.exp (-2 * lam * (r_outer - r_inner)) := by
            rw [← Real.exp_add]; congr 2; ring
    rw [hlhs_cancel, hrhs_combine] at hmul_rin
    exact hmul_rin
  have hint_le_zero : (∫ x in B_half, E_GH x) ≤ 0 := by
    by_contra hpos_int
    push Not at hpos_int
    let I₀ : ℝ := ∫ x in B_half, E_GH x
    have hI₀_pos : 0 < I₀ := hpos_int
    have hgap_pos : 0 < 2 * (r_outer - r_inner) := by linarith
    have hVol_nn : 0 ≤ Vol_Q := ENNReal.toReal_nonneg
    let C_top : ℝ := Vol_Q * C_ann + 1
    have hCtop_pos : 0 < C_top := by dsimp [C_top]; positivity
    let lam_star : ℝ := max lam₀ ((Real.log (C_top / (I₀ / 2)) + 1) / (2 * (r_outer - r_inner)))
    have hlam_ge : lam₀ ≤ lam_star := le_max_left _ _
    have hdec := hint_decay hlam_ge
    have hlog_lt : Real.log (C_top / (I₀ / 2)) < 2 * lam_star * (r_outer - r_inner) := by
      have h1 : (Real.log (C_top / (I₀ / 2)) + 1) / (2 * (r_outer - r_inner)) ≤ lam_star :=
        le_max_right _ _
      have h2 := (div_le_iff₀ hgap_pos).mp h1
      linarith
    have hexp_lt : Real.exp (-2 * lam_star * (r_outer - r_inner)) < (I₀ / 2) / C_top := by
      have h1 : -2 * lam_star * (r_outer - r_inner) < -Real.log (C_top / (I₀ / 2)) := by linarith
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_neg, Real.exp_log (div_pos hCtop_pos (half_pos hI₀_pos)), inv_div] at h2
      exact h2
    have hrhs_lt : (Vol_Q * C_ann) * Real.exp (-2 * lam_star * (r_outer - r_inner)) < I₀ / 2 := by
      have hVC_le : Vol_Q * C_ann ≤ C_top := by dsimp [C_top]; linarith
      calc (Vol_Q * C_ann) * Real.exp (-2 * lam_star * (r_outer - r_inner))
          ≤ C_top * Real.exp (-2 * lam_star * (r_outer - r_inner)) :=
            mul_le_mul_of_nonneg_right hVC_le (le_of_lt (Real.exp_pos _))
        _ < C_top * ((I₀ / 2) / C_top) := mul_lt_mul_of_pos_left hexp_lt hCtop_pos
        _ = I₀ / 2 := mul_div_cancel₀ _ (ne_of_gt hCtop_pos)
    change I₀ ≤ _ at hdec
    linarith
  have hE_zero_open : ∀ x ∈ openCube4 p₀ (ε ^ 35 / 2), E_GH x = 0 :=
    eq_zero_on_openBox_of_nonneg_setIntegral_le_zero4 hE_cont_B hE_nn_B hint_le_zero
  have hopen_sub_Uloc : openCube4 p₀ (ε ^ 35 / 2) ⊆ U_loc :=
    ((openCube4_subset_closedCube4 p₀ (ε ^ 35 / 2)).trans hB_sub_Q).trans
      (hQ_sub_Uε.trans hU_ε_sub)
  refine ⟨ε ^ 35 / 2, by positivity, hopen_sub_Uloc, fun x hx j => ?_⟩
  have hvol_pos : 0 < Real.sqrt (-(g x).det) :=
    Real.sqrt_pos.mpr (neg_pos.mpr (hg_loc.lorentzian x (hopen_sub_Uloc hx)).det_neg)
  exact snd_eq_zero_of_mul_sum_sq_eq_zero hvol_pos (hE_zero_open x hx) j

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
