module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TruthMines.Results.SmoothExtremalKerrUniqueness.GlobalExteriorSymmetry4
public import TruthMines.Results.SmoothExtremalKerrUniqueness.CarlemanTransportHelpers4

/-!
# Finite-Dimensional `ad_{K_p}` Companion-Matrix Carleman Continuation Across Timelike-Killing Domains

Establishes pure-`C^∞` (non-analytic) local Euclidean-ball Killing continuation across the entire
exterior domain `S₀.Q = G.W_ext ∪ outerTimelikeRegion3 S₀`, without invoking Müller zum Hagen's
harmonic-coordinate real-analyticity theorem:

1. **Smooth Matrix Exponential & Constant-Coefficient ODE Flow (`expMatFin`)**:
   Provides `expMatFin C_mat t = exp (t • C_mat)` on `Matrix (Fin m) (Fin m) ℝ` with `C^∞`
   entrywise smoothness, group law, and derivative `∂_t (expMatFin C_mat t) = C_mat * expMatFin C_mat t`.
2. **Coupled `|∂₀ G_i| ≤ C_p0 ∑_l |G_l|` Wave–Transport Carleman Uniqueness
   (`coupled_wave_transport_carleman_vanish4`)**:
   Extends the pointwise and integrated wave–transport Carleman estimate from `[T, Z] = 0`
   (`∂₀ G_i = 0`) to finite-dimensional coupled systems (`|∂₀ G_i| ≤ C_p0 ∑_l |G_l|`), observing
   that the `∂₀` contribution to `4 A_T (∂₀ ψ_i)²` produces only a `lam`-independent `O(1) * S_ψ`
   term absorbed directly into `7 * lam² * S_ψ`.
3. **4D Transverse Geodesic `m`-Coupled Killing Continuation
   (`local_coupled_killing_extension_of_strict_T_null_convex4`,
   `timelike_coupled_concentric_ball_killing_extension4`)**:
   Integrates the 4D transverse geodesic time shift `t_geod(y, s)` so `γ_4(t₀, y, τ) =
   (t₀ + t_geod(y, τ), q_box(y, τ))` is a full 4D affine geodesic with velocity `L_all`, propagates
   an `m`-tuple of Killing fields satisfying `∂₀ Z_a = ∑_b C_{a,b} Z_b` via `expMatFin C_mat`,
   verifies the 4D Ionescu–Klainerman Lemmas 2.6–2.8 wave–transport system, and extends the tuple
   across concentric Euclidean balls wherever `g(∂₀, ∂₀) < 0`.
4. **Finite-Dimensional `∂₀`-Companion Reduction & `K_p`-Adapted Flowbox Extension on `G.W_ext`
   (`exists_companion_killing_tuple_of_box_killing4`, `exterior_local_killing_ball_extension4`)**:
   Uses `20`-dimensionality of the Killing jet `(X(p₁), D_α X_β(p₁))` (`killing_eq_on_connected_of_jet_eq`)
   to extract a real minimal `∂₀`-polynomial (`1 ≤ m ≤ 20`, handling complex and repeated Jordan
   eigenvalues over `ℝ` without diagonalization) in `K_p`-adapted coordinates
   `F(s, u) = stationaryFlow4 s (G.Φ (c_p * s) (-ϑ(0, u), u))` (`K_p = T + c_p • G.Z` timelike),
   yielding arbitrary-subball `[T, Z] = 0` Killing extension around every point of `S₀.Q`.
-/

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

/-! ### 3. `exp(t • C_mat)`-equivariant families and 4D coupled transverse geodesic Killing extension -/

lemma expMatFin_comm_self {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ) (t : ℝ) :
    C_mat * expMatFin C_mat t = expMatFin C_mat t * C_mat := by
  ext a b
  simpa only [Matrix.mul_apply] using
    (hasDerivAt_expMatFin_entry C_mat t a b).unique
      (hasDerivAt_expMatFin_entry_right C_mat t a b)

/-- An `m`-component scalar family `F : Fin m → Vec4 → ℝ` on `stationaryCylinder4 W` is
`exp(t • C_mat)`-equivariant if `F_a(t, q) = ∑_c (exp(t • C_mat))_{a,c} F_c(0, q)`. -/
def IsExpEquivariantFamily4 {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ)
    (W : Set Vec3) (F : Fin m → Vec4 → ℝ) : Prop :=
  ∀ a : Fin m, ∀ q ∈ W, ∀ t : ℝ,
    F a (spacetimePoint4 t q) =
      ∑ c : Fin m, expMatFin C_mat t a c * F c (spacetimePoint4 0 q)

lemma IsExpEquivariantFamily4.mono {m : ℕ} {C_mat : Matrix (Fin m) (Fin m) ℝ}
    {W₁ W₂ : Set Vec3} (hsub : W₁ ⊆ W₂) {F : Fin m → Vec4 → ℝ}
    (hF : IsExpEquivariantFamily4 C_mat W₂ F) :
    IsExpEquivariantFamily4 C_mat W₁ F :=
  fun a q hq t => hF a q (hsub hq) t

lemma IsExpEquivariantFamily4.shift {m : ℕ} {C_mat : Matrix (Fin m) (Fin m) ℝ}
    {W : Set Vec3} {F : Fin m → Vec4 → ℝ}
    (hF : IsExpEquivariantFamily4 C_mat W F)
    (a : Fin m) {q : Vec3} (hq : q ∈ W) (t₁ t₂ : ℝ) :
    F a (spacetimePoint4 (t₁ + t₂) q) =
      ∑ b : Fin m, expMatFin C_mat t₁ a b * F b (spacetimePoint4 t₂ q) := by
  rw [hF a q hq (t₁ + t₂), expMatFin_add]
  simp_rw [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hF b q hq t₂, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

lemma IsExpEquivariantFamily4.add {m : ℕ} {C_mat : Matrix (Fin m) (Fin m) ℝ}
    {W : Set Vec3} {F₁ F₂ : Fin m → Vec4 → ℝ}
    (h₁ : IsExpEquivariantFamily4 C_mat W F₁)
    (h₂ : IsExpEquivariantFamily4 C_mat W F₂) :
    IsExpEquivariantFamily4 C_mat W (fun a x => F₁ a x + F₂ a x) := by
  intro a q hq t
  dsimp only
  rw [h₁ a q hq t, h₂ a q hq t, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

lemma IsExpEquivariantFamily4.sub {m : ℕ} {C_mat : Matrix (Fin m) (Fin m) ℝ}
    {W : Set Vec3} {F₁ F₂ : Fin m → Vec4 → ℝ}
    (h₁ : IsExpEquivariantFamily4 C_mat W F₁)
    (h₂ : IsExpEquivariantFamily4 C_mat W F₂) :
    IsExpEquivariantFamily4 C_mat W (fun a x => F₁ a x - F₂ a x) := by
  intro a q hq t
  dsimp only
  rw [h₁ a q hq t, h₂ a q hq t, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

lemma IsExpEquivariantFamily4.mul_time_indep {m : ℕ} {C_mat : Matrix (Fin m) (Fin m) ℝ}
    {W : Set Vec3} {ϕ : Vec4 → ℝ} {F : Fin m → Vec4 → ℝ}
    (hϕ : ∀ q ∈ W, ∀ t : ℝ, ϕ (spacetimePoint4 t q) = ϕ (spacetimePoint4 0 q))
    (hF : IsExpEquivariantFamily4 C_mat W F) :
    IsExpEquivariantFamily4 C_mat W (fun a x => ϕ x * F a x) := by
  intro a q hq t
  dsimp only
  rw [hϕ q hq t, hF a q hq t, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

lemma IsExpEquivariantFamily4.finset_sum {m : ℕ} {C_mat : Matrix (Fin m) (Fin m) ℝ}
    {W : Set Vec3} {ι : Type*} (S : Finset ι) {F : ι → Fin m → Vec4 → ℝ}
    (hF : ∀ k ∈ S, IsExpEquivariantFamily4 C_mat W (F k)) :
    IsExpEquivariantFamily4 C_mat W (fun a x => ∑ k ∈ S, F k a x) := by
  intro a q hq t
  dsimp only
  have h1 : (∑ k ∈ S, F k a (spacetimePoint4 t q)) =
      ∑ k ∈ S, ∑ c : Fin m, expMatFin C_mat t a c * F k c (spacetimePoint4 0 q) :=
    Finset.sum_congr rfl fun k hk => hF k hk a q hq t
  rw [h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm

lemma IsExpEquivariantFamily4.pderiv4_zero_eq {m : ℕ} {C_mat : Matrix (Fin m) (Fin m) ℝ}
    {W : Set Vec3} (hW : IsOpen W) {F : Fin m → Vec4 → ℝ}
    (hF_diff : ∀ a : Fin m, DifferentiableOn ℝ (F a) (stationaryCylinder4 W))
    (hF : IsExpEquivariantFamily4 C_mat W F)
    {x : Vec4} (hx : x ∈ stationaryCylinder4 W) (a : Fin m) :
    pderiv4 0 (F a) x = ∑ b : Fin m, C_mat a b * F b x := by
  have hUW : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4 hW
  have hd : DifferentiableAt ℝ (F a) x := (hF_diff a).differentiableAt (hUW.mem_nhds hx)
  apply pderiv4_eq_of_hasDerivAt hd
  let q : Vec3 := spatialProj4 x
  have hq : q ∈ W := hx
  have hfn : (fun s : ℝ => F a (x + s • basisVec4 0)) =
      fun s : ℝ => ∑ b : Fin m, expMatFin C_mat s a b * F b x := by
    ext s
    have hpt : x + s • basisVec4 0 = spacetimePoint4 (s + x 0) q := by
      ext μ; refine Fin.cases ?_ ?_ μ
      · simp [spacetimePoint4, basisVec4_apply, add_comm]
      · intro i; simp [spacetimePoint4, q, spatialProj4, basisVec4_apply]
    have hx_pt : spacetimePoint4 (x 0) q = x := spacetimePoint4_eta x
    rw [hpt, hF.shift a hq s (x 0), hx_pt]
  rw [hfn]
  have hd_sum : HasDerivAt (fun s : ℝ => ∑ b : Fin m, expMatFin C_mat s a b * F b x)
      (∑ b : Fin m, (∑ c : Fin m, C_mat a c * expMatFin C_mat 0 c b) * F b x) 0 :=
    HasDerivAt.fun_sum fun b _ => (hasDerivAt_expMatFin_entry C_mat 0 a b).mul_const (F b x)
  refine hd_sum.congr_deriv ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [expMatFin_zero, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

set_option backward.isDefEq.respectTransparency false in
lemma IsExpEquivariantFamily4.pderiv4_all {m : ℕ} {C_mat : Matrix (Fin m) (Fin m) ℝ}
    {W : Set Vec3} (hW : IsOpen W) {F : Fin m → Vec4 → ℝ}
    (hF_diff : ∀ a : Fin m, DifferentiableOn ℝ (F a) (stationaryCylinder4 W))
    (hF : IsExpEquivariantFamily4 C_mat W F) (α : Fin 4) :
    IsExpEquivariantFamily4 C_mat W (fun a x => pderiv4 α (F a) x) := by
  have hUW : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4 hW
  refine Fin.cases ?_ ?_ α
  · intro a q hq t
    dsimp only
    have hxt : spacetimePoint4 t q ∈ stationaryCylinder4 W :=
      (mem_stationaryCylinder4_spacetimePoint4 W t q).mpr hq
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 W :=
      (mem_stationaryCylinder4_spacetimePoint4 W 0 q).mpr hq
    rw [hF.pderiv4_zero_eq hW hF_diff hxt a]
    have hcomm := congr_fun (congr_fun (expMatFin_comm_self C_mat t) a)
    calc ∑ b : Fin m, C_mat a b * F b (spacetimePoint4 t q)
        = ∑ b : Fin m, C_mat a b *
            (∑ c : Fin m, expMatFin C_mat t b c * F c (spacetimePoint4 0 q)) :=
          Finset.sum_congr rfl fun b _ => by rw [hF b q hq t]
      _ = ∑ c : Fin m, ((C_mat * expMatFin C_mat t) a c) * F c (spacetimePoint4 0 q) := by
          simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ c : Fin m, ((expMatFin C_mat t * C_mat) a c) * F c (spacetimePoint4 0 q) :=
          Finset.sum_congr rfl fun c _ => by rw [hcomm c]
      _ = ∑ b : Fin m, expMatFin C_mat t a b *
            (∑ c : Fin m, C_mat b c * F c (spacetimePoint4 0 q)) := by
          simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ b : Fin m, expMatFin C_mat t a b * pderiv4 0 (F b) (spacetimePoint4 0 q) :=
          Finset.sum_congr rfl fun b _ => by rw [hF.pderiv4_zero_eq hW hF_diff hx0 b]
  · intro i a q hq t
    dsimp only
    have hxt : spacetimePoint4 t q ∈ stationaryCylinder4 W :=
      (mem_stationaryCylinder4_spacetimePoint4 W t q).mpr hq
    have hx0 : spacetimePoint4 0 q ∈ stationaryCylinder4 W :=
      (mem_stationaryCylinder4_spacetimePoint4 W 0 q).mpr hq
    have hd_t : DifferentiableAt ℝ (F a) (spacetimePoint4 t q) :=
      (hF_diff a).differentiableAt (hUW.mem_nhds hxt)
    apply pderiv4_eq_of_hasDerivAt hd_t
    let e_i : Vec3 := fun j => if j = i then 1 else 0
    have hcont_add : ContinuousAt (fun s : ℝ => q + s • e_i) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hmem_ev : ∀ᶠ s : ℝ in 𝓝 0, q + s • e_i ∈ W :=
      hcont_add.preimage_mem_nhds (hW.mem_nhds (by simpa using hq))
    have hev : (fun s : ℝ => F a (spacetimePoint4 t q + s • basisVec4 i.succ)) =ᶠ[𝓝 0]
        fun s : ℝ => ∑ c : Fin m,
          expMatFin C_mat t a c * F c (spacetimePoint4 0 q + s • basisVec4 i.succ) := by
      filter_upwards [hmem_ev] with s hs
      have hpt_t : spacetimePoint4 t q + s • basisVec4 i.succ =
          spacetimePoint4 t (q + s • e_i) := by
        ext μ; refine Fin.cases ?_ ?_ μ
        · simp [spacetimePoint4, basisVec4_apply, (Fin.succ_ne_zero i).symm]
        · intro j; simp [spacetimePoint4, e_i, basisVec4_apply, Fin.succ_inj]
      have hpt_0 : spacetimePoint4 0 q + s • basisVec4 i.succ =
          spacetimePoint4 0 (q + s • e_i) := by
        ext μ; refine Fin.cases ?_ ?_ μ
        · simp [spacetimePoint4, basisVec4_apply, (Fin.succ_ne_zero i).symm]
        · intro j; simp [spacetimePoint4, e_i, basisVec4_apply, Fin.succ_inj]
      rw [hpt_t, hpt_0, hF a (q + s • e_i) hs t]
    refine (HasDerivAt.fun_sum fun c _ => ?_).congr_of_eventuallyEq hev
    have hd_0 : DifferentiableAt ℝ (F c) (spacetimePoint4 0 q) :=
      (hF_diff c).differentiableAt (hUW.mem_nhds hx0)
    have hlin : HasDerivAt (fun s : ℝ => spacetimePoint4 0 q + s • basisVec4 i.succ)
        (basisVec4 i.succ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 i.succ)).const_add
        (spacetimePoint4 0 q)
    have hf0 : HasFDerivAt (F c) (fderiv ℝ (F c) (spacetimePoint4 0 q))
        (spacetimePoint4 0 q + (0 : ℝ) • basisVec4 i.succ) := by
      simpa using hd_0.hasFDerivAt
    have hc_d : HasDerivAt (fun s : ℝ => F c (spacetimePoint4 0 q + s • basisVec4 i.succ))
        (pderiv4 i.succ (F c) (spacetimePoint4 0 q)) 0 :=
      hf0.comp_hasDerivAt (0 : ℝ) hlin
    exact hc_d.const_mul (expMatFin C_mat t a c)

/-! ### 3b. `IsExpEquivariantFamily4` closure for IK tensors & 4D coupled geodesic Carleman extension -/

set_option backward.isDefEq.respectTransparency false

lemma lieBracket4_stationaryVec4_eq_pderiv4_zero (X : VecField4) (x : Vec4) (μ : Fin 4) :
    lieBracket4 stationaryVec4 X x μ = pderiv4 0 (fun y => X y μ) x := by
  unfold lieBracket4 stationaryVec4
  simp only [basisVec4_apply, pderiv4_const, mul_zero, sub_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Any `C¹` `m`-tuple of vector fields `Z : Fin m → VecField4` on `stationaryCylinder4 W`
satisfying `[T, Z a] = ∑_b C_mat a b • Z b` is `IsExpEquivariantFamily4 C_mat W` in every
coordinate component `μ : Fin 4`. -/
lemma isExpEquivariant_of_lieBracket_stationary4
    {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ)
    {W : Set Vec3} (hW : IsOpen W) {Z : Fin m → VecField4}
    (hZ_diff : ∀ (a : Fin m) (μ : Fin 4),
      DifferentiableOn ℝ (fun x => Z a x μ) (stationaryCylinder4 W))
    (hZ_comm : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W, ∀ μ : Fin 4,
      lieBracket4 stationaryVec4 (Z a) x μ = ∑ b : Fin m, C_mat a b * Z b x μ)
    (μ : Fin 4) :
    IsExpEquivariantFamily4 C_mat W (fun a x => Z a x μ) := by
  have hUW : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4 hW
  intro a q hq t
  let R_t : ℝ := |t| + 1
  have h0_mem : (0 : ℝ) ∈ Ioo (-R_t) R_t := by
    dsimp [R_t]; constructor <;> linarith [abs_nonneg t]
  have ht_mem : t ∈ Ioo (-R_t) R_t := by
    dsimp [R_t]; constructor <;> linarith [neg_abs_le t, le_abs_self t]
  let u : ℝ → Fin m → ℝ := fun τ b => Z b (spacetimePoint4 τ q) μ
  have hu_deriv : ∀ τ ∈ Ioo (-R_t) R_t, ∀ b : Fin m,
      HasDerivAt (fun s => u s b) (∑ c : Fin m, C_mat b c * u τ c) τ := by
    intro τ _ b
    have hxτ : spacetimePoint4 τ q ∈ stationaryCylinder4 W :=
      (mem_stationaryCylinder4_spacetimePoint4 W τ q).mpr hq
    have hd : DifferentiableAt ℝ (fun y => Z b y μ) (spacetimePoint4 τ q) :=
      (hZ_diff b μ).differentiableAt (hUW.mem_nhds hxτ)
    have hcurve : ∀ α : Fin 4,
        HasDerivAt (fun s => spacetimePoint4 s q α) (basisVec4 0 α) τ := by
      intro α; refine Fin.cases ?_ ?_ α
      · change HasDerivAt (fun s : ℝ => s) 1 τ; exact hasDerivAt_id τ
      · intro i; change HasDerivAt (fun _ : ℝ => q i) 0 τ; exact hasDerivAt_const τ (q i)
    have hc := hasDerivAt_comp_vec4_curve hd hcurve
    refine hc.congr_deriv ?_
    have hsum : (∑ α : Fin 4, basisVec4 0 α * pderiv4 α (fun y => Z b y μ) (spacetimePoint4 τ q)) =
        pderiv4 0 (fun y => Z b y μ) (spacetimePoint4 τ q) := by
      simp [basisVec4_apply]
    rw [hsum, ← lieBracket4_stationaryVec4_eq_pderiv4_zero, hZ_comm b _ hxτ μ]
  exact eq_expMatFin_mul_of_hasDerivAt_Ioo C_mat h0_mem hu_deriv t ht_mem a

/-- Spatial-time-shift propagation `F a x = ∑_c expMatFin C_mat (x 0 - t_s(spatialProj4 x)) a c * Y c (spatialProj4 x)`
is automatically `IsExpEquivariantFamily4 C_mat W F` and `C^∞` on `stationaryCylinder4 W`. -/
lemma isExpEquivariant_of_exp_sub_spatial4
    {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ)
    (W : Set Vec3) (t_s : Vec3 → ℝ) (Y : Fin m → Vec3 → ℝ) :
    IsExpEquivariantFamily4 C_mat W
      (fun a x => ∑ c : Fin m,
        expMatFin C_mat (x 0 - t_s (spatialProj4 x)) a c * Y c (spatialProj4 x)) := by
  intro a q _ t
  dsimp only
  have ht0 : (spacetimePoint4 t q) 0 = t := rfl
  have h00 : (spacetimePoint4 0 q) 0 = 0 := rfl
  rw [ht0, h00, spatialProj4_spacetimePoint4, spatialProj4_spacetimePoint4, zero_sub]
  have hmat : expMatFin C_mat (t - t_s q) =
      expMatFin C_mat t * expMatFin C_mat (-t_s q) := by
    rw [sub_eq_add_neg, expMatFin_add]
  calc ∑ c : Fin m, expMatFin C_mat (t - t_s q) a c * Y c q
      = ∑ c : Fin m, (∑ b : Fin m, expMatFin C_mat t a b * expMatFin C_mat (-t_s q) b c) * Y c q :=
        Finset.sum_congr rfl fun c _ => by rw [hmat, Matrix.mul_apply]
    _ = ∑ b : Fin m, expMatFin C_mat t a b *
          (∑ c : Fin m, expMatFin C_mat (-t_s q) b c * Y c q) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

lemma contDiffOn_of_exp_sub_spatial4
    {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ)
    {W : Set Vec3} {t_s : Vec3 → ℝ} {Y : Fin m → Vec3 → ℝ}
    (ht_cd : ContDiffOn ℝ (⊤ : ℕ∞) t_s W)
    (hY_cd : ∀ c : Fin m, ContDiffOn ℝ (⊤ : ℕ∞) (Y c) W) (a : Fin m) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec4 => ∑ c : Fin m,
        expMatFin C_mat (x 0 - t_s (spatialProj4 x)) a c * Y c (spatialProj4 x))
      (stationaryCylinder4 W) := by
  have hsp_maps : MapsTo spatialProj4 (stationaryCylinder4 W) W := fun _ hx => hx
  have ht_arg : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x : Vec4 => x 0 - t_s (spatialProj4 x)) (stationaryCylinder4 W) :=
    (coordCLM4 0).contDiff.contDiffOn.sub (ht_cd.comp contDiff_spatialProj4.contDiffOn hsp_maps)
  refine ContDiffOn.sum fun c _ => ?_
  exact ((contDiff_expMatFin_entry C_mat a c).comp_contDiffOn ht_arg).mul
    ((hY_cd c).comp contDiff_spatialProj4.contDiffOn hsp_maps)

lemma time_indep_pderiv4
    {W : Set Vec3} (hW : IsOpen W) {h : Vec4 → ℝ}
    (hh_cd : ContDiffOn ℝ 1 h (stationaryCylinder4 W))
    (hh_eq : ∀ q ∈ W, ∀ s : ℝ, h (spacetimePoint4 s q) = h (spacetimePoint4 0 q))
    (α : Fin 4) :
    ∀ q ∈ W, ∀ t : ℝ,
      pderiv4 α h (spacetimePoint4 t q) = pderiv4 α h (spacetimePoint4 0 q) := by
  have hUW : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4 hW
  refine fun q hq t => pderiv4_spacetimePoint4_eq_of_time_indep hW (fun r hr => ?_) hh_eq hq t α
  exact (hh_cd.differentiableOn one_ne_zero).differentiableAt
    (hUW.mem_nhds ((mem_stationaryCylinder4_spacetimePoint4 W 0 r).mpr hr))

lemma isExpEquivariant_lieDerivMetric4
    {m : ℕ} {C_mat : Matrix (Fin m) (Fin m) ℝ}
    {W_amb W : Set Vec3} (hW_amb : IsOpen W_amb) (hW : IsOpen W) (hW_sub : W ⊆ W_amb)
    {g : Sym2Field4} (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {Z_ext : Fin m → VecField4}
    (hZ_cd : ∀ (a : Fin m) (μ : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext a x μ) (stationaryCylinder4 W))
    (hZ_eqv : ∀ μ : Fin 4, IsExpEquivariantFamily4 C_mat W (fun a x => Z_ext a x μ))
    (p q : Fin 4) :
    IsExpEquivariantFamily4 C_mat W (fun a x => lieDerivMetric4 (Z_ext a) g x p q) := by
  obtain ⟨hg_time, _, _, _⟩ := stationary_metric_jets_time_indep hW_amb hg hT_kill
  have hU_sub : stationaryCylinder4 W ⊆ stationaryCylinder4 W_amb :=
    stationaryCylinder4_mono hW_sub
  have hg_entry : ∀ u v : Fin 4, ∀ r ∈ W, ∀ t : ℝ,
      g (spacetimePoint4 t r) u v = g (spacetimePoint4 0 r) u v :=
    fun u v r hr t => congr_fun (congr_fun (hg_time r (hW_sub hr) t) u) v
  have hdg_time : ∀ ρ u v : Fin 4, ∀ r ∈ W, ∀ t : ℝ,
      pderiv4 ρ (fun y => g y u v) (spacetimePoint4 t r) =
        pderiv4 ρ (fun y => g y u v) (spacetimePoint4 0 r) :=
    fun ρ u v => time_indep_pderiv4 hW (((hg.smooth u v).mono hU_sub).of_le (by simp))
      (hg_entry u v) ρ
  have hdZ_eqv : ∀ u ρ : Fin 4,
      IsExpEquivariantFamily4 C_mat W (fun a x => pderiv4 u (fun y => Z_ext a y ρ) x) :=
    fun u ρ => (hZ_eqv ρ).pderiv4_all hW (fun a => (hZ_cd a ρ).differentiableOn (by simp)) u
  have h1 : IsExpEquivariantFamily4 C_mat W
      (fun a x => ∑ ρ : Fin 4, pderiv4 ρ (fun y => g y p q) x * Z_ext a x ρ) :=
    IsExpEquivariantFamily4.finset_sum Finset.univ fun ρ _ =>
      (hZ_eqv ρ).mul_time_indep (hdg_time ρ p q)
  have h2 : IsExpEquivariantFamily4 C_mat W
      (fun a x => ∑ ρ : Fin 4, g x ρ q * pderiv4 p (fun y => Z_ext a y ρ) x) :=
    IsExpEquivariantFamily4.finset_sum Finset.univ fun ρ _ =>
      (hdZ_eqv p ρ).mul_time_indep (hg_entry ρ q)
  have h3 : IsExpEquivariantFamily4 C_mat W
      (fun a x => ∑ ρ : Fin 4, g x p ρ * pderiv4 q (fun y => Z_ext a y ρ) x) :=
    IsExpEquivariantFamily4.finset_sum Finset.univ fun ρ _ =>
      (hdZ_eqv q ρ).mul_time_indep (hg_entry p ρ)
  intro a r hr t
  have heq : ∀ b : Fin m, ∀ x : Vec4,
      lieDerivMetric4 (Z_ext b) g x p q =
        (∑ ρ : Fin 4, pderiv4 ρ (fun y => g y p q) x * Z_ext b x ρ) +
        (∑ ρ : Fin 4, g x ρ q * pderiv4 p (fun y => Z_ext b y ρ) x) +
        (∑ ρ : Fin 4, g x p ρ * pderiv4 q (fun y => Z_ext b y ρ) x) := by
    intro b x; unfold lieDerivMetric4
    congr 2; exact Finset.sum_congr rfl fun ρ _ => mul_comm _ _
  simp_rw [heq]
  exact ((h1.add h2).add h3) a r hr t

lemma isExpEquivariant_covDeriv04
    {m k : ℕ} {C_mat : Matrix (Fin m) (Fin m) ℝ}
    {W_amb W : Set Vec3} (hW_amb : IsOpen W_amb) (hW : IsOpen W) (hW_sub : W ⊆ W_amb)
    {g : Sym2Field4} (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {V : Fin m → Tensor04 k}
    (hV_diff : ∀ (a : Fin m) (α : Fin k → Fin 4),
      DifferentiableOn ℝ (fun x => V a x α) (stationaryCylinder4 W))
    (hV_eqv : ∀ α : Fin k → Fin 4, IsExpEquivariantFamily4 C_mat W (fun a x => V a x α))
    (idx : Fin (k + 1) → Fin 4) :
    IsExpEquivariantFamily4 C_mat W (fun a x => covDeriv04 g k (V a) x idx) := by
  obtain ⟨_, _, hchris_time, _⟩ := stationary_metric_jets_time_indep hW_amb hg hT_kill
  unfold covDeriv04
  dsimp only
  refine ((hV_eqv (fun j => idx j.succ)).pderiv4_all hW
    (fun a => hV_diff a (fun j => idx j.succ)) (idx 0)).sub ?_
  refine IsExpEquivariantFamily4.finset_sum Finset.univ fun j _ =>
    IsExpEquivariantFamily4.finset_sum Finset.univ fun τ _ => ?_
  exact (hV_eqv (Function.update (fun i => idx i.succ) j τ)).mul_time_indep
    (fun r hr t => hchris_time r (hW_sub hr) t τ (idx 0) (idx j.succ))

lemma isExpEquivariant_ikWave_and_ikTrans
    {m : ℕ} {C_mat : Matrix (Fin m) (Fin m) ℝ}
    {W_amb W : Set Vec3} (hW_amb : IsOpen W_amb) (hW : IsOpen W) (hW_sub : W ⊆ W_amb)
    {g : Sym2Field4} (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {L : VecField4}
    (hL_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x μ) (stationaryCylinder4 W))
    (hL_time : ∀ r ∈ W, ∀ t : ℝ, L (spacetimePoint4 t r) = L (spacetimePoint4 0 r))
    {Z_ext : Fin m → VecField4} {ω_skew : Fin m → Sym2Field4}
    (hZ_cd : ∀ (a : Fin m) (μ : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext a x μ) (stationaryCylinder4 W))
    (hω_cd : ∀ (a : Fin m) (α β : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ω_skew a x α β) (stationaryCylinder4 W))
    (hZ_eqv : ∀ μ : Fin 4, IsExpEquivariantFamily4 C_mat W (fun a x => Z_ext a x μ))
    (hω_eqv : ∀ α β : Fin 4, IsExpEquivariantFamily4 C_mat W (fun a x => ω_skew a x α β)) :
    (∀ i : ikWaveIdx4,
      IsExpEquivariantFamily4 C_mat W
        (fun a x => ikWaveField4 g (Z_ext a) (ω_skew a) i x)) ∧
    (∀ j : ikTransIdx4,
      IsExpEquivariantFamily4 C_mat W
        (fun a x => ikTransField4 g L (Z_ext a) (ω_skew a) j x)) := by
  have hU : IsOpen (stationaryCylinder4 W) := isOpen_stationaryCylinder4 hW
  have hU_sub : stationaryCylinder4 W ⊆ stationaryCylinder4 W_amb :=
    stationaryCylinder4_mono hW_sub
  have hg_loc : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W) :=
    ⟨hU, fun u v => (hg.smooth u v).mono hU_sub, fun x hx => hg.lorentzian x (hU_sub hx)⟩
  have hdet_loc : ∀ x ∈ stationaryCylinder4 W, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg_loc.lorentzian x hx).det_neg
  obtain ⟨_, hginv_time, _, hriem_time⟩ := stationary_metric_jets_time_indep hW_amb hg hT_kill
  have hπ_cd : ∀ (a : Fin m) (p q : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDerivMetric4 (Z_ext a) g y p q) (stationaryCylinder4 W) := by
    intro a p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun ρ _ => (hZ_cd a ρ).mul
      (contDiffOn_pderiv4_top ρ hU (hg_loc.smooth p q))).add
      (ContDiffOn.sum fun ρ _ => (hg_loc.smooth ρ q).mul
        (contDiffOn_pderiv4_top p hU (hZ_cd a ρ)))).add
      (ContDiffOn.sum fun ρ _ => (hg_loc.smooth p ρ).mul
        (contDiffOn_pderiv4_top q hU (hZ_cd a ρ)))
  have hπ_eqv : ∀ p q : Fin 4,
      IsExpEquivariantFamily4 C_mat W (fun a x => lieDerivMetric4 (Z_ext a) g x p q) :=
    fun p q => isExpEquivariant_lieDerivMetric4 hW_amb hW hW_sub hg hT_kill hZ_cd hZ_eqv p q
  have hB_cd : ∀ (a : Fin m) (γ : Fin 2 → Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikB4 g (Z_ext a) (ω_skew a) y γ) (stationaryCylinder4 W) :=
    fun a γ => contDiffOn_const.mul ((hπ_cd a (γ 0) (γ 1)).add (hω_cd a (γ 0) (γ 1)))
  have hB_eqv : ∀ γ : Fin 2 → Fin 4,
      IsExpEquivariantFamily4 C_mat W (fun a x => ikB4 g (Z_ext a) (ω_skew a) x γ) := by
    intro γ; unfold ikB4
    exact ((hπ_eqv (γ 0) (γ 1)).add (hω_eqv (γ 0) (γ 1))).mul_time_indep fun _ _ _ => rfl
  have hBdot_cd : ∀ (a : Fin m) (γ : Fin 2 → Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikBdot4 g L (Z_ext a) (ω_skew a) y γ)
        (stationaryCylinder4 W) := by
    intro a γ; unfold ikBdot4
    have hDB := contDiffOn_covDeriv04 hU hg_loc.smooth hdet_loc (hB_cd a)
    exact ContDiffOn.sum fun ρ _ => (hL_cd ρ).mul (hDB _)
  have hBdot_eqv : ∀ γ : Fin 2 → Fin 4,
      IsExpEquivariantFamily4 C_mat W (fun a x => ikBdot4 g L (Z_ext a) (ω_skew a) x γ) := by
    intro γ; unfold ikBdot4
    refine IsExpEquivariantFamily4.finset_sum Finset.univ fun ρ _ => ?_
    have hDB_eqv := isExpEquivariant_covDeriv04 hW_amb hW hW_sub hg hT_kill
      (fun a δ => (hB_cd a δ).differentiableOn (by simp)) hB_eqv (Fin.cons ρ γ)
    exact hDB_eqv.mul_time_indep fun r hr t => congr_fun (hL_time r hr t) ρ
  have hP_cd : ∀ (a : Fin m) (γ : Fin 3 → Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikP4 g (Z_ext a) (ω_skew a) y γ)
        (stationaryCylinder4 W) := by
    intro a γ; unfold ikP4
    have hDπ := contDiffOn_covDeriv04 hU hg_loc.smooth hdet_loc (k := 2)
      (fun δ => hπ_cd a (δ 0) (δ 1))
    have hDω := contDiffOn_covDeriv04 hU hg_loc.smooth hdet_loc (k := 2)
      (fun δ => hω_cd a (δ 0) (δ 1))
    exact ((hDπ _).sub (hDπ _)).sub (hDω _)
  have hP_eqv : ∀ γ : Fin 3 → Fin 4,
      IsExpEquivariantFamily4 C_mat W (fun a x => ikP4 g (Z_ext a) (ω_skew a) x γ) := by
    intro γ; unfold ikP4
    have hDπ_eqv := fun idx => isExpEquivariant_covDeriv04 hW_amb hW hW_sub hg hT_kill
      (k := 2) (V := fun a y δ => ikPi4 g (Z_ext a) y δ)
      (fun a δ => (hπ_cd a (δ 0) (δ 1)).differentiableOn (by simp))
      (fun δ => hπ_eqv (δ 0) (δ 1)) idx
    have hDω_eqv := fun idx => isExpEquivariant_covDeriv04 hW_amb hW hW_sub hg hT_kill
      (k := 2) (V := fun a y δ => ω_skew a y (δ 0) (δ 1))
      (fun a δ => (hω_cd a (δ 0) (δ 1)).differentiableOn (by simp))
      (fun δ => hω_eqv (δ 0) (δ 1)) idx
    exact ((hDπ_eqv _).sub (hDπ_eqv _)).sub (hDω_eqv _)
  have hW_eqv : ∀ γ : Fin 4 → Fin 4,
      IsExpEquivariantFamily4 C_mat W (fun a x => ikW4 g (Z_ext a) (ω_skew a) x γ) := by
    intro γ; unfold ikW4 boxProdR4
    have hRl_cd := fun u v w z => contDiffOn_riemannLow4 hU hg_loc.smooth hdet_loc u v w z
    have hR_time : ∀ δ : Fin 4 → Fin 4, ∀ r ∈ W, ∀ t : ℝ,
        riemannTensor04 g (spacetimePoint4 t r) δ = riemannTensor04 g (spacetimePoint4 0 r) δ :=
      fun δ r hr t => hriem_time r (hW_sub hr) t (δ 0) (δ 1) (δ 2) (δ 3)
    have hdR_time : ∀ σ : Fin 4, ∀ r ∈ W, ∀ t : ℝ,
        pderiv4 σ (fun y => riemannTensor04 g y γ) (spacetimePoint4 t r) =
          pderiv4 σ (fun y => riemannTensor04 g y γ) (spacetimePoint4 0 r) :=
      fun σ => time_indep_pderiv4 hW ((hRl_cd (γ 0) (γ 1) (γ 2) (γ 3)).of_le (by simp))
        (hR_time γ) σ
    have hdZ_eqv : ∀ u ρ : Fin 4,
        IsExpEquivariantFamily4 C_mat W (fun a x => pderiv4 u (fun y => Z_ext a y ρ) x) :=
      fun u ρ => (hZ_eqv ρ).pderiv4_all hW (fun a => (hZ_cd a ρ).differentiableOn (by simp)) u
    have hLR1 : IsExpEquivariantFamily4 C_mat W
        (fun a x => ∑ σ : Fin 4, pderiv4 σ (fun y => riemannTensor04 g y γ) x * Z_ext a x σ) :=
      IsExpEquivariantFamily4.finset_sum Finset.univ fun σ _ =>
        (hZ_eqv σ).mul_time_indep (hdR_time σ)
    have hLR2 : IsExpEquivariantFamily4 C_mat W
        (fun a x => ∑ j : Fin 4, ∑ ρ : Fin 4,
          riemannTensor04 g x (Function.update γ j ρ) *
            pderiv4 (γ j) (fun y => Z_ext a y ρ) x) :=
      IsExpEquivariantFamily4.finset_sum Finset.univ fun j _ =>
        IsExpEquivariantFamily4.finset_sum Finset.univ fun ρ _ =>
          (hdZ_eqv (γ j) ρ).mul_time_indep (hR_time (Function.update γ j ρ))
    have hLR_eqv : IsExpEquivariantFamily4 C_mat W
        (fun a x => lieDeriv04 (Z_ext a) 4 (riemannTensor04 g) x γ) := by
      intro a r hr t
      have heq : ∀ b : Fin m, ∀ x : Vec4,
          lieDeriv04 (Z_ext b) 4 (riemannTensor04 g) x γ =
            (∑ σ : Fin 4, pderiv4 σ (fun y => riemannTensor04 g y γ) x * Z_ext b x σ) +
            (∑ j : Fin 4, ∑ ρ : Fin 4,
              riemannTensor04 g x (Function.update γ j ρ) *
                pderiv4 (γ j) (fun y => Z_ext b y ρ) x) := by
        intro b x; unfold lieDeriv04
        congr 1
        · exact Finset.sum_congr rfl fun σ _ => mul_comm _ _
        · exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ρ _ => mul_comm _ _
      simp_rw [heq]
      exact (hLR1.add hLR2) a r hr t
    refine hLR_eqv.sub (IsExpEquivariantFamily4.finset_sum Finset.univ fun σ _ =>
      IsExpEquivariantFamily4.finset_sum Finset.univ fun τ _ => ?_)
    have hgi_t : ∀ r ∈ W, ∀ t : ℝ,
        (g (spacetimePoint4 t r))⁻¹ σ τ = (g (spacetimePoint4 0 r))⁻¹ σ τ :=
      fun r hr t => congr_fun (congr_fun (hginv_time r (hW_sub hr) t) σ) τ
    have hRl_t : ∀ u v w z : Fin 4, ∀ r ∈ W, ∀ t : ℝ,
        riemannLow4 g (spacetimePoint4 t r) u v w z =
          riemannLow4 g (spacetimePoint4 0 r) u v w z :=
      fun u v w z r hr t => hriem_time r (hW_sub hr) t u v w z
    have hB_mul : ∀ (idx2 : Fin 2 → Fin 4) (u v w z : Fin 4),
        IsExpEquivariantFamily4 C_mat W
          (fun a x => ikB4 g (Z_ext a) (ω_skew a) x idx2 * riemannLow4 g x u v w z) := by
      intro idx2 u v w z a r hr t
      have hm := (hB_eqv idx2).mul_time_indep (ϕ := fun y => riemannLow4 g y u v w z)
        (hRl_t u v w z) a r hr t
      dsimp only at hm ⊢
      simp_rw [mul_comm (ikB4 g _ _ _ idx2) (riemannLow4 g _ u v w z)]
      exact hm
    exact ((((hB_mul _ _ _ _ _).add (hB_mul _ _ _ _ _)).add
      (hB_mul _ _ _ _ _)).add (hB_mul _ _ _ _ _)).mul_time_indep hgi_t
  have hbase_cd : ∀ (a : Fin m) (b : ikBaseTransIdx4),
      ContDiffOn ℝ (⊤ : ℕ∞) (ikBaseTransField4 g L (Z_ext a) (ω_skew a) b)
        (stationaryCylinder4 W) := by
    intro a b; rcases b with ⟨u, v⟩ | ⟨⟨u, v⟩ | ⟨u, v, w⟩⟩
    · exact hB_cd a ![u, v]
    · exact hBdot_cd a ![u, v]
    · exact hP_cd a ![u, v, w]
  have hbase_eqv : ∀ b : ikBaseTransIdx4,
      IsExpEquivariantFamily4 C_mat W
        (fun a x => ikBaseTransField4 g L (Z_ext a) (ω_skew a) b x) := by
    intro b; rcases b with ⟨u, v⟩ | ⟨⟨u, v⟩ | ⟨u, v, w⟩⟩
    · exact hB_eqv ![u, v]
    · exact hBdot_eqv ![u, v]
    · exact hP_eqv ![u, v, w]
  refine ⟨fun i => hW_eqv ![i.1, i.2.1, i.2.2.1, i.2.2.2], fun ⟨b, o⟩ => ?_⟩
  cases o with
  | none => exact hbase_eqv b
  | some μ =>
    exact (hbase_eqv b).pderiv4_all hW (fun a => (hbase_cd a b).differentiableOn (by simp)) μ

/-- General 4D tensorial proof of Ionescu–Klainerman Lemma 2.6 orthogonality `(2.8)`
(`∑_β L^β (ℒ_{Z_ext} g)_{αβ} = 0`) requiring **no** time-independence of `Z_ext` when
`htransport_zero` integrates along full 4D geodesics of `L`. -/
lemma ik_orthogonality_of_general_transport4
    {W_amb V_f W_neg W_loc : Set Vec3}
    (_hW_amb : IsOpen W_amb) (hV_f : IsOpen V_f) (hW_loc : IsOpen W_loc)
    (hV_f_sub : V_f ⊆ W_amb) (hW_loc_sub : W_loc ⊆ V_f)
    {g : Sym2Field4}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} {f : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 V_f))
    (hf_stat : ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 f x (stationaryVec4 x) = 0)
    (hsub_neg : ∀ q ∈ V_f, f (spacetimePoint4 0 q) < f (spacetimePoint4 0 q₀) → q ∈ W_neg)
    {Z_neg L Z_ext : VecField4}
    (hZ_kill : IsKillingField4 Z_neg g (stationaryCylinder4 W_neg))
    (hL_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x μ) (stationaryCylinder4 W_loc))
    (hZ_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext x μ) (stationaryCylinder4 W_loc))
    (hL_geod : ∀ x ∈ stationaryCylinder4 W_loc, covDerivVec4 g L L x = 0)
    (hZ_agree : ∀ x ∈ stationaryCylinder4 W_loc,
      f x < f (spacetimePoint4 0 q₀) → Z_ext x = Z_neg x)
    (hZ_jacobi : ∀ x ∈ stationaryCylinder4 W_loc, ∀ μ : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * covDeriv2Covec4 g Z_ext x α β μ =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
          L x α * L x β * riemannLow4 g x μ β α ρ * Z_ext x ρ)
    (htransport_zero : ∀ (N : ℕ) (u : Fin N → Vec4 → ℝ) (A : Vec4 → Fin N → Fin N → ℝ),
      (∀ i : Fin N, DifferentiableOn ℝ (u i) (stationaryCylinder4 W_loc)) →
      (∀ i j : Fin N, ContinuousOn (fun x => A x i j) (stationaryCylinder4 W_loc)) →
      (∀ x ∈ stationaryCylinder4 W_loc,
        f x < f (spacetimePoint4 0 q₀) → ∀ i : Fin N, u i x = 0) →
      (∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin N,
        dirDeriv4 (u i) x (L x) = ∑ j : Fin N, A x i j * u j x) →
      ∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin N, u i x = 0) :
    ∀ x ∈ stationaryCylinder4 W_loc, ∀ α : Fin 4,
      ∑ β : Fin 4, L x β * lieDerivMetric4 Z_ext g x α β = 0 := by
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  let U_loc : Set Vec4 := stationaryCylinder4 W_loc
  have hU_loc : IsOpen U_loc := isOpen_stationaryCylinder4 hW_loc
  have hU_sub_amb : U_loc ⊆ stationaryCylinder4 W_amb :=
    stationaryCylinder4_mono (hW_loc_sub.trans hV_f_sub)
  have hg_loc : IsSmoothLorentzianMetric4 g U_loc :=
    ⟨hU_loc, fun μ ν => (hg.smooth μ ν).mono hU_sub_amb,
     fun x hx => hg.lorentzian x (hU_sub_amb hx)⟩
  have hdet_loc : ∀ x ∈ U_loc, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg_loc.lorentzian x hx).det_neg
  have hf_time : ∀ q ∈ V_f, ∀ t : ℝ, f (spacetimePoint4 t q) = f (spacetimePoint4 0 q) :=
    fun q hq t => scalar_spacetimePoint4_eq_of_stationary hV_f (hf_cd.of_le (by simp)) hf_stat hq t
  have hπ_sub_zero : ∀ x ∈ U_loc, f x < f p₀ → ∀ a b : Fin 4,
      lieDerivMetric4 Z_ext g x a b = 0 := by
    intro x hx hfx a b
    have hf_cont : ContinuousOn f U_loc :=
      hf_cd.continuousOn.mono (stationaryCylinder4_mono hW_loc_sub)
    have hU_sub_open : IsOpen {y ∈ U_loc | f y < f p₀} :=
      hf_cont.isOpen_inter_preimage hU_loc isOpen_Iio
    have hevZ : ∀ ρ : Fin 4, (fun z => Z_ext z ρ) =ᶠ[𝓝 x] (fun z => Z_neg z ρ) := by
      intro ρ
      filter_upwards [hU_sub_open.mem_nhds ⟨hx, hfx⟩] with z hz
      exact congr_fun (hZ_agree z hz.1 hz.2) ρ
    have hx_neg : x ∈ stationaryCylinder4 W_neg := by
      have hq_Vf : spatialProj4 x ∈ V_f := hW_loc_sub hx
      have hf0 : f (spacetimePoint4 0 (spatialProj4 x)) < f p₀ := by
        rw [← hf_time (spatialProj4 x) hq_Vf (x 0), spacetimePoint4_eta]; exact hfx
      exact hsub_neg (spatialProj4 x) hq_Vf hf0
    unfold lieDerivMetric4
    simp_rw [pderiv4_eq_of_eventuallyEq (hevZ _) _, hZ_agree x hx hfx]
    exact hZ_kill.killing x hx_neg a b
  let Z_cov : Tensor04 1 := fun y idx => covectorLower4 g Z_ext y (idx 0)
  have hZ_cov_cd : ∀ γ : Fin 1 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Z_cov y γ) U_loc :=
    fun γ => ContDiffOn.sum fun μ _ => (hg_loc.smooth (γ 0) μ).mul (hZ_cd μ)
  have hDZ_cd : ∀ γ : Fin 2 → Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => covDeriv04 g 1 Z_cov y γ) U_loc :=
    contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc hZ_cov_cd
  have hDZ_eq : ∀ y : Vec4, ∀ a b : Fin 4,
      covDeriv04 g 1 Z_cov y ![a, b] = covDerivCovec4 g Z_ext y a b := by
    intro y a b
    have hc : (![a, b] : Fin 2 → Fin 4) = Fin.cons a ![b] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, Fin.sum_univ_one]
    have hu : ∀ τ : Fin 4, Function.update (![b] : Fin 1 → Fin 4) 0 τ = ![τ] := by
      intro τ; ext i; fin_cases i; simp
    simp_rw [Matrix.cons_val_zero, hu]; rfl
  have hDDZ_eq : ∀ y : Vec4, ∀ u a b : Fin 4,
      covDeriv04 g 2 (covDeriv04 g 1 Z_cov) y ![u, a, b] = covDeriv2Covec4 g Z_ext y u a b := by
    intro y u a b
    have hc : (![u, a, b] : Fin 3 → Fin 4) = Fin.cons u ![a, b] := by ext i; fin_cases i <;> rfl
    rw [hc, covDeriv04_cons, Fin.sum_univ_two]
    have hu0 : ∀ τ : Fin 4, Function.update (![a, b] : Fin 2 → Fin 4) 0 τ = ![τ, b] := by
      intro τ; ext i; fin_cases i <;> simp
    have hu1 : ∀ τ : Fin 4, Function.update (![a, b] : Fin 2 → Fin 4) 1 τ = ![a, τ] := by
      intro τ; ext i; fin_cases i <;> simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    simp_rw [hu0, hu1, hDZ_eq, ← Finset.sum_add_distrib]; rfl
  have hπ_eq_DZ : ∀ y ∈ U_loc, ∀ a b : Fin 4,
      lieDerivMetric4 Z_ext g y a b =
        covDeriv04 g 1 Z_cov y ![a, b] + covDeriv04 g 1 Z_cov y ![b, a] := by
    intro y hy a b
    rw [hDZ_eq, hDZ_eq]
    exact (covDerivCovec4_add_swap_eq_lieDerivMetric4 hg_loc
      (fun μ => (hZ_cd μ).of_le (by simp)) hy a b).symm
  let w_cov : Tensor04 1 := fun y idx => ∑ β : Fin 4, L y β * covDeriv04 g 1 Z_cov y ![idx 0, β]
  have hw_cov_cd : ∀ γ : Fin 1 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => w_cov y γ) U_loc :=
    fun γ => ContDiffOn.sum fun β _ => (hL_cd β).mul (hDZ_cd ![γ 0, β])
  let V_scal : Vec4 → ℝ := fun y => ∑ α : Fin 4, L y α * w_cov y ![α]
  have hV_scal_eq : ∀ y : Vec4,
      V_scal y = ∑ α : Fin 4, ∑ β : Fin 4, L y α * L y β * covDerivCovec4 g Z_ext y α β := by
    intro y; dsimp [V_scal, w_cov]; simp_rw [hDZ_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have hV_scal_cd : ContDiffOn ℝ (⊤ : ℕ∞) V_scal U_loc :=
    ContDiffOn.sum fun α _ => (hL_cd α).mul (hw_cov_cd ![α])
  have hV_scal_sub : ∀ x ∈ U_loc, f x < f p₀ → V_scal x = 0 := by
    intro x hx hfx
    have h2 : 2 * V_scal x =
        ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * lieDerivMetric4 Z_ext g x α β := by
      simp_rw [hπ_eq_DZ x hx, hDZ_eq]; rw [hV_scal_eq]; simp only [Fin.sum_univ_four]; ring
    have hsum0 : ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * lieDerivMetric4 Z_ext g x α β = 0 :=
      Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => by
        rw [hπ_sub_zero x hx hfx α β, mul_zero]
    linarith
  have hV_scal_ode : ∀ x ∈ U_loc, dirDeriv4 V_scal x (L x) = 0 := by
    intro x hx
    have h1 := dirDeriv4_contract_vec_tensor1 hg_loc
      (fun μ => (hL_cd μ).of_le (by simp))
      (fun γ => (hw_cov_cd γ).of_le (by simp)) hx
    change dirDeriv4 V_scal x (L x) = _ at h1
    rw [h1]
    have hgeod0 : ∑ β : Fin 4, covDerivVec4 g L L x β * w_cov x ![β] = 0 :=
      Finset.sum_eq_zero fun β _ => by simp [congr_fun (hL_geod x hx) β]
    rw [hgeod0, zero_add]
    have h2 : (∑ μ : Fin 4, ∑ α : Fin 4, L x μ * L x α * covDeriv04 g 1 w_cov x ![μ, α]) =
        ∑ α : Fin 4, L x α *
          ((∑ β : Fin 4, covDerivVec4 g L L x β * covDeriv04 g 1 Z_cov x ![α, β]) +
           (∑ μ : Fin 4, ∑ β : Fin 4,
              L x μ * L x β * covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![μ, α, β])) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hα := dirDeriv4_contract_vec_tensor2 hg_loc
        (fun μ => (hL_cd μ).of_le (by simp))
        (fun γ => (hDZ_cd γ).of_le (by simp)) hx α
      have hcov_w : (∑ μ : Fin 4, L x μ * covDeriv04 g 1 w_cov x ![μ, α]) =
          dirDeriv4 (fun y => ∑ β : Fin 4, L y β * covDeriv04 g 1 Z_cov y ![α, β]) x (L x) -
            ∑ τ : Fin 4, (∑ μ : Fin 4, L x μ * christoffel4 g x τ μ α) *
              (∑ β : Fin 4, L x β * covDeriv04 g 1 Z_cov x ![τ, β]) := by
        unfold dirDeriv4
        have hcw : ∀ μ : Fin 4, covDeriv04 g 1 w_cov x ![μ, α] =
            pderiv4 μ (fun y => ∑ β : Fin 4, L y β * covDeriv04 g 1 Z_cov y ![α, β]) x -
              ∑ τ : Fin 4, christoffel4 g x τ μ α *
                (∑ β : Fin 4, L x β * covDeriv04 g 1 Z_cov x ![τ, β]) := by
          intro μ
          have hc : (![μ, α] : Fin 2 → Fin 4) = Fin.cons μ ![α] := by ext i; fin_cases i <;> rfl
          rw [hc, covDeriv04_cons, Fin.sum_univ_one]
          have hu : ∀ τ : Fin 4, Function.update (![α] : Fin 1 → Fin 4) 0 τ = ![τ] := by
            intro τ; ext i; fin_cases i; simp
          simp_rw [Matrix.cons_val_zero, hu]; rfl
        simp_rw [hcw]; simp only [Fin.sum_univ_four]; ring
      have hmul : (∑ μ : Fin 4, L x μ * L x α * covDeriv04 g 1 w_cov x ![μ, α]) =
          L x α * ∑ μ : Fin 4, L x μ * covDeriv04 g 1 w_cov x ![μ, α] := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ => by ring
      rw [hmul, hcov_w, hα]
    rw [h2]
    have hgeod2 : ∀ α : Fin 4,
        ∑ β : Fin 4, covDerivVec4 g L L x β * covDeriv04 g 1 Z_cov x ![α, β] = 0 :=
      fun α => Finset.sum_eq_zero fun β _ => by simp [congr_fun (hL_geod x hx) β]
    simp_rw [hgeod2, zero_add, hDDZ_eq]
    have hswap : (∑ α : Fin 4, L x α *
        ∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv2Covec4 g Z_ext x μ α β) =
        ∑ β : Fin 4, L x β *
          ∑ μ : Fin 4, ∑ α : Fin 4, L x μ * L x α * covDeriv2Covec4 g Z_ext x μ α β := by
      simp only [Fin.sum_univ_four]; ring
    rw [hswap]
    simp_rw [hZ_jacobi x hx]
    have hpull : (∑ β : Fin 4, L x β * ∑ μ : Fin 4, ∑ α : Fin 4, ∑ ρ : Fin 4,
        L x μ * L x α * riemannLow4 g x β α μ ρ * Z_ext x ρ) =
        ∑ β : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
          L x β * L x μ * L x α * riemannLow4 g x β α μ ρ * Z_ext x ρ := by
      refine Finset.sum_congr rfl fun β _ => ?_
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun ρ _ => by ring
    rw [hpull]
    have hsw : (∑ β : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
        L x β * L x μ * L x α * riemannLow4 g x β α μ ρ * Z_ext x ρ) =
        -(∑ β : Fin 4, ∑ α : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
          L x β * L x μ * L x α * riemannLow4 g x β α μ ρ * Z_ext x ρ) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [riemannLow4_skew12 hg_loc hx β α μ ρ]; ring
    linarith
  have h11 : ∀ x ∈ U_loc,
      ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * covDerivCovec4 g Z_ext x α β = 0 := by
    intro x hx; rw [← hV_scal_eq]
    exact htransport_zero 1 (fun _ => V_scal) (fun _ _ _ => 0)
      (fun _ => hV_scal_cd.differentiableOn (by simp))
      (fun _ _ => continuousOn_const)
      (fun y hy hfy _ => hV_scal_sub y hy hfy)
      (fun y hy _ => by simp [hV_scal_ode y hy])
      x hx 0
  let π_T : Tensor04 2 := fun y idx => lieDerivMetric4 Z_ext g y (idx 0) (idx 1)
  have hπ_T_cd : ∀ γ : Fin 2 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => π_T y γ) U_loc := by
    intro γ
    refine ((hDZ_cd ![γ 0, γ 1]).add (hDZ_cd ![γ 1, γ 0])).congr fun y hy => ?_
    exact hπ_eq_DZ y hy (γ 0) (γ 1)
  let v_vec : Fin 4 → Vec4 → ℝ := fun α y => ∑ β : Fin 4, L y β * π_T y ![α, β]
  have hv_cd : ∀ α : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (v_vec α) U_loc := fun α =>
    ContDiffOn.sum fun β _ => (hL_cd β).mul (hπ_T_cd ![α, β])
  let A_v : Vec4 → Fin 4 → Fin 4 → ℝ := fun x α τ =>
    (∑ μ : Fin 4, L x μ * christoffel4 g x τ μ α) - covDerivVecSlot4 g L x τ α
  have hA_v_cont : ∀ α τ : Fin 4, ContinuousOn (fun x => A_v x α τ) U_loc := by
    intro α τ; dsimp [A_v]; unfold covDerivVecSlot4
    refine ContDiffOn.continuousOn (𝕜 := ℝ) (n := (⊤ : ℕ∞)) ?_
    refine (ContDiffOn.sum fun μ _ => (hL_cd μ).mul
      (contDiffOn_christoffel4 hU_loc hg_loc.smooth hdet_loc τ μ α)).sub ?_
    exact (contDiffOn_pderiv4_top α hU_loc (hL_cd τ)).add
      (ContDiffOn.sum fun σ _ =>
        (contDiffOn_christoffel4 hU_loc hg_loc.smooth hdet_loc τ α σ).mul (hL_cd σ))
  have hv_ode : ∀ x ∈ U_loc, ∀ α : Fin 4,
      dirDeriv4 (v_vec α) x (L x) = ∑ τ : Fin 4, A_v x α τ * v_vec τ x := by
    intro x hx α
    have hdir := dirDeriv4_contract_vec_tensor2 hg_loc
      (fun μ => (hL_cd μ).of_le (by simp))
      (fun γ => (hπ_T_cd γ).of_le (by simp)) hx α
    change dirDeriv4 (v_vec α) x (L x) - _ = _ at hdir
    have hgeod0 : ∑ β : Fin 4, covDerivVec4 g L L x β * π_T x ![α, β] = 0 :=
      Finset.sum_eq_zero fun β _ => by simp [congr_fun (hL_geod x hx) β]
    rw [hgeod0, zero_add] at hdir
    have hdV0 : pderiv4 α (fun y => ∑ μ : Fin 4, ∑ β : Fin 4,
        L y μ * L y β * covDeriv04 g 1 Z_cov y ![μ, β]) x = 0 := by
      have hev : (fun y => ∑ μ : Fin 4, ∑ β : Fin 4,
          L y μ * L y β * covDeriv04 g 1 Z_cov y ![μ, β]) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hU_loc.mem_nhds hx] with y hy
        simpa [hDZ_eq] using h11 y hy
      rw [pderiv4_eq_of_eventuallyEq hev α, pderiv4_const]
    rw [pderiv4_double_contract_vec_tensor2 hg_loc
      (fun μ => (hL_cd μ).of_le (by simp))
      (fun γ => (hDZ_cd γ).of_le (by simp)) hx α] at hdV0
    have hDα_DZ :
        (∑ μ : Fin 4, ∑ β : Fin 4,
          L x μ * L x β * covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![α, μ, β]) =
        -∑ τ : Fin 4, covDerivVecSlot4 g L x τ α * v_vec τ x := by
      dsimp [v_vec, π_T]; simp_rw [hπ_eq_DZ x hx]
      simp only [Fin.sum_univ_four] at hdV0 ⊢; linarith
    have hDπ_split : ∀ μ β : Fin 4,
        covDeriv04 g 2 π_T x ![μ, α, β] =
          covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![μ, α, β] +
          covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![μ, β, α] := by
      intro μ β
      have hc : (![μ, α, β] : Fin 3 → Fin 4) = Fin.cons μ ![α, β] := by ext i; fin_cases i <;> rfl
      have hc' : (![μ, β, α] : Fin 3 → Fin 4) = Fin.cons μ ![β, α] := by ext i; fin_cases i <;> rfl
      rw [hc, covDeriv04_cons, covDeriv04_cons, hc', covDeriv04_cons]
      have hev : (fun y => π_T y ![α, β]) =ᶠ[𝓝 x]
          (fun y => covDeriv04 g 1 Z_cov y ![α, β] + covDeriv04 g 1 Z_cov y ![β, α]) := by
        filter_upwards [hU_loc.mem_nhds hx] with y hy
        exact hπ_eq_DZ y hy α β
      have hd1 : DifferentiableAt ℝ (fun y => covDeriv04 g 1 Z_cov y ![α, β]) x :=
        (((hDZ_cd ![α, β]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt
          one_ne_zero
      have hd2 : DifferentiableAt ℝ (fun y => covDeriv04 g 1 Z_cov y ![β, α]) x :=
        (((hDZ_cd ![β, α]).contDiffAt (hU_loc.mem_nhds hx)).of_le (by simp)).differentiableAt
          one_ne_zero
      rw [pderiv4_eq_of_eventuallyEq hev μ, pderiv4_add hd1 hd2 μ,
          Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have hu0 : ∀ (p q τ : Fin 4), Function.update (![p, q] : Fin 2 → Fin 4) 0 τ = ![τ, q] := by
        intro p q τ; ext i; fin_cases i <;> simp
      have hu1 : ∀ (p q τ : Fin 4), Function.update (![p, q] : Fin 2 → Fin 4) 1 τ = ![p, τ] := by
        intro p q τ; ext i; fin_cases i <;> simp
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      simp_rw [hu0, hu1]; dsimp [π_T]; simp_rw [hπ_eq_DZ x hx]
      simp only [Fin.sum_univ_four]; ring
    have hcomm_Z : ∀ μ β : Fin 4,
        covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![μ, α, β] =
          covDeriv04 g 2 (covDeriv04 g 1 Z_cov) x ![α, μ, β] -
            ∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ := by
      intro μ β
      have hr := covDeriv04_comm hg_loc (fun γ => (hZ_cov_cd γ).of_le (by simp)) hx μ α ![β]
      have hc1 : Fin.cons μ (Fin.cons α ![β]) = ![μ, α, β] := by ext i; fin_cases i <;> rfl
      have hc2 : Fin.cons α (Fin.cons μ ![β]) = ![α, μ, β] := by ext i; fin_cases i <;> rfl
      rw [hc1, hc2, Fin.sum_univ_one] at hr
      have hu : ∀ τ : Fin 4, Function.update (![β] : Fin 1 → Fin 4) 0 τ = ![τ] := by
        intro τ; ext i; fin_cases i; simp
      simp_rw [Matrix.cons_val_zero, hu] at hr
      have hlow : (∑ τ : Fin 4, riemann4 g x τ β μ α * Z_cov x ![τ]) =
          ∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ := by
        dsimp [Z_cov]; unfold covectorLower4 riemannLow4
        have hgs : ∀ τ ρ : Fin 4, g x τ ρ = g x ρ τ := fun τ ρ => by
          have := congr_fun (congr_fun (hg_loc.lorentzian x hx).symm ρ) τ
          simpa [Matrix.transpose_apply] using this
        simp only [Fin.sum_univ_four]
        simp_rw [hgs 0 1, hgs 0 2, hgs 0 3, hgs 1 2, hgs 1 3, hgs 2 3]; ring
      rw [hlow] at hr; linarith
    have hDπ_sum :
        (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv04 g 2 π_T x ![μ, α, β]) =
        -∑ τ : Fin 4, covDerivVecSlot4 g L x τ α * v_vec τ x := by
      simp_rw [hDπ_split, hcomm_Z, hDDZ_eq]
      have hjac := hZ_jacobi x hx α
      have hR_cancel :
          (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β *
            ((-∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ) +
              covDeriv2Covec4 g Z_ext x μ β α)) = 0 := by
        have hsplit_c :
            (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β *
              ((-∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ) +
                covDeriv2Covec4 g Z_ext x μ β α)) =
            -(∑ μ : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
                L x μ * L x β * riemannLow4 g x ρ β μ α * Z_ext x ρ) +
             (∑ μ : Fin 4, ∑ β : Fin 4,
                L x μ * L x β * covDeriv2Covec4 g Z_ext x μ β α) := by
          rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun β _ => ?_
          have hm : L x μ * L x β *
              ((-∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ) +
                covDeriv2Covec4 g Z_ext x μ β α) =
              L x μ * L x β * covDeriv2Covec4 g Z_ext x μ β α -
                (L x μ * L x β) * ∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ := by ring
          rw [hm, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun ρ _ => by ring
        rw [hsplit_c, hjac]
        have hsw_R :
            (∑ μ : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
              L x μ * L x β * riemannLow4 g x ρ β μ α * Z_ext x ρ) =
            (∑ μ : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
              L x μ * L x β * riemannLow4 g x α β μ ρ * Z_ext x ρ) := by
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun β _ =>
            Finset.sum_congr rfl fun ρ _ => ?_
          rw [← riemannLow4_pair_symm hg_loc hx ρ μ β α,
              riemannLow4_skew12 hg_loc hx α β ρ μ, riemannLow4_skew34 g x α β μ ρ]
          ring
        rw [hsw_R]; ring
      have hsplit2 :
          (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β *
            (covDeriv2Covec4 g Z_ext x α μ β -
              ∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ +
              covDeriv2Covec4 g Z_ext x μ β α)) =
          (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β * covDeriv2Covec4 g Z_ext x α μ β) +
          (∑ μ : Fin 4, ∑ β : Fin 4, L x μ * L x β *
            ((-∑ ρ : Fin 4, riemannLow4 g x ρ β μ α * Z_ext x ρ) +
              covDeriv2Covec4 g Z_ext x μ β α)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun β _ => by ring
      simp_rw [hDDZ_eq] at hDα_DZ
      rw [hsplit2, hDα_DZ, hR_cancel, add_zero]
    rw [hDπ_sum] at hdir
    dsimp [A_v, v_vec] at hdir ⊢
    simp only [Fin.sum_univ_four] at hdir ⊢; linarith
  exact htransport_zero 4 v_vec A_v
    (fun α => (hv_cd α).differentiableOn (by simp))
    hA_v_cont
    (fun y hy hfy α => Finset.sum_eq_zero fun β _ => by
      dsimp [π_T]; rw [hπ_sub_zero y hy hfy α β, mul_zero])
    hv_ode

set_option maxHeartbeats 1600000 in
/-- Transverse 4D geodesic flowbox extension of an `m`-tuple of Killing vector fields
`Z_neg : Fin m → VecField4` satisfying `[T, Z_neg a] = ∑_b C_mat a b • Z_neg b` across
`{f = f(0, q₀)}` via the 4D Jacobi ODE `(2.3)` and auxiliary skew-2-form transport `(2.9)`. -/
lemma exists_coupled_flowbox_candidates4
    {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ)
    {W_amb V_f W_neg : Set Vec3}
    (hW_amb : IsOpen W_amb) (hV_f : IsOpen V_f) (hW_neg : IsOpen W_neg)
    (hV_f_sub : V_f ⊆ W_amb) (hW_neg_sub : W_neg ⊆ V_f)
    {g : Sym2Field4}
    (hg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} (hq₀ : q₀ ∈ V_f)
    {f : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 V_f))
    (hf_stat : ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 f x (stationaryVec4 x) = 0)
    (hf_grad : ∃ μ : Fin 4, pderiv4 μ f (spacetimePoint4 0 q₀) ≠ 0)
    (hsub_neg : ∀ q ∈ V_f, f (spacetimePoint4 0 q) < f (spacetimePoint4 0 q₀) → q ∈ W_neg)
    {Z_neg : Fin m → VecField4}
    (hZ_kill : ∀ a : Fin m, IsKillingField4 (Z_neg a) g (stationaryCylinder4 W_neg))
    (hZ_comm : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_neg, ∀ μ : Fin 4,
      lieBracket4 stationaryVec4 (Z_neg a) x μ = ∑ b : Fin m, C_mat a b * Z_neg b x μ) :
    ∃ (W_loc : Set Vec3) (L : VecField4) (Z_ext : Fin m → VecField4)
      (ω_skew : Fin m → Sym2Field4),
      IsOpen W_loc ∧ q₀ ∈ W_loc ∧ W_loc ⊆ V_f ∧
      (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => L x μ) (stationaryCylinder4 W_loc)) ∧
      (∀ (a : Fin m) (μ : Fin 4),
        ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext a x μ) (stationaryCylinder4 W_loc)) ∧
      (∀ (a : Fin m) (α β : Fin 4),
        ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ω_skew a x α β) (stationaryCylinder4 W_loc)) ∧
      (∀ q ∈ W_loc, ∀ t : ℝ, L (spacetimePoint4 t q) = L (spacetimePoint4 0 q)) ∧
      (∀ μ : Fin 4, IsExpEquivariantFamily4 C_mat W_loc (fun a x => Z_ext a x μ)) ∧
      (∀ α β : Fin 4, IsExpEquivariantFamily4 C_mat W_loc (fun a x => ω_skew a x α β)) ∧
      (∀ x ∈ stationaryCylinder4 W_loc, covDerivVec4 g L L x = 0) ∧
      (∀ a : Fin m, ∀ x ∈ stationaryCylinder4 W_loc,
        f x < f (spacetimePoint4 0 q₀) → Z_ext a x = Z_neg a x) ∧
      (∀ a : Fin m, ∀ x ∈ stationaryCylinder4 W_loc,
        f x < f (spacetimePoint4 0 q₀) → ∀ α β : Fin 4, ω_skew a x α β = 0) ∧
      (∀ a : Fin m, ∀ x ∈ stationaryCylinder4 W_loc,
        ∀ α β : Fin 4, ω_skew a x β α = -ω_skew a x α β) ∧
      (∀ a : Fin m, ∀ x ∈ stationaryCylinder4 W_loc, ∀ μ : Fin 4,
        ∑ α : Fin 4, ∑ β : Fin 4, L x α * L x β * covDeriv2Covec4 g (Z_ext a) x α β μ =
          ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
            L x α * L x β * riemannLow4 g x μ β α ρ * Z_ext a x ρ) ∧
      (∀ a : Fin m, ∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4,
        covDerivSym2Along4 g (L x) (ω_skew a) x α β =
          ∑ ρ : Fin 4,
            (lieDerivMetric4 (Z_ext a) g x α ρ * covDerivVecSlot4 g L x ρ β -
             lieDerivMetric4 (Z_ext a) g x β ρ * covDerivVecSlot4 g L x ρ α)) ∧
      (∀ (N : ℕ) (u : Fin N → Vec4 → ℝ) (A : Vec4 → Fin N → Fin N → ℝ),
        (∀ i : Fin N, DifferentiableOn ℝ (u i) (stationaryCylinder4 W_loc)) →
        (∀ i j : Fin N, ContinuousOn (fun x => A x i j) (stationaryCylinder4 W_loc)) →
        (∀ x ∈ stationaryCylinder4 W_loc,
          f x < f (spacetimePoint4 0 q₀) → ∀ i : Fin N, u i x = 0) →
        (∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin N,
          dirDeriv4 (u i) x (L x) = ∑ j : Fin N, A x i j * u j x) →
        ∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin N, u i x = 0) ∧
      0 < dirDeriv4 f (spacetimePoint4 0 q₀) (L (spacetimePoint4 0 q₀)) := by
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  have hUV_open : IsOpen (stationaryCylinder4 V_f) := isOpen_stationaryCylinder4 hV_f
  have hUW_amb_open : IsOpen (stationaryCylinder4 W_amb) := isOpen_stationaryCylinder4 hW_amb
  have hUW_neg_open : IsOpen (stationaryCylinder4 W_neg) := isOpen_stationaryCylinder4 hW_neg
  have hdet_amb : ∀ x ∈ stationaryCylinder4 W_amb, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg.lorentzian x hx).det_neg
  obtain ⟨hg_time, hginv_time, hchris_time, hriem_time⟩ :=
    stationary_metric_jets_time_indep hW_amb hg hT_kill
  have hf_time : ∀ q ∈ V_f, ∀ t : ℝ, f (spacetimePoint4 t q) = f (spacetimePoint4 0 q) :=
    fun q hq t => scalar_spacetimePoint4_eq_of_stationary hV_f (hf_cd.of_le (by simp)) hf_stat hq t
  have hZ_neg_eqv : ∀ μ : Fin 4,
      IsExpEquivariantFamily4 C_mat W_neg (fun a x => Z_neg a x μ) :=
    isExpEquivariant_of_lieBracket_stationary4 C_mat hW_neg
      (fun a μ => ((hZ_kill a).smooth μ).differentiableOn (by simp)) hZ_comm
  obtain ⟨V_q', Ψ, G, L_all, r_y1, δ₁, hV_q'_open, hq0_Vq', hVq'_sub_Vf,
      hr_y1_pos, hδ₁_pos, hΨ0, hGq0, hG_cd, hq_box_cd, hΨG_box, hΨG,
      hL_all_cd, hL_all_time, hL_all_geod, hΨ_s_deriv, hf_strict_mono, hLf_pos⟩ :=
    exists_stationary_transverse_geodesic_flowbox hW_amb hV_f hV_f_sub hg hT_kill hq₀
      hf_cd hf_stat hf_grad
  let q_box : (Fin 2 → ℝ) × ℝ → Vec3 := fun p => Ψ (mkFlowZ p.1 p.2)
  let pairG : Vec3 → (Fin 2 → ℝ) × ℝ := fun q => (projFlowY (G q), G q 2)
  have hpairG_cd : ContDiffOn ℝ (⊤ : ℕ∞) pairG V_q' :=
    (contDiff_projFlowY.comp_contDiffOn hG_cd).prodMk
      ((coordCLM3 2).contDiff.comp_contDiffOn hG_cd)
  have hq_box_maps_Vq' : MapsTo q_box (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) V_q' :=
    fun p hp => (hΨG_box p.1 hp.1 p.2 hp.2).1
  have hq_box_maps_amb : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box p))
      (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) (stationaryCylinder4 W_amb) :=
    fun _ hp => by simpa [stationaryCylinder4] using hV_f_sub (hVq'_sub_Vf (hq_box_maps_Vq' hp))
  have hx_Vq'_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box p))
      (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) :=
    contDiff_spacetimePoint4_zero.comp_contDiffOn hq_box_cd
  have hx_maps_Vq' : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box p))
      (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) (stationaryCylinder4 V_q') :=
    fun _ hp => by simpa [stationaryCylinder4] using hq_box_maps_Vq' hp
  -- Step 0: Smooth 4D geodesic time coordinate `t_geod(y, s)` with `dt_geod/ds = L_all(0, q_box(y, s)) 0`
  let A_time : (Fin 2 → ℝ) × ℝ → Fin 2 → Fin 2 → ℝ :=
    fun p i j =>
      if i = 0 ∧ j = 1 then L_all (spacetimePoint4 0 (q_box p)) 0 else 0
  have hA_time_cd : ∀ i j : Fin 2,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => A_time p i j)
        (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) := by
    intro i j; dsimp only [A_time]
    split_ifs
    · exact (hL_all_cd 0).comp hx_Vq'_cd hx_maps_Vq'
    · exact contDiffOn_const
  obtain ⟨r_ode0, δ_ode0, hr_ode0_pos, hδ_ode0_pos, hδ_ode0_lt, hball_ode0, hfund0⟩ :=
    exists_smooth_linear_ode_fundamental_fin isOpen_ball (mem_ball_self hr_y1_pos)
      hδ₁_pos hA_time_cd
  have h0_mem_d0 : (0 : ℝ) ∈ Ioo (-δ_ode0) δ_ode0 := ⟨by linarith, by linarith⟩
  obtain ⟨Φ_t, hΦ_t_cd, hΦ_t_init, hΦ_t_ode⟩ :=
    hfund0 δ_ode0 0 hδ_ode0_pos le_rfl h0_mem_d0
  let t_geod : (Fin 2 → ℝ) × ℝ → ℝ := fun p => Φ_t 1 p 0
  have ht_geod_cd : ContDiffOn ℝ (⊤ : ℕ∞) t_geod
      (ball (0 : Fin 2 → ℝ) r_ode0 ×ˢ Ioo (-δ_ode0) δ_ode0) := hΦ_t_cd 1 0
  have hΦ_t_one : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_ode0, ∀ s ∈ Ioo (-δ_ode0) δ_ode0,
      Φ_t 1 (y, s) 1 = 1 := by
    intro y hy s hs
    have hu1 : ∀ τ ∈ Ioo (-δ_ode0) δ_ode0, ∀ _ : Fin 1,
        HasDerivAt (fun r => Φ_t 1 (y, r) 1) (∑ _ : Fin 1, (0 : ℝ) * Φ_t 1 (y, τ) 1) τ := by
      intro τ hτ _
      have hd := hΦ_t_ode 1 y hy τ hτ 1
      refine hd.congr_deriv ?_
      simp [A_time]
    have hu2 : ∀ τ ∈ Ioo (-δ_ode0) δ_ode0, ∀ _ : Fin 1,
        HasDerivAt (fun _ : ℝ => (1 : ℝ)) (∑ _ : Fin 1, (0 : ℝ) * (1 : ℝ)) τ := by
      intro τ _ _; simp; exact hasDerivAt_const τ 1
    have hinit : (fun _ : Fin 1 => Φ_t 1 (y, 0) 1) = fun _ : Fin 1 => (1 : ℝ) := by
      ext _; rw [hΦ_t_init 1 y hy]; simp [basisVecFin]
    exact congr_fun (linear_ode_fin_unique_on_Ioo h0_mem_d0
      (fun _ _ => continuousOn_const) hinit hu1 hu2 s hs) 0
  have ht_geod_deriv : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_ode0, ∀ s ∈ Ioo (-δ_ode0) δ_ode0,
      HasDerivAt (fun τ => t_geod (y, τ)) (L_all (spacetimePoint4 0 (q_box (y, s))) 0) s := by
    intro y hy s hs
    have hd := hΦ_t_ode 1 y hy s hs 0
    refine hd.congr_deriv ?_
    rw [Fin.sum_univ_two]
    simp [A_time, hΦ_t_one y hy s hs]
  let γ_geod4 : ℝ → (Fin 2 → ℝ) → ℝ → Vec4 :=
    fun t₀ y s => spacetimePoint4 (t₀ + t_geod (y, s)) (q_box (y, s))
  have hγ_geod4_deriv : ∀ (t₀ : ℝ), ∀ y ∈ ball (0 : Fin 2 → ℝ) r_ode0,
      ∀ s ∈ Ioo (-δ_ode0) δ_ode0, ∀ {h : Vec4 → ℝ},
        DifferentiableAt ℝ h (γ_geod4 t₀ y s) →
        HasDerivAt (fun τ => h (γ_geod4 t₀ y τ))
          (dirDeriv4 h (γ_geod4 t₀ y s) (L_all (γ_geod4 t₀ y s))) s := by
    intro t₀ y hy s hs h hh_diff
    have hy_y1 : y ∈ ball (0 : Fin 2 → ℝ) r_y1 := hball_ode0 hy
    have hs_d1 : s ∈ Ioo (-δ₁) δ₁ :=
      ⟨by linarith [hs.1, hδ_ode0_lt], by linarith [hs.2, hδ_ode0_lt]⟩
    have hcurve : ∀ α : Fin 4,
        HasDerivAt (fun τ => γ_geod4 t₀ y τ α) (L_all (γ_geod4 t₀ y s) α) s := by
      intro α
      have hL_eq : L_all (γ_geod4 t₀ y s) = L_all (spacetimePoint4 0 (q_box (y, s))) :=
        hL_all_time (q_box (y, s)) (t₀ + t_geod (y, s))
      rw [hL_eq]
      refine Fin.cases ?_ ?_ α
      · simpa [γ_geod4, spacetimePoint4] using (ht_geod_deriv y hy s hs).const_add t₀
      · intro i
        simpa [γ_geod4, spacetimePoint4] using hΨ_s_deriv y hy_y1 s hs_d1 i
    exact hasDerivAt_comp_vec4_curve hh_diff hcurve
  -- Step 1: 8-component Jacobi candidate `Z_ext : Fin m → VecField4`
  let e8 : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let A_jac : (Fin 2 → ℝ) × ℝ → Fin 8 → Fin 8 → ℝ :=
    fun p i j =>
      let x := spacetimePoint4 0 (q_box p)
      match e8.symm i, e8.symm j with
      | Sum.inl μ, Sum.inl ν => ∑ β : Fin 4, L_all x β * christoffel4 g x ν β μ
      | Sum.inl μ, Sum.inr ν => if ν = μ then 1 else 0
      | Sum.inr μ, Sum.inl ν =>
          ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
            L_all x α * L_all x β * riemannLow4 g x μ β α ρ * (g x)⁻¹ ρ ν
      | Sum.inr μ, Sum.inr ν => ∑ α : Fin 4, L_all x α * christoffel4 g x ν α μ
  have hsub_0_1 : ball (0 : Fin 2 → ℝ) r_ode0 ×ˢ Ioo (-δ_ode0) δ_ode0 ⊆
      ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁ := fun p hp =>
    ⟨hball_ode0 hp.1, ⟨by linarith [hp.2.1, hδ_ode0_lt], by linarith [hp.2.2, hδ_ode0_lt]⟩⟩
  have hA_jac_cd : ∀ i j : Fin 8,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => A_jac p i j)
        (ball (0 : Fin 2 → ℝ) r_ode0 ×ˢ Ioo (-δ_ode0) δ_ode0) := by
    intro i j
    have hx_cd := hx_Vq'_cd.mono hsub_0_1
    have h_Vq' : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box p))
        (ball (0 : Fin 2 → ℝ) r_ode0 ×ˢ Ioo (-δ_ode0) δ_ode0) (stationaryCylinder4 V_q') :=
      fun _ hp => hx_maps_Vq' (hsub_0_1 hp)
    have h_amb : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box p))
        (ball (0 : Fin 2 → ℝ) r_ode0 ×ˢ Ioo (-δ_ode0) δ_ode0) (stationaryCylinder4 W_amb) :=
      fun _ hp => hq_box_maps_amb (hsub_0_1 hp)
    dsimp only [A_jac]
    cases e8.symm i with
    | inl μ =>
      cases e8.symm j with
      | inl ν =>
        dsimp only
        exact ContDiffOn.sum fun β _ =>
          ((hL_all_cd β).comp hx_cd h_Vq').mul
            ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb ν β μ).comp hx_cd h_amb)
      | inr _ => dsimp only; exact contDiffOn_const
    | inr μ =>
      cases e8.symm j with
      | inl ν =>
        dsimp only
        exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ => ContDiffOn.sum fun ρ _ =>
          ((((hL_all_cd α).comp hx_cd h_Vq').mul
            ((hL_all_cd β).comp hx_cd h_Vq')).mul
            ((contDiffOn_riemannLow4 hUW_amb_open hg.smooth hdet_amb μ β α ρ).comp hx_cd h_amb)).mul
            ((contDiffOn_matrix_inv_entry4 hUW_amb_open hg.smooth hdet_amb ρ ν).comp hx_cd h_amb)
      | inr ν =>
        dsimp only
        exact ContDiffOn.sum fun α _ =>
          ((hL_all_cd α).comp hx_cd h_Vq').mul
            ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb ν α μ).comp hx_cd h_amb)
  obtain ⟨r_ode1, δ_ode1, hr_ode1_pos, hδ_ode1_pos, hδ_ode1_lt, hball_ode1, hfund1⟩ :=
    exists_smooth_linear_ode_fundamental_fin isOpen_ball (mem_ball_self hr_ode0_pos)
      hδ_ode0_pos hA_jac_cd
  let s_m1 : ℝ := -δ_ode1 / 2
  have hs_m1_mem : s_m1 ∈ Ioo (-δ_ode1) δ_ode1 :=
    ⟨by dsimp [s_m1]; linarith, by dsimp [s_m1]; linarith⟩
  have hs_m1_d0 : s_m1 ∈ Ioo (-δ_ode0) δ_ode0 :=
    ⟨by linarith [hs_m1_mem.1, hδ_ode1_lt], by linarith [hs_m1_mem.2, hδ_ode1_lt]⟩
  have hs_m1_d1 : s_m1 ∈ Ioo (-δ₁) δ₁ :=
    ⟨by linarith [hs_m1_d0.1, hδ_ode0_lt], by linarith [hs_m1_d0.2, hδ_ode0_lt]⟩
  obtain ⟨Φ_jac, hΦ_jac_cd, hΦ_jac_init, hΦ_jac_ode⟩ :=
    hfund1 δ_ode1 s_m1 hδ_ode1_pos le_rfl hs_m1_mem
  have hf_sm1_lt0 : f (spacetimePoint4 0 (q_box (0, s_m1))) < f p₀ := by
    have h0_eq : f (spacetimePoint4 0 (q_box (0, 0))) = f p₀ := by
      have hmk0 : mkFlowZ 0 0 = 0 := by ext k; fin_cases k <;> rfl
      dsimp [q_box, p₀]; rw [hmk0, hΨ0]
    rw [← h0_eq]
    exact hf_strict_mono 0 (mem_ball_self hr_y1_pos) hs_m1_d1 ⟨by linarith, by linarith⟩
      (by dsimp [s_m1]; linarith)
  have hf_sm1_cont : ContinuousAt (fun y => f (spacetimePoint4 0 (q_box (y, s_m1)))) 0 := by
    have hpair_cont : ContinuousAt (fun y : Fin 2 → ℝ => (y, s_m1)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    have h0_mem : ((0 : Fin 2 → ℝ), s_m1) ∈ ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁ :=
      ⟨mem_ball_self hr_y1_pos, hs_m1_d1⟩
    have hqb_cont : ContinuousAt q_box (0, s_m1) :=
      hq_box_cd.continuousOn.continuousAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds h0_mem)
    have hq0_Vf : q_box (0, s_m1) ∈ V_f := hVq'_sub_Vf (hq_box_maps_Vq' h0_mem)
    have hf0_c : ContinuousAt (fun r => f (spacetimePoint4 0 r)) (q_box (0, s_m1)) :=
      (hf_cd.continuousOn.continuousAt
        (hUV_open.mem_nhds (by simpa [stationaryCylinder4] using hq0_Vf))).comp
        contDiff_spacetimePoint4_zero.continuous.continuousAt
    exact ContinuousAt.comp (g := fun p => f (spacetimePoint4 0 (q_box p)))
      (f := fun y : Fin 2 → ℝ => (y, s_m1)) (hf0_c.comp hqb_cont) hpair_cont
  obtain ⟨r_sm1, hr_sm1_pos, hr_sm1_lt⟩ :=
    Metric.eventually_nhds_iff.mp (hf_sm1_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hf_sm1_lt0))
  let r_y_mid : ℝ := min r_ode1 (r_sm1 / 2)
  have hr_y_mid_pos : 0 < r_y_mid := lt_min hr_ode1_pos (half_pos hr_sm1_pos)
  have hr_y_mid_le_ode1 : r_y_mid ≤ r_ode1 := min_le_left _ _
  have hball_mid_ode0 : ball (0 : Fin 2 → ℝ) r_y_mid ⊆ ball (0 : Fin 2 → ℝ) r_ode0 :=
    fun _ hy => hball_ode1 (mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_mid_le_ode1))
  have hball_mid_y1 : ball (0 : Fin 2 → ℝ) r_y_mid ⊆ ball (0 : Fin 2 → ℝ) r_y1 :=
    fun _ hy => hball_ode0 (hball_mid_ode0 hy)
  have hsm1_in_Wneg : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y_mid, q_box (y, s_m1) ∈ W_neg := by
    intro y hy
    have hlt_sm1 : dist y 0 < r_sm1 :=
      lt_trans (lt_of_lt_of_le (mem_ball.mp hy) (min_le_right _ _)) (half_lt_self hr_sm1_pos)
    exact hsub_neg (q_box (y, s_m1))
      (hVq'_sub_Vf (hq_box_maps_Vq' ⟨hball_mid_y1 hy, hs_m1_d1⟩)) (hr_sm1_lt hlt_sm1)
  have hU_neg_sub_amb : stationaryCylinder4 W_neg ⊆ stationaryCylinder4 W_amb :=
    stationaryCylinder4_mono (hW_neg_sub.trans hV_f_sub)
  have hZ_low_cd : ∀ (c : Fin m) (μ : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covectorLower4 g (Z_neg c) z μ)
        (stationaryCylinder4 W_neg) :=
    fun c μ => ContDiffOn.sum fun ρ _ =>
      ((hg.smooth μ ρ).mono hU_neg_sub_amb).mul ((hZ_kill c).smooth ρ)
  have hZ_cov_cd : ∀ (c : Fin m) (β μ : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDerivCovec4 g (Z_neg c) z β μ)
        (stationaryCylinder4 W_neg) := by
    intro c β μ; unfold covDerivCovec4
    exact (contDiffOn_pderiv4_top β hUW_neg_open (hZ_low_cd c μ)).sub
      (ContDiffOn.sum fun σ _ =>
        ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb σ β μ).mono hU_neg_sub_amb).mul
          (hZ_low_cd c σ))
  let w_neg8_pt : Fin m → Vec4 → Fin 8 → ℝ :=
    fun c x k =>
      match e8.symm k with
      | Sum.inl μ => covectorLower4 g (Z_neg c) x μ
      | Sum.inr μ => ∑ β : Fin 4, L_all x β * covDerivCovec4 g (Z_neg c) x β μ
  let w_sol8 : Fin m → (Fin 2 → ℝ) × ℝ → Fin 8 → ℝ :=
    fun c p i => ∑ k : Fin 8, w_neg8_pt c (γ_geod4 0 p.1 s_m1) k * Φ_jac k p i
  have hw_sol8_cd : ∀ (c : Fin m) (i : Fin 8),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => w_sol8 c p i)
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) := by
    intro c i
    have hp_sm1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × ℝ => (p.1, s_m1)) :=
      contDiff_fst.prodMk contDiff_const
    have hp_maps0 : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => (p.1, s_m1))
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1)
        (ball (0 : Fin 2 → ℝ) r_ode0 ×ˢ Ioo (-δ_ode0) δ_ode0) :=
      fun p hp => ⟨hball_mid_ode0 hp.1, hs_m1_d0⟩
    have hp_maps1 : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => (p.1, s_m1))
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1)
        (ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁) :=
      fun p hp => ⟨hball_mid_y1 hp.1, hs_m1_d1⟩
    have hγ_sm1_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : (Fin 2 → ℝ) × ℝ => γ_geod4 0 p.1 s_m1)
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) := by
      have ht_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : (Fin 2 → ℝ) × ℝ => (0 : ℝ) + t_geod (p.1, s_m1))
          (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) :=
        contDiffOn_const.add (ht_geod_cd.comp hp_sm1.contDiffOn hp_maps0)
      have hq_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : (Fin 2 → ℝ) × ℝ => q_box (p.1, s_m1))
          (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) :=
        hq_box_cd.comp hp_sm1.contDiffOn hp_maps1
      rw [contDiffOn_pi]; intro μ; refine Fin.cases ?_ ?_ μ
      · exact ht_cd
      · intro l; exact ((coordCLM3 l).contDiff.comp_contDiffOn hq_cd)
    have hγ_maps_Wneg : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => γ_geod4 0 p.1 s_m1)
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) (stationaryCylinder4 W_neg) :=
      fun p hp => by simpa [γ_geod4, stationaryCylinder4] using hsm1_in_Wneg p.1 hp.1
    have hγ_maps_Vq' : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => γ_geod4 0 p.1 s_m1)
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) (stationaryCylinder4 V_q') :=
      fun p hp => by simpa [γ_geod4, stationaryCylinder4] using hq_box_maps_Vq' (hp_maps1 hp)
    have hsub_box : ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1 ⊆
        ball (0 : Fin 2 → ℝ) r_ode1 ×ˢ Ioo (-δ_ode1) δ_ode1 :=
      fun p hp => ⟨mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hp.1) hr_y_mid_le_ode1), hp.2⟩
    refine ContDiffOn.sum fun k _ => ?_
    have hw_k_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : (Fin 2 → ℝ) × ℝ => w_neg8_pt c (γ_geod4 0 p.1 s_m1) k)
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) := by
      dsimp only [w_neg8_pt]
      cases e8.symm k with
      | inl μ => dsimp only; exact (hZ_low_cd c μ).comp hγ_sm1_cd hγ_maps_Wneg
      | inr μ =>
        dsimp only
        exact ContDiffOn.sum fun β _ =>
          ((hL_all_cd β).comp hγ_sm1_cd hγ_maps_Vq').mul
            ((hZ_cov_cd c β μ).comp hγ_sm1_cd hγ_maps_Wneg)
    exact hw_k_cd.mul ((hΦ_jac_cd k i).mono hsub_box)
  have hw_sol8_init : ∀ (c : Fin m), ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y_mid,
      w_sol8 c (y, s_m1) = w_neg8_pt c (γ_geod4 0 y s_m1) := by
    intro c y hy
    have hy_ode : y ∈ ball (0 : Fin 2 → ℝ) r_ode1 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_mid_le_ode1)
    ext i; dsimp [w_sol8]; simp_rw [hΦ_jac_init _ y hy_ode]; simp [basisVecFin]
  have hw_sol8_ode : ∀ (c : Fin m), ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y_mid,
      ∀ s ∈ Ioo (-δ_ode1) δ_ode1, ∀ i : Fin 8,
        HasDerivAt (fun τ => w_sol8 c (y, τ) i)
          (∑ j : Fin 8, A_jac (y, s) i j * w_sol8 c (y, s) j) s := by
    intro c y hy s hs i
    have hy_ode : y ∈ ball (0 : Fin 2 → ℝ) r_ode1 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_mid_le_ode1)
    have hd : HasDerivAt (fun τ => ∑ k : Fin 8, w_neg8_pt c (γ_geod4 0 y s_m1) k * Φ_jac k (y, τ) i)
        (∑ k : Fin 8, w_neg8_pt c (γ_geod4 0 y s_m1) k *
          (∑ j : Fin 8, A_jac (y, s) i j * Φ_jac k (y, s) j)) s :=
      HasDerivAt.fun_sum fun k _ => (hΦ_jac_ode k y hy_ode s hs i).const_mul _
    have hrhs : (∑ k : Fin 8, w_neg8_pt c (γ_geod4 0 y s_m1) k *
          (∑ j : Fin 8, A_jac (y, s) i j * Φ_jac k (y, s) j)) =
        ∑ j : Fin 8, A_jac (y, s) i j * w_sol8 c (y, s) j := by
      dsimp [w_sol8]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rwa [hrhs] at hd
  let W_loc1 : Set Vec3 :=
    {q ∈ V_q' | pairG q ∈ ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1}
  have hW_loc1_open : IsOpen W_loc1 :=
    hpairG_cd.continuousOn.isOpen_inter_preimage hV_q'_open (isOpen_ball.prod isOpen_Ioo)
  have hW_loc1_sub_Vq' : W_loc1 ⊆ V_q' := fun _ hq => hq.1
  have hUW_loc1_open : IsOpen (stationaryCylinder4 W_loc1) :=
    isOpen_stationaryCylinder4 hW_loc1_open
  have hq0_Wloc1 : q₀ ∈ W_loc1 := by
    refine ⟨hq0_Vq', ?_⟩
    dsimp [pairG]; rw [hGq0]
    have hpy0 : projFlowY 0 = 0 := by ext j; fin_cases j <;> rfl
    have hz20 : ((0 : Vec3) 2) = 0 := rfl
    rw [hpy0, hz20]
    exact ⟨mem_ball_self hr_y_mid_pos, ⟨by linarith, by linarith⟩⟩
  have hq_box_in_Wloc1 : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y_mid, ∀ s ∈ Ioo (-δ_ode1) δ_ode1,
      q_box (y, s) ∈ W_loc1 ∧ pairG (q_box (y, s)) = (y, s) := by
    intro y hy s hs
    have hy_y1 : y ∈ ball (0 : Fin 2 → ℝ) r_y1 := hball_mid_y1 hy
    have hs_d1 : s ∈ Ioo (-δ₁) δ₁ :=
      ⟨by linarith [hs.1, hδ_ode1_lt, hδ_ode0_lt], by linarith [hs.2, hδ_ode1_lt, hδ_ode0_lt]⟩
    obtain ⟨hq_Vq', hG_eq⟩ := hΨG_box y hy_y1 s hs_d1
    have hpair : pairG (q_box (y, s)) = (y, s) := by
      dsimp [pairG, q_box]; rw [hG_eq, projFlowY_mkFlowZ y s]; rfl
    exact ⟨⟨hq_Vq', by rw [hpair]; exact ⟨hy, hs⟩⟩, hpair⟩
  let t_sp : Vec3 → ℝ := fun q => t_geod (pairG q)
  have ht_sp_cd_W1 : ContDiffOn ℝ (⊤ : ℕ∞) t_sp W_loc1 := by
    have hsub : ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1 ⊆
        ball (0 : Fin 2 → ℝ) r_ode0 ×ˢ Ioo (-δ_ode0) δ_ode0 := fun p hp =>
      ⟨hball_mid_ode0 hp.1, ⟨by linarith [hp.2.1, hδ_ode1_lt], by linarith [hp.2.2, hδ_ode1_lt]⟩⟩
    exact (ht_geod_cd.mono hsub).comp (hpairG_cd.mono hW_loc1_sub_Vq') fun _ hq => hq.2
  let Ξ1 : Fin m → VecField4 := fun a x μ =>
    ∑ c : Fin m, expMatFin C_mat (x 0 - t_sp (spatialProj4 x)) a c *
      w_sol8 c (pairG (spatialProj4 x)) (e8 (Sum.inl μ))
  let H_eta1 : Fin m → VecField4 := fun a x μ =>
    ∑ c : Fin m, expMatFin C_mat (x 0 - t_sp (spatialProj4 x)) a c *
      w_sol8 c (pairG (spatialProj4 x)) (e8 (Sum.inr μ))
  let Z_ext1 : Fin m → VecField4 := fun a x ρ =>
    ∑ ν : Fin 4, (g x)⁻¹ ρ ν * Ξ1 a x ν
  have hΞ1_cd : ∀ (a : Fin m) (μ : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Ξ1 a x μ) (stationaryCylinder4 W_loc1) :=
    fun a μ => contDiffOn_of_exp_sub_spatial4 C_mat ht_sp_cd_W1
      (fun c => (hw_sol8_cd c (e8 (Sum.inl μ))).comp (hpairG_cd.mono hW_loc1_sub_Vq')
        fun _ hq => hq.2) a
  have hH_eta1_cd : ∀ (a : Fin m) (μ : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => H_eta1 a x μ) (stationaryCylinder4 W_loc1) :=
    fun a μ => contDiffOn_of_exp_sub_spatial4 C_mat ht_sp_cd_W1
      (fun c => (hw_sol8_cd c (e8 (Sum.inr μ))).comp (hpairG_cd.mono hW_loc1_sub_Vq')
        fun _ hq => hq.2) a
  have hZ_ext1_cd : ∀ (a : Fin m) (ρ : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_ext1 a x ρ) (stationaryCylinder4 W_loc1) := by
    intro a ρ
    have hsub_amb : stationaryCylinder4 W_loc1 ⊆ stationaryCylinder4 W_amb :=
      stationaryCylinder4_mono (hW_loc1_sub_Vq'.trans (hVq'_sub_Vf.trans hV_f_sub))
    exact ContDiffOn.sum fun ν _ =>
      ((contDiffOn_matrix_inv_entry4 hUW_amb_open hg.smooth hdet_amb ρ ν).mono hsub_amb).mul
        (hΞ1_cd a ν)
  have hZ_ext1_eqv : ∀ ρ : Fin 4,
      IsExpEquivariantFamily4 C_mat W_loc1 (fun a x => Z_ext1 a x ρ) := by
    intro ρ
    refine IsExpEquivariantFamily4.finset_sum Finset.univ fun ν _ => ?_
    exact (isExpEquivariant_of_exp_sub_spatial4 C_mat W_loc1 t_sp
      (fun c q => w_sol8 c (pairG q) (e8 (Sum.inl ν)))).mul_time_indep
      (fun q hq t => congr_fun (congr_fun
        (hginv_time q (hV_f_sub (hVq'_sub_Vf hq.1)) t) ρ) ν)
  have hcovLower_Z_ext1 : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_loc1, ∀ μ : Fin 4,
      covectorLower4 g (Z_ext1 a) x μ = Ξ1 a x μ := by
    intro a x hx μ
    have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr (hdet_amb x (hV_f_sub (hVq'_sub_Vf hx.1)))
    have hmul := Matrix.mul_nonsing_inv (g x) hu
    unfold covectorLower4; dsimp [Z_ext1]
    calc ∑ ρ : Fin 4, g x μ ρ * (∑ ν : Fin 4, (g x)⁻¹ ρ ν * Ξ1 a x ν)
        = ∑ ν : Fin 4, ((g x * (g x)⁻¹) μ ν) * Ξ1 a x ν := by
            simp_rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => by ring
      _ = Ξ1 a x μ := by rw [hmul]; simp [Matrix.one_apply]
  have hH_eta1_eq : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_loc1, ∀ μ : Fin 4,
      H_eta1 a x μ = ∑ β : Fin 4, L_all x β * covDerivCovec4 g (Z_ext1 a) x β μ := by
    intro a x hx μ
    let q := spatialProj4 x
    have hq_W1 : q ∈ W_loc1 := hx
    let y := projFlowY (G q)
    let s := G q 2
    have hy : y ∈ ball (0 : Fin 2 → ℝ) r_y_mid := hq_W1.2.1
    have hs : s ∈ Ioo (-δ_ode1) δ_ode1 := hq_W1.2.2
    have hqb_ys : q_box (y, s) = q := by
      dsimp [q_box, y, s]; rw [mkFlowZ_eta (G q), hΨG q hq_W1.1]
    let t₀ : ℝ := x 0 - t_geod (y, s)
    have hγ_at_s : γ_geod4 t₀ y s = x := by
      dsimp [γ_geod4, t₀]; rw [hqb_ys, sub_add_cancel]; exact spacetimePoint4_eta x
    have hev_curve : (fun τ => Ξ1 a (γ_geod4 t₀ y τ) μ) =ᶠ[𝓝 s]
        fun τ => ∑ c : Fin m, expMatFin C_mat t₀ a c * w_sol8 c (y, τ) (e8 (Sum.inl μ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with τ hτ
      have hsp_eq :
          pairG (spatialProj4 (spacetimePoint4 (t₀ + t_geod (y, τ)) (q_box (y, τ)))) = (y, τ) := by
        rw [spatialProj4_spacetimePoint4]; exact (hq_box_in_Wloc1 y hy τ hτ).2
      change ∑ c : Fin m,
        expMatFin C_mat ((t₀ + t_geod (y, τ)) -
          t_geod (pairG (spatialProj4 (spacetimePoint4 (t₀ + t_geod (y, τ)) (q_box (y, τ)))))) a c *
        w_sol8 c (pairG (spatialProj4 (spacetimePoint4 (t₀ + t_geod (y, τ)) (q_box (y, τ)))))
          (e8 (Sum.inl μ)) = _
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hsp_eq, add_sub_cancel_right]
    have hΞ_s_deriv : HasDerivAt (fun τ => Ξ1 a (γ_geod4 t₀ y τ) μ)
        (∑ c : Fin m, expMatFin C_mat t₀ a c *
          (∑ j : Fin 8, A_jac (y, s) (e8 (Sum.inl μ)) j * w_sol8 c (y, s) j)) s :=
      (HasDerivAt.fun_sum fun c _ =>
        (hw_sol8_ode c y hy s hs (e8 (Sum.inl μ))).const_mul (expMatFin C_mat t₀ a c)).congr_of_eventuallyEq
        hev_curve
    have hΞ_diff : DifferentiableAt ℝ (fun z => Ξ1 a z μ) (γ_geod4 t₀ y s) := by
      rw [hγ_at_s]
      exact (((hΞ1_cd a μ).contDiffAt (hUW_loc1_open.mem_nhds hx)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hchain := hγ_geod4_deriv t₀ y (hball_mid_ode0 hy) s
      ⟨by linarith [hs.1, hδ_ode1_lt], by linarith [hs.2, hδ_ode1_lt]⟩ hΞ_diff
    have heq_d := hchain.unique hΞ_s_deriv
    rw [hγ_at_s] at heq_d
    have hpair_x : pairG (spatialProj4 x) = (y, s) := rfl
    have ht_diff_x : x 0 - t_sp (spatialProj4 x) = t₀ := rfl
    have hq_amb : q ∈ W_amb := hV_f_sub (hVq'_sub_Vf hq_W1.1)
    have hLx : L_all (spacetimePoint4 0 q) = L_all x := by
      conv_rhs => rw [← spacetimePoint4_eta x, hL_all_time q (x 0)]
    have hcx : ∀ ν β : Fin 4,
        christoffel4 g (spacetimePoint4 0 q) ν β μ = christoffel4 g x ν β μ := by
      intro ν β; conv_rhs => rw [← spacetimePoint4_eta x, hchris_time q hq_amb (x 0)]
    have hrhs_exp :
        (∑ c : Fin m, expMatFin C_mat t₀ a c *
          (∑ j : Fin 8, A_jac (y, s) (e8 (Sum.inl μ)) j * w_sol8 c (y, s) j)) =
        (∑ ν : Fin 4, (∑ β : Fin 4, L_all x β * christoffel4 g x ν β μ) * Ξ1 a x ν) +
        H_eta1 a x μ := by
      have h_each : ∀ c : Fin m,
          (∑ j : Fin 8, A_jac (y, s) (e8 (Sum.inl μ)) j * w_sol8 c (y, s) j) =
            (∑ ν : Fin 4, (∑ β : Fin 4, L_all x β * christoffel4 g x ν β μ) *
              w_sol8 c (y, s) (e8 (Sum.inl ν))) +
            w_sol8 c (y, s) (e8 (Sum.inr μ)) := by
        intro c
        rw [← e8.sum_comp, Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun ν _ => ?_
          dsimp [A_jac]; rw [e8.symm_apply_apply, e8.symm_apply_apply, hqb_ys, hLx]
          simp_rw [hcx]
        · have hs2 : ∀ ν : Fin 4, A_jac (y, s) (e8 (Sum.inl μ)) (e8 (Sum.inr ν)) *
              w_sol8 c (y, s) (e8 (Sum.inr ν)) =
              (if ν = μ then 1 else 0) * w_sol8 c (y, s) (e8 (Sum.inr ν)) := by
            intro ν; dsimp [A_jac]; rw [e8.symm_apply_apply, e8.symm_apply_apply]
          simp_rw [hs2]; simp
      simp_rw [h_each, mul_add, Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => ?_
      change _ = (∑ β : Fin 4, L_all x β * christoffel4 g x ν β μ) *
        (∑ c : Fin m, expMatFin C_mat t₀ a c * w_sol8 c (y, s) (e8 (Sum.inl ν)))
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [hrhs_exp] at heq_d
    have hcov_eq : ∀ β : Fin 4,
        covDerivCovec4 g (Z_ext1 a) x β μ =
          pderiv4 β (fun z => Ξ1 a z μ) x -
            ∑ ν : Fin 4, christoffel4 g x ν β μ * Ξ1 a x ν := by
      intro β; unfold covDerivCovec4
      have hev_low : (fun z => covectorLower4 g (Z_ext1 a) z μ) =ᶠ[𝓝 x] (fun z => Ξ1 a z μ) := by
        filter_upwards [hUW_loc1_open.mem_nhds hx] with z hz
        exact hcovLower_Z_ext1 a z hz μ
      rw [pderiv4_eq_of_eventuallyEq hev_low β]
      congr 1; refine Finset.sum_congr rfl fun ν _ => by rw [hcovLower_Z_ext1 a x hx ν]
    simp_rw [hcov_eq]
    unfold dirDeriv4 at heq_d
    simp only [Fin.sum_univ_four] at heq_d ⊢; linarith
  have hZ_ext1_jacobi : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_loc1, ∀ μ : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4, L_all x α * L_all x β * covDeriv2Covec4 g (Z_ext1 a) x α β μ =
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
          L_all x α * L_all x β * riemannLow4 g x μ β α ρ * Z_ext1 a x ρ := by
    intro a x hx μ
    let q := spatialProj4 x
    have hq_W1 : q ∈ W_loc1 := hx
    let y := projFlowY (G q)
    let s := G q 2
    have hy : y ∈ ball (0 : Fin 2 → ℝ) r_y_mid := hq_W1.2.1
    have hs : s ∈ Ioo (-δ_ode1) δ_ode1 := hq_W1.2.2
    have hqb_ys : q_box (y, s) = q := by
      dsimp [q_box, y, s]; rw [mkFlowZ_eta (G q), hΨG q hq_W1.1]
    let t₀ : ℝ := x 0 - t_geod (y, s)
    have hγ_at_s : γ_geod4 t₀ y s = x := by
      dsimp [γ_geod4, t₀]; rw [hqb_ys, sub_add_cancel]; exact spacetimePoint4_eta x
    have hev_curve : (fun τ => H_eta1 a (γ_geod4 t₀ y τ) μ) =ᶠ[𝓝 s]
        fun τ => ∑ c : Fin m, expMatFin C_mat t₀ a c * w_sol8 c (y, τ) (e8 (Sum.inr μ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with τ hτ
      have hsp_eq :
          pairG (spatialProj4 (spacetimePoint4 (t₀ + t_geod (y, τ)) (q_box (y, τ)))) = (y, τ) := by
        rw [spatialProj4_spacetimePoint4]; exact (hq_box_in_Wloc1 y hy τ hτ).2
      change ∑ c : Fin m,
        expMatFin C_mat ((t₀ + t_geod (y, τ)) -
          t_geod (pairG (spatialProj4 (spacetimePoint4 (t₀ + t_geod (y, τ)) (q_box (y, τ)))))) a c *
        w_sol8 c (pairG (spatialProj4 (spacetimePoint4 (t₀ + t_geod (y, τ)) (q_box (y, τ)))))
          (e8 (Sum.inr μ)) = _
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hsp_eq, add_sub_cancel_right]
    have hH_s_deriv : HasDerivAt (fun τ => H_eta1 a (γ_geod4 t₀ y τ) μ)
        (∑ c : Fin m, expMatFin C_mat t₀ a c *
          (∑ j : Fin 8, A_jac (y, s) (e8 (Sum.inr μ)) j * w_sol8 c (y, s) j)) s :=
      (HasDerivAt.fun_sum fun c _ =>
        (hw_sol8_ode c y hy s hs (e8 (Sum.inr μ))).const_mul (expMatFin C_mat t₀ a c)).congr_of_eventuallyEq
        hev_curve
    have hH_diff : DifferentiableAt ℝ (fun z => H_eta1 a z μ) (γ_geod4 t₀ y s) := by
      rw [hγ_at_s]
      exact (((hH_eta1_cd a μ).contDiffAt (hUW_loc1_open.mem_nhds hx)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hchain := hγ_geod4_deriv t₀ y (hball_mid_ode0 hy) s
      ⟨by linarith [hs.1, hδ_ode1_lt], by linarith [hs.2, hδ_ode1_lt]⟩ hH_diff
    have heq_d := hchain.unique hH_s_deriv
    rw [hγ_at_s] at heq_d
    have hpair_x : pairG (spatialProj4 x) = (y, s) := rfl
    have ht_diff_x : x 0 - t_sp (spatialProj4 x) = t₀ := rfl
    have hq_amb : q ∈ W_amb := hV_f_sub (hVq'_sub_Vf hq_W1.1)
    have hLx : L_all (spacetimePoint4 0 q) = L_all x := by
      conv_rhs => rw [← spacetimePoint4_eta x, hL_all_time q (x 0)]
    have hcx : ∀ ν α : Fin 4,
        christoffel4 g (spacetimePoint4 0 q) ν α μ = christoffel4 g x ν α μ := by
      intro ν α; conv_rhs => rw [← spacetimePoint4_eta x, hchris_time q hq_amb (x 0)]
    have hrx : ∀ β α ρ : Fin 4,
        riemannLow4 g (spacetimePoint4 0 q) μ β α ρ = riemannLow4 g x μ β α ρ := by
      intro β α ρ; conv_rhs => rw [← spacetimePoint4_eta x, hriem_time q hq_amb (x 0)]
    have hgix : ∀ ρ ν : Fin 4, (g (spacetimePoint4 0 q))⁻¹ ρ ν = (g x)⁻¹ ρ ν := by
      intro ρ ν; conv_rhs => rw [← spacetimePoint4_eta x, hginv_time q hq_amb (x 0)]
    have hrhs_exp :
        (∑ c : Fin m, expMatFin C_mat t₀ a c *
          (∑ j : Fin 8, A_jac (y, s) (e8 (Sum.inr μ)) j * w_sol8 c (y, s) j)) =
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
          L_all x α * L_all x β * riemannLow4 g x μ β α ρ * Z_ext1 a x ρ) +
        (∑ ν : Fin 4, (∑ α : Fin 4, L_all x α * christoffel4 g x ν α μ) *
          (∑ β : Fin 4, L_all x β * covDerivCovec4 g (Z_ext1 a) x β ν)) := by
      have h_each : ∀ c : Fin m,
          (∑ j : Fin 8, A_jac (y, s) (e8 (Sum.inr μ)) j * w_sol8 c (y, s) j) =
            (∑ ν : Fin 4,
              (∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
                L_all x α * L_all x β * riemannLow4 g x μ β α ρ * (g x)⁻¹ ρ ν) *
              w_sol8 c (y, s) (e8 (Sum.inl ν))) +
            (∑ ν : Fin 4, (∑ α : Fin 4, L_all x α * christoffel4 g x ν α μ) *
              w_sol8 c (y, s) (e8 (Sum.inr ν))) := by
        intro c
        rw [← e8.sum_comp, Fintype.sum_sum_type]
        congr 1
        · refine Finset.sum_congr rfl fun ν _ => ?_
          dsimp [A_jac]; rw [e8.symm_apply_apply, e8.symm_apply_apply, hqb_ys, hLx]
          simp_rw [hrx, hgix]
        · refine Finset.sum_congr rfl fun ν _ => ?_
          dsimp [A_jac]; rw [e8.symm_apply_apply, e8.symm_apply_apply, hqb_ys, hLx]
          simp_rw [hcx]
      simp_rw [h_each, mul_add, Finset.sum_add_distrib]
      congr 1
      · have h1 : (∑ c : Fin m, expMatFin C_mat t₀ a c *
            ∑ ν : Fin 4,
              (∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
                L_all x α * L_all x β * riemannLow4 g x μ β α ρ * (g x)⁻¹ ρ ν) *
              w_sol8 c (y, s) (e8 (Sum.inl ν))) =
            ∑ ν : Fin 4,
              (∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
                L_all x α * L_all x β * riemannLow4 g x μ β α ρ * (g x)⁻¹ ρ ν) *
              Ξ1 a x ν := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ => ?_
          change _ = (∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
              L_all x α * L_all x β * riemannLow4 g x μ β α ρ * (g x)⁻¹ ρ ν) *
            (∑ c : Fin m, expMatFin C_mat t₀ a c * w_sol8 c (y, s) (e8 (Sum.inl ν)))
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
        rw [h1]; dsimp [Z_ext1]; simp only [Fin.sum_univ_four]; ring
      · simp_rw [← hH_eta1_eq a x hx, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => ?_
        change _ = (∑ α : Fin 4, L_all x α * christoffel4 g x ν α μ) *
          (∑ c : Fin m, expMatFin C_mat t₀ a c * w_sol8 c (y, s) (e8 (Sum.inr ν)))
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
    rw [hrhs_exp] at heq_d
    have hL_cd_W1 : ∀ β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => L_all z β)
        (stationaryCylinder4 W_loc1) :=
      fun β => (hL_all_cd β).mono (stationaryCylinder4_mono hW_loc1_sub_Vq')
    have hF_cd_W1 : ∀ β : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => covDerivCovec4 g (Z_ext1 a) z β μ) (stationaryCylinder4 W_loc1) := by
      intro β; unfold covDerivCovec4
      have hsub_amb : stationaryCylinder4 W_loc1 ⊆ stationaryCylinder4 W_amb :=
        stationaryCylinder4_mono (hW_loc1_sub_Vq'.trans (hVq'_sub_Vf.trans hV_f_sub))
      have hlow_cd : ∀ σ : Fin 4,
          ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covectorLower4 g (Z_ext1 a) z σ)
            (stationaryCylinder4 W_loc1) :=
        fun σ => (hΞ1_cd a σ).congr fun z hz => hcovLower_Z_ext1 a z hz σ
      exact (contDiffOn_pderiv4_top β hUW_loc1_open (hlow_cd μ)).sub
        (ContDiffOn.sum fun σ _ =>
          ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb σ β μ).mono hsub_amb).mul
            (hlow_cd σ))
    have hL_diff_x : ∀ β : Fin 4, DifferentiableAt ℝ (fun z => L_all z β) x := fun β =>
      (((hL_cd_W1 β).contDiffAt (hUW_loc1_open.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hF_diff_x : ∀ β : Fin 4,
        DifferentiableAt ℝ (fun z => covDerivCovec4 g (Z_ext1 a) z β μ) x := fun β =>
      (((hF_cd_W1 β).contDiffAt (hUW_loc1_open.mem_nhds hx)).of_le (by simp)).differentiableAt
        one_ne_zero
    have hdH_eq : ∀ α : Fin 4,
        pderiv4 α (fun z => H_eta1 a z μ) x =
          ∑ β : Fin 4, (pderiv4 α (fun z => L_all z β) x * covDerivCovec4 g (Z_ext1 a) x β μ +
            L_all x β * pderiv4 α (fun z => covDerivCovec4 g (Z_ext1 a) z β μ) x) := by
      intro α
      have hevH : (fun z => H_eta1 a z μ) =ᶠ[𝓝 x]
          fun z => ∑ β : Fin 4, L_all z β * covDerivCovec4 g (Z_ext1 a) z β μ := by
        filter_upwards [hUW_loc1_open.mem_nhds hx] with z hz
        exact hH_eta1_eq a z hz μ
      rw [pderiv4_eq_of_eventuallyEq hevH α,
          pderiv4_sum univ (fun β _ => (hL_diff_x β).fun_mul (hF_diff_x β)) α]
      exact Finset.sum_congr rfl fun β _ => pderiv4_mul (hL_diff_x β) (hF_diff_x β) α
    have hgeod_x : ∀ τ : Fin 4,
        (∑ α : Fin 4, L_all x α * pderiv4 α (fun z => L_all z τ) x) =
          -∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g x τ α β * L_all x α * L_all x β := by
      intro τ
      have h0 := congr_fun (hL_all_geod x (hW_loc1_sub_Vq' hx)) τ
      unfold covDerivVec4 covDerivAlongVec4 at h0
      simp only [Pi.zero_apply] at h0; linarith
    have hcomb := geod_second_covDeriv_comb4 (L_all x)
      (fun α β => pderiv4 α (fun z => L_all z β) x)
      (christoffel4 g x)
      (fun β ν => covDerivCovec4 g (Z_ext1 a) x β ν)
      (fun α β => pderiv4 α (fun z => covDerivCovec4 g (Z_ext1 a) z β μ) x) μ hgeod_x
    unfold dirDeriv4 at heq_d
    simp_rw [hdH_eq] at heq_d
    unfold covDeriv2Covec4
    linarith
  have hZ_ext1_agree : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_loc1,
      f x < f p₀ → Z_ext1 a x = Z_neg a x := by
    intro a x hx hfx_lt
    let q := spatialProj4 x
    have hq_W1 : q ∈ W_loc1 := hx
    let y := projFlowY (G q)
    let s₁ := G q 2
    have hy : y ∈ ball (0 : Fin 2 → ℝ) r_y_mid := hq_W1.2.1
    have hs₁ : s₁ ∈ Ioo (-δ_ode1) δ_ode1 := hq_W1.2.2
    have hqb_ys1 : q_box (y, s₁) = q := by
      dsimp [q_box, y, s₁]; rw [mkFlowZ_eta (G q), hΨG q hq_W1.1]
    have hy_y1 : y ∈ ball (0 : Fin 2 → ℝ) r_y1 := hball_mid_y1 hy
    have hf0_q_lt : f (spacetimePoint4 0 (q_box (y, s₁))) < f p₀ := by
      rw [hqb_ys1]
      rw [← hf_time q (hVq'_sub_Vf hq_W1.1) (x 0), spacetimePoint4_eta]; exact hfx_lt
    have hf0_sm1_lt : f (spacetimePoint4 0 (q_box (y, s_m1))) < f p₀ := by
      have hy_sm1 : dist y 0 < r_sm1 :=
        lt_trans (lt_of_lt_of_le (mem_ball.mp hy) (min_le_right _ _)) (half_lt_self hr_sm1_pos)
      exact hr_sm1_lt hy_sm1
    let s_top : ℝ := max s_m1 s₁
    have hs_top_mem : s_top ∈ Ioo (-δ_ode1) δ_ode1 :=
      ⟨lt_of_lt_of_le hs_m1_mem.1 (le_max_left _ _), max_lt hs_m1_mem.2 hs₁.2⟩
    have hf_stop_lt : f (spacetimePoint4 0 (q_box (y, s_top))) < f p₀ := by
      rcases max_choice s_m1 s₁ with htop | htop <;> rw [show s_top = _ from htop]
      · exact hf0_sm1_lt
      · exact hf0_q_lt
    have hstop_d1 : s_top ∈ Ioo (-δ₁) δ₁ :=
      ⟨by linarith [hs_top_mem.1, hδ_ode1_lt, hδ_ode0_lt],
       by linarith [hs_top_mem.2, hδ_ode1_lt, hδ_ode0_lt]⟩
    have hf_curve_cont : ContinuousAt (fun τ => f (spacetimePoint4 0 (q_box (y, τ)))) s_top := by
      have hp_cont : ContinuousAt (fun τ : ℝ => (y, τ)) s_top :=
        continuousAt_const.prodMk continuousAt_id
      have hqb_c : ContinuousAt q_box (y, s_top) :=
        hq_box_cd.continuousOn.continuousAt
          ((isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hy_y1, hstop_d1⟩)
      have hq_Vf : q_box (y, s_top) ∈ V_f := hVq'_sub_Vf (hq_box_maps_Vq' ⟨hy_y1, hstop_d1⟩)
      have hf0_c : ContinuousAt (fun r => f (spacetimePoint4 0 r)) (q_box (y, s_top)) :=
        (hf_cd.continuousOn.continuousAt
          (hUV_open.mem_nhds (by simpa [stationaryCylinder4] using hq_Vf))).comp
          contDiff_spacetimePoint4_zero.continuous.continuousAt
      exact (hf0_c.comp hqb_c).comp hp_cont
    obtain ⟨r_t, hr_t_pos, hr_t_lt⟩ :=
      Metric.eventually_nhds_iff.mp (hf_curve_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hf_stop_lt))
    let s_hi : ℝ := s_top + min (r_t / 2) ((δ_ode1 - s_top) / 2)
    have hs_hi_gt : s_top < s_hi := by
      have : 0 < min (r_t / 2) ((δ_ode1 - s_top) / 2) :=
        lt_min (half_pos hr_t_pos) (by linarith [hs_top_mem.2])
      dsimp [s_hi]; linarith
    have hs_hi_lt : s_hi < δ_ode1 := by
      have : min (r_t / 2) ((δ_ode1 - s_top) / 2) ≤ (δ_ode1 - s_top) / 2 := min_le_right _ _
      dsimp [s_hi]; linarith [hs_top_mem.2]
    have hf_shi_lt : f (spacetimePoint4 0 (q_box (y, s_hi))) < f p₀ := by
      apply hr_t_lt
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_hi_gt)]
      have : s_hi - s_top ≤ r_t / 2 := by
        dsimp [s_hi]; linarith [min_le_left (r_t / 2) ((δ_ode1 - s_top) / 2)]
      linarith
    have hsub_Wneg : ∀ s ∈ Ioo (-δ_ode1) s_hi, q_box (y, s) ∈ W_neg := by
      intro s hs
      have hs_d1 : s ∈ Ioo (-δ₁) δ₁ :=
        ⟨by linarith [hs.1, hδ_ode1_lt, hδ_ode0_lt],
         by linarith [hs.2, hs_hi_lt, hδ_ode1_lt, hδ_ode0_lt]⟩
      have hshi_d1 : s_hi ∈ Ioo (-δ₁) δ₁ :=
        ⟨by linarith [hs.1, hs.2, hδ_ode1_lt, hδ_ode0_lt],
         by linarith [hs_hi_lt, hδ_ode1_lt, hδ_ode0_lt]⟩
      exact hsub_neg (q_box (y, s)) (hVq'_sub_Vf (hq_box_maps_Vq' ⟨hy_y1, hs_d1⟩))
        (lt_trans (hf_strict_mono y hy_y1 hs_d1 hshi_d1 hs.2) hf_shi_lt)
    have hw_eq_all : ∀ c : Fin m,
        w_sol8 c (y, s₁) = w_neg8_pt c (γ_geod4 0 y s₁) := by
      intro c
      have hu_neg_ode : ∀ s ∈ Ioo (-δ_ode1) s_hi, ∀ i : Fin 8,
          HasDerivAt (fun τ => w_neg8_pt c (γ_geod4 0 y τ) i)
            (∑ j : Fin 8, A_jac (y, s) i j * w_neg8_pt c (γ_geod4 0 y s) j) s := by
        intro s hs i
        have hs_d0 : s ∈ Ioo (-δ_ode0) δ_ode0 :=
          ⟨by linarith [hs.1, hδ_ode1_lt], by linarith [hs.2, hs_hi_lt, hδ_ode1_lt]⟩
        have hs_d1 : s ∈ Ioo (-δ₁) δ₁ :=
          ⟨by linarith [hs_d0.1, hδ_ode0_lt], by linarith [hs_d0.2, hδ_ode0_lt]⟩
        have hq_Wneg : q_box (y, s) ∈ W_neg := hsub_Wneg s hs
        have hq_Vq' : q_box (y, s) ∈ V_q' := hq_box_maps_Vq' ⟨hy_y1, hs_d1⟩
        let xs := γ_geod4 0 y s
        have hxs_Wneg : xs ∈ stationaryCylinder4 W_neg := by
          simpa [xs, γ_geod4, stationaryCylinder4] using hq_Wneg
        have hxs_Vq' : xs ∈ stationaryCylinder4 V_q' := by
          simpa [xs, γ_geod4, stationaryCylinder4] using hq_Vq'
        have hxs_amb : xs ∈ stationaryCylinder4 W_amb := hU_neg_sub_amb hxs_Wneg
        have hq_amb : q_box (y, s) ∈ W_amb := hV_f_sub (hW_neg_sub hq_Wneg)
        have hL_xs : L_all (spacetimePoint4 0 (q_box (y, s))) = L_all xs :=
          (hL_all_time (q_box (y, s)) (0 + t_geod (y, s))).symm
        have hc_xs : ∀ τ α β : Fin 4,
            christoffel4 g (spacetimePoint4 0 (q_box (y, s))) τ α β = christoffel4 g xs τ α β :=
          fun τ α β => (hchris_time (q_box (y, s)) hq_amb (0 + t_geod (y, s)) τ α β).symm
        have hr_xs : ∀ μ β α ρ : Fin 4,
            riemannLow4 g (spacetimePoint4 0 (q_box (y, s))) μ β α ρ = riemannLow4 g xs μ β α ρ :=
          fun μ β α ρ => (hriem_time (q_box (y, s)) hq_amb (0 + t_geod (y, s)) μ β α ρ).symm
        have hgi_xs : ∀ ρ ν : Fin 4,
            (g (spacetimePoint4 0 (q_box (y, s))))⁻¹ ρ ν = (g xs)⁻¹ ρ ν :=
          fun ρ ν => congr_fun (congr_fun
            (hginv_time (q_box (y, s)) hq_amb (0 + t_geod (y, s))).symm ρ) ν
        rw [← e8.apply_symm_apply i]
        cases e8.symm i with
        | inl μ =>
          have hfn : (fun τ => w_neg8_pt c (γ_geod4 0 y τ) (e8 (Sum.inl μ))) =
              fun τ => covectorLower4 g (Z_neg c) (γ_geod4 0 y τ) μ := by
            ext τ; dsimp [w_neg8_pt]; rw [e8.symm_apply_apply]
          rw [hfn]
          have hdiff : DifferentiableAt ℝ (fun z => covectorLower4 g (Z_neg c) z μ) xs :=
            (((hZ_low_cd c μ).contDiffAt (hUW_neg_open.mem_nhds hxs_Wneg)).of_le
              (by simp)).differentiableAt one_ne_zero
          have hchain := hγ_geod4_deriv 0 y (hball_mid_ode0 hy) s hs_d0 hdiff
          refine hchain.congr_deriv ?_
          rw [← e8.sum_comp, Fintype.sum_sum_type]
          have h1 : (∑ ν : Fin 4, A_jac (y, s) (e8 (Sum.inl μ)) (e8 (Sum.inl ν)) *
              w_neg8_pt c xs (e8 (Sum.inl ν))) =
              ∑ ν : Fin 4, (∑ β : Fin 4, L_all xs β * christoffel4 g xs ν β μ) *
                covectorLower4 g (Z_neg c) xs ν := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            dsimp [A_jac, w_neg8_pt]; rw [e8.symm_apply_apply, e8.symm_apply_apply, hL_xs]
            simp_rw [hc_xs]
          have h2 : (∑ ν : Fin 4, A_jac (y, s) (e8 (Sum.inl μ)) (e8 (Sum.inr ν)) *
              w_neg8_pt c xs (e8 (Sum.inr ν))) =
              ∑ β : Fin 4, L_all xs β * covDerivCovec4 g (Z_neg c) xs β μ := by
            have hs2 : ∀ ν : Fin 4, A_jac (y, s) (e8 (Sum.inl μ)) (e8 (Sum.inr ν)) *
                w_neg8_pt c xs (e8 (Sum.inr ν)) =
                (if ν = μ then 1 else 0) * w_neg8_pt c xs (e8 (Sum.inr ν)) := by
              intro ν; dsimp [A_jac]; rw [e8.symm_apply_apply, e8.symm_apply_apply]
            simp_rw [hs2]; simp [w_neg8_pt]
          rw [h1, h2]; unfold dirDeriv4 covDerivCovec4; simp only [Fin.sum_univ_four]; ring
        | inr μ =>
          let η_neg : Vec4 → ℝ :=
            fun z => ∑ β : Fin 4, L_all z β * covDerivCovec4 g (Z_neg c) z β μ
          have hfn : (fun τ => w_neg8_pt c (γ_geod4 0 y τ) (e8 (Sum.inr μ))) =
              fun τ => η_neg (γ_geod4 0 y τ) := by
            ext τ; dsimp [w_neg8_pt, η_neg]; rw [e8.symm_apply_apply]
          rw [hfn]
          have hL_diff_xs : ∀ β : Fin 4, DifferentiableAt ℝ (fun z => L_all z β) xs := fun β =>
            (((hL_all_cd β).contDiffAt
              ((isOpen_stationaryCylinder4 hV_q'_open).mem_nhds hxs_Vq')).of_le
              (by simp)).differentiableAt one_ne_zero
          have hF_diff_xs : ∀ β : Fin 4,
              DifferentiableAt ℝ (fun z => covDerivCovec4 g (Z_neg c) z β μ) xs := fun β =>
            (((hZ_cov_cd c β μ).contDiffAt (hUW_neg_open.mem_nhds hxs_Wneg)).of_le
              (by simp)).differentiableAt one_ne_zero
          have hη_diff : DifferentiableAt ℝ η_neg xs :=
            DifferentiableAt.fun_sum fun β _ => (hL_diff_xs β).fun_mul (hF_diff_xs β)
          have hchain := hγ_geod4_deriv 0 y (hball_mid_ode0 hy) s hs_d0 hη_diff
          refine hchain.congr_deriv ?_
          have hdη : ∀ α : Fin 4,
              pderiv4 α η_neg xs =
                ∑ β : Fin 4, (pderiv4 α (fun z => L_all z β) xs *
                    covDerivCovec4 g (Z_neg c) xs β μ +
                  L_all xs β * pderiv4 α (fun z => covDerivCovec4 g (Z_neg c) z β μ) xs) := by
            intro α; dsimp [η_neg]
            rw [pderiv4_sum univ (fun β _ => (hL_diff_xs β).fun_mul (hF_diff_xs β)) α]
            exact Finset.sum_congr rfl fun β _ => pderiv4_mul (hL_diff_xs β) (hF_diff_xs β) α
          have hgeod_xs : ∀ τ : Fin 4,
              (∑ α : Fin 4, L_all xs α * pderiv4 α (fun z => L_all z τ) xs) =
                -∑ α : Fin 4, ∑ β : Fin 4, christoffel4 g xs τ α β * L_all xs α * L_all xs β := by
            intro τ
            have h0 := congr_fun (hL_all_geod xs hxs_Vq') τ
            unfold covDerivVec4 covDerivAlongVec4 at h0
            simp only [Pi.zero_apply] at h0; linarith
          have hg_neg : IsSmoothLorentzianMetric4 g (stationaryCylinder4 W_neg) :=
            ⟨hUW_neg_open, fun u v => (hg.smooth u v).mono hU_neg_sub_amb,
             fun z hz => hg.lorentzian z (hU_neg_sub_amb hz)⟩
          have hkost : ∀ α β : Fin 4,
              pderiv4 α (fun z => covDerivCovec4 g (Z_neg c) z β μ) xs -
                ∑ τ : Fin 4, (christoffel4 g xs τ α β * covDerivCovec4 g (Z_neg c) xs τ μ +
                  christoffel4 g xs τ α μ * covDerivCovec4 g (Z_neg c) xs β τ) =
                ∑ ρ : Fin 4, riemannLow4 g xs μ β α ρ * Z_neg c xs ρ :=
            fun α β => kostant_killing_second_covDeriv4 hg_neg (hZ_kill c) hxs_Wneg α β μ
          have hZ_raise : ∀ ρ : Fin 4,
              Z_neg c xs ρ = ∑ ν : Fin 4, (g xs)⁻¹ ρ ν * covectorLower4 g (Z_neg c) xs ν :=
            fun ρ => (raise_covectorLower4_eq (hdet_amb xs hxs_amb) ρ).symm
          have hcomb := geod_second_covDeriv_comb4 (L_all xs)
            (fun α β => pderiv4 α (fun z => L_all z β) xs)
            (christoffel4 g xs)
            (fun β ν => covDerivCovec4 g (Z_neg c) xs β ν)
            (fun α β => pderiv4 α (fun z => covDerivCovec4 g (Z_neg c) z β μ) xs) μ hgeod_xs
          rw [← e8.sum_comp, Fintype.sum_sum_type]
          have h1 : (∑ ν : Fin 4, A_jac (y, s) (e8 (Sum.inr μ)) (e8 (Sum.inl ν)) *
              w_neg8_pt c xs (e8 (Sum.inl ν))) =
              ∑ α : Fin 4, ∑ β : Fin 4, L_all xs α * L_all xs β *
                (∑ ρ : Fin 4, riemannLow4 g xs μ β α ρ * Z_neg c xs ρ) := by
            have hs1 : ∀ ν : Fin 4, A_jac (y, s) (e8 (Sum.inr μ)) (e8 (Sum.inl ν)) *
                w_neg8_pt c xs (e8 (Sum.inl ν)) =
                (∑ α : Fin 4, ∑ β : Fin 4, ∑ ρ : Fin 4,
                  L_all xs α * L_all xs β * riemannLow4 g xs μ β α ρ * (g xs)⁻¹ ρ ν) *
                covectorLower4 g (Z_neg c) xs ν := by
              intro ν; dsimp [A_jac, w_neg8_pt]
              rw [e8.symm_apply_apply, e8.symm_apply_apply, hL_xs]; simp_rw [hr_xs, hgi_xs]
            simp_rw [hs1, hZ_raise]; simp only [Fin.sum_univ_four]; ring
          have h2 : (∑ ν : Fin 4, A_jac (y, s) (e8 (Sum.inr μ)) (e8 (Sum.inr ν)) *
              w_neg8_pt c xs (e8 (Sum.inr ν))) =
              ∑ ν : Fin 4, (∑ α : Fin 4, L_all xs α * christoffel4 g xs ν α μ) *
                (∑ β : Fin 4, L_all xs β * covDerivCovec4 g (Z_neg c) xs β ν) := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            dsimp [A_jac, w_neg8_pt]
            rw [e8.symm_apply_apply, e8.symm_apply_apply, hL_xs]; simp_rw [hc_xs]
          rw [h1, h2]
          simp_rw [← hkost]
          change dirDeriv4 η_neg xs (L_all xs) = _
          unfold dirDeriv4; simp_rw [hdη]
          linarith [hcomb]
      have hA_cont : ∀ i j : Fin 8, ContinuousOn (fun s => A_jac (y, s) i j) (Ioo (-δ_ode1) s_hi) := by
        intro i j
        exact (hA_jac_cd i j).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun s hs => ⟨hball_mid_ode0 hy,
            ⟨by linarith [hs.1, hδ_ode1_lt], by linarith [hs.2, hs_hi_lt, hδ_ode1_lt]⟩⟩
      have hsm1_in : s_m1 ∈ Ioo (-δ_ode1) s_hi :=
        ⟨hs_m1_mem.1, lt_of_le_of_lt (le_max_left _ _) hs_hi_gt⟩
      have hs1_in : s₁ ∈ Ioo (-δ_ode1) s_hi :=
        ⟨hs₁.1, lt_of_le_of_lt (le_max_right _ _) hs_hi_gt⟩
      exact linear_ode_fin_unique_on_Ioo hsm1_in hA_cont (hw_sol8_init c y hy)
        (fun s hs i => hw_sol8_ode c y hy s ⟨hs.1, lt_trans hs.2 hs_hi_lt⟩ i)
        hu_neg_ode s₁ hs1_in
    have hq_Wneg : q ∈ W_neg := by
      rw [← hqb_ys1]
      exact hsub_Wneg s₁ ⟨hs₁.1, lt_of_le_of_lt (le_max_right _ _) hs_hi_gt⟩
    have hx_amb : x ∈ stationaryCylinder4 W_amb := hV_f_sub (hW_neg_sub hq_Wneg)
    have hγs1_amb : γ_geod4 0 y s₁ ∈ stationaryCylinder4 W_amb := by
      simpa [γ_geod4, hqb_ys1, stationaryCylinder4] using hV_f_sub (hW_neg_sub hq_Wneg)
    ext ρ
    have hgi_eq : ∀ ν : Fin 4, (g x)⁻¹ ρ ν = (g (γ_geod4 0 y s₁))⁻¹ ρ ν := by
      intro ν
      have h1 := congr_fun (congr_fun (hginv_time q (hV_f_sub (hW_neg_sub hq_Wneg)) (x 0)) ρ) ν
      have h2 := congr_fun (congr_fun
        (hginv_time q (hV_f_sub (hW_neg_sub hq_Wneg)) (0 + t_geod (y, s₁))) ρ) ν
      dsimp [γ_geod4]
      rw [hqb_ys1]
      rw [show spacetimePoint4 (x 0) q = x from spacetimePoint4_eta x] at h1
      exact h1.trans h2.symm
    have hZ_at_γ : ∀ c : Fin m,
        (∑ ν : Fin 4, (g x)⁻¹ ρ ν * w_sol8 c (y, s₁) (e8 (Sum.inl ν))) =
          Z_neg c (spacetimePoint4 (t_geod (y, s₁)) q) ρ := by
      intro c
      simp_rw [hgi_eq, hw_eq_all c]
      have hγ_eq : γ_geod4 0 y s₁ = spacetimePoint4 (t_geod (y, s₁)) q := by
        dsimp [γ_geod4]; rw [zero_add, hqb_ys1]
      have hdet_γ : (g (γ_geod4 0 y s₁)).det ≠ 0 := hdet_amb _ hγs1_amb
      have hr : ∑ ν : Fin 4, (g (γ_geod4 0 y s₁))⁻¹ ρ ν *
          w_neg8_pt c (γ_geod4 0 y s₁) (e8 (Sum.inl ν)) = Z_neg c (γ_geod4 0 y s₁) ρ := by
        have : ∀ ν : Fin 4, w_neg8_pt c (γ_geod4 0 y s₁) (e8 (Sum.inl ν)) =
            covectorLower4 g (Z_neg c) (γ_geod4 0 y s₁) ν := by
          intro ν; dsimp [w_neg8_pt]; rw [e8.symm_apply_apply]
        simp_rw [this]
        exact raise_covectorLower4_eq hdet_γ ρ
      rwa [← hγ_eq]
    have hpair_x : pairG (spatialProj4 x) = (y, s₁) := rfl
    have ht_sp_x : t_sp (spatialProj4 x) = t_geod (y, s₁) := rfl
    calc Z_ext1 a x ρ
        = ∑ c : Fin m, expMatFin C_mat (x 0 - t_geod (y, s₁)) a c *
            (∑ ν : Fin 4, (g x)⁻¹ ρ ν * w_sol8 c (y, s₁) (e8 (Sum.inl ν))) := by
          dsimp [Z_ext1, Ξ1]; rw [hpair_x, ht_sp_x]
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun ν _ => by ring
      _ = ∑ c : Fin m, expMatFin C_mat (x 0 - t_geod (y, s₁)) a c *
            Z_neg c (spacetimePoint4 (t_geod (y, s₁)) q) ρ :=
          Finset.sum_congr rfl fun c _ => by rw [hZ_at_γ c]
      _ = Z_neg a x ρ := by
          have hsh := (hZ_neg_eqv ρ).shift a hq_Wneg (x 0 - t_geod (y, s₁)) (t_geod (y, s₁))
          rw [sub_add_cancel, show spacetimePoint4 (x 0) q = x from spacetimePoint4_eta x] at hsh
          exact hsh.symm
  -- Step 2: `(16 + m)`-component auxiliary skew-2-form tuple `ω_skew : Fin m → Sym2Field4`
  let e16m : (Fin 4 × Fin 4) ⊕ Fin m ≃ Fin (16 + m) :=
    (finProdFinEquiv.sumCongr (Equiv.refl (Fin m))).trans finSumFinEquiv
  let b_om : Fin m → Vec4 → Fin 4 → Fin 4 → ℝ :=
    fun a x α β =>
      ∑ ρ : Fin 4,
        (lieDerivMetric4 (Z_ext1 a) g x α ρ * covDerivVecSlot4 g L_all x ρ β -
         lieDerivMetric4 (Z_ext1 a) g x β ρ * covDerivVecSlot4 g L_all x ρ α)
  have hsub_W1_Vq' : stationaryCylinder4 W_loc1 ⊆ stationaryCylinder4 V_q' :=
    stationaryCylinder4_mono hW_loc1_sub_Vq'
  have hsub_W1_amb : stationaryCylinder4 W_loc1 ⊆ stationaryCylinder4 W_amb :=
    stationaryCylinder4_mono (hW_loc1_sub_Vq'.trans (hVq'_sub_Vf.trans hV_f_sub))
  have hdL_cd : ∀ ρ c : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => covDerivVecSlot4 g L_all x ρ c)
        (stationaryCylinder4 W_loc1) := by
    intro ρ c; unfold covDerivVecSlot4
    refine (contDiffOn_pderiv4_top c hUW_loc1_open ((hL_all_cd ρ).mono hsub_W1_Vq')).add ?_
    exact ContDiffOn.sum fun τ _ =>
      ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb ρ c τ).mono hsub_W1_amb).mul
        ((hL_all_cd τ).mono hsub_W1_Vq')
  have hdL_time : ∀ ρ c : Fin 4, ∀ r ∈ W_loc1, ∀ t : ℝ,
      covDerivVecSlot4 g L_all (spacetimePoint4 t r) ρ c =
        covDerivVecSlot4 g L_all (spacetimePoint4 0 r) ρ c := by
    intro ρ c r hr t; unfold covDerivVecSlot4
    have hp := time_indep_pderiv4 hW_loc1_open (((hL_all_cd ρ).mono hsub_W1_Vq').of_le (by simp))
      (fun r' _ τ => congr_fun (hL_all_time r' τ) ρ) c r hr t
    rw [hp, hL_all_time r t]
    simp_rw [hchris_time r (hV_f_sub (hVq'_sub_Vf hr.1)) t]
  have hb_om_cd : ∀ (a : Fin m) (α β : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => b_om a x α β) (stationaryCylinder4 W_loc1) := by
    intro a α β
    have hπ_cd : ∀ u v : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun x => lieDerivMetric4 (Z_ext1 a) g x u v)
          (stationaryCylinder4 W_loc1) := by
      intro u v; unfold lieDerivMetric4
      refine ((ContDiffOn.sum fun ρ _ => (hZ_ext1_cd a ρ).mul
        ((contDiffOn_pderiv4_top ρ hUW_amb_open (hg.smooth u v)).mono hsub_W1_amb)).add
        (ContDiffOn.sum fun ρ _ => ((hg.smooth ρ v).mono hsub_W1_amb).mul
          (contDiffOn_pderiv4_top u hUW_loc1_open (hZ_ext1_cd a ρ)))).add
        (ContDiffOn.sum fun ρ _ => ((hg.smooth u ρ).mono hsub_W1_amb).mul
          (contDiffOn_pderiv4_top v hUW_loc1_open (hZ_ext1_cd a ρ)))
    exact ContDiffOn.sum fun ρ _ =>
      ((hπ_cd α ρ).mul (hdL_cd ρ β)).sub ((hπ_cd β ρ).mul (hdL_cd ρ α))
  have hb_om_eqv : ∀ α β : Fin 4,
      IsExpEquivariantFamily4 C_mat W_loc1 (fun a x => b_om a x α β) := by
    intro α β
    have hπ_eqv := fun u v => isExpEquivariant_lieDerivMetric4 hW_amb hW_loc1_open
      (hW_loc1_sub_Vq'.trans (hVq'_sub_Vf.trans hV_f_sub)) hg hT_kill hZ_ext1_cd hZ_ext1_eqv u v
    refine IsExpEquivariantFamily4.finset_sum Finset.univ fun ρ _ => ?_
    have hm1 : IsExpEquivariantFamily4 C_mat W_loc1
        (fun a x => lieDerivMetric4 (Z_ext1 a) g x α ρ * covDerivVecSlot4 g L_all x ρ β) := by
      intro a r hr t
      have hm := (hπ_eqv α ρ).mul_time_indep
        (ϕ := fun y => covDerivVecSlot4 g L_all y ρ β) (hdL_time ρ β) a r hr t
      dsimp only at hm ⊢
      simp_rw [mul_comm (lieDerivMetric4 _ g _ α ρ) (covDerivVecSlot4 g L_all _ ρ β)]
      exact hm
    have hm2 : IsExpEquivariantFamily4 C_mat W_loc1
        (fun a x => lieDerivMetric4 (Z_ext1 a) g x β ρ * covDerivVecSlot4 g L_all x ρ α) := by
      intro a r hr t
      have hm := (hπ_eqv β ρ).mul_time_indep
        (ϕ := fun y => covDerivVecSlot4 g L_all y ρ α) (hdL_time ρ α) a r hr t
      dsimp only at hm ⊢
      simp_rw [mul_comm (lieDerivMetric4 _ g _ β ρ) (covDerivVecSlot4 g L_all _ ρ α)]
      exact hm
    exact hm1.sub hm2
  have hb_om_zero_sub : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_loc1, f x < f p₀ →
      ∀ α β : Fin 4, b_om a x α β = 0 := by
    intro a x hx hfx α β
    have hq_Vf : spatialProj4 x ∈ V_f := hVq'_sub_Vf (hW_loc1_sub_Vq' hx)
    have hf_cont_x : ContinuousAt f x :=
      hf_cd.continuousOn.continuousAt
        (hUV_open.mem_nhds (by simpa [stationaryCylinder4] using hq_Vf))
    have hev_sub : Z_ext1 a =ᶠ[𝓝 x] Z_neg a := by
      filter_upwards [hUW_loc1_open.mem_nhds hx,
        hf_cont_x.preimage_mem_nhds (isOpen_Iio.mem_nhds hfx)] with z hz1 hz2
      exact hZ_ext1_agree a z hz1 hz2
    have hx_Wneg : x ∈ stationaryCylinder4 W_neg := by
      have hf0_lt : f (spacetimePoint4 0 (spatialProj4 x)) < f p₀ := by
        rw [← hf_time (spatialProj4 x) hq_Vf (x 0), spacetimePoint4_eta]; exact hfx
      exact hsub_neg (spatialProj4 x) hq_Vf hf0_lt
    have hπ0 : ∀ u v : Fin 4, lieDerivMetric4 (Z_ext1 a) g x u v = 0 := by
      intro u v
      have hdZ : ∀ μ ρ : Fin 4,
          pderiv4 μ (fun z => Z_ext1 a z ρ) x = pderiv4 μ (fun z => Z_neg a z ρ) x :=
        fun μ ρ => pderiv4_eq_of_eventuallyEq (hev_sub.fun_comp (fun v : Vec4 => v ρ)) μ
      unfold lieDerivMetric4
      simp_rw [hZ_ext1_agree a x hx hfx, hdZ]
      exact (hZ_kill a).killing x hx_Wneg u v
    dsimp [b_om]; simp [hπ0]
  let A_om : (Fin 2 → ℝ) × ℝ → Fin (16 + m) → Fin (16 + m) → ℝ :=
    fun p i j =>
      let x0 := spacetimePoint4 0 (q_box p)
      let xg := γ_geod4 0 p.1 p.2
      match e16m.symm i, e16m.symm j with
      | Sum.inl (α, β), Sum.inl (γ, δ) =>
          (if δ = β then ∑ ρ : Fin 4, L_all x0 ρ * christoffel4 g x0 γ ρ α else 0) +
          (if γ = α then ∑ ρ : Fin 4, L_all x0 ρ * christoffel4 g x0 δ ρ β else 0)
      | Sum.inl (α, β), Sum.inr c => b_om c xg α β
      | Sum.inr _, _ => 0
  have hA_om_cd : ∀ i j : Fin (16 + m),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => A_om p i j)
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) := by
    intro i j
    have hsub_mid_0 : ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1 ⊆
        ball (0 : Fin 2 → ℝ) r_ode0 ×ˢ Ioo (-δ_ode0) δ_ode0 := fun p hp =>
      ⟨hball_mid_ode0 hp.1, ⟨by linarith [hp.2.1, hδ_ode1_lt], by linarith [hp.2.2, hδ_ode1_lt]⟩⟩
    have hsub_mid_1 : ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1 ⊆
        ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁ := hsub_mid_0.trans hsub_0_1
    have hx0_cd := hx_Vq'_cd.mono hsub_mid_1
    have hx0_Vq' : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box p))
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) (stationaryCylinder4 V_q') :=
      fun _ hp => hx_maps_Vq' (hsub_mid_1 hp)
    have hx0_amb : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => spacetimePoint4 0 (q_box p))
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) (stationaryCylinder4 W_amb) :=
      fun _ hp => hq_box_maps_amb (hsub_mid_1 hp)
    have hxg_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : (Fin 2 → ℝ) × ℝ => γ_geod4 0 p.1 p.2)
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) := by
      rw [contDiffOn_pi]; intro μ; refine Fin.cases ?_ ?_ μ
      · exact contDiffOn_const.add (ht_geod_cd.mono hsub_mid_0)
      · intro l; exact (coordCLM3 l).contDiff.comp_contDiffOn (hq_box_cd.mono hsub_mid_1)
    have hxg_W1 : MapsTo (fun p : (Fin 2 → ℝ) × ℝ => γ_geod4 0 p.1 p.2)
        (ball (0 : Fin 2 → ℝ) r_y_mid ×ˢ Ioo (-δ_ode1) δ_ode1) (stationaryCylinder4 W_loc1) :=
      fun p hp => by simpa [γ_geod4, stationaryCylinder4] using (hq_box_in_Wloc1 p.1 hp.1 p.2 hp.2).1
    dsimp only [A_om]
    cases e16m.symm i with
    | inl ab =>
      rcases ab with ⟨α, β⟩
      cases e16m.symm j with
      | inl gd =>
        rcases gd with ⟨γ, δ⟩
        dsimp only
        refine ContDiffOn.add ?_ ?_
        · split_ifs
          · exact ContDiffOn.sum fun ρ _ =>
              ((hL_all_cd ρ).comp hx0_cd hx0_Vq').mul
                ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb γ ρ α).comp
                  hx0_cd hx0_amb)
          · exact contDiffOn_const
        · split_ifs
          · exact ContDiffOn.sum fun ρ _ =>
              ((hL_all_cd ρ).comp hx0_cd hx0_Vq').mul
                ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb δ ρ β).comp
                  hx0_cd hx0_amb)
          · exact contDiffOn_const
      | inr c => dsimp only; exact (hb_om_cd c α β).comp hxg_cd hxg_W1
    | inr _ => dsimp only; exact contDiffOn_const
  obtain ⟨r_ode2, δ_ode2, hr_ode2_pos, hδ_ode2_pos, hδ_ode2_lt, hball_ode2, hfund2⟩ :=
    exists_smooth_linear_ode_fundamental_fin isOpen_ball (mem_ball_self hr_y_mid_pos)
      hδ_ode1_pos hA_om_cd
  let s_m2 : ℝ := -δ_ode2 / 2
  have hs_m2_mem : s_m2 ∈ Ioo (-δ_ode2) δ_ode2 :=
    ⟨by dsimp [s_m2]; linarith, by dsimp [s_m2]; linarith⟩
  have hs_m2_d1 : s_m2 ∈ Ioo (-δ₁) δ₁ :=
    ⟨by linarith [hs_m2_mem.1, hδ_ode2_lt, hδ_ode1_lt, hδ_ode0_lt],
     by linarith [hs_m2_mem.2, hδ_ode2_lt, hδ_ode1_lt, hδ_ode0_lt]⟩
  obtain ⟨Φ_om, hΦ_om_cd, hΦ_om_init, hΦ_om_ode⟩ :=
    hfund2 δ_ode2 s_m2 hδ_ode2_pos le_rfl hs_m2_mem
  have hf_sm2_lt0 : f (spacetimePoint4 0 (q_box (0, s_m2))) < f p₀ := by
    have h0_eq : f (spacetimePoint4 0 (q_box (0, 0))) = f p₀ := by
      have hmk0 : mkFlowZ 0 0 = 0 := by ext k; fin_cases k <;> rfl
      dsimp [q_box, p₀]; rw [hmk0, hΨ0]
    rw [← h0_eq]
    exact hf_strict_mono 0 (mem_ball_self hr_y1_pos) hs_m2_d1 ⟨by linarith, by linarith⟩
      (by dsimp [s_m2]; linarith)
  have hf_sm2_cont : ContinuousAt (fun y => f (spacetimePoint4 0 (q_box (y, s_m2)))) 0 := by
    have hpair_cont : ContinuousAt (fun y : Fin 2 → ℝ => (y, s_m2)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    have h0_mem : ((0 : Fin 2 → ℝ), s_m2) ∈ ball (0 : Fin 2 → ℝ) r_y1 ×ˢ Ioo (-δ₁) δ₁ :=
      ⟨mem_ball_self hr_y1_pos, hs_m2_d1⟩
    have hqb_cont : ContinuousAt q_box (0, s_m2) :=
      hq_box_cd.continuousOn.continuousAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds h0_mem)
    have hq0_Vf : q_box (0, s_m2) ∈ V_f := hVq'_sub_Vf (hq_box_maps_Vq' h0_mem)
    have hf0_c : ContinuousAt (fun r => f (spacetimePoint4 0 r)) (q_box (0, s_m2)) :=
      (hf_cd.continuousOn.continuousAt
        (hUV_open.mem_nhds (by simpa [stationaryCylinder4] using hq0_Vf))).comp
        contDiff_spacetimePoint4_zero.continuous.continuousAt
    exact ContinuousAt.comp (g := fun p => f (spacetimePoint4 0 (q_box p)))
      (f := fun y : Fin 2 → ℝ => (y, s_m2)) (hf0_c.comp hqb_cont) hpair_cont
  obtain ⟨r_sm2, hr_sm2_pos, hr_sm2_lt⟩ :=
    Metric.eventually_nhds_iff.mp (hf_sm2_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hf_sm2_lt0))
  let r_y : ℝ := min r_ode2 (r_sm2 / 2)
  have hr_y_pos : 0 < r_y := lt_min hr_ode2_pos (half_pos hr_sm2_pos)
  have hr_y_le_ode2 : r_y ≤ r_ode2 := min_le_left _ _
  let W_loc : Set Vec3 :=
    {q ∈ V_q' | pairG q ∈ ball (0 : Fin 2 → ℝ) r_y ×ˢ Ioo (-δ_ode2) δ_ode2}
  have hW_loc_open : IsOpen W_loc :=
    hpairG_cd.continuousOn.isOpen_inter_preimage hV_q'_open (isOpen_ball.prod isOpen_Ioo)
  have hW_loc_sub_W1 : W_loc ⊆ W_loc1 := fun q hq =>
    ⟨hq.1, ⟨hball_ode2 (mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hq.2.1) hr_y_le_ode2)),
      ⟨by linarith [hq.2.2.1, hδ_ode2_lt], by linarith [hq.2.2.2, hδ_ode2_lt]⟩⟩⟩
  have hW_loc_sub_Vq' : W_loc ⊆ V_q' := fun _ hq => hq.1
  have hq0_Wloc : q₀ ∈ W_loc := by
    refine ⟨hq0_Vq', ?_⟩
    dsimp [pairG]; rw [hGq0]
    have hpy0 : projFlowY 0 = 0 := by ext j; fin_cases j <;> rfl
    have hz20 : ((0 : Vec3) 2) = 0 := rfl
    rw [hpy0, hz20]
    exact ⟨mem_ball_self hr_y_pos, ⟨by linarith, by linarith⟩⟩
  have hq_box_in_Wloc : ∀ y ∈ ball (0 : Fin 2 → ℝ) r_y, ∀ s ∈ Ioo (-δ_ode2) δ_ode2,
      q_box (y, s) ∈ W_loc ∧ pairG (q_box (y, s)) = (y, s) := by
    intro y hy s hs
    have hy_mid : y ∈ ball (0 : Fin 2 → ℝ) r_y_mid :=
      hball_ode2 (mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_le_ode2))
    have hs_d1 : s ∈ Ioo (-δ_ode1) δ_ode1 :=
      ⟨by linarith [hs.1, hδ_ode2_lt], by linarith [hs.2, hδ_ode2_lt]⟩
    obtain ⟨hq_W1, hpair⟩ := hq_box_in_Wloc1 y hy_mid s hs_d1
    exact ⟨⟨hq_W1.1, by rw [hpair]; exact ⟨hy, hs⟩⟩, hpair⟩
  let k_aux : Fin m → Fin (16 + m) := fun c => e16m (Sum.inr c)
  have hΦ_om_inr : ∀ (c c' : Fin m), ∀ y ∈ ball (0 : Fin 2 → ℝ) r_ode2,
      ∀ s ∈ Ioo (-δ_ode2) δ_ode2,
      Φ_om (k_aux c) (y, s) (k_aux c') = if c' = c then 1 else 0 := by
    intro c c' y hy s hs
    let val0 : ℝ := if c' = c then 1 else 0
    have hu1 : ∀ τ ∈ Ioo (-δ_ode2) δ_ode2, ∀ _ : Fin 1,
        HasDerivAt (fun r => Φ_om (k_aux c) (y, r) (k_aux c'))
          (∑ _ : Fin 1, (0 : ℝ) * Φ_om (k_aux c) (y, τ) (k_aux c')) τ := by
      intro τ hτ _
      have hd := hΦ_om_ode (k_aux c) y hy τ hτ (k_aux c')
      refine hd.congr_deriv ?_
      simp only [zero_mul, Finset.sum_const_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      dsimp [A_om, k_aux]; rw [e16m.symm_apply_apply]; simp
    have hu2 : ∀ τ ∈ Ioo (-δ_ode2) δ_ode2, ∀ _ : Fin 1,
        HasDerivAt (fun _ : ℝ => val0) (∑ _ : Fin 1, (0 : ℝ) * val0) τ := by
      intro τ _ _; simp; exact hasDerivAt_const τ val0
    have hinit : (fun _ : Fin 1 => Φ_om (k_aux c) (y, s_m2) (k_aux c')) =
        fun _ : Fin 1 => val0 := by
      ext _; rw [hΦ_om_init (k_aux c) y hy]
      dsimp [basisVecFin, k_aux, val0]
      by_cases h : c' = c
      · subst h; simp
      · have hne : e16m (Sum.inr c') ≠ e16m (Sum.inr c) :=
          fun heq => h (Sum.inr_injective (e16m.injective heq))
        simp [h, hne]
    exact congr_fun (linear_ode_fin_unique_on_Ioo hs_m2_mem
      (fun _ _ => continuousOn_const) hinit hu1 hu2 s hs) 0
  have hω_geod_ode : ∀ (c : Fin m), ∀ y ∈ ball (0 : Fin 2 → ℝ) r_ode2,
      ∀ s ∈ Ioo (-δ_ode2) δ_ode2, ∀ α β : Fin 4,
      HasDerivAt (fun τ => Φ_om (k_aux c) (y, τ) (e16m (Sum.inl (α, β))))
        ((∑ ρ : Fin 4, ∑ τ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
            (christoffel4 g (spacetimePoint4 0 (q_box (y, s))) τ ρ α *
              Φ_om (k_aux c) (y, s) (e16m (Sum.inl (τ, β))) +
             christoffel4 g (spacetimePoint4 0 (q_box (y, s))) τ ρ β *
              Φ_om (k_aux c) (y, s) (e16m (Sum.inl (α, τ))))) +
          b_om c (γ_geod4 0 y s) α β) s := by
    intro c y hy s hs α β
    have hd := hΦ_om_ode (k_aux c) y hy s hs (e16m (Sum.inl (α, β)))
    refine hd.congr_deriv ?_
    rw [← e16m.sum_comp, Fintype.sum_sum_type]
    congr 1
    · rw [Fintype.sum_prod_type]
      have hs_inl : ∀ γ δ : Fin 4,
          A_om (y, s) (e16m (Sum.inl (α, β))) (e16m (Sum.inl (γ, δ))) *
            Φ_om (k_aux c) (y, s) (e16m (Sum.inl (γ, δ))) =
          ((if δ = β then ∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
              christoffel4 g (spacetimePoint4 0 (q_box (y, s))) γ ρ α else 0) +
           (if γ = α then ∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
              christoffel4 g (spacetimePoint4 0 (q_box (y, s))) δ ρ β else 0)) *
          Φ_om (k_aux c) (y, s) (e16m (Sum.inl (γ, δ))) := by
        intro γ δ; dsimp [A_om]; rw [e16m.symm_apply_apply, e16m.symm_apply_apply]
      simp_rw [hs_inl, add_mul, Finset.sum_add_distrib]
      have h1 : (∑ γ : Fin 4, ∑ δ : Fin 4,
          (if δ = β then ∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
              christoffel4 g (spacetimePoint4 0 (q_box (y, s))) γ ρ α else 0) *
            Φ_om (k_aux c) (y, s) (e16m (Sum.inl (γ, δ)))) =
          ∑ γ : Fin 4, (∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
              christoffel4 g (spacetimePoint4 0 (q_box (y, s))) γ ρ α) *
            Φ_om (k_aux c) (y, s) (e16m (Sum.inl (γ, β))) :=
        Finset.sum_congr rfl fun γ _ => by simp
      have h2 : (∑ γ : Fin 4, ∑ δ : Fin 4,
          (if γ = α then ∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
              christoffel4 g (spacetimePoint4 0 (q_box (y, s))) δ ρ β else 0) *
            Φ_om (k_aux c) (y, s) (e16m (Sum.inl (γ, δ)))) =
          ∑ δ : Fin 4, (∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
              christoffel4 g (spacetimePoint4 0 (q_box (y, s))) δ ρ β) *
            Φ_om (k_aux c) (y, s) (e16m (Sum.inl (α, δ))) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun δ _ => by simp
      rw [h1, h2]; simp only [Fin.sum_univ_four]; ring
    · have hs_inr : ∀ c' : Fin m,
          A_om (y, s) (e16m (Sum.inl (α, β))) (e16m (Sum.inr c')) *
            Φ_om (k_aux c) (y, s) (e16m (Sum.inr c')) =
          b_om c' (γ_geod4 0 y s) α β * (if c' = c then 1 else 0) := by
        intro c'
        have hk : e16m (Sum.inr c') = k_aux c' := rfl
        dsimp [A_om]; rw [e16m.symm_apply_apply, e16m.symm_apply_apply, hk, hΦ_om_inr c c' y hy s hs]
      simp_rw [hs_inr]; simp
  let ω_skew : Fin m → Sym2Field4 := fun a x =>
    Matrix.of fun α β =>
      ∑ c : Fin m, expMatFin C_mat (x 0 - t_sp (spatialProj4 x)) a c *
        Φ_om (k_aux c) (pairG (spatialProj4 x)) (e16m (Sum.inl (α, β)))
  have hωs_cd : ∀ (a : Fin m) (α β : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ω_skew a x α β) (stationaryCylinder4 W_loc) := by
    intro a α β
    have hsub_box2 : ball (0 : Fin 2 → ℝ) r_y ×ˢ Ioo (-δ_ode2) δ_ode2 ⊆
        ball (0 : Fin 2 → ℝ) r_ode2 ×ˢ Ioo (-δ_ode2) δ_ode2 :=
      fun p hp => ⟨mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hp.1) hr_y_le_ode2), hp.2⟩
    exact contDiffOn_of_exp_sub_spatial4 C_mat (ht_sp_cd_W1.mono hW_loc_sub_W1)
      (fun c => ((hΦ_om_cd (k_aux c) (e16m (Sum.inl (α, β)))).mono hsub_box2).comp
        (hpairG_cd.mono hW_loc_sub_Vq') fun _ hq => hq.2) a
  have hωs_eqv : ∀ α β : Fin 4,
      IsExpEquivariantFamily4 C_mat W_loc (fun a x => ω_skew a x α β) :=
    fun α β => isExpEquivariant_of_exp_sub_spatial4 C_mat W_loc t_sp
      (fun c q => Φ_om (k_aux c) (pairG q) (e16m (Sum.inl (α, β))))
  have hωs_transport : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4,
      covDerivSym2Along4 g (L_all x) (ω_skew a) x α β = b_om a x α β := by
    intro a x hx α β
    have hUW_loc_open : IsOpen (stationaryCylinder4 W_loc) :=
      isOpen_stationaryCylinder4 hW_loc_open
    let q := spatialProj4 x
    have hq_W : q ∈ W_loc := hx
    let y := projFlowY (G q)
    let s := G q 2
    have hy : y ∈ ball (0 : Fin 2 → ℝ) r_y := hq_W.2.1
    have hs : s ∈ Ioo (-δ_ode2) δ_ode2 := hq_W.2.2
    have hy_ode2 : y ∈ ball (0 : Fin 2 → ℝ) r_ode2 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_le_ode2)
    have hy_ode0 : y ∈ ball (0 : Fin 2 → ℝ) r_ode0 := hball_mid_ode0 (hball_ode2 hy_ode2)
    have hs_d0 : s ∈ Ioo (-δ_ode0) δ_ode0 :=
      ⟨by linarith [hs.1, hδ_ode2_lt, hδ_ode1_lt], by linarith [hs.2, hδ_ode2_lt, hδ_ode1_lt]⟩
    have hqb_ys : q_box (y, s) = q := by
      dsimp [q_box, y, s]; rw [mkFlowZ_eta (G q), hΨG q hq_W.1]
    let t₀ : ℝ := x 0 - t_geod (y, s)
    have hγ_at_s : γ_geod4 t₀ y s = x := by
      dsimp [γ_geod4, t₀]; rw [hqb_ys, sub_add_cancel]; exact spacetimePoint4_eta x
    have hev_curve : (fun τ => ω_skew a (γ_geod4 t₀ y τ) α β) =ᶠ[𝓝 s]
        fun τ => ∑ c : Fin m, expMatFin C_mat t₀ a c *
          Φ_om (k_aux c) (y, τ) (e16m (Sum.inl (α, β))) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with τ hτ
      have hsp_eq :
          pairG (spatialProj4 (spacetimePoint4 (t₀ + t_geod (y, τ)) (q_box (y, τ)))) = (y, τ) := by
        rw [spatialProj4_spacetimePoint4]; exact (hq_box_in_Wloc y hy τ hτ).2
      change ∑ c : Fin m,
        expMatFin C_mat ((t₀ + t_geod (y, τ)) -
          t_geod (pairG (spatialProj4 (spacetimePoint4 (t₀ + t_geod (y, τ)) (q_box (y, τ)))))) a c *
        Φ_om (k_aux c) (pairG (spatialProj4 (spacetimePoint4 (t₀ + t_geod (y, τ)) (q_box (y, τ)))))
          (e16m (Sum.inl (α, β))) = _
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hsp_eq, add_sub_cancel_right]
    have hω_s_deriv := (HasDerivAt.fun_sum fun c _ =>
      (hω_geod_ode c y hy_ode2 s hs α β).const_mul (expMatFin C_mat t₀ a c)).congr_of_eventuallyEq
      hev_curve
    have hω_diff : DifferentiableAt ℝ (fun z => ω_skew a z α β) (γ_geod4 t₀ y s) := by
      rw [hγ_at_s]
      exact (((hωs_cd a α β).contDiffAt (hUW_loc_open.mem_nhds hx)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hchain := hγ_geod4_deriv t₀ y hy_ode0 s hs_d0 hω_diff
    have heq_d := hchain.unique hω_s_deriv
    rw [hγ_at_s] at heq_d
    have hpair_x : pairG (spatialProj4 x) = (y, s) := rfl
    have ht_diff_x : x 0 - t_sp (spatialProj4 x) = t₀ := rfl
    have hq_amb : q ∈ W_amb := hV_f_sub (hVq'_sub_Vf hq_W.1)
    have hLx : L_all (spacetimePoint4 0 (q_box (y, s))) = L_all x := by
      rw [hqb_ys]; conv_rhs => rw [← spacetimePoint4_eta x, hL_all_time q (x 0)]
    have hcx : ∀ τ ρ u : Fin 4,
        christoffel4 g (spacetimePoint4 0 (q_box (y, s))) τ ρ u = christoffel4 g x τ ρ u := by
      intro τ ρ u; rw [hqb_ys]; conv_rhs => rw [← spacetimePoint4_eta x, hchris_time q hq_amb (x 0)]
    have hbx_sum : (∑ c : Fin m, expMatFin C_mat t₀ a c * b_om c (γ_geod4 0 y s) α β) =
        b_om a x α β := by
      have hγ0 : γ_geod4 0 y s = spacetimePoint4 (t_geod (y, s)) q := by
        dsimp [γ_geod4]; rw [zero_add, hqb_ys]
      rw [hγ0]
      have hsh := (hb_om_eqv α β).shift a (hW_loc_sub_W1 hq_W) t₀ (t_geod (y, s))
      have ht_add : t₀ + t_geod (y, s) = x 0 := sub_add_cancel (x 0) (t_geod (y, s))
      rw [ht_add, show spacetimePoint4 (x 0) q = x from spacetimePoint4_eta x] at hsh
      exact hsh.symm
    have hrhs_exp :
        (∑ c : Fin m, expMatFin C_mat t₀ a c *
          ((∑ ρ : Fin 4, ∑ τ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
              (christoffel4 g (spacetimePoint4 0 (q_box (y, s))) τ ρ α *
                Φ_om (k_aux c) (y, s) (e16m (Sum.inl (τ, β))) +
               christoffel4 g (spacetimePoint4 0 (q_box (y, s))) τ ρ β *
                Φ_om (k_aux c) (y, s) (e16m (Sum.inl (α, τ))))) +
            b_om c (γ_geod4 0 y s) α β)) =
        (∑ ρ : Fin 4, ∑ τ : Fin 4, L_all x ρ *
          (christoffel4 g x τ ρ α * ω_skew a x τ β +
           christoffel4 g x τ ρ β * ω_skew a x α τ)) +
        b_om a x α β := by
      have hω_entry : ∀ u v : Fin 4,
          ω_skew a x u v = ∑ c : Fin m,
            expMatFin C_mat t₀ a c * Φ_om (k_aux c) (y, s) (e16m (Sum.inl (u, v))) :=
        fun _ _ => rfl
      simp_rw [mul_add, Finset.sum_add_distrib, hbx_sum, hLx, hcx, hω_entry]
      congr 1
      simp only [Fin.sum_univ_four]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [hrhs_exp] at heq_d
    unfold covDerivSym2Along4
    unfold dirDeriv4 at heq_d
    simp only [Fin.sum_univ_four] at heq_d ⊢; linarith
  have hωs_skew : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_loc, ∀ α β : Fin 4,
      ω_skew a x β α = -ω_skew a x α β := by
    intro a x hx α β
    let q := spatialProj4 x
    have hq_W : q ∈ W_loc := hx
    let y := projFlowY (G q)
    let s₁ := G q 2
    have hy : y ∈ ball (0 : Fin 2 → ℝ) r_y := hq_W.2.1
    have hs₁ : s₁ ∈ Ioo (-δ_ode2) δ_ode2 := hq_W.2.2
    have hy_ode2 : y ∈ ball (0 : Fin 2 → ℝ) r_ode2 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_le_ode2)
    have hy_y1 : y ∈ ball (0 : Fin 2 → ℝ) r_y1 := hball_mid_y1 (hball_ode2 hy_ode2)
    let e16 : Fin 4 × Fin 4 ≃ Fin 16 := finProdFinEquiv
    let A16 : ℝ → Fin 16 → Fin 16 → ℝ := fun s i j =>
      let x0 := spacetimePoint4 0 (q_box (y, s))
      let ab := e16.symm i
      let gd := e16.symm j
      (if gd.2 = ab.2 then ∑ ρ : Fin 4, L_all x0 ρ * christoffel4 g x0 gd.1 ρ ab.1 else 0) +
      (if gd.1 = ab.1 then ∑ ρ : Fin 4, L_all x0 ρ * christoffel4 g x0 gd.2 ρ ab.2 else 0)
    have hA16_cont : ∀ i j : Fin 16, ContinuousOn (fun s => A16 s i j) (Ioo (-δ_ode2) δ_ode2) := by
      intro i j
      have hp_c : ContinuousOn (fun s : ℝ => spacetimePoint4 0 (q_box (y, s)))
          (Ioo (-δ_ode2) δ_ode2) :=
        contDiff_spacetimePoint4_zero.continuous.comp_continuousOn
          (hq_box_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun s hs =>
            ⟨hy_y1, ⟨by linarith [hs.1, hδ_ode2_lt, hδ_ode1_lt, hδ_ode0_lt],
                     by linarith [hs.2, hδ_ode2_lt, hδ_ode1_lt, hδ_ode0_lt]⟩⟩)
      have hp_Vq' : MapsTo (fun s : ℝ => spacetimePoint4 0 (q_box (y, s)))
          (Ioo (-δ_ode2) δ_ode2) (stationaryCylinder4 V_q') := fun s hs => by
        simpa [stationaryCylinder4] using hq_box_maps_Vq'
          ⟨hy_y1, ⟨by linarith [hs.1, hδ_ode2_lt, hδ_ode1_lt, hδ_ode0_lt],
                   by linarith [hs.2, hδ_ode2_lt, hδ_ode1_lt, hδ_ode0_lt]⟩⟩
      have hp_amb : MapsTo (fun s : ℝ => spacetimePoint4 0 (q_box (y, s)))
          (Ioo (-δ_ode2) δ_ode2) (stationaryCylinder4 W_amb) := fun _ hs =>
        hV_f_sub (hVq'_sub_Vf (hp_Vq' hs))
      dsimp only [A16]
      refine ContinuousOn.add ?_ ?_ <;> (
        split_ifs
        · exact continuousOn_finsetSum _ fun ρ _ =>
            ((hL_all_cd ρ).continuousOn.comp hp_c hp_Vq').mul
              ((contDiffOn_christoffel4 hUW_amb_open hg.smooth hdet_amb _ ρ _).continuousOn.comp
                hp_c hp_amb)
        · exact continuousOn_const)
    have hc_skew : ∀ c : Fin m,
        Φ_om (k_aux c) (y, s₁) (e16m (Sum.inl (α, β))) +
        Φ_om (k_aux c) (y, s₁) (e16m (Sum.inl (β, α))) = 0 := by
      intro c
      let u_sym : ℝ → Fin 16 → ℝ := fun s i =>
        let ab := e16.symm i
        Φ_om (k_aux c) (y, s) (e16m (Sum.inl (ab.1, ab.2))) +
        Φ_om (k_aux c) (y, s) (e16m (Sum.inl (ab.2, ab.1)))
      have hu_init : u_sym s_m2 = fun _ => 0 := by
        ext i; dsimp [u_sym]; rw [hΦ_om_init (k_aux c) y hy_ode2]
        have hne1 : e16m (Sum.inl ((e16.symm i).1, (e16.symm i).2)) ≠ k_aux c :=
          fun h => Sum.inl_ne_inr (e16m.injective h)
        have hne2 : e16m (Sum.inl ((e16.symm i).2, (e16.symm i).1)) ≠ k_aux c :=
          fun h => Sum.inl_ne_inr (e16m.injective h)
        simp [basisVecFin, hne1, hne2]
      have hu_ode : ∀ s ∈ Ioo (-δ_ode2) δ_ode2, ∀ i : Fin 16,
          HasDerivAt (fun τ => u_sym τ i) (∑ j : Fin 16, A16 s i j * u_sym s j) s := by
        intro s hs i
        rcases hab : e16.symm i with ⟨u, v⟩
        have hfn : (fun τ => u_sym τ i) =
            fun τ => Φ_om (k_aux c) (y, τ) (e16m (Sum.inl (u, v))) +
              Φ_om (k_aux c) (y, τ) (e16m (Sum.inl (v, u))) := by
          ext τ; dsimp [u_sym]; rw [hab]
        rw [hfn]
        have hadd := (hω_geod_ode c y hy_ode2 s hs u v).add (hω_geod_ode c y hy_ode2 s hs v u)
        refine hadd.congr_deriv ?_
        have hb_cancel : b_om c (γ_geod4 0 y s) u v + b_om c (γ_geod4 0 y s) v u = 0 := by
          dsimp [b_om]; simp only [Fin.sum_univ_four]; ring
        rw [← e16.sum_comp, Fintype.sum_prod_type]
        have hsj : ∀ γ δ : Fin 4,
            A16 s i (e16 (γ, δ)) * u_sym s (e16 (γ, δ)) =
              ((if δ = v then ∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
                  christoffel4 g (spacetimePoint4 0 (q_box (y, s))) γ ρ u else 0) +
               (if γ = u then ∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
                  christoffel4 g (spacetimePoint4 0 (q_box (y, s))) δ ρ v else 0)) *
              (Φ_om (k_aux c) (y, s) (e16m (Sum.inl (γ, δ))) +
               Φ_om (k_aux c) (y, s) (e16m (Sum.inl (δ, γ)))) := by
          intro γ δ; dsimp [A16, u_sym]; rw [hab, e16.symm_apply_apply]
        simp_rw [hsj, add_mul, Finset.sum_add_distrib]
        have hleft : (∑ γ : Fin 4, ∑ δ : Fin 4,
            (if δ = v then ∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
                christoffel4 g (spacetimePoint4 0 (q_box (y, s))) γ ρ u else 0) *
              (Φ_om (k_aux c) (y, s) (e16m (Sum.inl (γ, δ))) +
               Φ_om (k_aux c) (y, s) (e16m (Sum.inl (δ, γ))))) =
            ∑ γ : Fin 4, (∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
                christoffel4 g (spacetimePoint4 0 (q_box (y, s))) γ ρ u) *
              (Φ_om (k_aux c) (y, s) (e16m (Sum.inl (γ, v))) +
               Φ_om (k_aux c) (y, s) (e16m (Sum.inl (v, γ)))) :=
          Finset.sum_congr rfl fun γ _ => by simp
        have hright : (∑ γ : Fin 4, ∑ δ : Fin 4,
            (if γ = u then ∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
                christoffel4 g (spacetimePoint4 0 (q_box (y, s))) δ ρ v else 0) *
              (Φ_om (k_aux c) (y, s) (e16m (Sum.inl (γ, δ))) +
               Φ_om (k_aux c) (y, s) (e16m (Sum.inl (δ, γ))))) =
            ∑ δ : Fin 4, (∑ ρ : Fin 4, L_all (spacetimePoint4 0 (q_box (y, s))) ρ *
                christoffel4 g (spacetimePoint4 0 (q_box (y, s))) δ ρ v) *
              (Φ_om (k_aux c) (y, s) (e16m (Sum.inl (u, δ))) +
               Φ_om (k_aux c) (y, s) (e16m (Sum.inl (δ, u)))) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun δ _ => by simp
        rw [hleft, hright]
        simp only [Fin.sum_univ_four] at hb_cancel ⊢; linarith
      have hu0_ode : ∀ s ∈ Ioo (-δ_ode2) δ_ode2, ∀ i : Fin 16,
          HasDerivAt (fun _ : ℝ => (0 : ℝ)) (∑ j : Fin 16, A16 s i j * (0 : ℝ)) s := by
        intro s _ _; simp only [mul_zero, Finset.sum_const_zero]; exact hasDerivAt_const s 0
      have hi_eq := congr_fun (linear_ode_fin_unique_on_Ioo hs_m2_mem hA16_cont hu_init
        hu_ode hu0_ode s₁ hs₁) (e16 (α, β))
      dsimp [u_sym] at hi_eq; rwa [e16.symm_apply_apply] at hi_eq
    have hsum0 : ω_skew a x α β + ω_skew a x β α = 0 := by
      change (∑ c : Fin m, expMatFin C_mat (x 0 - t_sp (spatialProj4 x)) a c *
          Φ_om (k_aux c) (y, s₁) (e16m (Sum.inl (α, β)))) +
        (∑ c : Fin m, expMatFin C_mat (x 0 - t_sp (spatialProj4 x)) a c *
          Φ_om (k_aux c) (y, s₁) (e16m (Sum.inl (β, α)))) = 0
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [← mul_add, hc_skew c, mul_zero]
    linarith
  have hωs_agree : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_loc,
      f x < f p₀ → ∀ α β : Fin 4, ω_skew a x α β = 0 := by
    intro a x hx hfx_lt α β
    let q := spatialProj4 x
    have hq_W : q ∈ W_loc := hx
    let y := projFlowY (G q)
    let s₁ := G q 2
    have hy : y ∈ ball (0 : Fin 2 → ℝ) r_y := hq_W.2.1
    have hs₁ : s₁ ∈ Ioo (-δ_ode2) δ_ode2 := hq_W.2.2
    have hy_ode2 : y ∈ ball (0 : Fin 2 → ℝ) r_ode2 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_le_ode2)
    have hy_mid : y ∈ ball (0 : Fin 2 → ℝ) r_y_mid := hball_ode2 hy_ode2
    have hy_y1 : y ∈ ball (0 : Fin 2 → ℝ) r_y1 := hball_mid_y1 hy_mid
    have hqb_ys1 : q_box (y, s₁) = q := by
      dsimp [q_box, y, s₁]; rw [mkFlowZ_eta (G q), hΨG q hq_W.1]
    have hf0_q_lt : f (spacetimePoint4 0 (q_box (y, s₁))) < f p₀ := by
      rw [hqb_ys1, ← hf_time q (hVq'_sub_Vf hq_W.1) (x 0), spacetimePoint4_eta]; exact hfx_lt
    have hf0_sm2_lt : f (spacetimePoint4 0 (q_box (y, s_m2))) < f p₀ := by
      have hy_sm2 : dist y 0 < r_sm2 :=
        lt_trans (lt_of_lt_of_le (mem_ball.mp hy) (min_le_right _ _)) (half_lt_self hr_sm2_pos)
      exact hr_sm2_lt hy_sm2
    let s_top : ℝ := max s_m2 s₁
    have hs_top_mem : s_top ∈ Ioo (-δ_ode2) δ_ode2 :=
      ⟨lt_of_lt_of_le hs_m2_mem.1 (le_max_left _ _), max_lt hs_m2_mem.2 hs₁.2⟩
    have hf_stop_lt : f (spacetimePoint4 0 (q_box (y, s_top))) < f p₀ := by
      rcases max_choice s_m2 s₁ with htop | htop <;> rw [show s_top = _ from htop]
      · exact hf0_sm2_lt
      · exact hf0_q_lt
    have hstop_d1 : s_top ∈ Ioo (-δ₁) δ₁ :=
      ⟨by linarith [hs_top_mem.1, hδ_ode2_lt, hδ_ode1_lt, hδ_ode0_lt],
       by linarith [hs_top_mem.2, hδ_ode2_lt, hδ_ode1_lt, hδ_ode0_lt]⟩
    have hf_curve_cont : ContinuousAt (fun τ => f (spacetimePoint4 0 (q_box (y, τ)))) s_top := by
      have hp_cont : ContinuousAt (fun τ : ℝ => (y, τ)) s_top :=
        continuousAt_const.prodMk continuousAt_id
      have hqb_c : ContinuousAt q_box (y, s_top) :=
        hq_box_cd.continuousOn.continuousAt
          ((isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨hy_y1, hstop_d1⟩)
      have hq_Vf : q_box (y, s_top) ∈ V_f := hVq'_sub_Vf (hq_box_maps_Vq' ⟨hy_y1, hstop_d1⟩)
      have hf0_c : ContinuousAt (fun r => f (spacetimePoint4 0 r)) (q_box (y, s_top)) :=
        (hf_cd.continuousOn.continuousAt
          (hUV_open.mem_nhds (by simpa [stationaryCylinder4] using hq_Vf))).comp
          contDiff_spacetimePoint4_zero.continuous.continuousAt
      exact (hf0_c.comp hqb_c).comp hp_cont
    obtain ⟨r_t, hr_t_pos, hr_t_lt⟩ :=
      Metric.eventually_nhds_iff.mp (hf_curve_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hf_stop_lt))
    let s_hi : ℝ := s_top + min (r_t / 2) ((δ_ode2 - s_top) / 2)
    have hs_hi_gt : s_top < s_hi := by
      have : 0 < min (r_t / 2) ((δ_ode2 - s_top) / 2) :=
        lt_min (half_pos hr_t_pos) (by linarith [hs_top_mem.2])
      dsimp [s_hi]; linarith
    have hs_hi_lt : s_hi < δ_ode2 := by
      have : min (r_t / 2) ((δ_ode2 - s_top) / 2) ≤ (δ_ode2 - s_top) / 2 := min_le_right _ _
      dsimp [s_hi]; linarith [hs_top_mem.2]
    have hf_shi_lt : f (spacetimePoint4 0 (q_box (y, s_hi))) < f p₀ := by
      apply hr_t_lt
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_hi_gt)]
      have : s_hi - s_top ≤ r_t / 2 := by
        dsimp [s_hi]; linarith [min_le_left (r_t / 2) ((δ_ode2 - s_top) / 2)]
      linarith
    have hsub_f_lt : ∀ s ∈ Ioo (-δ_ode2) s_hi,
        f (γ_geod4 0 y s) < f p₀ := by
      intro s hs
      have hs_d1 : s ∈ Ioo (-δ₁) δ₁ :=
        ⟨by linarith [hs.1, hδ_ode2_lt, hδ_ode1_lt, hδ_ode0_lt],
         by linarith [hs.2, hs_hi_lt, hδ_ode2_lt, hδ_ode1_lt, hδ_ode0_lt]⟩
      have hshi_d1 : s_hi ∈ Ioo (-δ₁) δ₁ :=
        ⟨by linarith [hs.1, hs.2, hδ_ode2_lt, hδ_ode1_lt, hδ_ode0_lt],
         by linarith [hs_hi_lt, hδ_ode2_lt, hδ_ode1_lt, hδ_ode0_lt]⟩
      have hq_Vf : q_box (y, s) ∈ V_f := hVq'_sub_Vf (hq_box_maps_Vq' ⟨hy_y1, hs_d1⟩)
      dsimp [γ_geod4]; rw [hf_time (q_box (y, s)) hq_Vf]
      exact lt_trans (hf_strict_mono y hy_y1 hs_d1 hshi_d1 hs.2) hf_shi_lt
    have hc_zero : ∀ c : Fin m,
        Φ_om (k_aux c) (y, s₁) (e16m (Sum.inl (α, β))) = 0 := by
      intro c
      let u_const : ℝ → Fin (16 + m) → ℝ := fun _ => basisVecFin (16 + m) (k_aux c)
      have hinit_c : Φ_om (k_aux c) (y, s_m2) = u_const s_m2 := hΦ_om_init (k_aux c) y hy_ode2
      have hu_const_ode : ∀ s ∈ Ioo (-δ_ode2) s_hi, ∀ i : Fin (16 + m),
          HasDerivAt (fun τ => u_const τ i) (∑ j : Fin (16 + m), A_om (y, s) i j * u_const s j) s := by
        intro s hs i
        have hs_mid : s ∈ Ioo (-δ_ode1) δ_ode1 :=
          ⟨by linarith [hs.1, hδ_ode2_lt], by linarith [hs.2, hs_hi_lt, hδ_ode2_lt]⟩
        have hxs_W1 : γ_geod4 0 y s ∈ stationaryCylinder4 W_loc1 := by
          simpa [γ_geod4, stationaryCylinder4] using (hq_box_in_Wloc1 y hy_mid s hs_mid).1
        have hsum0 : ∑ j : Fin (16 + m), A_om (y, s) i j * u_const s j = 0 := by
          dsimp [u_const]
          rw [Finset.sum_eq_single (k_aux c)]
          · simp only [basisVecFin, ↓reduceIte, mul_one]; dsimp [A_om, k_aux]
            cases e16m.symm i with
            | inl ab =>
              rcases ab with ⟨u, v⟩; rw [e16m.symm_apply_apply]
              exact hb_om_zero_sub c _ hxs_W1 (hsub_f_lt s hs) u v
            | inr _ => rfl
          · intro j _ hj; simp [basisVecFin, hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum0]; exact hasDerivAt_const s _
      have hA_cont : ∀ i j : Fin (16 + m),
          ContinuousOn (fun s => A_om (y, s) i j) (Ioo (-δ_ode2) s_hi) := fun i j =>
        (hA_om_cd i j).continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun s hs =>
          ⟨hy_mid, ⟨by linarith [hs.1, hδ_ode2_lt], by linarith [hs.2, hs_hi_lt, hδ_ode2_lt]⟩⟩
      have hsm2_in : s_m2 ∈ Ioo (-δ_ode2) s_hi :=
        ⟨hs_m2_mem.1, lt_of_le_of_lt (le_max_left _ _) hs_hi_gt⟩
      have hs1_in : s₁ ∈ Ioo (-δ_ode2) s_hi :=
        ⟨hs₁.1, lt_of_le_of_lt (le_max_right _ _) hs_hi_gt⟩
      have hi_eq := congr_fun (linear_ode_fin_unique_on_Ioo hsm2_in hA_cont hinit_c
        (fun s hs i => hΦ_om_ode (k_aux c) y hy_ode2 s ⟨hs.1, lt_trans hs.2 hs_hi_lt⟩ i)
        hu_const_ode s₁ hs1_in) (e16m (Sum.inl (α, β)))
      have hne : e16m (Sum.inl (α, β)) ≠ k_aux c := fun h => Sum.inl_ne_inr (e16m.injective h)
      dsimp [u_const] at hi_eq; rw [hi_eq]; simp [basisVecFin, hne]
    change ∑ c : Fin m, expMatFin C_mat (x 0 - t_sp (spatialProj4 x)) a c *
        Φ_om (k_aux c) (y, s₁) (e16m (Sum.inl (α, β))) = 0
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [hc_zero c, mul_zero]
  have htransport_zero :
      ∀ (N : ℕ) (u : Fin N → Vec4 → ℝ) (A : Vec4 → Fin N → Fin N → ℝ),
        (∀ i : Fin N, DifferentiableOn ℝ (u i) (stationaryCylinder4 W_loc)) →
        (∀ i j : Fin N, ContinuousOn (fun x => A x i j) (stationaryCylinder4 W_loc)) →
        (∀ x ∈ stationaryCylinder4 W_loc, f x < f p₀ → ∀ i : Fin N, u i x = 0) →
        (∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin N,
          dirDeriv4 (u i) x (L_all x) = ∑ j : Fin N, A x i j * u j x) →
        ∀ x ∈ stationaryCylinder4 W_loc, ∀ i : Fin N, u i x = 0 := by
    intro N u A hu_diff hA_cont hu_sub hu_ode x hx i
    have hUW_loc_open : IsOpen (stationaryCylinder4 W_loc) :=
      isOpen_stationaryCylinder4 hW_loc_open
    let q := spatialProj4 x
    have hq_W : q ∈ W_loc := hx
    let y := projFlowY (G q)
    let s₁ := G q 2
    have hy : y ∈ ball (0 : Fin 2 → ℝ) r_y := hq_W.2.1
    have hs₁ : s₁ ∈ Ioo (-δ_ode2) δ_ode2 := hq_W.2.2
    have hy_ode2 : y ∈ ball (0 : Fin 2 → ℝ) r_ode2 :=
      mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hy) hr_y_le_ode2)
    have hy_mid : y ∈ ball (0 : Fin 2 → ℝ) r_y_mid := hball_ode2 hy_ode2
    have hy_ode0 : y ∈ ball (0 : Fin 2 → ℝ) r_ode0 := hball_mid_ode0 hy_mid
    have hy_y1 : y ∈ ball (0 : Fin 2 → ℝ) r_y1 := hball_ode0 hy_ode0
    let t₀ : ℝ := x 0 - t_geod (y, s₁)
    have hγ_Wloc : ∀ s ∈ Ioo (-δ_ode2) δ_ode2, γ_geod4 t₀ y s ∈ stationaryCylinder4 W_loc :=
      fun s hs => by simpa [γ_geod4, stationaryCylinder4] using (hq_box_in_Wloc y hy s hs).1
    have hγ_cont : ContinuousOn (fun s : ℝ => γ_geod4 t₀ y s) (Ioo (-δ_ode2) δ_ode2) := by
      rw [continuousOn_pi]; intro μ; refine Fin.cases ?_ ?_ μ
      · exact continuousOn_const.add
          (ht_geod_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun s hs =>
            ⟨hy_ode0, ⟨by linarith [hs.1, hδ_ode2_lt, hδ_ode1_lt],
                       by linarith [hs.2, hδ_ode2_lt, hδ_ode1_lt]⟩⟩)
      · intro l
        exact ((coordCLM3 l).continuous.comp_continuousOn
          (hq_box_cd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun s hs =>
            ⟨hy_y1, ⟨by linarith [hs.1, hδ_ode2_lt, hδ_ode1_lt, hδ_ode0_lt],
                     by linarith [hs.2, hδ_ode2_lt, hδ_ode1_lt, hδ_ode0_lt]⟩⟩))
    let u_s : ℝ → Fin N → ℝ := fun s k => u k (γ_geod4 t₀ y s)
    let A_s : ℝ → Fin N → Fin N → ℝ := fun s k l => A (γ_geod4 t₀ y s) k l
    have hA_s_cont : ∀ k l : Fin N, ContinuousOn (fun s => A_s s k l) (Ioo (-δ_ode2) δ_ode2) :=
      fun k l => (hA_cont k l).comp hγ_cont hγ_Wloc
    have hu_s_init : u_s s_m2 = fun _ => 0 := by
      ext k; dsimp [u_s]
      have hf_lt : f (γ_geod4 t₀ y s_m2) < f p₀ := by
        have hq_Vf : q_box (y, s_m2) ∈ V_f :=
          hVq'_sub_Vf (hq_box_maps_Vq' ⟨hy_y1, hs_m2_d1⟩)
        dsimp [γ_geod4]; rw [hf_time (q_box (y, s_m2)) hq_Vf]
        have hy_sm2 : dist y 0 < r_sm2 :=
          lt_trans (lt_of_lt_of_le (mem_ball.mp hy) (min_le_right _ _)) (half_lt_self hr_sm2_pos)
        exact hr_sm2_lt hy_sm2
      exact hu_sub _ (hγ_Wloc s_m2 hs_m2_mem) hf_lt k
    have hu_s_ode : ∀ s ∈ Ioo (-δ_ode2) δ_ode2, ∀ k : Fin N,
        HasDerivAt (fun τ => u_s τ k) (∑ l : Fin N, A_s s k l * u_s s l) s := by
      intro s hs k
      have hs_d0 : s ∈ Ioo (-δ_ode0) δ_ode0 :=
        ⟨by linarith [hs.1, hδ_ode2_lt, hδ_ode1_lt], by linarith [hs.2, hδ_ode2_lt, hδ_ode1_lt]⟩
      have hdiff : DifferentiableAt ℝ (u k) (γ_geod4 t₀ y s) :=
        (hu_diff k).differentiableAt (hUW_loc_open.mem_nhds (hγ_Wloc s hs))
      have hd := hγ_geod4_deriv t₀ y hy_ode0 s hs_d0 hdiff
      rwa [hu_ode _ (hγ_Wloc s hs) k] at hd
    have hu0_ode : ∀ s ∈ Ioo (-δ_ode2) δ_ode2, ∀ k : Fin N,
        HasDerivAt (fun _ : ℝ => (0 : ℝ)) (∑ l : Fin N, A_s s k l * (0 : ℝ)) s := by
      intro s _ _; simp only [mul_zero, Finset.sum_const_zero]; exact hasDerivAt_const s 0
    have heq0 := linear_ode_fin_unique_on_Ioo hs_m2_mem hA_s_cont hu_s_init
      hu_s_ode hu0_ode s₁ hs₁
    have hqb_ys1 : q_box (y, s₁) = q := by
      dsimp [q_box, y, s₁]; rw [mkFlowZ_eta (G q), hΨG q hq_W.1]
    have hγ_s1 : γ_geod4 t₀ y s₁ = x := by
      dsimp [γ_geod4, t₀]; rw [hqb_ys1, sub_add_cancel]; exact spacetimePoint4_eta x
    have hi0 := congr_fun heq0 i
    dsimp [u_s] at hi0; rwa [hγ_s1] at hi0
  have hsub_cyl1 : stationaryCylinder4 W_loc ⊆ stationaryCylinder4 W_loc1 :=
    stationaryCylinder4_mono hW_loc_sub_W1
  have hsub_cyl_Vq' : stationaryCylinder4 W_loc ⊆ stationaryCylinder4 V_q' :=
    stationaryCylinder4_mono hW_loc_sub_Vq'
  exact ⟨W_loc, L_all, Z_ext1, ω_skew, hW_loc_open, hq0_Wloc,
    hW_loc_sub_Vq'.trans hVq'_sub_Vf,
    fun μ => (hL_all_cd μ).mono hsub_cyl_Vq',
    fun a μ => (hZ_ext1_cd a μ).mono hsub_cyl1,
    hωs_cd,
    fun q _ t => hL_all_time q t,
    fun μ a q hq t => hZ_ext1_eqv μ a q (hW_loc_sub_W1 hq) t,
    hωs_eqv,
    fun x hx => hL_all_geod x (hsub_cyl_Vq' hx),
    fun a x hx hfx => hZ_ext1_agree a x (hsub_cyl1 hx) hfx,
    hωs_agree,
    hωs_skew,
    fun a x hx μ => hZ_ext1_jacobi a x (hsub_cyl1 hx) μ,
    hωs_transport,
    htransport_zero,
    hLf_pos⟩

/-- **Local Coupled Killing Extension Across a Strictly `T`-Null Convex Hypersurface**:
given a smooth stationary 4D Einstein-vacuum spacetime `(stationaryCylinder4 W_amb, g, T = ∂₀)`,
a `T`-invariant smooth boundary function `f` strictly `T`-null convex at `(0, q₀)`, and an `m`-tuple
of Killing vector fields `Z_neg : Fin m → VecField4` on `stationaryCylinder4 W_neg`
(`{f < f(0, q₀)} ⊆ W_neg`) satisfying `[T, Z_neg a] = ∑_b C_mat a b • Z_neg b`, there exist an open
neighborhood `W_ext ⊆ V_f` of `q₀` and a smooth `m`-tuple of Killing vector fields
`Z_ext : Fin m → VecField4` on `stationaryCylinder4 W_ext` satisfying
`[T, Z_ext a] = ∑_b C_mat a b • Z_ext b` and agreeing with `Z_neg` on `{f < f(0, q₀)}`. -/
theorem local_coupled_killing_extension_of_strict_T_null_convex4
    {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ)
    {W_amb V_f W_neg : Set Vec3}
    (hW_amb : IsOpen W_amb) (hV_f : IsOpen V_f) (hW_neg : IsOpen W_neg)
    (hV_f_sub : V_f ⊆ W_amb) (hW_neg_sub : W_neg ⊆ V_f)
    {g : Sym2Field4}
    (hg_vac : SatisfiesEinsteinVacuum4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} (hq₀ : q₀ ∈ V_f)
    {f : Vec4 → ℝ}
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f (stationaryCylinder4 V_f))
    (hf_stat : ∀ x ∈ stationaryCylinder4 V_f, dirDeriv4 f x (stationaryVec4 x) = 0)
    (hf_convex : IsStrictlyTNullConvexAt4 g stationaryVec4 f (spacetimePoint4 0 q₀))
    (hsub_neg : ∀ q ∈ V_f, f (spacetimePoint4 0 q) < f (spacetimePoint4 0 q₀) → q ∈ W_neg)
    {Z_neg : Fin m → VecField4}
    (hZ_kill : ∀ a : Fin m, IsKillingField4 (Z_neg a) g (stationaryCylinder4 W_neg))
    (hZ_comm : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_neg, ∀ μ : Fin 4,
      lieBracket4 stationaryVec4 (Z_neg a) x μ = ∑ b : Fin m, C_mat a b * Z_neg b x μ) :
    ∃ (W_ext : Set Vec3) (Z_ext : Fin m → VecField4),
      IsOpen W_ext ∧ q₀ ∈ W_ext ∧ W_ext ⊆ V_f ∧
      (∀ a : Fin m, IsKillingField4 (Z_ext a) g (stationaryCylinder4 W_ext)) ∧
      (∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_ext, ∀ μ : Fin 4,
        lieBracket4 stationaryVec4 (Z_ext a) x μ = ∑ b : Fin m, C_mat a b * Z_ext b x μ) ∧
      (∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_ext,
        f x < f (spacetimePoint4 0 q₀) → Z_ext a x = Z_neg a x) := by
  have hg := hg_vac.toIsSmoothLorentzianMetric4
  obtain ⟨W_loc, L, Z_ext, ω_skew, hW_loc, hq₀_loc, hW_loc_sub,
      hL_cd, hZ_cd, hω_cd, hL_time, hZ_eqv, hω_eqv, hL_geod,
      hZ_agree, hω_agree, hω_skew, hZ_jacobi, hω_transport, htransport_zero, hLf_pos⟩ :=
    exists_coupled_flowbox_candidates4 C_mat hW_amb hV_f hW_neg hV_f_sub hW_neg_sub
      hg hT_kill hq₀ hf_cd hf_stat hf_convex.2.1 hsub_neg hZ_kill hZ_comm
  let p₀ : Vec4 := spacetimePoint4 0 q₀
  let U_loc : Set Vec4 := stationaryCylinder4 W_loc
  have hU_loc : IsOpen U_loc := isOpen_stationaryCylinder4 hW_loc
  have hW_loc_amb : W_loc ⊆ W_amb := hW_loc_sub.trans hV_f_sub
  have hU_sub_amb : U_loc ⊆ stationaryCylinder4 W_amb := stationaryCylinder4_mono hW_loc_amb
  have hg_loc : IsSmoothLorentzianMetric4 g U_loc :=
    ⟨hU_loc, fun μ ν => (hg.smooth μ ν).mono hU_sub_amb,
     fun x hx => hg.lorentzian x (hU_sub_amb hx)⟩
  have hg_vac_loc : SatisfiesEinsteinVacuum4 g U_loc :=
    ⟨hg_loc, fun x hx => hg_vac.ricci_zero x (hU_sub_amb hx)⟩
  have hdet_loc : ∀ x ∈ U_loc, (g x).det ≠ 0 :=
    fun x hx => ne_of_lt (hg_loc.lorentzian x hx).det_neg
  let G_all : (Fin m × ikWaveIdx4) → Vec4 → ℝ :=
    fun p => ikWaveField4 g (Z_ext p.1) (ω_skew p.1) p.2
  let H_all : (Fin m × ikTransIdx4) → Vec4 → ℝ :=
    fun p => ikTransField4 g L (Z_ext p.1) (ω_skew p.1) p.2
  have hπ_cd : ∀ (a : Fin m) (p q : Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDerivMetric4 (Z_ext a) g y p q) U_loc := by
    intro a p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun ρ _ => (hZ_cd a ρ).mul
      (contDiffOn_pderiv4_top ρ hU_loc (hg_loc.smooth p q))).add
      (ContDiffOn.sum fun ρ _ => (hg_loc.smooth ρ q).mul
        (contDiffOn_pderiv4_top p hU_loc (hZ_cd a ρ)))).add
      (ContDiffOn.sum fun ρ _ => (hg_loc.smooth p ρ).mul
        (contDiffOn_pderiv4_top q hU_loc (hZ_cd a ρ)))
  have hB_cd : ∀ (a : Fin m) (γ : Fin 2 → Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikB4 g (Z_ext a) (ω_skew a) y γ) U_loc :=
    fun a γ => contDiffOn_const.mul ((hπ_cd a (γ 0) (γ 1)).add (hω_cd a (γ 0) (γ 1)))
  have hBdot_cd : ∀ (a : Fin m) (γ : Fin 2 → Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikBdot4 g L (Z_ext a) (ω_skew a) y γ) U_loc := by
    intro a γ; unfold ikBdot4
    have hDB := contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc (hB_cd a)
    exact ContDiffOn.sum fun ρ _ => (hL_cd ρ).mul (hDB _)
  have hP_cd : ∀ (a : Fin m) (γ : Fin 3 → Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikP4 g (Z_ext a) (ω_skew a) y γ) U_loc := by
    intro a γ; unfold ikP4
    have hDπ := contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc (k := 2)
      (fun δ => hπ_cd a (δ 0) (δ 1))
    have hDω := contDiffOn_covDeriv04 hU_loc hg_loc.smooth hdet_loc (k := 2)
      (fun δ => hω_cd a (δ 0) (δ 1))
    exact ((hDπ _).sub (hDπ _)).sub (hDω _)
  have hW_cd : ∀ (a : Fin m) (γ : Fin 4 → Fin 4),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ikW4 g (Z_ext a) (ω_skew a) y γ) U_loc := by
    intro a γ; unfold ikW4 boxProdR4
    have hRl := fun u v w z => contDiffOn_riemannLow4 hU_loc hg_loc.smooth hdet_loc u v w z
    have hR_cd : ∀ δ : Fin 4 → Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => riemannTensor04 g y δ) U_loc :=
      fun δ => hRl (δ 0) (δ 1) (δ 2) (δ 3)
    have hgi_cd := fun p q => contDiffOn_matrix_inv_entry4 hU_loc hg_loc.smooth hdet_loc p q
    have hLR : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => lieDeriv04 (Z_ext a) 4 (riemannTensor04 g) y γ) U_loc := by
      unfold lieDeriv04
      exact (ContDiffOn.sum fun σ _ => (hZ_cd a σ).mul
        (contDiffOn_pderiv4_top σ hU_loc (hR_cd γ))).add
        (ContDiffOn.sum fun j _ => ContDiffOn.sum fun ρ _ =>
          (contDiffOn_pderiv4_top (γ j) hU_loc (hZ_cd a ρ)).mul (hR_cd _))
    refine hLR.sub (ContDiffOn.sum fun σ _ => ContDiffOn.sum fun τ _ => (hgi_cd σ τ).mul ?_)
    exact ((((hB_cd a _).mul (hRl _ _ _ _)).add ((hB_cd a _).mul (hRl _ _ _ _))).add
           ((hB_cd a _).mul (hRl _ _ _ _))).add ((hB_cd a _).mul (hRl _ _ _ _))
  have hG_cd : ∀ p : Fin m × ikWaveIdx4, ContDiffOn ℝ (⊤ : ℕ∞) (G_all p) U_loc :=
    fun ⟨a, i⟩ => hW_cd a ![i.1, i.2.1, i.2.2.1, i.2.2.2]
  have hbase_cd : ∀ (a : Fin m) (b : ikBaseTransIdx4),
      ContDiffOn ℝ (⊤ : ℕ∞) (ikBaseTransField4 g L (Z_ext a) (ω_skew a) b) U_loc := by
    intro a b; rcases b with ⟨u, v⟩ | ⟨⟨u, v⟩ | ⟨u, v, w⟩⟩
    · exact hB_cd a ![u, v]
    · exact hBdot_cd a ![u, v]
    · exact hP_cd a ![u, v, w]
  have hH_cd : ∀ p : Fin m × ikTransIdx4, ContDiffOn ℝ (⊤ : ℕ∞) (H_all p) U_loc := by
    rintro ⟨a, ⟨b, o⟩⟩; cases o with
    | none => exact hbase_cd a b
    | some μ => exact contDiffOn_pderiv4_top μ hU_loc (hbase_cd a b)
  obtain ⟨hG_eqv, hH_eqv⟩ :=
    isExpEquivariant_ikWave_and_ikTrans hW_amb hW_loc hW_loc_amb hg hT_kill
      hL_cd hL_time hZ_cd hω_cd hZ_eqv hω_eqv
  -- `∂₀` linear coupling bound `|pderiv4 0 (G_all p) x| ≤ C_p0 * ∑_q |G_all q x|`
  let C_p0 : ℝ := ∑ a : Fin m, ∑ b : Fin m, |C_mat a b|
  have hC_p0_nn : 0 ≤ C_p0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hG_p0_bound : ∀ p : Fin m × ikWaveIdx4, ∀ x ∈ U_loc,
      |pderiv4 0 (G_all p) x| ≤ C_p0 * ∑ q : Fin m × ikWaveIdx4, |G_all q x| := by
    rintro ⟨a, i⟩ x hx
    have hp0 := (hG_eqv i).pderiv4_zero_eq hW_loc
      (fun b => (hG_cd (b, i)).differentiableOn (by simp)) hx a
    dsimp [G_all] at hp0 ⊢
    rw [hp0]
    calc |∑ b : Fin m, C_mat a b * ikWaveField4 g (Z_ext b) (ω_skew b) i x|
        ≤ ∑ b : Fin m, |C_mat a b| * |ikWaveField4 g (Z_ext b) (ω_skew b) i x| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun b _ => by rw [abs_mul])
      _ ≤ ∑ b : Fin m, C_p0 * |ikWaveField4 g (Z_ext b) (ω_skew b) i x| := by
          refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have h1 : |C_mat a b| ≤ ∑ c : Fin m, |C_mat a c| :=
            Finset.single_le_sum (f := fun c : Fin m => |C_mat a c|)
              (fun c _ => abs_nonneg _) (Finset.mem_univ b)
          have h2 : (∑ c : Fin m, |C_mat a c|) ≤ C_p0 :=
            Finset.single_le_sum (f := fun a' : Fin m => ∑ c : Fin m, |C_mat a' c|)
              (fun a' _ => Finset.sum_nonneg fun c _ => abs_nonneg _)
              (Finset.mem_univ a)
          exact h1.trans h2
      _ = C_p0 * ∑ b : Fin m, |ikWaveField4 g (Z_ext b) (ω_skew b) i x| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_p0 * ∑ q : Fin m × ikWaveIdx4, |G_all q x| := by
          refine mul_le_mul_of_nonneg_left ?_ hC_p0_nn
          rw [Fintype.sum_prod_type_right]
          exact Finset.single_le_sum
            (f := fun l : ikWaveIdx4 => ∑ b : Fin m, |G_all (b, l) x|)
            (fun l _ => Finset.sum_nonneg fun b _ => abs_nonneg _)
            (Finset.mem_univ i)
  -- Vanishing of `(G_all, H_all)` on `{x ∈ U_loc | f x < f p₀}`
  have hf_time : ∀ q ∈ V_f, ∀ t : ℝ, f (spacetimePoint4 t q) = f (spacetimePoint4 0 q) :=
    fun q hq t => scalar_spacetimePoint4_eq_of_stationary hV_f (hf_cd.of_le (by simp)) hf_stat hq t
  let U_sub : Set Vec4 := {x ∈ U_loc | f x < f p₀}
  have hU_sub_open : IsOpen U_sub :=
    (hf_cd.continuousOn.mono (stationaryCylinder4_mono hW_loc_sub)).isOpen_inter_preimage
      hU_loc isOpen_Iio
  have hU_sub_in_neg : U_sub ⊆ stationaryCylinder4 W_neg := by
    intro y ⟨hy_loc, hfy⟩
    have hqy_Vf : spatialProj4 y ∈ V_f := hW_loc_sub hy_loc
    have hf0 : f (spacetimePoint4 0 (spatialProj4 y)) < f p₀ := by
      rw [← hf_time (spatialProj4 y) hqy_Vf (y 0), spacetimePoint4_eta]; exact hfy
    exact hsub_neg (spatialProj4 y) hqy_Vf hf0
  have hGH_sub_zero : ∀ y ∈ U_loc, f y < f p₀ →
      (∀ p : Fin m × ikWaveIdx4, G_all p y = 0) ∧
      (∀ p : Fin m × ikTransIdx4, H_all p y = 0) := by
    intro y hy_loc hfy
    have hy : y ∈ U_sub := ⟨hy_loc, hfy⟩
    have hg_sub : IsSmoothLorentzianMetric4 g U_sub :=
      ⟨hU_sub_open, fun μ ν => (hg_loc.smooth μ ν).mono (fun _ h => h.1),
       fun z hz => hg_loc.lorentzian z hz.1⟩
    have hπ_zero : ∀ (a : Fin m), ∀ z ∈ U_sub, ∀ u v : Fin 4,
        lieDerivMetric4 (Z_ext a) g z u v = 0 := by
      intro a z hz u v
      unfold lieDerivMetric4
      have hevZ : ∀ ρ : Fin 4, (fun w => Z_ext a w ρ) =ᶠ[𝓝 z] (fun w => Z_neg a w ρ) := by
        intro ρ
        filter_upwards [hU_sub_open.mem_nhds hz] with w hw
        exact congr_fun (hZ_agree a w hw.1 hw.2) ρ
      simp_rw [pderiv4_eq_of_eventuallyEq (hevZ _) _, hZ_agree a z hz.1 hz.2]
      exact (hZ_kill a).killing z (hU_sub_in_neg hz) u v
    have hB_zero : ∀ (a : Fin m), ∀ z ∈ U_sub, ∀ γ : Fin 2 → Fin 4,
        ikB4 g (Z_ext a) (ω_skew a) z γ = 0 := by
      intro a z hz γ; unfold ikB4
      rw [hπ_zero a z hz (γ 0) (γ 1), hω_agree a z hz.1 hz.2 (γ 0) (γ 1)]; ring
    constructor
    · rintro ⟨a, i⟩
      have hZ_kill_sub : IsKillingField4 (Z_ext a) g U_sub :=
        ⟨fun μ => (hZ_cd a μ).mono (fun _ h => h.1), hπ_zero a⟩
      dsimp [G_all, ikWaveField4]; unfold ikW4 boxProdR4
      rw [lieDeriv04_riemannLow4_eq_zero_of_killing hg_sub hZ_kill_sub hy i.1 i.2.1 i.2.2.1 i.2.2.2]
      simp_rw [hB_zero a y hy, zero_mul, add_zero, mul_zero, Finset.sum_const_zero, sub_self]
    · rintro ⟨a, ⟨b, o⟩⟩
      have hbase_zero : ∀ z ∈ U_sub, ∀ b' : ikBaseTransIdx4,
          ikBaseTransField4 g L (Z_ext a) (ω_skew a) b' z = 0 := by
        intro z hz b'
        have hDB0 : ∀ u p q : Fin 4,
            covDeriv04 g 2 (ikB4 g (Z_ext a) (ω_skew a)) z (Fin.cons u ![p, q]) = 0 := by
          intro u p q; rw [covDeriv04_cons]
          have hev : (fun w => ikB4 g (Z_ext a) (ω_skew a) w ![p, q]) =ᶠ[𝓝 z] fun _ => 0 := by
            filter_upwards [hU_sub_open.mem_nhds hz] with w hw
            exact hB_zero a w hw ![p, q]
          rw [pderiv4_eq_of_eventuallyEq hev u, pderiv4_const]
          simp_rw [hB_zero a z hz, mul_zero, Finset.sum_const_zero, sub_self]
        have hDπ0 : ∀ u p q : Fin 4,
            covDeriv04 g 2 (ikPi4 g (Z_ext a)) z (Fin.cons u ![p, q]) = 0 := by
          intro u p q; rw [covDeriv04_cons]
          have hev : (fun w => ikPi4 g (Z_ext a) w ![p, q]) =ᶠ[𝓝 z] fun _ => 0 := by
            filter_upwards [hU_sub_open.mem_nhds hz] with w hw
            exact hπ_zero a w hw p q
          rw [pderiv4_eq_of_eventuallyEq hev u, pderiv4_const]
          simp_rw [ikPi4, hπ_zero a z hz, mul_zero, Finset.sum_const_zero, sub_self]
        have hDω0 : ∀ u p q : Fin 4,
            covDeriv04 g 2 (fun w idx => ω_skew a w (idx 0) (idx 1)) z (Fin.cons u ![p, q]) = 0 := by
          intro u p q; rw [covDeriv04_cons]
          have hfn : (fun w => ω_skew a w (![p, q] 0) (![p, q] 1)) = (fun w => ω_skew a w p q) := rfl
          have hev : (fun w => ω_skew a w p q) =ᶠ[𝓝 z] fun _ => 0 := by
            filter_upwards [hU_sub_open.mem_nhds hz] with w hw
            exact hω_agree a w hw.1 hw.2 p q
          rw [hfn, pderiv4_eq_of_eventuallyEq hev u, pderiv4_const, zero_sub, neg_eq_zero]
          exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun τ _ => by
            rw [hω_agree a z hz.1 hz.2, mul_zero]
        rcases b' with ⟨u, v⟩ | ⟨⟨u, v⟩ | ⟨u, v, w⟩⟩
        · exact hB_zero a z hz ![u, v]
        · dsimp [ikBaseTransField4]; unfold ikBdot4
          simp_rw [hDB0, mul_zero, Finset.sum_const_zero]
        · dsimp [ikBaseTransField4]; unfold ikP4
          have hc1 : (![u, v, w] : Fin 3 → Fin 4) 1 = v := rfl
          have hc2 : (![u, v, w] : Fin 3 → Fin 4) 2 = w := rfl
          simp only [Matrix.cons_val_zero, hc1, hc2]
          rw [hDπ0, hDπ0, hDω0]; ring
      cases o with
      | none => exact hbase_zero y hy b
      | some μ =>
        dsimp [H_all, ikTransField4]
        have hev : ikBaseTransField4 g L (Z_ext a) (ω_skew a) b =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [hU_sub_open.mem_nhds hy] with z hz
          exact hbase_zero z hz b
        rw [pderiv4_eq_of_eventuallyEq hev μ, pderiv4_const]
  -- Closed wave–transport linear combinations for each `a : Fin m`
  have h28 : ∀ a : Fin m, ∀ x ∈ U_loc, ∀ α : Fin 4,
      ∑ β : Fin 4, L x β * lieDerivMetric4 (Z_ext a) g x α β = 0 :=
    fun a => ik_orthogonality_of_general_transport4 hW_amb hV_f hW_loc hV_f_sub hW_loc_sub
      hg hf_cd hf_stat hsub_neg (hZ_kill a) hL_cd (hZ_cd a) hL_geod
      (hZ_agree a) (hZ_jacobi a) htransport_zero
  have hwave_lin : ∀ p : Fin m × ikWaveIdx4,
      IsSmoothLinCombOn U_loc (ikFullJetField4 g L (Z_ext p.1) (ω_skew p.1))
        (fun x => waveOp4 g (G_all p) x) :=
    fun ⟨a, i⟩ => ik_lemma_2_8_wave_W hg_vac_loc L (Z_ext a) (hZ_cd a) (hω_cd a) (hω_skew a)
      ![i.1, i.2.1, i.2.2.1, i.2.2.2]
  have htrans_lin : ∀ p : Fin m × ikTransIdx4,
      IsSmoothLinCombOn U_loc (ikFullJetField4 g L (Z_ext p.1) (ω_skew p.1))
        (fun x => dirDeriv4 (H_all p) x (L x)) := by
    rintro ⟨a, ⟨b, o⟩⟩
    have htrans0 := ik_lemma_2_7_transport_of_orthogonality hW_amb hW_loc hV_f_sub hW_loc_sub
      hg hL_cd (hZ_cd a) (hω_cd a) hL_geod (hω_skew a) (hZ_jacobi a) (hω_transport a) (h28 a) b
    have hzero_diff : ∀ idx : ikZeroJetIdx4,
        DifferentiableOn ℝ (ikZeroJetField4 g L (Z_ext a) (ω_skew a) idx) U_loc := by
      intro idx; cases idx with
      | inl i => exact (hG_cd (a, i)).differentiableOn (by simp)
      | inr b' => exact (hbase_cd a b').differentiableOn (by simp)
    cases o with
    | none => exact mem_ikFullJet_of_mem_ikZeroJet htrans0
    | some γ =>
      dsimp only [H_all, ikTransField4]
      have hjet1 := IsSmoothLinCombOn.pderiv4_jet hU_loc hzero_diff htrans0 γ
      have hjet1_full : IsSmoothLinCombOn U_loc (ikFullJetField4 g L (Z_ext a) (ω_skew a))
          (pderiv4 γ (fun y => dirDeriv4 (ikBaseTransField4 g L (Z_ext a) (ω_skew a) b) y (L y))) := by
        refine IsSmoothLinCombOn.map_basis (fun q => ?_) hjet1
        rcases q with ⟨idx, om⟩
        cases idx with
        | inl i =>
          cases om with
          | none => exact IsSmoothLinCombOn.basis _ (Sum.inl (i, none))
          | some μ => exact IsSmoothLinCombOn.basis _ (Sum.inl (i, some μ))
        | inr b' =>
          cases om with
          | none => exact IsSmoothLinCombOn.basis _ (Sum.inr (b', none))
          | some μ => exact IsSmoothLinCombOn.basis _ (Sum.inr (b', some μ))
      have hcomm_term : IsSmoothLinCombOn U_loc (ikFullJetField4 g L (Z_ext a) (ω_skew a))
          (fun x => ∑ ρ : Fin 4,
            pderiv4 γ (fun y => L y ρ) x *
              pderiv4 ρ (ikBaseTransField4 g L (Z_ext a) (ω_skew a) b) x) :=
        IsSmoothLinCombOn.sum Finset.univ fun ρ _ =>
          (IsSmoothLinCombOn.basis (ikFullJetField4 g L (Z_ext a) (ω_skew a))
            (Sum.inr (b, some ρ))).smul_smooth (contDiffOn_pderiv4_top γ hU_loc (hL_cd ρ))
      refine (hjet1_full.sub hcomm_term).congr fun x hx => ?_
      exact dirDeriv4_pderiv4_comm_vecField hU_loc hL_cd ((hbase_cd a b).of_le (by simp)) hx γ
  have hjet_le_tot : ∀ (a : Fin m) (x : Vec4),
      (∑ idx : ikFullJetIdx4, |ikFullJetField4 g L (Z_ext a) (ω_skew a) idx x|) ≤
        (∑ q : Fin m × ikWaveIdx4, |G_all q x|) +
        (∑ q : Fin m × ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G_all q) x|) +
        (∑ r : Fin m × ikTransIdx4, |H_all r x|) := by
    intro a x
    have h1 : (∑ p : ikWaveIdx4 × Option (Fin 4),
        |ikFullJetField4 g L (Z_ext a) (ω_skew a) (Sum.inl p) x|) =
        (∑ l : ikWaveIdx4, |G_all (a, l) x|) +
        (∑ l : ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G_all (a, l)) x|) := by
      rw [Fintype.sum_prod_type]
      have hopt : ∀ l : ikWaveIdx4,
          (∑ o : Option (Fin 4), |ikFullJetField4 g L (Z_ext a) (ω_skew a) (Sum.inl (l, o)) x|) =
            |G_all (a, l) x| + ∑ μ : Fin 4, |pderiv4 μ (G_all (a, l)) x| :=
        fun l => Fintype.sum_option _
      simp_rw [hopt, Finset.sum_add_distrib]
    have h2 : (∑ p : ikTransIdx4,
        |ikFullJetField4 g L (Z_ext a) (ω_skew a) (Sum.inr p) x|) =
        ∑ j : ikTransIdx4, |H_all (a, j) x| :=
      Finset.sum_congr rfl fun _ _ => rfl
    rw [Fintype.sum_sum_type, h1, h2]
    have ha1 : (∑ l : ikWaveIdx4, |G_all (a, l) x|) ≤
        ∑ q : Fin m × ikWaveIdx4, |G_all q x| := by
      conv_rhs => rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum
        (f := fun b : Fin m => ∑ l : ikWaveIdx4, |G_all (b, l) x|)
        (fun b _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    have ha2 : (∑ l : ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G_all (a, l)) x|) ≤
        ∑ q : Fin m × ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G_all q) x| := by
      conv_rhs => rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum
        (f := fun b : Fin m => ∑ l : ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G_all (b, l)) x|)
        (fun b _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ a)
    have ha3 : (∑ j : ikTransIdx4, |H_all (a, j) x|) ≤
        ∑ r : Fin m × ikTransIdx4, |H_all r x| := by
      conv_rhs => rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum
        (f := fun b : Fin m => ∑ j : ikTransIdx4, |H_all (b, j) x|)
        (fun b _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    linarith
  have hsys_compact : ∀ K : Set Vec4, IsCompact K → K ⊆ U_loc →
      ∃ M : ℝ, 0 ≤ M ∧
        (∀ x ∈ K, ∀ p : Fin m × ikWaveIdx4,
          |waveOp4 g (G_all p) x| ≤ M *
            ((∑ q : Fin m × ikWaveIdx4, |G_all q x|) +
             (∑ q : Fin m × ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G_all q) x|) +
             (∑ r : Fin m × ikTransIdx4, |H_all r x|))) ∧
        (∀ x ∈ K, ∀ p : Fin m × ikTransIdx4,
          |dirDeriv4 (H_all p) x (L x)| ≤ M *
            ((∑ q : Fin m × ikWaveIdx4, |G_all q x|) +
             (∑ q : Fin m × ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G_all q) x|) +
             (∑ r : Fin m × ikTransIdx4, |H_all r x|))) := by
    intro K hK hKU
    choose CG hCG_nn hCG_le using fun p => (hwave_lin p).abs_le_on_compact hK hKU
    choose CH hCH_nn hCH_le using fun p => (htrans_lin p).abs_le_on_compact hK hKU
    let M_G : ℝ := ∑ p : Fin m × ikWaveIdx4, CG p
    let M_H : ℝ := ∑ a : Fin m, ∑ b : ikBaseTransIdx4, ∑ o : Option (Fin 4), CH (a, (b, o))
    have hMG_nn : 0 ≤ M_G := Finset.sum_nonneg fun p _ => hCG_nn p
    have hMH_nn : 0 ≤ M_H := Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun o _ => hCH_nn (a, (b, o))
    have htot_nn : ∀ x : Vec4, 0 ≤
        (∑ q : Fin m × ikWaveIdx4, |G_all q x|) +
        (∑ q : Fin m × ikWaveIdx4, ∑ μ : Fin 4, |pderiv4 μ (G_all q) x|) +
        (∑ r : Fin m × ikTransIdx4, |H_all r x|) := fun x =>
      add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    refine ⟨M_G + M_H, add_nonneg hMG_nn hMH_nn, ?_, ?_⟩
    · intro x hx p
      have h1 : CG p ≤ M_G + M_H :=
        le_add_of_le_of_nonneg
          (Finset.single_le_sum (fun q _ => hCG_nn q) (Finset.mem_univ p)) hMH_nn
      exact (hCG_le p x hx).trans ((mul_le_mul_of_nonneg_left (hjet_le_tot p.1 x) (hCG_nn p)).trans
        (mul_le_mul_of_nonneg_right h1 (htot_nn x)))
    · rintro x hx ⟨a, ⟨b, o⟩⟩
      have ho : CH (a, (b, o)) ≤ ∑ o' : Option (Fin 4), CH (a, (b, o')) :=
        Finset.single_le_sum (fun o' _ => hCH_nn (a, (b, o'))) (Finset.mem_univ o)
      have hb : (∑ o' : Option (Fin 4), CH (a, (b, o'))) ≤
          ∑ b' : ikBaseTransIdx4, ∑ o' : Option (Fin 4), CH (a, (b', o')) :=
        Finset.single_le_sum
          (fun b' _ => Finset.sum_nonneg fun o' _ => hCH_nn (a, (b', o'))) (Finset.mem_univ b)
      have ha : (∑ b' : ikBaseTransIdx4, ∑ o' : Option (Fin 4), CH (a, (b', o'))) ≤ M_H :=
        Finset.single_le_sum
          (fun a' _ => Finset.sum_nonneg fun b' _ =>
            Finset.sum_nonneg fun o' _ => hCH_nn (a', (b', o'))) (Finset.mem_univ a)
      have h1 : CH (a, (b, o)) ≤ M_G + M_H := le_add_of_nonneg_of_le hMG_nn (ho.trans (hb.trans ha))
      exact (hCH_le (a, (b, o)) x hx).trans
        ((mul_le_mul_of_nonneg_left (hjet_le_tot a x) (hCH_nn _)).trans
          (mul_le_mul_of_nonneg_right h1 (htot_nn x)))
  have hp₀_loc : p₀ ∈ U_loc := (mem_stationaryCylinder4_spacetimePoint4 W_loc 0 q₀).mpr hq₀_loc
  have hf_p0_zero : ∀ x ∈ U_loc, pderiv4 0 f x = 0 := by
    intro x hx
    have hs := hf_stat x (hW_loc_sub hx)
    unfold dirDeriv4 stationaryVec4 at hs
    simpa [basisVec4_apply] using hs
  obtain ⟨r_cube, hr_cube_pos, hcube_sub, hH_cube_zero⟩ :=
    coupled_wave_transport_carleman_vanish4 hg_loc hp₀_loc
      (hf_cd.mono (stationaryCylinder4_mono hW_loc_sub)) hf_p0_zero hf_convex
      hL_cd hLf_pos hG_cd hH_cd hC_p0_nn hG_p0_bound hGH_sub_zero hsys_compact
  let W_ext : Set Vec3 := {q ∈ W_loc | spacetimePoint4 0 q ∈ openCube4 p₀ r_cube}
  have hW_ext_open : IsOpen W_ext :=
    hW_loc.inter ((isOpen_openCube4 p₀ r_cube).preimage contDiff_spacetimePoint4_zero.continuous)
  have hq₀_ext : q₀ ∈ W_ext := ⟨hq₀_loc, mem_openCube4_self p₀ hr_cube_pos⟩
  have hW_ext_sub : W_ext ⊆ V_f := fun _ hq => hW_loc_sub hq.1
  have hU_ext_sub_loc : stationaryCylinder4 W_ext ⊆ U_loc := fun _ hx => hx.1
  have hH_zero_cyl : ∀ x ∈ stationaryCylinder4 W_ext,
      ∀ (a : Fin m) (j : ikTransIdx4), H_all (a, j) x = 0 := by
    intro x hx a j
    let q := spatialProj4 x
    have hq : q ∈ W_ext := hx
    have hx_eq : spacetimePoint4 (x 0) q = x := spacetimePoint4_eta x
    rw [← hx_eq]
    dsimp [H_all]
    refine (hH_eqv j a q hq.1 (x 0)).trans (Finset.sum_eq_zero fun c _ => ?_)
    have h0 := hH_cube_zero (spacetimePoint4 0 q) hq.2 (c, j)
    dsimp only [H_all] at h0 ⊢; rw [h0, mul_zero]
  have hZ_kill_ext : ∀ a : Fin m, IsKillingField4 (Z_ext a) g (stationaryCylinder4 W_ext) := by
    intro a
    refine ⟨fun μ => (hZ_cd a μ).mono hU_ext_sub_loc, fun x hx u v => ?_⟩
    have h1 : ikB4 g (Z_ext a) (ω_skew a) x ![u, v] = 0 := hH_zero_cyl x hx a (Sum.inl (u, v), none)
    have h2 : ikB4 g (Z_ext a) (ω_skew a) x ![v, u] = 0 := hH_zero_cyl x hx a (Sum.inl (v, u), none)
    rw [(ikPi4_and_omega_from_ikB4 hg_loc (hω_skew a) (hU_ext_sub_loc hx) u v).1, h1, h2, add_zero]
  have hZ_comm_ext : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_ext, ∀ μ : Fin 4,
      lieBracket4 stationaryVec4 (Z_ext a) x μ = ∑ b : Fin m, C_mat a b * Z_ext b x μ := by
    intro a x hx μ
    rw [lieBracket4_stationaryVec4_eq_pderiv4_zero]
    exact (hZ_eqv μ).pderiv4_zero_eq hW_loc
      (fun b => (hZ_cd b μ).differentiableOn (by simp)) (hU_ext_sub_loc hx) a
  exact ⟨W_ext, Z_ext, hW_ext_open, hq₀_ext, hW_ext_sub, hZ_kill_ext, hZ_comm_ext,
    fun a x hx hfx => hZ_agree a x (hU_ext_sub_loc hx) hfx⟩

/-- Any nonempty intersection `euclidBall3 q₁ ρ₁ ∩ euclidBall3 q₂ ρ₂` of two open Euclidean 3-balls
centered on the sphere `euclidSphere3 q₀ s_star` (`s_star > 0`) meets the inner open ball
`euclidBall3 q₀ s_star` (by distance-nonincreasing radial projection onto `euclidSphere3 q₀ s_star`). -/
lemma euclidBall3_sphere_inter_meets_inner_ball3
    {q₀ q₁ q₂ : Vec3} {s_star ρ₁ ρ₂ : ℝ}
    (hs_pos : 0 < s_star) (_hρ₁ : 0 < ρ₁) (_hρ₂ : 0 < ρ₂)
    (hq₁ : q₁ ∈ euclidSphere3 q₀ s_star) (hq₂ : q₂ ∈ euclidSphere3 q₀ s_star)
    (hinter : (euclidBall3 q₁ ρ₁ ∩ euclidBall3 q₂ ρ₂).Nonempty) :
    ((euclidBall3 q₁ ρ₁ ∩ euclidBall3 q₂ ρ₂) ∩ euclidBall3 q₀ s_star).Nonempty := by
  obtain ⟨y, hy₁, hy₂⟩ := hinter
  rcases lt_or_ge (euclidNormSq3 (y - q₀)) (s_star ^ 2) with hlt | hge
  · exact ⟨y, ⟨hy₁, hy₂⟩, hlt⟩
  · let u : Vec3 := y - q₀
    let R_y : ℝ := Real.sqrt (euclidNormSq3 u)
    have hRy_ge : s_star ≤ R_y := by
      rw [← Real.sqrt_sq (le_of_lt hs_pos)]
      exact Real.sqrt_le_sqrt hge
    have hRy_pos : 0 < R_y := lt_of_lt_of_le hs_pos hRy_ge
    have hRy_sq : R_y ^ 2 = euclidNormSq3 u := Real.sq_sqrt (euclidNormSq3_nonneg u)
    let lam : ℝ := s_star / R_y
    have hlam_le : lam ≤ 1 := (div_le_one hRy_pos).mpr hRy_ge
    have hlam_mul : lam * R_y = s_star := div_mul_cancel₀ s_star (ne_of_gt hRy_pos)
    let z : Vec3 := q₀ + lam • u
    have hz_sph : z ∈ euclidSphere3 q₀ s_star := by
      change euclidNormSq3 (z - q₀) = s_star ^ 2
      have hsub : z - q₀ = lam • u := by dsimp [z]; abel
      rw [hsub, euclidNormSq3_smul, ← hRy_sq, ← mul_pow, hlam_mul]
    have hproj_le : ∀ q_c : Vec3, q_c ∈ euclidSphere3 q₀ s_star →
        euclidNormSq3 (z - q_c) ≤ euclidNormSq3 (y - q_c) := by
      intro q_c hqc
      let v : Vec3 := q_c - q₀
      have hv_sq : euclidNormSq3 v = s_star ^ 2 := hqc
      let ip : ℝ := ∑ k : Fin 3, u k * v k
      have hcs : ip ≤ s_star * R_y := by
        have hsq_nn : 0 ≤ ∑ k : Fin 3, (s_star * u k - R_y * v k) ^ 2 :=
          Finset.sum_nonneg fun k _ => sq_nonneg _
        have hexp : (∑ k : Fin 3, (s_star * u k - R_y * v k) ^ 2) =
            s_star ^ 2 * euclidNormSq3 u + R_y ^ 2 * euclidNormSq3 v -
              2 * s_star * R_y * ip := by
          dsimp [ip]; unfold euclidNormSq3; simp only [Fin.sum_univ_three]; ring
        rw [hexp, ← hRy_sq, hv_sq] at hsq_nn
        have hpos_sr : 0 < s_star * R_y := mul_pos hs_pos hRy_pos
        nlinarith
      have hy_diff : y - q_c = u - v := by dsimp [u, v]; abel
      have hz_diff : z - q_c = lam • u - v := by dsimp [z, v]; abel
      have hdiff_eq : euclidNormSq3 (y - q_c) - euclidNormSq3 (z - q_c) =
          R_y ^ 2 - s_star ^ 2 - 2 * (1 - lam) * ip := by
        rw [hy_diff, hz_diff]
        have hlam_sq : lam ^ 2 * euclidNormSq3 u = s_star ^ 2 := by
          rw [← hRy_sq, ← mul_pow, hlam_mul]
        have h_exp : euclidNormSq3 (u - v) - euclidNormSq3 (lam • u - v) =
            (1 - lam ^ 2) * euclidNormSq3 u - 2 * (1 - lam) * ip := by
          dsimp [ip]; unfold euclidNormSq3
          simp only [Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [h_exp]; linarith [hRy_sq, hlam_sq]
      have h1_lam_nn : 0 ≤ 1 - lam := sub_nonneg.mpr hlam_le
      have hip_bound : 2 * (1 - lam) * ip ≤ 2 * (R_y - s_star) * s_star := by
        calc 2 * (1 - lam) * ip
            ≤ 2 * (1 - lam) * (s_star * R_y) := by nlinarith
          _ = 2 * (R_y - lam * R_y) * s_star := by ring
          _ = 2 * (R_y - s_star) * s_star := by rw [hlam_mul]
      have hnonneg : 0 ≤ R_y ^ 2 - s_star ^ 2 - 2 * (1 - lam) * ip := by
        nlinarith [sq_nonneg (R_y - s_star), hip_bound]
      linarith
    have hz_in : z ∈ euclidBall3 q₁ ρ₁ ∩ euclidBall3 q₂ ρ₂ :=
      ⟨lt_of_le_of_lt (hproj_le q₁ hq₁) hy₁, lt_of_le_of_lt (hproj_le q₂ hq₂) hy₂⟩
    have hz_cl : z ∈ closure (euclidBall3 q₀ s_star) :=
      euclidSphere3_subset_closure_euclidBall3 q₀ hs_pos hz_sph
    exact mem_closure_iff.mp hz_cl _
      ((isOpen_euclidBall3 q₁ ρ₁).inter (isOpen_euclidBall3 q₂ ρ₂)) hz_in

/-- Concentric Euclidean-ball continuation of an `m`-tuple of Killing vector fields
`Z_in : Fin m → VecField4` satisfying `[T, Z_in a] = ∑_b C_mat a b • Z_in b` from
`euclidBall3 q₀ r_in` to `euclidBall3 q₀ R` on any smooth stationary 4D Einstein-vacuum spacetime
`(stationaryCylinder4 W_amb, g, T = ∂₀)` on which `T` is strictly timelike across `euclidBall3 q₀ R`. -/
theorem timelike_coupled_concentric_ball_killing_extension4
    {m : ℕ} (C_mat : Matrix (Fin m) (Fin m) ℝ)
    {W_amb : Set Vec3} (_hW_amb : IsOpen W_amb)
    {g : Sym2Field4}
    (hg_vac : SatisfiesEinsteinVacuum4 g (stationaryCylinder4 W_amb))
    (hT_kill : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_amb))
    {q₀ : Vec3} {r_in R : ℝ} (hr_in : 0 < r_in) (hr_le : r_in ≤ R)
    (hB_amb : euclidBall3 q₀ R ⊆ W_amb)
    (hT_timelike : ∀ q ∈ euclidBall3 q₀ R,
      killingNorm4 stationaryVec4 g (spacetimePoint4 0 q) < 0)
    {Z_in : Fin m → VecField4}
    (hZ_kill : ∀ a : Fin m, IsKillingField4 (Z_in a) g (stationaryCylinder4 (euclidBall3 q₀ r_in)))
    (hZ_comm : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ r_in), ∀ μ : Fin 4,
      lieBracket4 stationaryVec4 (Z_in a) x μ = ∑ b : Fin m, C_mat a b * Z_in b x μ) :
    ∃ Z_out : Fin m → VecField4,
      (∀ a : Fin m, IsKillingField4 (Z_out a) g (stationaryCylinder4 (euclidBall3 q₀ R))) ∧
      (∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ R), ∀ μ : Fin 4,
        lieBracket4 stationaryVec4 (Z_out a) x μ = ∑ b : Fin m, C_mat a b * Z_out b x μ) ∧
      (∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ r_in),
        Z_out a x = Z_in a x) := by
  classical
  have hg := hg_vac.toIsSmoothLorentzianMetric4
  let I_reach : Set ℝ :=
    {r : ℝ | (r_in ≤ r ∧ r ≤ R) ∧
      ∃ Z : Fin m → VecField4,
        (∀ a : Fin m, IsKillingField4 (Z a) g (stationaryCylinder4 (euclidBall3 q₀ r))) ∧
        (∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ r), ∀ μ : Fin 4,
          lieBracket4 stationaryVec4 (Z a) x μ = ∑ b : Fin m, C_mat a b * Z b x μ) ∧
        (∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ r_in), Z a x = Z_in a x)}
  have hrin_mem : r_in ∈ I_reach :=
    ⟨⟨le_rfl, hr_le⟩, Z_in, hZ_kill, hZ_comm, fun _ _ _ => rfl⟩
  have hI_ne : I_reach.Nonempty := ⟨r_in, hrin_mem⟩
  have hI_bdd : BddAbove I_reach := ⟨R, fun _ hr => hr.1.2⟩
  let s_star : ℝ := sSup I_reach
  have hs_ge_in : r_in ≤ s_star := le_csSup hI_bdd hrin_mem
  have hs_le_R : s_star ≤ R := csSup_le hI_ne fun _ hr => hr.1.2
  have hs_pos : 0 < s_star := lt_of_lt_of_le hr_in hs_ge_in
  have hex_at_r : ∀ r < s_star, r_in ≤ r →
      ∃ Z : Fin m → VecField4,
        (∀ a : Fin m, IsKillingField4 (Z a) g (stationaryCylinder4 (euclidBall3 q₀ r))) ∧
        (∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ r), ∀ μ : Fin 4,
          lieBracket4 stationaryVec4 (Z a) x μ = ∑ b : Fin m, C_mat a b * Z b x μ) ∧
        (∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ r_in), Z a x = Z_in a x) := by
    intro r hr_lt hr_ge
    obtain ⟨r', hr'_mem, hr_lt_r'⟩ := (lt_csSup_iff hI_bdd hI_ne).mp hr_lt
    obtain ⟨Z', hZ'_k, hZ'_c, hZ'_a⟩ := hr'_mem.2
    have hsub : stationaryCylinder4 (euclidBall3 q₀ r) ⊆ stationaryCylinder4 (euclidBall3 q₀ r') :=
      fun _ hx => euclidBall3_mono q₀ (le_trans (le_of_lt hr_in) hr_ge) (le_of_lt hr_lt_r') hx
    exact ⟨Z',
      fun a => ⟨fun μ => ((hZ'_k a).smooth μ).mono hsub,
                fun x hx u v => (hZ'_k a).killing x (hsub hx) u v⟩,
      fun a x hx μ => hZ'_c a x (hsub hx) μ,
      hZ'_a⟩
  have hstar_mem : s_star ∈ I_reach := by
    rcases eq_or_lt_of_le hs_ge_in with heq | hgt
    · rw [← heq]; exact hrin_mem
    · choose Z_fam hZ_fam_k hZ_fam_c hZ_fam_a using
        fun (p : {r : ℝ // r_in ≤ r ∧ r < s_star}) => hex_at_r p.1 p.2.2 p.2.1
      have hfam_agree : ∀ (p₁ p₂ : {r : ℝ // r_in ≤ r ∧ r < s_star}) (a : Fin m),
          ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ (min p₁.1 p₂.1)),
            Z_fam p₁ a x = Z_fam p₂ a x := by
        intro p₁ p₂ a x hx
        let r_m := min p₁.1 p₂.1
        have hrm_ge : r_in ≤ r_m := le_min p₁.2.1 p₂.2.1
        have hrm_pos : 0 < r_m := lt_of_lt_of_le hr_in hrm_ge
        have hrm_amb : euclidBall3 q₀ r_m ⊆ W_amb :=
          (euclidBall3_mono q₀ (le_of_lt hrm_pos)
            (le_trans (min_le_left _ _) (le_trans (le_of_lt p₁.2.2) hs_le_R))).trans hB_amb
        have hg_rm : IsSmoothLorentzianMetric4 g (stationaryCylinder4 (euclidBall3 q₀ r_m)) :=
          ⟨isOpen_stationaryCylinder4 (isOpen_euclidBall3 q₀ r_m),
           fun u v => (hg.smooth u v).mono (stationaryCylinder4_mono hrm_amb),
           fun z hz => hg.lorentzian z (hrm_amb hz)⟩
        have hsub1 : stationaryCylinder4 (euclidBall3 q₀ r_m) ⊆
            stationaryCylinder4 (euclidBall3 q₀ p₁.1) :=
          fun _ hz => euclidBall3_mono q₀ (le_of_lt hrm_pos) (min_le_left _ _) hz
        have hsub2 : stationaryCylinder4 (euclidBall3 q₀ r_m) ⊆
            stationaryCylinder4 (euclidBall3 q₀ p₂.1) :=
          fun _ hz => euclidBall3_mono q₀ (le_of_lt hrm_pos) (min_le_right _ _) hz
        have hp₀_in : spacetimePoint4 0 q₀ ∈ stationaryCylinder4 (euclidBall3 q₀ r_in) :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 q₀).mpr (mem_euclidBall3_self q₀ hr_in)
        have hp₀_rm : spacetimePoint4 0 q₀ ∈ stationaryCylinder4 (euclidBall3 q₀ r_m) :=
          (mem_stationaryCylinder4_spacetimePoint4 _ 0 q₀).mpr (mem_euclidBall3_self q₀ hrm_pos)
        have hev : Z_fam p₁ a =ᶠ[𝓝 (spacetimePoint4 0 q₀)] Z_fam p₂ a := by
          filter_upwards [(isOpen_stationaryCylinder4 (isOpen_euclidBall3 q₀ r_in)).mem_nhds hp₀_in]
            with z hz
          exact (hZ_fam_a p₁ a z hz).trans (hZ_fam_a p₂ a z hz).symm
        have hcov_eq : ∀ u v : Fin 4,
            covDerivCovec4 g (Z_fam p₁ a) (spacetimePoint4 0 q₀) u v =
              covDerivCovec4 g (Z_fam p₂ a) (spacetimePoint4 0 q₀) u v := by
          intro u v; unfold covDerivCovec4
          have hev_low : covectorLower4 g (Z_fam p₁ a) =ᶠ[𝓝 (spacetimePoint4 0 q₀)]
              covectorLower4 g (Z_fam p₂ a) := by
            filter_upwards [hev] with z hz
            ext σ; unfold covectorLower4; rw [hz]
          rw [pderiv4_eq_of_eventuallyEq (hev_low.mono fun z hz => congr_fun hz v) u,
              hev_low.self_of_nhds]
        exact killing_eq_on_connected_of_jet_eq hg_rm
          (isConnected_stationaryCylinder4 (isConnected_euclidBall3 q₀ hrm_pos)).isPreconnected
          ⟨fun μ => ((hZ_fam_k p₁ a).smooth μ).mono hsub1,
           fun z hz u v => (hZ_fam_k p₁ a).killing z (hsub1 hz) u v⟩
          ⟨fun μ => ((hZ_fam_k p₂ a).smooth μ).mono hsub2,
           fun z hz u v => (hZ_fam_k p₂ a).killing z (hsub2 hz) u v⟩
          hp₀_rm hev.self_of_nhds hcov_eq x hx
      let r_of : Vec3 → ℝ := fun q =>
        max r_in ((Real.sqrt (euclidNormSq3 (q - q₀)) + s_star) / 2)
      have hr_of_mem : ∀ q ∈ euclidBall3 q₀ s_star,
          r_in ≤ r_of q ∧ r_of q < s_star ∧ q ∈ euclidBall3 q₀ (r_of q) := by
        intro q hq
        have hnorm_lt : Real.sqrt (euclidNormSq3 (q - q₀)) < s_star := by
          rw [← Real.sqrt_sq (le_of_lt hs_pos)]
          exact Real.sqrt_lt_sqrt (euclidNormSq3_nonneg _) hq
        have hmid_lt : (Real.sqrt (euclidNormSq3 (q - q₀)) + s_star) / 2 < s_star := by linarith
        have hmid_gt : Real.sqrt (euclidNormSq3 (q - q₀)) <
            (Real.sqrt (euclidNormSq3 (q - q₀)) + s_star) / 2 := by linarith
        refine ⟨le_max_left _ _, max_lt hgt hmid_lt, ?_⟩
        change euclidNormSq3 (q - q₀) < (r_of q) ^ 2
        have hle : (Real.sqrt (euclidNormSq3 (q - q₀)) + s_star) / 2 ≤ r_of q := le_max_right _ _
        have hsq : (Real.sqrt (euclidNormSq3 (q - q₀))) ^ 2 = euclidNormSq3 (q - q₀) :=
          Real.sq_sqrt (euclidNormSq3_nonneg _)
        have hnn : 0 ≤ Real.sqrt (euclidNormSq3 (q - q₀)) := Real.sqrt_nonneg _
        nlinarith
      let Z_star : Fin m → VecField4 := fun a x =>
        if hx : spatialProj4 x ∈ euclidBall3 q₀ s_star then
          Z_fam ⟨r_of (spatialProj4 x),
            ⟨(hr_of_mem _ hx).1, (hr_of_mem _ hx).2.1⟩⟩ a x
        else 0
      have hZ_star_eq_on : ∀ (p : {r : ℝ // r_in ≤ r ∧ r < s_star}) (a : Fin m),
          ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ p.1), Z_star a x = Z_fam p a x := by
        intro p a x hx
        have hx_s : spatialProj4 x ∈ euclidBall3 q₀ s_star :=
          euclidBall3_mono q₀ (le_trans (le_of_lt hr_in) p.2.1) (le_of_lt p.2.2) hx
        dsimp only [Z_star]; simp only [hx_s, ↓reduceDIte]
        let p_x : {r : ℝ // r_in ≤ r ∧ r < s_star} :=
          ⟨r_of (spatialProj4 x), ⟨(hr_of_mem _ hx_s).1, (hr_of_mem _ hx_s).2.1⟩⟩
        have hx_min : x ∈ stationaryCylinder4 (euclidBall3 q₀ (min p_x.1 p.1)) := by
          rcases min_choice p_x.1 p.1 with hm | hm <;>
            change spatialProj4 x ∈ euclidBall3 q₀ (min p_x.1 p.1) <;> rw [hm]
          · exact (hr_of_mem _ hx_s).2.2
          · exact hx
        exact hfam_agree p_x p a x hx_min
      have hZ_star_k : ∀ a : Fin m,
          IsKillingField4 (Z_star a) g (stationaryCylinder4 (euclidBall3 q₀ s_star)) := by
        intro a
        refine ⟨fun μ => contDiffOn_of_locally_contDiffOn fun x hx => ?_,
                fun x hx u v => ?_⟩
        · let p_x : {r : ℝ // r_in ≤ r ∧ r < s_star} :=
            ⟨r_of (spatialProj4 x), ⟨(hr_of_mem _ hx).1, (hr_of_mem _ hx).2.1⟩⟩
          refine ⟨stationaryCylinder4 (euclidBall3 q₀ p_x.1),
            isOpen_stationaryCylinder4 (isOpen_euclidBall3 q₀ p_x.1),
            (hr_of_mem _ hx).2.2,
            (((hZ_fam_k p_x a).smooth μ).mono Set.inter_subset_right).congr fun y hy =>
              congr_fun (hZ_star_eq_on p_x a y hy.2) μ⟩
        · let p_x : {r : ℝ // r_in ≤ r ∧ r < s_star} :=
            ⟨r_of (spatialProj4 x), ⟨(hr_of_mem _ hx).1, (hr_of_mem _ hx).2.1⟩⟩
          have hx_p : x ∈ stationaryCylinder4 (euclidBall3 q₀ p_x.1) := (hr_of_mem _ hx).2.2
          have hev : Z_star a =ᶠ[𝓝 x] Z_fam p_x a := by
            filter_upwards [(isOpen_stationaryCylinder4
              (isOpen_euclidBall3 q₀ p_x.1)).mem_nhds hx_p] with y hy
            exact hZ_star_eq_on p_x a y hy
          unfold lieDerivMetric4
          have hp : ∀ ρ σ : Fin 4,
              pderiv4 ρ (fun w => Z_star a w σ) x = pderiv4 ρ (fun w => Z_fam p_x a w σ) x :=
            fun ρ σ => pderiv4_eq_of_eventuallyEq (hev.mono fun w hw => congr_fun hw σ) ρ
          simp_rw [hev.self_of_nhds, hp]
          exact (hZ_fam_k p_x a).killing x hx_p u v
      have hZ_star_c : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ s_star),
          ∀ μ : Fin 4,
            lieBracket4 stationaryVec4 (Z_star a) x μ = ∑ b : Fin m, C_mat a b * Z_star b x μ := by
        intro a x hx μ
        let p_x : {r : ℝ // r_in ≤ r ∧ r < s_star} :=
          ⟨r_of (spatialProj4 x), ⟨(hr_of_mem _ hx).1, (hr_of_mem _ hx).2.1⟩⟩
        have hx_p : x ∈ stationaryCylinder4 (euclidBall3 q₀ p_x.1) := (hr_of_mem _ hx).2.2
        have hev : Z_star a =ᶠ[𝓝 x] Z_fam p_x a := by
          filter_upwards [(isOpen_stationaryCylinder4
            (isOpen_euclidBall3 q₀ p_x.1)).mem_nhds hx_p] with y hy
          exact hZ_star_eq_on p_x a y hy
        rw [lieBracket4_stationaryVec4_eq_pderiv4_zero,
            pderiv4_eq_of_eventuallyEq (hev.mono fun w hw => congr_fun hw μ) 0,
            ← lieBracket4_stationaryVec4_eq_pderiv4_zero,
            hZ_fam_c p_x a x hx_p μ]
        exact Finset.sum_congr rfl fun b _ => by rw [hZ_star_eq_on p_x b x hx_p]
      have hZ_star_a : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ r_in),
          Z_star a x = Z_in a x := by
        intro a x hx
        let p_in : {r : ℝ // r_in ≤ r ∧ r < s_star} := ⟨r_in, ⟨le_rfl, hgt⟩⟩
        exact (hZ_star_eq_on p_in a x hx).trans (hZ_fam_a p_in a x hx)
      exact ⟨⟨hs_ge_in, hs_le_R⟩, Z_star, hZ_star_k, hZ_star_c, hZ_star_a⟩
  obtain ⟨_, Z_star, hZ_star_k, hZ_star_c, hZ_star_a⟩ := hstar_mem
  by_cases h_eq_R : s_star = R
  · rw [h_eq_R] at hZ_star_k hZ_star_c
    exact ⟨Z_star, hZ_star_k, hZ_star_c, hZ_star_a⟩
  exfalso
  have hs_lt_R : s_star < R := lt_of_le_of_ne hs_le_R h_eq_R
  let W_R : Set Vec3 := euclidBall3 q₀ R
  let W_orig : Set Vec3 := euclidBall3 q₀ s_star
  let C_slice : Set Vec3 := euclidSphere3 q₀ s_star
  have hW_R_open : IsOpen W_R := isOpen_euclidBall3 q₀ R
  have hW_orig_open : IsOpen W_orig := isOpen_euclidBall3 q₀ s_star
  have hW_orig_sub : W_orig ⊆ W_R := euclidBall3_mono q₀ (le_of_lt hs_pos) (le_of_lt hs_lt_R)
  have hC_cpt : IsCompact C_slice := isCompact_euclidSphere3 q₀ (le_of_lt hs_pos)
  have hC_in_R : C_slice ⊆ W_R := fun q hq => by
    change euclidNormSq3 (q - q₀) < R ^ 2; rw [hq]; nlinarith
  have hg_R_vac : SatisfiesEinsteinVacuum4 g (stationaryCylinder4 W_R) :=
    ⟨⟨isOpen_stationaryCylinder4 hW_R_open,
      fun u v => (hg.smooth u v).mono (stationaryCylinder4_mono hB_amb),
      fun x hx => hg.lorentzian x (hB_amb hx)⟩,
     fun x hx u v => hg_vac.ricci_zero x (hB_amb hx) u v⟩
  have hT_R : IsKillingField4 stationaryVec4 g (stationaryCylinder4 W_R) :=
    ⟨fun μ => (hT_kill.smooth μ).mono (stationaryCylinder4_mono hB_amb),
     fun x hx u v => hT_kill.killing x (hB_amb hx) u v⟩
  let f : Vec4 → ℝ := fun x => euclidNormSq3 (spatialProj4 x - q₀) - s_star ^ 2
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := by
    unfold f euclidNormSq3
    refine (ContDiff.sum fun i _ => ?_).sub contDiff_const
    exact (((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.pi fun j : Fin 3 => coordCLM4 j.succ)).contDiff.sub contDiff_const).pow 2
  have hf_stat : ∀ x : Vec4, dirDeriv4 f x (stationaryVec4 x) = 0 := by
    intro x
    have hp0 : pderiv4 0 f x = 0 :=
      pderiv4_eq_zero_of_indep (hf_cd.differentiable (by simp) x) fun t => by
        dsimp [f]
        have : spatialProj4 (x + t • basisVec4 0) = spatialProj4 x := by
          ext i; simp [spatialProj4, basisVec4_apply]
        rw [this]
    unfold dirDeriv4 stationaryVec4
    simp only [basisVec4_apply, one_mul, zero_mul, ite_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hp0]
  have hf_pderiv_succ : ∀ (i : Fin 3) (x : Vec4),
      pderiv4 i.succ f x = 2 * (spatialProj4 x i - q₀ i) := by
    intro i x
    apply pderiv4_eq_of_hasDerivAt (hf_cd.differentiable (by simp) x)
    have hfn : (fun t : ℝ => f (x + t • basisVec4 i.succ)) =
        fun t : ℝ => (∑ j : Fin 3,
          (spatialProj4 x j - q₀ j + t * (if j = i then (1 : ℝ) else 0)) ^ 2) - s_star ^ 2 := by
      ext t
      dsimp only [f, euclidNormSq3, spatialProj4, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; simp only [basisVec4_apply, Fin.succ_inj]; ring
    rw [hfn]
    have hd_sum : HasDerivAt
        (fun t : ℝ => ∑ j : Fin 3,
          (spatialProj4 x j - q₀ j + t * (if j = i then (1 : ℝ) else 0)) ^ 2)
        (∑ j : Fin 3,
          2 * (spatialProj4 x j - q₀ j + 0 * (if j = i then (1 : ℝ) else 0)) *
            (if j = i then (1 : ℝ) else 0)) 0 := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hlin : HasDerivAt
          (fun t : ℝ => spatialProj4 x j - q₀ j + t * (if j = i then (1 : ℝ) else 0))
          (if j = i then (1 : ℝ) else 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if j = i then (1 : ℝ) else 0)).const_add
          (spatialProj4 x j - q₀ j)
      have hmul := hlin.mul hlin
      convert hmul using 1
      · ext t; dsimp only [Pi.mul_apply]; ring
      · ring
    have hd := hd_sum.sub_const (s_star ^ 2)
    simpa [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ] using hd
  -- At every `q ∈ C_slice`, obtain an Euclidean ball `euclidBall3 q ρ_q ⊆ W_R` carrying a local extension
  have hloc_ball : ∀ q : C_slice, ∃ (ρ : ℝ) (Z_q : Fin m → VecField4),
      0 < ρ ∧ euclidBall3 q.1 ρ ⊆ W_R ∧
      (∀ a : Fin m, IsKillingField4 (Z_q a) g (stationaryCylinder4 (euclidBall3 q.1 ρ))) ∧
      (∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 (euclidBall3 q.1 ρ), ∀ μ : Fin 4,
        lieBracket4 stationaryVec4 (Z_q a) x μ = ∑ b : Fin m, C_mat a b * Z_q b x μ) ∧
      (∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 (euclidBall3 q.1 ρ ∩ W_orig),
        Z_q a x = Z_star a x) := by
    rintro ⟨q, hq_C⟩
    have hq_R : q ∈ W_R := hC_in_R hq_C
    have hp0_R : spacetimePoint4 0 q ∈ stationaryCylinder4 W_R :=
      (mem_stationaryCylinder4_spacetimePoint4 W_R 0 q).mpr hq_R
    have hdf_nz : ∃ α : Fin 4, pderiv4 α f (spacetimePoint4 0 q) ≠ 0 := by
      by_contra hall0
      push Not at hall0
      have hdiff0 : ∀ i : Fin 3, q i - q₀ i = 0 := by
        intro i
        have h := hall0 i.succ
        rw [hf_pderiv_succ i (spacetimePoint4 0 q), spatialProj4_spacetimePoint4] at h
        linarith
      have hsq0 : euclidNormSq3 (q - q₀) = 0 := by
        unfold euclidNormSq3; simp [Pi.sub_apply, hdiff0]
      have hsq_pos : 0 < s_star ^ 2 := sq_pos_of_pos hs_pos
      rw [← hq_C, hsq0] at hsq_pos
      exact lt_irrefl 0 hsq_pos
    have hconv : IsStrictlyTNullConvexAt4 g stationaryVec4 f (spacetimePoint4 0 q) :=
      vacuous_strict_T_null_convex_on_timelike4
        (hg_R_vac.lorentzian _ hp0_R) (hT_timelike q hq_R) (hf_stat _) hdf_nz
    have hf_q0 : f (spacetimePoint4 0 q) = 0 := by
      dsimp [f]; rw [spatialProj4_spacetimePoint4, hq_C, sub_self]
    have hsub_neg : ∀ y ∈ W_R, f (spacetimePoint4 0 y) < f (spacetimePoint4 0 q) → y ∈ W_orig := by
      intro y _ hy_lt
      rw [hf_q0] at hy_lt; dsimp [f] at hy_lt; rw [spatialProj4_spacetimePoint4] at hy_lt
      change euclidNormSq3 (y - q₀) < s_star ^ 2; linarith
    obtain ⟨W_q, Z_q, hW_q_open, hq_Wq, hW_q_sub, hZ_q_k, hZ_q_c, hZ_q_ag⟩ :=
      local_coupled_killing_extension_of_strict_T_null_convex4 C_mat
        hW_R_open hW_R_open hW_orig_open Subset.rfl hW_orig_sub
        hg_R_vac hT_R hq_R hf_cd.contDiffOn (fun x _ => hf_stat x) hconv
        hsub_neg hZ_star_k hZ_star_c
    obtain ⟨r_b, hr_b_pos, hball_Wq⟩ := Metric.isOpen_iff.mp hW_q_open q hq_Wq
    -- `euclidBall3 q (r_b / 2) ⊆ Metric.ball q r_b` since `‖y - q‖_∞ ≤ √(euclidNormSq3 (y - q))`
    let ρ : ℝ := r_b / 2
    have hρ_pos : 0 < ρ := half_pos hr_b_pos
    have hB_sub_Wq : euclidBall3 q ρ ⊆ W_q := by
      intro y hy
      apply hball_Wq
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr_b_pos]
      intro k
      have hsq_k : (y k - q k) ^ 2 ≤ euclidNormSq3 (y - q) :=
        Finset.single_le_sum (f := fun j : Fin 3 => (y j - q j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      have hlt_ρ : euclidNormSq3 (y - q) < ρ ^ 2 := hy
      have habs_lt : |y k - q k| < ρ := by
        have := Real.sqrt_lt_sqrt (sq_nonneg _) (lt_of_le_of_lt hsq_k hlt_ρ)
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (le_of_lt hρ_pos)] at this
      exact lt_trans habs_lt (half_lt_self hr_b_pos)
    have hcyl_sub : stationaryCylinder4 (euclidBall3 q ρ) ⊆ stationaryCylinder4 W_q :=
      stationaryCylinder4_mono hB_sub_Wq
    refine ⟨ρ, Z_q, hρ_pos, hB_sub_Wq.trans hW_q_sub,
      fun a => ⟨fun μ => ((hZ_q_k a).smooth μ).mono hcyl_sub,
                fun x hx u v => (hZ_q_k a).killing x (hcyl_sub hx) u v⟩,
      fun a x hx μ => hZ_q_c a x (hcyl_sub hx) μ,
      fun a x hx => hZ_q_ag a x (hcyl_sub hx.1) (by
        rw [hf_q0]; dsimp [f]
        have hlt : euclidNormSq3 (spatialProj4 x - q₀) < s_star ^ 2 := hx.2
        linarith)⟩
  choose ρ_f Z_f hρ_f_pos hB_f_sub hZ_f_k hZ_f_c hZ_f_ag using hloc_ball
  obtain ⟨F_cov, hF_cov⟩ := hC_cpt.elim_finite_subcover
    (fun q : C_slice => euclidBall3 q.1 (ρ_f q))
    (fun q => isOpen_euclidBall3 q.1 (ρ_f q))
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, mem_euclidBall3_self y (hρ_f_pos ⟨y, hy⟩)⟩)
  -- Pairwise agreement of `Z_f q₁` and `Z_f q₂` on `euclidBall3 q₁ (ρ_f q₁) ∩ euclidBall3 q₂ (ρ_f q₂)`
  have hZ_f_pair : ∀ (q₁ q₂ : C_slice) (a : Fin m),
      ∀ x ∈ stationaryCylinder4 (euclidBall3 q₁.1 (ρ_f q₁) ∩ euclidBall3 q₂.1 (ρ_f q₂)),
        Z_f q₁ a x = Z_f q₂ a x := by
    intro q₁ q₂ a x hx
    let B12 : Set Vec3 := euclidBall3 q₁.1 (ρ_f q₁) ∩ euclidBall3 q₂.1 (ρ_f q₂)
    have hB12_open : IsOpen B12 :=
      (isOpen_euclidBall3 q₁.1 _).inter (isOpen_euclidBall3 q₂.1 _)
    have hB12_conv : Convex ℝ B12 :=
      (convex_euclidBall3 q₁.1 (hρ_f_pos q₁)).inter (convex_euclidBall3 q₂.1 (hρ_f_pos q₂))
    have hB12_ne : B12.Nonempty := ⟨spatialProj4 x, hx⟩
    have hB12_conn : IsConnected B12 := ⟨hB12_ne, hB12_conv.isPreconnected⟩
    obtain ⟨y_in, hy_B12, hy_orig⟩ :=
      euclidBall3_sphere_inter_meets_inner_ball3 hs_pos (hρ_f_pos q₁) (hρ_f_pos q₂)
        q₁.2 q₂.2 hB12_ne
    let p_in : Vec4 := spacetimePoint4 0 y_in
    have hp_B12 : p_in ∈ stationaryCylinder4 B12 :=
      (mem_stationaryCylinder4_spacetimePoint4 B12 0 y_in).mpr hy_B12
    have hU_int_open : IsOpen (stationaryCylinder4 (B12 ∩ W_orig)) :=
      isOpen_stationaryCylinder4 (hB12_open.inter hW_orig_open)
    have hp_int : p_in ∈ stationaryCylinder4 (B12 ∩ W_orig) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ 0 y_in).mpr ⟨hy_B12, hy_orig⟩
    have hev : Z_f q₁ a =ᶠ[𝓝 p_in] Z_f q₂ a := by
      filter_upwards [hU_int_open.mem_nhds hp_int] with z hz
      exact (hZ_f_ag q₁ a z ⟨hz.1.1, hz.2⟩).trans (hZ_f_ag q₂ a z ⟨hz.1.2, hz.2⟩).symm
    have hcov_eq : ∀ u v : Fin 4,
        covDerivCovec4 g (Z_f q₁ a) p_in u v = covDerivCovec4 g (Z_f q₂ a) p_in u v := by
      intro u v; unfold covDerivCovec4
      have hev_low : covectorLower4 g (Z_f q₁ a) =ᶠ[𝓝 p_in] covectorLower4 g (Z_f q₂ a) := by
        filter_upwards [hev] with z hz; ext σ; unfold covectorLower4; rw [hz]
      rw [pderiv4_eq_of_eventuallyEq (hev_low.mono fun z hz => congr_fun hz v) u,
          hev_low.self_of_nhds]
    have hB12_amb : B12 ⊆ W_amb := fun z hz => hB_amb (hB_f_sub q₁ hz.1)
    have hg_B12 : IsSmoothLorentzianMetric4 g (stationaryCylinder4 B12) :=
      ⟨isOpen_stationaryCylinder4 hB12_open,
       fun u v => (hg.smooth u v).mono (stationaryCylinder4_mono hB12_amb),
       fun z hz => hg.lorentzian z (hB12_amb hz)⟩
    have hsub1 : stationaryCylinder4 B12 ⊆ stationaryCylinder4 (euclidBall3 q₁.1 (ρ_f q₁)) :=
      fun _ hz => hz.1
    have hsub2 : stationaryCylinder4 B12 ⊆ stationaryCylinder4 (euclidBall3 q₂.1 (ρ_f q₂)) :=
      fun _ hz => hz.2
    exact killing_eq_on_connected_of_jet_eq hg_B12
      (isConnected_stationaryCylinder4 hB12_conn).isPreconnected
      ⟨fun μ => ((hZ_f_k q₁ a).smooth μ).mono hsub1,
       fun z hz u v => (hZ_f_k q₁ a).killing z (hsub1 hz) u v⟩
      ⟨fun μ => ((hZ_f_k q₂ a).smooth μ).mono hsub2,
       fun z hz u v => (hZ_f_k q₂ a).killing z (hsub2 hz) u v⟩
      hp_B12 hev.self_of_nhds hcov_eq x hx
  let V₀ : Set Vec3 := ⋃ q ∈ F_cov, euclidBall3 q.1 (ρ_f q)
  have hV₀_open : IsOpen V₀ := isOpen_biUnion fun q _ => isOpen_euclidBall3 q.1 (ρ_f q)
  have hC_V₀ : C_slice ⊆ V₀ := hF_cov
  let W_new : Set Vec3 := W_orig ∪ V₀
  have hW_new_open : IsOpen W_new := hW_orig_open.union hV₀_open
  let Z_new : Fin m → VecField4 := fun a x =>
    if hx_o : x ∈ stationaryCylinder4 W_orig then Z_star a x
    else if hx_v : ∃ q ∈ F_cov, x ∈ stationaryCylinder4 (euclidBall3 q.1 (ρ_f q)) then
      Z_f hx_v.choose a x
    else 0
  have hZ_new_orig : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_orig,
      Z_new a x = Z_star a x :=
    fun a x hx => by simp only [Z_new, hx, ↓reduceDIte]
  have hZ_new_ball : ∀ (q : C_slice), q ∈ F_cov → ∀ (a : Fin m),
      ∀ x ∈ stationaryCylinder4 (euclidBall3 q.1 (ρ_f q)),
        Z_new a x = Z_f q a x := by
    intro q hq_F a x hx
    dsimp only [Z_new]
    by_cases hx_o : x ∈ stationaryCylinder4 W_orig
    · simp only [hx_o, ↓reduceDIte]; exact (hZ_f_ag q a x ⟨hx, hx_o⟩).symm
    · simp only [hx_o, ↓reduceDIte]
      have hex : ∃ q' ∈ F_cov, x ∈ stationaryCylinder4 (euclidBall3 q'.1 (ρ_f q')) :=
        ⟨q, hq_F, hx⟩
      simp only [hex, ↓reduceDIte]
      exact hZ_f_pair hex.choose q a x ⟨hex.choose_spec.2, hx⟩
  have hZ_new_k : ∀ a : Fin m, IsKillingField4 (Z_new a) g (stationaryCylinder4 W_new) := by
    intro a
    refine ⟨fun μ => contDiffOn_of_locally_contDiffOn fun x hx => ?_,
            fun x hx u v => ?_⟩
    · rcases hx with hx_o | hx_v
      · exact ⟨stationaryCylinder4 W_orig, isOpen_stationaryCylinder4 hW_orig_open, hx_o,
          (((hZ_star_k a).smooth μ).mono Set.inter_subset_right).congr
            fun y hy => congr_fun (hZ_new_orig a y hy.2) μ⟩
      · obtain ⟨q, hq_F, hx_q⟩ := Set.mem_iUnion₂.mp hx_v
        exact ⟨stationaryCylinder4 (euclidBall3 q.1 (ρ_f q)),
          isOpen_stationaryCylinder4 (isOpen_euclidBall3 q.1 _), hx_q,
          (((hZ_f_k q a).smooth μ).mono Set.inter_subset_right).congr
            fun y hy => congr_fun (hZ_new_ball q hq_F a y hy.2) μ⟩
    · rcases hx with hx_o | hx_v
      · have hev : Z_new a =ᶠ[𝓝 x] Z_star a := by
          filter_upwards [(isOpen_stationaryCylinder4 hW_orig_open).mem_nhds hx_o] with y hy
          exact hZ_new_orig a y hy
        unfold lieDerivMetric4
        have hp : ∀ ρ σ : Fin 4,
            pderiv4 ρ (fun w => Z_new a w σ) x = pderiv4 ρ (fun w => Z_star a w σ) x :=
          fun ρ σ => pderiv4_eq_of_eventuallyEq (hev.mono fun w hw => congr_fun hw σ) ρ
        simp_rw [hev.self_of_nhds, hp]; exact (hZ_star_k a).killing x hx_o u v
      · obtain ⟨q, hq_F, hx_q⟩ := Set.mem_iUnion₂.mp hx_v
        have hev : Z_new a =ᶠ[𝓝 x] Z_f q a := by
          filter_upwards [(isOpen_stationaryCylinder4
            (isOpen_euclidBall3 q.1 _)).mem_nhds hx_q] with y hy
          exact hZ_new_ball q hq_F a y hy
        unfold lieDerivMetric4
        have hp : ∀ ρ σ : Fin 4,
            pderiv4 ρ (fun w => Z_new a w σ) x = pderiv4 ρ (fun w => Z_f q a w σ) x :=
          fun ρ σ => pderiv4_eq_of_eventuallyEq (hev.mono fun w hw => congr_fun hw σ) ρ
        simp_rw [hev.self_of_nhds, hp]; exact (hZ_f_k q a).killing x hx_q u v
  have hZ_new_c : ∀ (a : Fin m), ∀ x ∈ stationaryCylinder4 W_new, ∀ μ : Fin 4,
      lieBracket4 stationaryVec4 (Z_new a) x μ = ∑ b : Fin m, C_mat a b * Z_new b x μ := by
    intro a x hx μ
    rcases hx with hx_o | hx_v
    · have hev : Z_new a =ᶠ[𝓝 x] Z_star a := by
        filter_upwards [(isOpen_stationaryCylinder4 hW_orig_open).mem_nhds hx_o] with y hy
        exact hZ_new_orig a y hy
      rw [lieBracket4_stationaryVec4_eq_pderiv4_zero,
          pderiv4_eq_of_eventuallyEq (hev.mono fun w hw => congr_fun hw μ) 0,
          ← lieBracket4_stationaryVec4_eq_pderiv4_zero,
          hZ_star_c a x hx_o μ]
      exact Finset.sum_congr rfl fun b _ => by rw [hZ_new_orig b x hx_o]
    · obtain ⟨q, hq_F, hx_q⟩ := Set.mem_iUnion₂.mp hx_v
      have hev : Z_new a =ᶠ[𝓝 x] Z_f q a := by
        filter_upwards [(isOpen_stationaryCylinder4
          (isOpen_euclidBall3 q.1 _)).mem_nhds hx_q] with y hy
        exact hZ_new_ball q hq_F a y hy
      rw [lieBracket4_stationaryVec4_eq_pderiv4_zero,
          pderiv4_eq_of_eventuallyEq (hev.mono fun w hw => congr_fun hw μ) 0,
          ← lieBracket4_stationaryVec4_eq_pderiv4_zero,
          hZ_f_c q a x hx_q μ]
      exact Finset.sum_congr rfl fun b _ => by rw [hZ_new_ball q hq_F b x hx_q]
  -- Extract `r_next ∈ (s_star, R]` with `euclidBall3 q₀ r_next ⊆ W_new`
  have hcb_new : euclidClosedBall3 q₀ s_star ⊆ W_new := by
    intro q hq
    rcases lt_or_eq_of_le (show euclidNormSq3 (q - q₀) ≤ s_star ^ 2 from hq) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr (hC_V₀ heq)
  let r_mid : ℝ := (s_star + R) / 2
  have hrmid_gt : s_star < r_mid := by dsimp [r_mid]; linarith
  have hrmid_lt : r_mid < R := by dsimp [r_mid]; linarith
  let K_rem : Set Vec3 := euclidClosedBall3 q₀ r_mid \ W_new
  have hK_rem_cpt : IsCompact K_rem :=
    (isCompact_euclidClosedBall3 q₀ (le_of_lt (lt_trans hs_pos hrmid_gt))).diff hW_new_open
  obtain ⟨r_next, hr_next_gt, hr_next_le, hB_next_sub⟩ :
      ∃ r_next : ℝ, s_star < r_next ∧ r_next ≤ R ∧ euclidBall3 q₀ r_next ⊆ W_new := by
    by_cases hne : K_rem.Nonempty
    · obtain ⟨q_m, hq_m, hmin⟩ := hK_rem_cpt.exists_isMinOn hne
        ((continuous_euclidNormSq3.comp (continuous_id.sub continuous_const)).continuousOn)
      have hgt_sq : s_star ^ 2 < euclidNormSq3 (q_m - q₀) := by
        by_contra hle; exact hq_m.2 (hcb_new (not_lt.mp hle))
      let r_n : ℝ := min r_mid (Real.sqrt (euclidNormSq3 (q_m - q₀)))
      have hsqrt_gt : s_star < Real.sqrt (euclidNormSq3 (q_m - q₀)) := by
        rw [← Real.sqrt_sq (le_of_lt hs_pos)]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hgt_sq
      have hrn_gt : s_star < r_n := lt_min hrmid_gt hsqrt_gt
      have hrn_le : r_n ≤ R := le_trans (min_le_left _ _) (le_of_lt hrmid_lt)
      refine ⟨r_n, hrn_gt, hrn_le, fun q hq => ?_⟩
      by_contra hnotW
      have hrn_pos : 0 < r_n := lt_trans hs_pos hrn_gt
      have hq_cb : q ∈ euclidClosedBall3 q₀ r_mid := by
        change euclidNormSq3 (q - q₀) ≤ r_mid ^ 2
        have hlt : euclidNormSq3 (q - q₀) < r_n ^ 2 := hq
        have hle : r_n ≤ r_mid := min_le_left _ _
        nlinarith [hrn_pos]
      have hge : euclidNormSq3 (q_m - q₀) ≤ euclidNormSq3 (q - q₀) := hmin ⟨hq_cb, hnotW⟩
      have hle_rn : r_n ≤ Real.sqrt (euclidNormSq3 (q_m - q₀)) := min_le_right _ _
      have hsq_le : r_n ^ 2 ≤ euclidNormSq3 (q_m - q₀) := by
        have h1 : r_n ^ 2 ≤ (Real.sqrt (euclidNormSq3 (q_m - q₀))) ^ 2 := by nlinarith
        rwa [Real.sq_sqrt (euclidNormSq3_nonneg _)] at h1
      have hlt : euclidNormSq3 (q - q₀) < r_n ^ 2 := hq
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨r_mid, hrmid_gt, le_of_lt hrmid_lt, fun q hq => ?_⟩
      by_contra hnotW
      have hlt : euclidNormSq3 (q - q₀) < r_mid ^ 2 := hq
      have hmem : q ∈ K_rem := ⟨le_of_lt hlt, hnotW⟩
      rw [hne] at hmem; exact hmem
  have hr_next_mem : r_next ∈ I_reach := by
    have hsub : stationaryCylinder4 (euclidBall3 q₀ r_next) ⊆ stationaryCylinder4 W_new :=
      fun _ hx => hB_next_sub hx
    have hsub_in : stationaryCylinder4 (euclidBall3 q₀ r_in) ⊆ stationaryCylinder4 W_orig :=
      fun _ hx => euclidBall3_mono q₀ (le_of_lt hr_in) hs_ge_in hx
    refine ⟨⟨le_trans hs_ge_in (le_of_lt hr_next_gt), hr_next_le⟩, Z_new,
      fun a => ⟨fun μ => ((hZ_new_k a).smooth μ).mono hsub,
                fun x hx u v => (hZ_new_k a).killing x (hsub hx) u v⟩,
      fun a x hx μ => hZ_new_c a x (hsub hx) μ,
      fun a x hx => (hZ_new_orig a x (hsub_in hx)).trans (hZ_star_a a x hx)⟩
  have : r_next ≤ s_star := le_csSup hI_bdd hr_next_mem
  linarith

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
