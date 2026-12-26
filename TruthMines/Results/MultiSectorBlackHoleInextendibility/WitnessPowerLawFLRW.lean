module

public import TruthMines.Results.MultiSectorBlackHoleInextendibility.Statement
import TruthMines.Results.AsymptoticallyKasnerInextendibility.DiagonalCollarGeometry
import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection
import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.GlobalMaximum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Witness 4a: Power-Law Spatially Flat FLRW Contracting Spacetimes for Every `p ∈ (0, 1)`

Constructs for every `p ∈ (0, 1)` an explicit globally hyperbolic 4D spacetime on `(0, 1)_τ × ℝ³`
(realized globally on `M = Vec4` via `collarChart4 1 zero_lt_one`) with metric
`g = -dτ² + τ^{2 p} (dx₁² + dx₂² + dx₃²)`, proving both `IsGloballyHyperbolicSpacetime4 g T` and
`IsGlobalSubBallisticContractingSpacetime4 C` with `C.T₀ = 1`, `C.N_lapse τ x = 1`,
`C.h_sp τ x = Matrix.diagonal (fun _ => (Real.rpow τ p) ^ 2)`, `C.a_min τ = Real.rpow τ p`, and
`C.ω_area τ = (Real.rpow τ p) ^ 2`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.Results.MultiSectorBlackHoleInextendibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)

section PowerLawFLRWWitness

/-- Smooth `(τ, θ)`-diagonal collar specification on `(0, 1) × ℝ³` for power-law spatially flat
FLRW `g = -dτ² + τ^{2 p} (dx₁² + dx₂² + dx₃²)`. -/
private def flrwDiagData (p : ℝ) : DiagCollarData4 where
  T₀ := 1
  hT₀_pos := zero_lt_one
  f μ τ _ := if μ = 0 then 0 else p * Real.log τ
  df_τ μ τ _ := if μ = 0 then 0 else p * τ⁻¹
  df_θ _ _ _ := 0
  d2f_ττ μ τ _ := if μ = 0 then 0 else -(p / τ ^ 2)
  d2f_τθ _ _ _ := 0
  d2f_θθ _ _ _ := 0
  hf_smooth μ := by
    by_cases hμ : μ = 0
    · simp [hμ]; exact contDiffOn_const
    · simp only [hμ, ↓reduceIte]
      have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => Real.log q.1)
          (Set.Ioo 0 1 ×ˢ Set.univ) := fun q hq =>
        ((Real.contDiffAt_log.mpr hq.1.1.ne').comp q contDiffAt_fst).contDiffWithinAt
      exact contDiffOn_const.mul hlog
  hdf_τ_smooth μ := by
    by_cases hμ : μ = 0
    · simp [hμ]; exact contDiffOn_const
    · simp only [hμ, ↓reduceIte]
      have hinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => q.1⁻¹)
          (Set.Ioo 0 1 ×ˢ Set.univ) := fun q hq =>
        (contDiffAt_fst.inv hq.1.1.ne').contDiffWithinAt
      exact contDiffOn_const.mul hinv
  hdf_θ_smooth _ := contDiffOn_const
  hdf_τ μ τ hτ _ := by
    by_cases hμ : μ = 0
    · simp [hμ]; exact hasDerivAt_const τ 0
    · simp only [hμ, ↓reduceIte]
      exact (Real.hasDerivAt_log hτ.1.ne').const_mul p
  hdf_θ μ τ _ θ := hasDerivAt_const θ _
  hd2f_ττ μ τ hτ _ := by
    by_cases hμ : μ = 0
    · simp [hμ]; exact hasDerivAt_const τ 0
    · simp only [hμ, ↓reduceIte]
      exact ((hasDerivAt_inv hτ.1.ne').const_mul p).congr_deriv (by ring)
  hd2f_τθ _ τ _ _ := hasDerivAt_const τ 0
  hd2f_θτ _ _ _ θ := hasDerivAt_const θ _
  hd2f_θθ _ _ _ θ := hasDerivAt_const θ 0

private lemma exp_two_mul_log_eq_rpow_sq {τ : ℝ} (hτ : 0 < τ) (p : ℝ) :
    Real.exp (2 * (p * Real.log τ)) = (Real.rpow τ p) ^ 2 := by
  change Real.exp (2 * (p * Real.log τ)) = (τ ^ p) ^ 2
  rw [Real.rpow_def_of_pos hτ, ← Real.exp_nat_mul]
  congr 1
  ring

private lemma dsigmaCollar_one_le_one (s : ℝ) : dsigmaCollar 1 s ≤ 1 := by
  unfold dsigmaCollar
  rw [div_le_one (sq_pos_of_pos (one_add_exp_pos s))]
  nlinarith [Real.exp_pos s, sq_nonneg (Real.exp s)]

private lemma monotone_sigmaCollar_one : Monotone (sigmaCollar 1) := by
  refine monotone_of_deriv_nonneg ((contDiff_sigmaCollar 1).differentiable (by simp)) fun r => ?_
  rw [(hasDerivAt_sigmaCollar 1 r).deriv]
  exact (dsigmaCollar_pos zero_lt_one r).le

private lemma flrw_futureCausalAt_bounds (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {s_lo : ℝ} {q : Vec4} (hq_lo : s_lo ≤ q 0) {v : Vec4}
    (hfc : (flrwDiagData p).metric.FutureCausalAt ((flrwDiagData p).timeOrient.field q) v) :
    v 0 ≤ 0 ∧
    ∀ μ : Fin 4, |v μ| ≤ (1 + (Real.rpow (sigmaCollar 1 s_lo) p)⁻¹) * (-v 0) := by
  rcases hfc with ⟨hvv, hTv⟩
  have hds_pos : 0 < dsigmaCollar 1 (q 0) := dsigmaCollar_pos zero_lt_one (q 0)
  have hds_le1 : dsigmaCollar 1 (q 0) ≤ 1 := dsigmaCollar_one_le_one (q 0)
  have hτ_q_pos : 0 < sigmaCollar 1 (q 0) := sigmaCollar_pos zero_lt_one (q 0)
  have hτ_lo_pos : 0 < sigmaCollar 1 s_lo := sigmaCollar_pos zero_lt_one s_lo
  -- Time orientation `g(T, v) ≤ 0` gives `v 0 ≤ 0`
  have hTv_eval : (flrwDiagData p).metric.form q ((flrwDiagData p).timeOrient.field q) v =
      (dsigmaCollar 1 (q 0)) ^ 2 * v 0 := by
    change (flrwDiagData p).formAt q (-basisVec4 0) v = _
    rw [(flrwDiagData p).formAt_eval]
    simp [DiagCollarData4.modelScale, flrwDiagData, basisVec4_apply]
  rw [hTv_eval] at hTv
  have hv0_np : v 0 ≤ 0 := nonpos_of_mul_nonpos_right hTv (sq_pos_of_pos hds_pos)
  -- Null-cone bound `g(v, v) ≤ 0` gives `(τ_q^p) * |v i.succ| ≤ dsigmaCollar * (-v 0) ≤ -v 0`
  have hvv_eval : (flrwDiagData p).metric.form q v v =
      -(dsigmaCollar 1 (q 0)) ^ 2 * (v 0) ^ 2 +
        (Real.rpow (sigmaCollar 1 (q 0)) p) ^ 2 *
          ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) := by
    change (flrwDiagData p).formAt q v v = _
    rw [(flrwDiagData p).formAt_eval]
    simp only [Fin.sum_univ_four, DiagCollarData4.modelScale, flrwDiagData,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, Real.exp_zero, mul_one,
      exp_two_mul_log_eq_rpow_sq hτ_q_pos p]
    ring
  rw [hvv_eval] at hvv
  -- Monotonicity of `sigmaCollar 1` on `[s_lo, q 0]`
  have hτ_mono : sigmaCollar 1 s_lo ≤ sigmaCollar 1 (q 0) :=
    monotone_sigmaCollar_one hq_lo
  have hrpow_le : Real.rpow (sigmaCollar 1 s_lo) p ≤ Real.rpow (sigmaCollar 1 (q 0)) p :=
    Real.rpow_le_rpow hτ_lo_pos.le hτ_mono hp.1.le
  have hrpow_lo_pos : 0 < Real.rpow (sigmaCollar 1 s_lo) p :=
    Real.rpow_pos_of_pos hτ_lo_pos p
  refine ⟨hv0_np, fun μ => ?_⟩
  have hK_ge1 : 1 ≤ 1 + (Real.rpow (sigmaCollar 1 s_lo) p)⁻¹ :=
    by linarith [inv_pos.mpr hrpow_lo_pos]
  have hsp_bd : ∀ k : Fin 4, k ≠ 0 →
      |v k| ≤ (1 + (Real.rpow (sigmaCollar 1 s_lo) p)⁻¹) * (-v 0) := by
    intro k hk
    have hk_sq : (v k) ^ 2 ≤ (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := by
      fin_cases k
      · exact False.elim (hk rfl)
      · dsimp; nlinarith [sq_nonneg (v 2), sq_nonneg (v 3)]
      · dsimp; nlinarith [sq_nonneg (v 1), sq_nonneg (v 3)]
      · dsimp; nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have hmul_sq : (Real.rpow (sigmaCollar 1 s_lo) p * |v k|) ^ 2 ≤ (-v 0) ^ 2 := by
      calc (Real.rpow (sigmaCollar 1 s_lo) p * |v k|) ^ 2
          = (Real.rpow (sigmaCollar 1 s_lo) p) ^ 2 * (v k) ^ 2 := by
              rw [mul_pow, sq_abs]
        _ ≤ (Real.rpow (sigmaCollar 1 (q 0)) p) ^ 2 * (v k) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ hrpow_lo_pos.le hrpow_le 2) (sq_nonneg _)
        _ ≤ (Real.rpow (sigmaCollar 1 (q 0)) p) ^ 2 *
              ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) :=
              mul_le_mul_of_nonneg_left hk_sq (by positivity)
        _ ≤ (dsigmaCollar 1 (q 0)) ^ 2 * (v 0) ^ 2 := by linarith only [hvv]
        _ ≤ 1 ^ 2 * (v 0) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ hds_pos.le hds_le1 2) (sq_nonneg _)
        _ = (-v 0) ^ 2 := by ring
    have hrt := Real.sqrt_le_sqrt hmul_sq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by linarith only [hv0_np])] at hrt
    have hdiv : |v k| ≤ (Real.rpow (sigmaCollar 1 s_lo) p)⁻¹ * (-v 0) := by
      rw [inv_mul_eq_div, le_div_iff₀' hrpow_lo_pos]
      exact hrt
    linarith [hdiv, neg_nonneg.mpr hv0_np]
  by_cases hμ0 : μ = 0
  · subst hμ0; rw [abs_of_nonpos hv0_np]; nlinarith [hv0_np, hK_ge1]
  · exact hsp_bd μ hμ0

private lemma flrw_piece_trapping (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {a b : Vec4} (c : SmoothCurvePiece I₄ a b)
    (hc : c.IsFutureCausal (flrwDiagData p).timeOrient) :
    b 0 ≤ a 0 ∧
    ∀ t ∈ Set.Icc c.start c.finish,
      b 0 ≤ (c.curve t) 0 ∧ (c.curve t) 0 ≤ a 0 ∧
      ∀ μ : Fin 4, |(c.curve t) μ - a μ| ≤
        (1 + (Real.rpow (sigmaCollar 1 (b 0)) p)⁻¹) * (a 0 - (c.curve t) 0) := by
  let vVel : ℝ → Vec4 := fun s => (curveVelocity (I := I₄) c.curve s : Vec4)
  have hw_hd : ∀ s ∈ Set.Icc c.start c.finish, HasDerivAt c.curve (vVel s) s := by
    intro s hs
    have hd : DifferentiableAt ℝ c.curve s :=
      (c.smooth s hs).contDiffAt.differentiableAt (by simp)
    have hvel : vVel s = deriv c.curve s := by
      dsimp [vVel, curveVelocity]
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ c.curve s (1 : ℝ) = deriv c.curve s
      rw [hd.hasDerivAt.hasFDerivAt.fderiv]
      simp
    rw [hvel]
    exact hd.hasDerivAt
  have hμ_hd : ∀ (μ : Fin 4), ∀ s ∈ Set.Icc c.start c.finish,
      HasDerivAt (fun r => (c.curve r) μ) ((vVel s) μ) s :=
    fun μ s hs =>
      (EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s (hw_hd s hs)
  -- First show `c.curve` has nonincreasing `0`-coordinate on `[c.start, c.finish]`
  have h0_anti : AntitoneOn (fun r => (c.curve r) 0) (Set.Icc c.start c.finish) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc c.start c.finish) ?_ ?_ ?_
    · intro s hs; exact (hμ_hd 0 s hs).continuousAt.continuousWithinAt
    · intro s hs; rw [interior_Icc] at hs
      exact (hμ_hd 0 s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      have hs_icc : s ∈ Set.Icc c.start c.finish := ⟨hs.1.le, hs.2.le⟩
      rw [(hμ_hd 0 s hs_icc).deriv]
      exact (flrw_futureCausalAt_bounds p hp le_rfl (hc s hs_icc).1).1
  have hst_mem : c.start ∈ Set.Icc c.start c.finish := ⟨le_rfl, c.ordered.le⟩
  have hfi_mem : c.finish ∈ Set.Icc c.start c.finish := ⟨c.ordered.le, le_rfl⟩
  have hb_le_t : ∀ t ∈ Set.Icc c.start c.finish, b 0 ≤ (c.curve t) 0 := by
    intro t ht
    have h := h0_anti ht hfi_mem ht.2
    dsimp at h; rwa [c.finish_eq] at h
  have ht_le_a : ∀ t ∈ Set.Icc c.start c.finish, (c.curve t) 0 ≤ a 0 := by
    intro t ht
    have h := h0_anti hst_mem ht ht.1
    dsimp at h; rwa [c.start_eq] at h
  refine ⟨hb_le_t c.start hst_mem |>.trans (by rw [c.start_eq]), fun t ht => ?_⟩
  refine ⟨hb_le_t t ht, ht_le_a t ht, fun μ => ?_⟩
  let K_b : ℝ := 1 + (Real.rpow (sigmaCollar 1 (b 0)) p)⁻¹
  have hmono_of_hd : ∀ (f f' : ℝ → ℝ),
      (∀ s ∈ Set.Icc c.start c.finish, HasDerivAt f (f' s) s) →
      (∀ s ∈ Set.Icc c.start c.finish, 0 ≤ f' s) →
      MonotoneOn f (Set.Icc c.start c.finish) := by
    intro f f' hfd hnn
    refine monotoneOn_of_deriv_nonneg (convex_Icc c.start c.finish) ?_ ?_ ?_
    · intro s hs; exact (hfd s hs).continuousAt.continuousWithinAt
    · intro s hs; rw [interior_Icc] at hs
      exact (hfd s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      rw [(hfd s ⟨hs.1.le, hs.2.le⟩).deriv]
      exact hnn s ⟨hs.1.le, hs.2.le⟩
  have hplus := hmono_of_hd
    (fun r => -K_b * (c.curve r) 0 - (c.curve r) μ)
    (fun s => K_b * (-(vVel s) 0) - (vVel s) μ)
    (fun s hs => (((hμ_hd 0 s hs).const_mul (-K_b)).sub (hμ_hd μ s hs)).congr_deriv (by ring))
    (fun s hs => by
      have hbnd := (flrw_futureCausalAt_bounds p hp (hb_le_t s hs) (hc s hs).1).2 μ
      linarith [(abs_le.mp hbnd).2])
  have hminus := hmono_of_hd
    (fun r => -K_b * (c.curve r) 0 + (c.curve r) μ)
    (fun s => K_b * (-(vVel s) 0) + (vVel s) μ)
    (fun s hs => (((hμ_hd 0 s hs).const_mul (-K_b)).add (hμ_hd μ s hs)).congr_deriv (by ring))
    (fun s hs => by
      have hbnd := (flrw_futureCausalAt_bounds p hp (hb_le_t s hs) (hc s hs).1).2 μ
      linarith [(abs_le.mp hbnd).1])
  have hp1 := hplus hst_mem ht ht.1
  have hm1 := hminus hst_mem ht ht.1
  dsimp at hp1 hm1
  rw [c.start_eq] at hp1 hm1
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma flrw_chain_trapping (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {a b : Vec4} (P : (flrwDiagData p).timeOrient.CausalChainWithin Set.univ a b) :
    b 0 ≤ a 0 ∧
    ∀ y ∈ P.image,
      b 0 ≤ y 0 ∧ y 0 ≤ a 0 ∧
      ∀ μ : Fin 4, |y μ - a μ| ≤
        (1 + (Real.rpow (sigmaCollar 1 (b 0)) p)⁻¹) * (a 0 - y 0) := by
  have hK_mono : ∀ {s₁ s₂ : ℝ}, s₁ ≤ s₂ →
      1 + (Real.rpow (sigmaCollar 1 s₂) p)⁻¹ ≤ 1 + (Real.rpow (sigmaCollar 1 s₁) p)⁻¹ := by
    intro s₁ s₂ hs
    have h1 : 0 < Real.rpow (sigmaCollar 1 s₁) p :=
      Real.rpow_pos_of_pos (sigmaCollar_pos zero_lt_one s₁) p
    have hle := Real.rpow_le_rpow (sigmaCollar_pos zero_lt_one s₁).le
      (monotone_sigmaCollar_one hs) hp.1.le
    exact add_le_add_right (inv_anti₀ h1 hle) 1
  induction P with
  | nil _ =>
    refine ⟨le_rfl, fun y hy => ?_⟩
    simp only [TimeOrientation.CausalChainWithin.image, mem_singleton_iff] at hy
    subst hy
    exact ⟨le_rfl, le_rfl, fun _ => by simp⟩
  | @snoc q r prev c hc _ ih =>
    obtain ⟨hq_le_a, hprev⟩ := ih
    obtain ⟨hr_le_q, hpiece⟩ := flrw_piece_trapping p hp c hc
    refine ⟨hr_le_q.trans hq_le_a, fun y hy => ?_⟩
    simp only [TimeOrientation.CausalChainWithin.image, mem_union, mem_image] at hy
    rcases hy with hy_prev | ⟨t, ht, rfl⟩
    · obtain ⟨hq_le_y, hy_le_a, hcoord⟩ := hprev y hy_prev
      refine ⟨hr_le_q.trans hq_le_y, hy_le_a, fun μ => ?_⟩
      exact (hcoord μ).trans
        (mul_le_mul_of_nonneg_right (hK_mono hr_le_q) (sub_nonneg.mpr hy_le_a))
    · obtain ⟨hr_le_t, ht_le_q, hcoord⟩ := hpiece t ht
      obtain ⟨_, _, hq_coord⟩ := hprev q prev.finish_mem
      refine ⟨hr_le_t, ht_le_q.trans hq_le_a, fun μ => ?_⟩
      have hq_up : |q μ - a μ| ≤
          (1 + (Real.rpow (sigmaCollar 1 (r 0)) p)⁻¹) * (a 0 - q 0) :=
        (hq_coord μ).trans
          (mul_le_mul_of_nonneg_right (hK_mono hr_le_q) (sub_nonneg.mpr hq_le_a))
      calc |(c.curve t) μ - a μ|
          ≤ |(c.curve t) μ - q μ| + |q μ - a μ| := abs_sub_le _ _ _
        _ ≤ (1 + (Real.rpow (sigmaCollar 1 (r 0)) p)⁻¹) * (q 0 - (c.curve t) 0) +
            (1 + (Real.rpow (sigmaCollar 1 (r 0)) p)⁻¹) * (a 0 - q 0) :=
          add_le_add (hcoord μ) hq_up
        _ = (1 + (Real.rpow (sigmaCollar 1 (r 0)) p)⁻¹) * (a 0 - (c.curve t) 0) := by ring

private lemma flrw_stronglyCausal (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    (flrwDiagData p).timeOrient.StronglyCausal := by
  intro x W hW hxW
  rw [Metric.isOpen_iff] at hW
  obtain ⟨ε, hε_pos, hballW⟩ := hW x hxW
  let K_x : ℝ := 1 + (Real.rpow (sigmaCollar 1 (x 0 - 1)) p)⁻¹
  have hKx_pos : 0 < K_x := by
    have h1 : 0 < Real.rpow (sigmaCollar 1 (x 0 - 1)) p :=
      Real.rpow_pos_of_pos (sigmaCollar_pos zero_lt_one (x 0 - 1)) p
    change 0 < 1 + (Real.rpow (sigmaCollar 1 (x 0 - 1)) p)⁻¹
    linarith [inv_pos.mpr h1]
  let δ : ℝ := min (1 / 2 : ℝ) (ε / (10 * K_x + 4))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε_pos (by positivity))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_ε : δ ≤ ε / (10 * K_x + 4) := min_le_right _ _
  refine ⟨Metric.ball x δ, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos,
    (Metric.ball_subset_ball (by
      have h1 : (1 : ℝ) < 10 * K_x + 4 := by linarith
      exact hδ_le_ε.trans (div_le_self hε_pos.le h1.le))).trans hballW, ?_⟩
  intro a b ha hb P y hy
  apply hballW
  rw [Metric.mem_ball, dist_eq_norm] at ha hb ⊢
  obtain ⟨_, htr⟩ := flrw_chain_trapping p hp P
  obtain ⟨hb_le_y, hy_le_a, hcoord⟩ := htr y hy
  have hb0_ge : x 0 - 1 ≤ b 0 := by
    have h1 := PiLp.norm_apply_le (b - x) 0
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
    linarith [(abs_le.mp h1).1, hb, hδ_le_half]
  have hKb_le : 1 + (Real.rpow (sigmaCollar 1 (b 0)) p)⁻¹ ≤ K_x := by
    have h1 : 0 < Real.rpow (sigmaCollar 1 (x 0 - 1)) p :=
      Real.rpow_pos_of_pos (sigmaCollar_pos zero_lt_one (x 0 - 1)) p
    exact add_le_add_right
      (inv_anti₀ h1
        (Real.rpow_le_rpow (sigmaCollar_pos zero_lt_one (x 0 - 1)).le
          (monotone_sigmaCollar_one hb0_ge) hp.1.le)) 1
  have hab0 : a 0 - b 0 < 2 * δ := by
    have ha0 := (abs_le.mp (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a - x) 0)).2
    have hb0 := (abs_le.mp (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (b - x) 0)).1
    linarith [ha, hb]
  have h4Kδ_pos : 0 < 4 * K_x * δ := by positivity
  have h2Kδ_pos : 0 < 2 * K_x * δ := by positivity
  have hcoord_bd : ∀ μ : Fin 4, |y μ - a μ| ≤ 2 * K_x * δ := by
    intro μ
    calc |y μ - a μ|
        ≤ (1 + (Real.rpow (sigmaCollar 1 (b 0)) p)⁻¹) * (a 0 - y 0) := hcoord μ
      _ ≤ K_x * (a 0 - b 0) :=
          mul_le_mul hKb_le (by linarith [hb_le_y]) (sub_nonneg.mpr hy_le_a) hKx_pos.le
      _ ≤ 2 * K_x * δ := by nlinarith [hab0, hKx_pos]
  have hya_sq : ‖y - a‖ ^ 2 ≤ (4 * K_x * δ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ μ : Fin 4, ‖(y - a) μ‖ ^ 2 ≤ (2 * K_x * δ) ^ 2 := fun μ => by
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_pos h2Kδ_pos]
      exact hcoord_bd μ
    calc ∑ μ : Fin 4, ‖(y - a) μ‖ ^ 2
        ≤ ∑ _μ : Fin 4, (2 * K_x * δ) ^ 2 := Finset.sum_le_sum fun μ _ => hterm μ
      _ = (4 * K_x * δ) ^ 2 := by simp; ring
  have hya : ‖y - a‖ ≤ 4 * K_x * δ := by
    have h1 := Real.sqrt_le_sqrt hya_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq h4Kδ_pos.le] at h1
  have hmul_ε : δ * (10 * K_x + 4) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 10 * K_x + 4)).mp hδ_le_ε
  calc ‖y - x‖
      ≤ ‖y - a‖ + ‖a - x‖ := norm_sub_le_norm_sub_add_norm_sub y a x
    _ < 4 * K_x * δ + δ := add_lt_add_of_le_of_lt hya ha
    _ < ε := by nlinarith [hmul_ε, hKx_pos, hδ_pos]

private lemma flrw_globallyHyperbolic (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    IsGloballyHyperbolicSpacetime4 (flrwDiagData p).metric (flrwDiagData p).timeOrient where
  strongly_causal := flrw_stronglyCausal p hp
  compact_diamonds a b := by
    let g := (flrwDiagData p).metric
    let T := (flrwDiagData p).timeOrient
    let D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : Vec4 → Type _) :=
      g.toPseudoRiemannianMetric.adjusted AtlasConnection.chosenFlat
    have hcompat : g.toPseudoRiemannianMetric.Compatible D :=
      g.toPseudoRiemannianMetric.adjusted_compatible AtlasConnection.chosenFlat
    have htor : D.torsion = 0 :=
      g.toPseudoRiemannianMetric.adjusted_torsion_free AtlasConnection.chosenFlat
        AtlasConnection.chosenFlat_torsion
    have hreg : ∀ U : Set Vec4, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U :=
      g.toPseudoRiemannianMetric.compatible_torsionFree_smooth D hcompat htor
    by_cases hord : b 0 ≤ a 0
    · let K_b : ℝ := 1 + (Real.rpow (sigmaCollar 1 (b 0)) p)⁻¹
      have hKb_pos : 0 < K_b := by
        have h1 : 0 < Real.rpow (sigmaCollar 1 (b 0)) p :=
          Real.rpow_pos_of_pos (sigmaCollar_pos zero_lt_one (b 0)) p
        change 0 < 1 + (Real.rpow (sigmaCollar 1 (b 0)) p)⁻¹
        linarith [inv_pos.mpr h1]
      let R_box : ℝ := ‖a‖ + 4 * K_b * (a 0 - b 0) + 1
      let K_M : Set Vec4 :=
        {y : Vec4 | b 0 ≤ y 0 ∧ y 0 ≤ a 0 ∧
          ∀ μ : Fin 4, |y μ - a μ| ≤ K_b * (a 0 - b 0)}
      have hKM_closed : IsClosed K_M := by
        have c0 : Continuous fun y : Vec4 => y 0 :=
          (EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ).continuous
        have h2 : IsClosed {y : Vec4 | ∀ μ : Fin 4, |y μ - a μ| ≤ K_b * (a 0 - b 0)} := by
          have heq : {y : Vec4 | ∀ μ : Fin 4, |y μ - a μ| ≤ K_b * (a 0 - b 0)} =
              ⋂ μ : Fin 4, {y : Vec4 | |y μ - a μ| ≤ K_b * (a 0 - b 0)} := by
            ext y; simp
          rw [heq]
          refine isClosed_iInter fun μ => ?_
          exact isClosed_le
            (((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).continuous.sub continuous_const).abs)
            continuous_const
        exact (isClosed_le continuous_const c0).inter
          ((isClosed_le c0 continuous_const).inter h2)
      have hKM_bdd : Bornology.IsBounded K_M := by
        rw [Metric.isBounded_iff_subset_closedBall (0 : Vec4)]
        refine ⟨R_box, fun y hy => ?_⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        have hK_nn : 0 ≤ K_b * (a 0 - b 0) :=
          mul_nonneg hKb_pos.le (sub_nonneg.mpr hord)
        have hya_sq : ‖y - a‖ ^ 2 ≤ (2 * (K_b * (a 0 - b 0))) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ μ : Fin 4, ‖(y - a) μ‖ ^ 2
              ≤ ∑ _μ : Fin 4, (K_b * (a 0 - b 0)) ^ 2 := by
                refine Finset.sum_le_sum fun μ _ => ?_
                rw [PiLp.sub_apply, Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_nonneg hK_nn]
                exact hy.2.2 μ
            _ = (2 * (K_b * (a 0 - b 0))) ^ 2 := by simp; ring
        have hya : ‖y - a‖ ≤ 2 * (K_b * (a 0 - b 0)) := by
          have h1 := Real.sqrt_le_sqrt hya_sq
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
        have htri : ‖y‖ ≤ ‖y - a‖ + ‖a‖ := by
          have heq : y = (y - a) + a := by abel
          conv_lhs => rw [heq]
          exact norm_add_le _ _
        dsimp [R_box]
        linarith
      have hKM_comp : IsCompact K_M := Metric.isCompact_of_isClosed_isBounded hKM_closed hKM_bdd
      obtain ⟨V, hV_comp, hV_real, hV_dom⟩ :=
        GeodesicExponential.exists_compact_weight_graph (flrw_stronglyCausal p hp)
          hreg hcompat htor hKM_comp
      let C_rel : Set (Vec4 × Vec4) := (fun e : Vec4 × Vec4 × ℝ => (e.1, e.2.1)) '' V
      have hC_closed : IsClosed C_rel :=
        (hV_comp.image (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).isClosed
      have hdiamond_eq : T.causalDiamond a b =
          {x ∈ K_M | (a, x) ∈ C_rel ∧ (x, b) ∈ C_rel} := by
        ext x
        constructor
        · rintro ⟨hax, hxb⟩
          obtain ⟨P₁⟩ := T.causalWithin_iff_nonempty_chain.mp (T.causalWithin_univ_iff.mpr hax)
          obtain ⟨P₂⟩ := T.causalWithin_iff_nonempty_chain.mp (T.causalWithin_univ_iff.mpr hxb)
          obtain ⟨hx_le_a, hP₁_img⟩ := flrw_chain_trapping p hp P₁
          obtain ⟨hb_le_x, hP₂_img⟩ := flrw_chain_trapping p hp P₂
          have hK_mono_xb :
              1 + (Real.rpow (sigmaCollar 1 (x 0)) p)⁻¹ ≤ K_b := by
            have h1 : 0 < Real.rpow (sigmaCollar 1 (b 0)) p :=
              Real.rpow_pos_of_pos (sigmaCollar_pos zero_lt_one (b 0)) p
            exact add_le_add_right
              (inv_anti₀ h1
                (Real.rpow_le_rpow (sigmaCollar_pos zero_lt_one (b 0)).le
                  (monotone_sigmaCollar_one hb_le_x) hp.1.le))
              1
          have hx_coord := (hP₁_img x P₁.finish_mem).2.2
          have hx_KM : x ∈ K_M := ⟨hb_le_x, hx_le_a, fun μ =>
            (hx_coord μ).trans
              (mul_le_mul hK_mono_xb (by linarith [hb_le_x]) (sub_nonneg.mpr hx_le_a)
                hKb_pos.le)⟩
          have hP₁_sub : P₁.image ⊆ K_M := fun y hy => by
            obtain ⟨hx_le_y, hy_le_a, hy_c⟩ := hP₁_img y hy
            exact ⟨hb_le_x.trans hx_le_y, hy_le_a, fun μ =>
              (hy_c μ).trans
                (mul_le_mul hK_mono_xb (by linarith [hb_le_x, hx_le_y])
                  (sub_nonneg.mpr hy_le_a) hKb_pos.le)⟩
          have hP₂_sub : P₂.image ⊆ K_M := fun y hy => by
            obtain ⟨hb_le_y, hy_le_x, hy_c⟩ := hP₂_img y hy
            refine ⟨hb_le_y, hy_le_x.trans hx_le_a, fun μ => ?_⟩
            calc |y μ - a μ|
                ≤ |y μ - x μ| + |x μ - a μ| := abs_sub_le _ _ _
              _ ≤ K_b * (x 0 - y 0) + K_b * (a 0 - x 0) :=
                  add_le_add (hy_c μ)
                    ((hx_coord μ).trans
                      (mul_le_mul_of_nonneg_right hK_mono_xb (sub_nonneg.mpr hx_le_a)))
              _ ≤ K_b * (a 0 - b 0) := by
                  nlinarith [hb_le_y, hKb_pos]
          obtain ⟨w₁, hw₁, _⟩ := hV_dom P₁ hP₁_sub
          obtain ⟨w₂, hw₂, _⟩ := hV_dom P₂ hP₂_sub
          exact ⟨hx_KM, ⟨(a, x, w₁), hw₁, rfl⟩, ⟨(x, b, w₂), hw₂, rfl⟩⟩
        · rintro ⟨_, ⟨e₁, he₁, heq₁⟩, ⟨e₂, he₂, heq₂⟩⟩
          obtain ⟨P₁, _, _⟩ := hV_real e₁ he₁
          obtain ⟨P₂, _, _⟩ := hV_real e₂ he₂
          have h1 : T.Causal e₁.1 e₁.2.1 := T.causalWithin_univ_iff.mp P₁.causalWithin
          have h2 : T.Causal e₂.1 e₂.2.1 := T.causalWithin_univ_iff.mp P₂.causalWithin
          rcases Prod.mk.inj heq₁ with ⟨he₁_1, he₁_2⟩
          rcases Prod.mk.inj heq₂ with ⟨he₂_1, he₂_2⟩
          rw [he₁_1, he₁_2] at h1
          rw [he₂_1, he₂_2] at h2
          exact ⟨h1, h2⟩
      rw [hdiamond_eq]
      refine hKM_comp.inter_right ?_
      exact (hC_closed.preimage (continuous_const.prodMk continuous_id)).inter
        (hC_closed.preimage (continuous_id.prodMk continuous_const))
    · have hempty : T.causalDiamond a b = ∅ := by
        ext x
        simp only [mem_empty_iff_false, iff_false]
        rintro ⟨hax, hxb⟩
        obtain ⟨P₁⟩ := T.causalWithin_iff_nonempty_chain.mp (T.causalWithin_univ_iff.mpr hax)
        obtain ⟨P₂⟩ := T.causalWithin_iff_nonempty_chain.mp (T.causalWithin_univ_iff.mpr hxb)
        obtain ⟨hx_le_a, _⟩ := flrw_chain_trapping p hp P₁
        obtain ⟨hb_le_x, _⟩ := flrw_chain_trapping p hp P₂
        exact hord (hb_le_x.trans hx_le_a)
      rw [hempty]
      exact isCompact_empty

private lemma flrw_integrableOn_inv_rpow {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) {T_loc : ℝ}
    (hT : 0 < T_loc) :
    IntegrableOn (fun τ : ℝ => (Real.rpow τ p)⁻¹) (Set.Ioo 0 T_loc) volume := by
  have hint : IntervalIntegrable (fun τ : ℝ => Real.rpow τ (-p)) volume 0 T_loc :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith [hp.2])
  have hint_ioo : IntegrableOn (fun τ : ℝ => Real.rpow τ (-p)) (Set.Ioo 0 T_loc) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp hint
  refine hint_ioo.congr_fun (fun τ hτ => ?_) measurableSet_Ioo
  change τ ^ (-p) = (τ ^ p)⁻¹
  exact Real.rpow_neg hτ.1.le p

/-- `SubBallisticContractingCollar4` realization of power-law flat FLRW on `(0, 1) × ℝ³`. -/
private def flrwContractingCollar4 (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    SubBallisticContractingCollar4 (flrwDiagData p).metric (flrwDiagData p).timeOrient where
  chart := (flrwDiagData p).chart
  chart_mem := (flrwDiagData p).chart_mem
  T₀ := 1
  hT₀_pos := zero_lt_one
  U_sp := Set.univ
  hU_open := isOpen_univ
  htarget := rfl
  N_lapse _ _ := 1
  h_sp τ _ := Matrix.diagonal (fun _ : Fin 3 => (Real.rpow τ p) ^ 2)
  a_min τ := Real.rpow τ p
  ω_area τ := (Real.rpow τ p) ^ 2
  hN_smooth := contDiffOn_const
  hh_smooth i j := by
    by_cases hij : i = j
    · subst hij
      intro y hy
      have hy0_pos : 0 < y 0 := hy.1.1
      have hc0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 0) y :=
        (EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ).contDiff.contDiffAt
      have hlog0 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => Real.log (z 0)) y :=
        (Real.contDiffAt_log.mpr hy0_pos.ne').comp (f := fun z : Vec4 => z 0) y hc0
      have hlog : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => 2 * (p * Real.log (z 0))) y :=
        contDiffAt_const.mul (contDiffAt_const.mul hlog0)
      have hev : (fun z : Vec4 => Matrix.diagonal (fun _ : Fin 3 => (Real.rpow (z 0) p) ^ 2) i i) =ᶠ[
          𝓝 y] fun z : Vec4 => Real.exp (2 * (p * Real.log (z 0))) := by
        filter_upwards [(isOpen_lt continuous_const
          (EuclideanSpace.proj 0 : Vec4 →L[ℝ] ℝ).continuous).mem_nhds hy0_pos] with z hz
        have hz' : 0 < z 0 := hz
        rw [Matrix.diagonal_apply_eq, exp_two_mul_log_eq_rpow_sq hz' p]
      exact (hlog.exp.congr_of_eventuallyEq hev).contDiffWithinAt
    · have heq : (fun y : Vec4 =>
          Matrix.diagonal (fun _ : Fin 3 => (Real.rpow (y 0) p) ^ 2) i j) = fun _ => 0 := by
        ext y; simp [Matrix.diagonal_apply_ne _ hij]
      rw [heq]; exact contDiffOn_const
  hN_pos _ _ _ _ := zero_lt_one
  hh_symm _ _ _ _ i j := by
    by_cases hij : i = j
    · subst hij; rfl
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  hmetric y hy := by
    refine ⟨?_, fun i => ?_, fun i j => ?_⟩
    · have h00 := (flrwDiagData p).chart_metric_eval hy 0 0
      simpa [flrwDiagData, lorSign4] using h00
    · have h0i := (flrwDiagData p).chart_metric_eval hy 0 i.succ
      simpa [(Fin.succ_ne_zero i).symm] using h0i
    · have hij := (flrwDiagData p).chart_metric_eval hy i.succ j.succ
      by_cases h_eq : i = j
      · subst h_eq
        simpa [flrwDiagData, lorSign4, Fin.succ_ne_zero,
          exp_two_mul_log_eq_rpow_sq hy.1.1 p] using hij
      · have hne : i.succ ≠ j.succ := fun h => h_eq (Fin.succ_inj.mp h)
        simpa [hne, Matrix.diagonal_apply_ne _ h_eq] using hij
  hfuture_crushing y hy := (flrwDiagData p).chart_time_orient hy
  ha_cont := continuousOn_id.rpow_const fun _ _ => Or.inr hp.1.le
  ha_pos _ hτ := Real.rpow_pos_of_pos hτ.1 p
  ha_bdd := ⟨1, zero_lt_one, fun _ hτ => Real.rpow_le_one hτ.1.le hτ.2.le hp.1.le⟩
  ha_particle_horizon := flrw_integrableOn_inv_rpow hp zero_lt_one
  hω_cont := (continuousOn_id.rpow_const fun _ _ => Or.inr hp.1.le).pow 2
  hω_nonneg _ _ := sq_nonneg _
  hω_zero := by
    have hcont : ContinuousAt (fun τ : ℝ => (τ ^ p) ^ 2) 0 :=
      (Real.continuousAt_rpow_const 0 p (Or.inr hp.1.le)).pow 2
    have h0 : ((0 : ℝ) ^ p) ^ 2 = 0 := by
      rw [Real.zero_rpow hp.1.ne', zero_pow (by norm_num)]
    have ht : Tendsto (fun τ : ℝ => (τ ^ p) ^ 2) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (((0 : ℝ) ^ p) ^ 2)) :=
      hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [h0] at ht
  hlocal_bounds x_star _ := by
    refine ⟨1, 1, 1, 1, 1, 1, fun _ => 0, zero_lt_one, ⟨zero_lt_one, le_rfl⟩,
      zero_lt_one, le_rfl, zero_lt_one, le_rfl, Set.subset_univ _,
      continuousOn_const, fun _ _ => le_rfl, ?_, fun τ hτ x _ => ?_⟩
    · simpa [div_eq_mul_inv] using flrw_integrableOn_inv_rpow hp zero_lt_one
    · have hrp_le1 : Real.rpow τ p ≤ 1 := Real.rpow_le_one hτ.1.le hτ.2.le hp.1.le
      have hrp_nn : 0 ≤ Real.rpow τ p := Real.rpow_nonneg hτ.1.le p
      refine ⟨le_rfl, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
      · intro ξ
        rw [PiLp.norm_sq_eq_of_L2]
        simp [Fin.sum_univ_three, sq_abs]
        ring_nf
        exact le_rfl
      · intro i
        simp only [Matrix.diagonal_apply_eq]
        nlinarith [hrp_le1, hrp_nn]
      · rw [Matrix.det_diagonal]
        simp only [Fin.prod_univ_three]
        ring_nf
        exact le_rfl
      · intro k
        simp
      · intro k ξ
        simp

/-- **Part 4a — Power-Law Spatially Flat FLRW Satisfiability Witness for Every `p ∈ (0, 1)`**:
Realizes `IsGloballyHyperbolicSpacetime4` and `IsGlobalSubBallisticContractingSpacetime4` on
`(0, 1) × ℝ³` with `N_lapse = 1`, `h_sp = diag(τ^{2p}, τ^{2p}, τ^{2p})`, `a_min = τ^p`, and
`ω_area = τ^{2p}`. -/
public theorem exists_powerLaw_flrw_contracting_witness :
    ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (M : Type) (tsM : TopologicalSpace M),
        letI : TopologicalSpace M := tsM
        ∃ (_ : T2Space M) (csM : ChartedSpace Vec4 M),
          letI : ChartedSpace Vec4 M := csM
          ∃ (_ : IsManifold 𝓘(ℝ, Vec4) ∞ M)
            (g : LorentzianMetric 𝓘(ℝ, Vec4) M) (T : TimeOrientation g)
            (C : SubBallisticContractingCollar4 g T),
            IsGloballyHyperbolicSpacetime4 g T ∧
            IsGlobalSubBallisticContractingSpacetime4 C ∧
            C.T₀ = 1 ∧
            (∀ τ ∈ Set.Ioo (0 : ℝ) 1, ∀ x : Vec3,
              C.N_lapse τ x = 1 ∧
              C.h_sp τ x = Matrix.diagonal (fun _ : Fin 3 => (Real.rpow τ p) ^ 2) ∧
              C.a_min τ = Real.rpow τ p ∧
              C.ω_area τ = (Real.rpow τ p) ^ 2) := by
  intro p hp
  let C := flrwContractingCollar4 p hp
  have hglob : IsGlobalSubBallisticContractingSpacetime4 C :=
    { hsource_univ := rfl
      hU_univ := rfl
      hglobal_drift := by
        refine ⟨1, 1, zero_lt_one, zero_lt_one, fun τ hτ x ξ => ⟨le_rfl, ?_⟩⟩
        have h1p : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
        have hdiv : (Real.rpow τ p) ^ 2 / (1 + ‖x‖ ^ 2) ≤ (Real.rpow τ p) ^ 2 :=
          div_le_self (sq_nonneg _) h1p
        have hsum : (∑ i : Fin 3, ∑ j : Fin 3, C.h_sp τ x i j * ξ i * ξ j) =
            (Real.rpow τ p) ^ 2 * ‖ξ‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          dsimp [C, flrwContractingCollar4]
          simp [Fin.sum_univ_three, sq_abs]
          ring
        rw [hsum, one_mul]
        exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _) }
  exact ⟨Vec4, inferInstance, inferInstance, inferInstance, inferInstance,
    (flrwDiagData p).metric, (flrwDiagData p).timeOrient, C,
    flrw_globallyHyperbolic p hp, hglob, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩

end PowerLawFLRWWitness

end TruthMines.Results.MultiSectorBlackHoleInextendibility
