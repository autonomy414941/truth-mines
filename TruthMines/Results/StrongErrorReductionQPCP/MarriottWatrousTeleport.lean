module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import TruthMines.Results.StrongErrorReductionQPCP.EmpiricalConcentration
public import TruthMines.Results.StrongErrorReductionQPCP.Statement

/-!
# Algebraic Marriott–Watrous Alternating-Projection Filter and Quantitative Strong Error Reduction

Proves two self-contained pillars connecting `EmpiricalConcentration.lean` to the compiled
non-adaptive verifier:

1. **Exact `m`-Step Alternating Two-Projector Binomial Identity (`marriottWatrous_filter_trace`)**:
   For any orthogonal projectors `P₀, P₁` with `P₀ = |a₀⟩⟨a₀| ⊗ I_ι` and effective PSD operator
   `M_eff = V₀ᴴ P₁ V₀` (`0 ≼ M_eff ≼ 1`), `m` alternating deferred-measurement projections
   (`P₁ / (1 - P₁)` at even steps, `P₀ / (1 - P₀)` at odd steps) produce a `Bin(m, μ_i)`
   distribution on the number of non-transition steps `stayCount m rec` in each eigenspace `μ_i` of
   `M_eff`, proved purely algebraically without trigonometry or boundary-case divisions.
2. **End-to-End Quantitative Completeness, Maximally-Mixed Separation, and Soundness Bounds**:
   Combining `marriottWatrous_filter_trace` with `binomial_lower_tail_exp`,
   `binomial_upper_tail_exp`, `expected_empirical_eigenvector_l2_sq_le`,
   `opNormLe_expected_empirical_pow`, and `prob_mul_one_sub_pow_le` establishes the exact
   completeness (`≥ 1 - ε_c`), maximally-mixed acceptance (`≥ (1 - ε_c) / 2^M`), soundness
   (`≤ ε_s`), and simultaneous query bound (`1024 · 2^q` and `2048 · 4^q`) for the compiled
   parameter schedule.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.StrongErrorReductionQPCP

open scoped BigOperators Matrix Kronecker ComplexOrder
open TruthMines.Core.InformationTheory.Quantum

/-! ## 1. Pure Linear-Algebraic `m`-Step Alternating Two-Projector Binomial Theorem -/

section AlternatingProjectors

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- Binary measurement branch `Π` (`b = true`) or `1 - Π` (`b = false`). -/
def projBranch (P_op : Matrix H H ℂ) (b : Bool) : Matrix H H ℂ :=
  if b then P_op else 1 - P_op

/-- Alternating projector at step `s`: `P₁` branch when `s % 2 = 0`, `P₀` branch when `s % 2 = 1`. -/
def mwStepProj (P₀ P₁ : Matrix H H ℂ) (s : ℕ) (b : Bool) : Matrix H H ℂ :=
  if s % 2 = 0 then projBranch P₁ b else projBranch P₀ b

/-- Product of `m` alternating projector branches along outcome record `rec : Fin m → Bool`. -/
def mwStepsOp (P₀ P₁ : Matrix H H ℂ) : ∀ (m : ℕ), (Fin m → Bool) → Matrix H H ℂ
  | 0, _ => 1
  | m + 1, rec =>
      mwStepProj P₀ P₁ m (rec (Fin.last m)) * mwStepsOp P₀ P₁ m (fun i => rec i.castSucc)

/-- Previous outcome bit before step `m` (`true` at `m = 0`, `rec (Fin.last m')` at `m = m' + 1`). -/
def mwLastBit : ∀ (m : ℕ), (Fin m → Bool) → Bool
  | 0, _ => true
  | m + 1, rec => rec (Fin.last m)

/-- Number of non-transition ("stay") steps across `m` alternating measurements, starting from
reference bit `true` at `s = 0`. -/
def stayCount : ∀ (m : ℕ), (Fin m → Bool) → ℕ
  | 0, _ => 0
  | m + 1, rec =>
      let prev := mwLastBit m (fun i => rec i.castSucc)
      stayCount m (fun i => rec i.castSucc) + if rec (Fin.last m) == prev then 1 else 0

/-- Basis frame vector in `span {v, P₁ *ᵥ v}` at parity `evenPos = decide (m % 2 = 0)` and last
outcome bit `b : Bool`. -/
def mwFrameVec (P₁ : Matrix H H ℂ) (v : H → ℂ) (μ : ℝ) (evenPos b : Bool) : H → ℂ :=
  if evenPos then
    if b then v else P₁ *ᵥ v - (μ : ℂ) • v
  else
    if b then P₁ *ᵥ v else v - P₁ *ᵥ v

/-- Squared-norm weight factor of `mwFrameVec P₁ v μ evenPos b` relative to `l2Norm v ^ 2`. -/
def mwFrameWeight (μ : ℝ) (evenPos b : Bool) : ℝ :=
  if evenPos then
    if b then 1 else μ * (1 - μ)
  else
    if b then μ else 1 - μ

omit [DecidableEq H] in
lemma dotProduct_mwFrameVec_orth {P₀ P₁ : Matrix H H ℂ}
    (hP₀_herm : P₀.IsHermitian) (hP₁_herm : P₁.IsHermitian) (hP₁_idem : P₁ * P₁ = P₁)
    {v₁ v₂ : H → ℂ} {μ₁ μ₂ : ℝ}
    (hv₁ : P₀ *ᵥ v₁ = v₁) (hv₂ : P₀ *ᵥ v₂ = v₂)
    (hμ₁ : (P₀ * P₁) *ᵥ v₁ = (μ₁ : ℂ) • v₁) (hμ₂ : (P₀ * P₁) *ᵥ v₂ = (μ₂ : ℂ) • v₂)
    (horth : star v₁ ⬝ᵥ v₂ = 0)
    (e₁ b₁ e₂ b₂ : Bool) :
    star (mwFrameVec P₁ v₁ μ₁ e₁ b₁) ⬝ᵥ mwFrameVec P₁ v₂ μ₂ e₂ b₂ = 0 := by
  have h12 : star v₁ ⬝ᵥ (P₁ *ᵥ v₂) = 0 := by
    calc star v₁ ⬝ᵥ (P₁ *ᵥ v₂)
        = star (P₀ *ᵥ v₁) ⬝ᵥ (P₁ *ᵥ v₂) := by rw [hv₁]
      _ = star v₁ ⬝ᵥ ((P₀ᴴ * P₁) *ᵥ v₂) := by
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
              ← Matrix.dotProduct_mulVec]
      _ = star v₁ ⬝ᵥ ((P₀ * P₁) *ᵥ v₂) := by rw [hP₀_herm.eq]
      _ = ((μ₂ : ℝ) : ℂ) * (star v₁ ⬝ᵥ v₂) := by rw [hμ₂, dotProduct_smul, smul_eq_mul]
      _ = 0 := by rw [horth, mul_zero]
  have h21 : star (P₁ *ᵥ v₁) ⬝ᵥ v₂ = 0 := by
    have h21' : star v₂ ⬝ᵥ (P₁ *ᵥ v₁) = 0 := by
      have horth' : star v₂ ⬝ᵥ v₁ = 0 := by
        have hc : star (star v₁ ⬝ᵥ v₂) = star v₂ ⬝ᵥ v₁ := by
          simp [dotProduct, star_sum, mul_comm]
        rw [← hc, horth, star_zero]
      calc star v₂ ⬝ᵥ (P₁ *ᵥ v₁)
          = star (P₀ *ᵥ v₂) ⬝ᵥ (P₁ *ᵥ v₁) := by rw [hv₂]
        _ = star v₂ ⬝ᵥ ((P₀ᴴ * P₁) *ᵥ v₁) := by
              rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
                ← Matrix.dotProduct_mulVec]
        _ = star v₂ ⬝ᵥ ((P₀ * P₁) *ᵥ v₁) := by rw [hP₀_herm.eq]
        _ = ((μ₁ : ℝ) : ℂ) * (star v₂ ⬝ᵥ v₁) := by rw [hμ₁, dotProduct_smul, smul_eq_mul]
        _ = 0 := by rw [horth', mul_zero]
    have hc : star (star v₂ ⬝ᵥ (P₁ *ᵥ v₁)) = star (P₁ *ᵥ v₁) ⬝ᵥ v₂ := by
      simp [dotProduct, star_sum, mul_comm]
    rw [← hc, h21', star_zero]
  have h22 : star (P₁ *ᵥ v₁) ⬝ᵥ (P₁ *ᵥ v₂) = 0 := by
    calc star (P₁ *ᵥ v₁) ⬝ᵥ (P₁ *ᵥ v₂)
        = star v₁ ⬝ᵥ ((P₁ᴴ * P₁) *ᵥ v₂) := by
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
              ← Matrix.dotProduct_mulVec]
      _ = star v₁ ⬝ᵥ (P₁ *ᵥ v₂) := by rw [hP₁_herm.eq, hP₁_idem]
      _ = 0 := h12
  cases e₁ <;> cases b₁ <;> cases e₂ <;> cases b₂ <;>
    simp [mwFrameVec, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, horth, h12, h21, h22]

omit [DecidableEq H] in
lemma l2Norm_sq_mwFrameVec {P₀ P₁ : Matrix H H ℂ}
    (hP₀_herm : P₀.IsHermitian) (hP₁_herm : P₁.IsHermitian) (hP₁_idem : P₁ * P₁ = P₁)
    {v : H → ℂ} {μ : ℝ}
    (hv : P₀ *ᵥ v = v) (hμ : (P₀ * P₁) *ᵥ v = (μ : ℂ) • v)
    (evenPos b : Bool) :
    l2Norm (mwFrameVec P₁ v μ evenPos b) ^ 2 = mwFrameWeight μ evenPos b * l2Norm v ^ 2 := by
  have hv_dot : star v ⬝ᵥ v = ((l2Norm v ^ 2 : ℝ) : ℂ) := dotProduct_self_eq_l2Norm_sq v
  have h12 : star v ⬝ᵥ (P₁ *ᵥ v) = ((μ : ℝ) : ℂ) * ((l2Norm v ^ 2 : ℝ) : ℂ) := by
    calc star v ⬝ᵥ (P₁ *ᵥ v)
        = star (P₀ *ᵥ v) ⬝ᵥ (P₁ *ᵥ v) := by rw [hv]
      _ = star v ⬝ᵥ ((P₀ᴴ * P₁) *ᵥ v) := by
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
              ← Matrix.dotProduct_mulVec]
      _ = star v ⬝ᵥ ((P₀ * P₁) *ᵥ v) := by rw [hP₀_herm.eq]
      _ = ((μ : ℝ) : ℂ) * ((l2Norm v ^ 2 : ℝ) : ℂ) := by
            rw [hμ, dotProduct_smul, smul_eq_mul, hv_dot]
  have h21 : star (P₁ *ᵥ v) ⬝ᵥ v = ((μ : ℝ) : ℂ) * ((l2Norm v ^ 2 : ℝ) : ℂ) := by
    have hc : star (star v ⬝ᵥ (P₁ *ᵥ v)) = star (P₁ *ᵥ v) ⬝ᵥ v := by
      simp [dotProduct, star_sum, mul_comm]
    rw [← hc, h12]
    simp [Complex.conj_ofReal]
  have h22 : star (P₁ *ᵥ v) ⬝ᵥ (P₁ *ᵥ v) = ((μ : ℝ) : ℂ) * ((l2Norm v ^ 2 : ℝ) : ℂ) := by
    calc star (P₁ *ᵥ v) ⬝ᵥ (P₁ *ᵥ v)
        = star v ⬝ᵥ ((P₁ᴴ * P₁) *ᵥ v) := by
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
              ← Matrix.dotProduct_mulVec]
      _ = star v ⬝ᵥ (P₁ *ᵥ v) := by rw [hP₁_herm.eq, hP₁_idem]
      _ = ((μ : ℝ) : ℂ) * ((l2Norm v ^ 2 : ℝ) : ℂ) := h12
  suffices hC : ((l2Norm (mwFrameVec P₁ v μ evenPos b) ^ 2 : ℝ) : ℂ) =
      (((mwFrameWeight μ evenPos b * l2Norm v ^ 2 : ℝ)) : ℂ) from Complex.ofReal_injective hC
  rw [← dotProduct_self_eq_l2Norm_sq]
  cases evenPos <;> cases b
  · dsimp [mwFrameVec, mwFrameWeight]
    simp only [star_sub, sub_dotProduct, dotProduct_sub, hv_dot, h12, h21, h22]
    push_cast; ring
  · dsimp [mwFrameVec, mwFrameWeight]
    rw [h22]; push_cast; ring
  · dsimp [mwFrameVec, mwFrameWeight]
    simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, hv_dot, h12, h21, h22, Complex.real_smul, star_trivial]
    push_cast; ring
  · dsimp [mwFrameVec, mwFrameWeight]
    rw [hv_dot]; push_cast; ring

lemma stayCount_le : ∀ (m : ℕ) (r : Fin m → Bool), stayCount m r ≤ m
  | 0, _ => by simp [stayCount]
  | k + 1, r => by
      unfold stayCount
      dsimp only
      have := stayCount_le k (fun i => r i.castSucc)
      split_ifs <;> omega

/-- Exact scalar amplitude `c` and frame representation of `mwStepsOp P₀ P₁ m rec *ᵥ v`. -/
theorem mwStepsOp_mulVec_eq_smul_frame {P₀ P₁ : Matrix H H ℂ}
    (hP₀_idem : P₀ * P₀ = P₀) (hP₁_idem : P₁ * P₁ = P₁)
    {v : H → ℂ} {μ : ℝ}
    (hv : P₀ *ᵥ v = v) (hμ : (P₀ * P₁) *ᵥ v = (μ : ℂ) • v) :
    ∀ (m : ℕ) (rec : Fin m → Bool),
      ∃ c : ℝ,
        mwStepsOp P₀ P₁ m rec *ᵥ v =
          (c : ℂ) • mwFrameVec P₁ v μ (decide (m % 2 = 0)) (mwLastBit m rec) ∧
        c ^ 2 * mwFrameWeight μ (decide (m % 2 = 0)) (mwLastBit m rec) =
          μ ^ (stayCount m rec) * (1 - μ) ^ (m - stayCount m rec)
  | 0, rec => ⟨1, by simp [mwStepsOp, mwFrameVec, mwLastBit],
      by simp [mwFrameWeight, mwLastBit, stayCount]⟩
  | m + 1, rec => by
      obtain ⟨c, hc_vec, hc_wt⟩ :=
        mwStepsOp_mulVec_eq_smul_frame hP₀_idem hP₁_idem hv hμ m (fun i => rec i.castSucc)
      have hsc_le : stayCount m (fun i => rec i.castSucc) ≤ m :=
        stayCount_le m (fun i => rec i.castSucc)
      have hP₁_idem_v : P₁ *ᵥ (P₁ *ᵥ v) = P₁ *ᵥ v := by
        rw [Matrix.mulVec_mulVec, hP₁_idem]
      have hP₀_P₁_v : P₀ *ᵥ (P₁ *ᵥ v) = (μ : ℂ) • v := by
        rw [Matrix.mulVec_mulVec, hμ]
      have hsub_one : ∀ {k : ℕ}, k ≤ m → m + 1 - (k + 1) = m - k := fun _ => by omega
      have hsub_zero : ∀ {k : ℕ}, k ≤ m → m + 1 - k = (m - k) + 1 := fun _ => by omega
      have hstep_lhs : mwStepsOp P₀ P₁ (m + 1) rec *ᵥ v =
          (c : ℂ) • (mwStepProj P₀ P₁ m (rec (Fin.last m)) *ᵥ
            mwFrameVec P₁ v μ (decide (m % 2 = 0)) (mwLastBit m (fun i => rec i.castSucc))) := by
        unfold mwStepsOp
        rw [← Matrix.mulVec_mulVec, hc_vec, Matrix.mulVec_smul]
      have hlast : mwLastBit (m + 1) rec = rec (Fin.last m) := rfl
      have hsc_succ : stayCount (m + 1) rec =
          stayCount m (fun i => rec i.castSucc) +
            if rec (Fin.last m) == mwLastBit m (fun i => rec i.castSucc) then 1 else 0 := rfl
      by_cases hm_even : m % 2 = 0
      · have hm1_odd : ¬ ((m + 1) % 2 = 0) := by omega
        have he0 : decide (m % 2 = 0) = true := decide_eq_true hm_even
        have he1 : decide ((m + 1) % 2 = 0) = false := decide_eq_false hm1_odd
        rw [hstep_lhs, he0, hlast, hsc_succ]
        rw [he0] at hc_wt
        simp only [mwStepProj, hm_even, ↓reduceIte, he1]
        cases hb_prev : mwLastBit m (fun i => rec i.castSucc) <;>
          cases hb_new : rec (Fin.last m)
        · refine ⟨c * (- μ), ?_, ?_⟩
          · dsimp [projBranch, mwFrameVec]
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, hP₁_idem_v,
              Matrix.mulVec_smul]
            ext i; simp [Complex.ofReal_mul, Complex.real_smul]; ring
          · rw [hb_prev] at hc_wt
            dsimp [mwFrameWeight] at hc_wt ⊢
            rw [hsub_one hsc_le, pow_succ]
            calc (c * -μ) ^ 2 * (1 - μ) = (c ^ 2 * (μ * (1 - μ))) * μ := by ring
              _ = _ := by rw [hc_wt]; ring
        · refine ⟨c * (1 - μ), ?_, ?_⟩
          · dsimp [projBranch, mwFrameVec]
            rw [Matrix.mulVec_sub, hP₁_idem_v, Matrix.mulVec_smul]
            ext i; simp [Complex.ofReal_mul, Complex.ofReal_sub, Complex.real_smul]; ring
          · rw [hb_prev] at hc_wt
            dsimp [mwFrameWeight] at hc_wt ⊢
            rw [Nat.add_zero, hsub_zero hsc_le, pow_succ]
            calc (c * (1 - μ)) ^ 2 * μ = (c ^ 2 * (μ * (1 - μ))) * (1 - μ) := by ring
              _ = _ := by rw [hc_wt]; ring
        · refine ⟨c, ?_, ?_⟩
          · dsimp [projBranch, mwFrameVec]
            rw [Matrix.sub_mulVec, Matrix.one_mulVec]
          · rw [hb_prev] at hc_wt
            dsimp [mwFrameWeight] at hc_wt ⊢
            rw [Nat.add_zero, hsub_zero hsc_le, pow_succ]
            calc c ^ 2 * (1 - μ) = (c ^ 2 * 1) * (1 - μ) := by ring
              _ = _ := by rw [hc_wt]; ring
        · refine ⟨c, ?_, ?_⟩
          · dsimp [projBranch, mwFrameVec]
          · rw [hb_prev] at hc_wt
            dsimp [mwFrameWeight] at hc_wt ⊢
            rw [hsub_one hsc_le, pow_succ]
            calc c ^ 2 * μ = (c ^ 2 * 1) * μ := by ring
              _ = _ := by rw [hc_wt]; ring
      · have hm1_even : (m + 1) % 2 = 0 := by omega
        have he0 : decide (m % 2 = 0) = false := decide_eq_false hm_even
        have he1 : decide ((m + 1) % 2 = 0) = true := decide_eq_true hm1_even
        rw [hstep_lhs, he0, hlast, hsc_succ]
        rw [he0] at hc_wt
        simp only [mwStepProj, hm_even, ↓reduceIte, he1]
        cases hb_prev : mwLastBit m (fun i => rec i.castSucc) <;>
          cases hb_new : rec (Fin.last m)
        · refine ⟨-c, ?_, ?_⟩
          · dsimp [projBranch, mwFrameVec]
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, hv, hP₀_P₁_v]
            ext i; simp [Complex.real_smul]; ring
          · rw [hb_prev] at hc_wt
            dsimp [mwFrameWeight] at hc_wt ⊢
            rw [hsub_one hsc_le, pow_succ]
            calc (-c) ^ 2 * (μ * (1 - μ)) = (c ^ 2 * (1 - μ)) * μ := by ring
              _ = _ := by rw [hc_wt]; ring
        · refine ⟨c * (1 - μ), ?_, ?_⟩
          · dsimp [projBranch, mwFrameVec]
            rw [Matrix.mulVec_sub, hv, hP₀_P₁_v]
            ext i; simp [Complex.ofReal_mul, Complex.ofReal_sub, Complex.real_smul]; ring
          · rw [hb_prev] at hc_wt
            dsimp [mwFrameWeight] at hc_wt ⊢
            rw [Nat.add_zero, hsub_zero hsc_le, pow_succ]
            calc (c * (1 - μ)) ^ 2 * 1 = (c ^ 2 * (1 - μ)) * (1 - μ) := by ring
              _ = _ := by rw [hc_wt]; ring
        · refine ⟨c, ?_, ?_⟩
          · dsimp [projBranch, mwFrameVec]
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, hP₀_P₁_v]
            ext i; simp [Complex.real_smul]
          · rw [hb_prev] at hc_wt
            dsimp [mwFrameWeight] at hc_wt ⊢
            rw [Nat.add_zero, hsub_zero hsc_le, pow_succ]
            calc c ^ 2 * (μ * (1 - μ)) = (c ^ 2 * μ) * (1 - μ) := by ring
              _ = _ := by rw [hc_wt]; ring
        · refine ⟨c * μ, ?_, ?_⟩
          · dsimp [projBranch, mwFrameVec]
            rw [hP₀_P₁_v]
            ext i; simp [Complex.ofReal_mul, Complex.real_smul]; ring
          · rw [hb_prev] at hc_wt
            dsimp [mwFrameWeight] at hc_wt ⊢
            rw [hsub_one hsc_le, pow_succ]
            calc (c * μ) ^ 2 * 1 = (c ^ 2 * μ) * μ := by ring
              _ = _ := by rw [hc_wt]; ring

/-- Exact branch squared norm `‖mwStepsOp P₀ P₁ m rec *ᵥ v‖² = μ^k (1 - μ)^{m - k} ‖v‖²`. -/
theorem l2Norm_sq_mwStepsOp_mulVec {P₀ P₁ : Matrix H H ℂ}
    (hP₀_herm : P₀.IsHermitian) (hP₀_idem : P₀ * P₀ = P₀)
    (hP₁_herm : P₁.IsHermitian) (hP₁_idem : P₁ * P₁ = P₁)
    {v : H → ℂ} {μ : ℝ}
    (hv : P₀ *ᵥ v = v) (hμ : (P₀ * P₁) *ᵥ v = (μ : ℂ) • v)
    (m : ℕ) (rec : Fin m → Bool) :
    l2Norm (mwStepsOp P₀ P₁ m rec *ᵥ v) ^ 2 =
      μ ^ (stayCount m rec) * (1 - μ) ^ (m - stayCount m rec) * l2Norm v ^ 2 := by
  obtain ⟨c, hc_vec, hc_wt⟩ :=
    mwStepsOp_mulVec_eq_smul_frame hP₀_idem hP₁_idem hv hμ m rec
  rw [hc_vec, l2Norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    l2Norm_sq_mwFrameVec hP₀_herm hP₁_herm hP₁_idem hv hμ, ← mul_assoc, hc_wt]

/-- Exact orthogonality of `mwStepsOp P₀ P₁ m rec` branches across distinct eigenspaces. -/
theorem dotProduct_mwStepsOp_mulVec_orth {P₀ P₁ : Matrix H H ℂ}
    (hP₀_herm : P₀.IsHermitian) (hP₀_idem : P₀ * P₀ = P₀)
    (hP₁_herm : P₁.IsHermitian) (hP₁_idem : P₁ * P₁ = P₁)
    {v₁ v₂ : H → ℂ} {μ₁ μ₂ : ℝ}
    (hv₁ : P₀ *ᵥ v₁ = v₁) (hv₂ : P₀ *ᵥ v₂ = v₂)
    (hμ₁ : (P₀ * P₁) *ᵥ v₁ = (μ₁ : ℂ) • v₁) (hμ₂ : (P₀ * P₁) *ᵥ v₂ = (μ₂ : ℂ) • v₂)
    (horth : star v₁ ⬝ᵥ v₂ = 0)
    (m : ℕ) (rec : Fin m → Bool) :
    star (mwStepsOp P₀ P₁ m rec *ᵥ v₁) ⬝ᵥ (mwStepsOp P₀ P₁ m rec *ᵥ v₂) = 0 := by
  obtain ⟨c₁, hc₁, _⟩ := mwStepsOp_mulVec_eq_smul_frame hP₀_idem hP₁_idem hv₁ hμ₁ m rec
  obtain ⟨c₂, hc₂, _⟩ := mwStepsOp_mulVec_eq_smul_frame hP₀_idem hP₁_idem hv₂ hμ₂ m rec
  rw [hc₁, hc₂, star_smul, smul_dotProduct, dotProduct_smul,
    dotProduct_mwFrameVec_orth hP₀_herm hP₁_herm hP₁_idem hv₁ hv₂ hμ₁ hμ₂ horth]
  simp
/-- Pascal induction summing any weight `g (stayCount m rec) * μ^k * (1 - μ)^{m - k}` over all
`2^m` outcome records `rec : Fin m → Bool`. -/
theorem sum_stayCount_binomial (m : ℕ) (μ : ℝ) (g : ℕ → ℝ) :
    (∑ rec : Fin m → Bool,
      g (stayCount m rec) * (μ ^ (stayCount m rec) * (1 - μ) ^ (m - stayCount m rec))) =
    ∑ k ∈ Finset.range (m + 1),
      g k * ((Nat.choose m k : ℝ) * μ ^ k * (1 - μ) ^ (m - k)) := by
  induction m generalizing g with
  | zero =>
      have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext rec
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact Fin.elim0 i
      rw [huniq, Finset.sum_singleton]
      simp [stayCount]
  | succ m ih =>
      let e : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun rec => (fun i => rec i.castSucc, rec (Fin.last m))
          left_inv := fun ⟨r, b⟩ => by
            ext i
            · simp [Fin.snoc_castSucc]
            · simp [Fin.snoc_last]
          right_inv := fun rec => by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp [Fin.snoc_last]
            · intro j; simp [Fin.snoc_castSucc] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hpair : ∀ r : Fin m → Bool,
          (∑ b : Bool,
            g (stayCount (m + 1) (e (r, b))) *
              (μ ^ (stayCount (m + 1) (e (r, b))) *
                (1 - μ) ^ (m + 1 - stayCount (m + 1) (e (r, b))))) =
          (g (stayCount m r + 1) * μ) *
            (μ ^ (stayCount m r) * (1 - μ) ^ (m - stayCount m r)) +
          (g (stayCount m r) * (1 - μ)) *
            (μ ^ (stayCount m r) * (1 - μ) ^ (m - stayCount m r)) := by
        intro r
        have hsc_le : stayCount m r ≤ m := by
          clear ih g μ e
          induction m with
          | zero => simp [stayCount]
          | succ k ihk =>
              unfold stayCount
              dsimp only
              have := ihk (fun i => r i.castSucc)
              split_ifs <;> omega
        have he_init : ∀ b : Bool, (fun i : Fin m => e (r, b) i.castSucc) = r := by
          intro b; funext i; dsimp [e]; simp [Fin.snoc_castSucc]
        have he_last : ∀ b : Bool, e (r, b) (Fin.last m) = b := by
          intro b; dsimp [e]; simp [Fin.snoc_last]
        rw [Fintype.sum_bool]
        have hsc_b : ∀ b : Bool, stayCount (m + 1) (e (r, b)) =
            stayCount m r + if b == mwLastBit m r then 1 else 0 := by
          intro b
          change stayCount m (fun i => e (r, b) i.castSucc) +
            (if e (r, b) (Fin.last m) == mwLastBit m (fun i => e (r, b) i.castSucc) then 1 else 0) = _
          rw [he_init b, he_last b]
        simp only [hsc_b]
        cases hprev : mwLastBit m r
        · have h1 : m + 1 - stayCount m r = (m - stayCount m r) + 1 := by omega
          have h2 : m + 1 - (stayCount m r + 1) = m - stayCount m r := by omega
          have htf : (true == false) = false := rfl
          have hff : (false == false) = true := rfl
          rw [htf, hff]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [h1, h2, pow_succ, pow_succ]
          ring
        · have h1 : m + 1 - (stayCount m r + 1) = m - stayCount m r := by omega
          have h2 : m + 1 - stayCount m r = (m - stayCount m r) + 1 := by omega
          have htt : (true == true) = true := rfl
          have hft : (false == true) = false := rfl
          rw [htt, hft]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [h1, h2, pow_succ, pow_succ]
          ring
      simp_rw [hpair, Finset.sum_add_distrib]
      rw [ih (fun k => g (k + 1) * μ), ih (fun k => g k * (1 - μ))]
      have hL : (∑ k ∈ Finset.range (m + 1),
            (g (k + 1) * μ) * ((Nat.choose m k : ℝ) * μ ^ k * (1 - μ) ^ (m - k))) =
          ∑ k ∈ Finset.range (m + 1),
            g (k + 1) * ((Nat.choose m k : ℝ) * μ ^ (k + 1) * (1 - μ) ^ (m + 1 - (k + 1))) := by
        refine Finset.sum_congr rfl fun k _ => by rw [Nat.succ_sub_succ_eq_sub, pow_succ]; ring
      have hR : (∑ k ∈ Finset.range (m + 1),
            (g k * (1 - μ)) * ((Nat.choose m k : ℝ) * μ ^ k * (1 - μ) ^ (m - k))) =
          ∑ k ∈ Finset.range (m + 1),
            g k * ((Nat.choose m k : ℝ) * μ ^ k * (1 - μ) ^ (m + 1 - k)) := by
        refine Finset.sum_congr rfl fun k hk => by
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hsub : m + 1 - k = (m - k) + 1 := by omega
          rw [hsub, pow_succ]; ring
      rw [hL, hR]
      -- Reindex `∑_{k=0}^m` + `∑_{k=0}^m` into `∑_{k=0}^{m+1}` via `Nat.choose_succ_succ`!
      rw [Finset.sum_range_succ' (fun k =>
            g k * ((Nat.choose m k : ℝ) * μ ^ k * (1 - μ) ^ (m + 1 - k))),
          Finset.sum_range_succ (fun k =>
            g (k + 1) * ((Nat.choose m k : ℝ) * μ ^ (k + 1) * (1 - μ) ^ (m + 1 - (k + 1)))),
          Finset.sum_range_succ' (fun k =>
            g k * ((Nat.choose (m + 1) k : ℝ) * μ ^ k * (1 - μ) ^ (m + 1 - k))),
          Finset.sum_range_succ (fun k =>
            g (k + 1) * ((Nat.choose (m + 1) (k + 1) : ℝ) * μ ^ (k + 1) *
              (1 - μ) ^ (m + 1 - (k + 1))))]
      have hmid :
          (∑ k ∈ Finset.range m,
            g (k + 1) * ((Nat.choose m k : ℝ) * μ ^ (k + 1) * (1 - μ) ^ (m + 1 - (k + 1)))) +
          (∑ k ∈ Finset.range m,
            g (k + 1) * ((Nat.choose m (k + 1) : ℝ) * μ ^ (k + 1) *
              (1 - μ) ^ (m + 1 - (k + 1)))) =
          ∑ k ∈ Finset.range m,
            g (k + 1) * ((Nat.choose (m + 1) (k + 1) : ℝ) * μ ^ (k + 1) *
              (1 - μ) ^ (m + 1 - (k + 1))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]
        ring
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]
      linarith

end AlternatingProjectors

/-! ## 2. Bipartite `workspaceInitEmbed` Spectral Filter Trace Formula -/

section FilterTrace

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- Initial ancilla projector `P₀ = |a₀⟩⟨a₀| ⊗ I_ι` on `α × ι`. -/
def ancillaInitProj (a₀ : α) : Matrix (α × ι) (α × ι) ℂ :=
  Matrix.diagonal fun p => if p.1 = a₀ then 1 else 0

omit [Fintype α] [Fintype ι] in
lemma ancillaInitProj_isHermitian (a₀ : α) : (ancillaInitProj (ι := ι) a₀).IsHermitian := by
  ext p q
  by_cases h : p = q
  · subst h; simp only [ancillaInitProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hp : p.1 = a₀ <;> simp [hp]
  · have h' : q ≠ p := Ne.symm h; simp [ancillaInitProj, h, h']

lemma ancillaInitProj_idem (a₀ : α) :
    (ancillaInitProj (ι := ι) a₀) * (ancillaInitProj (ι := ι) a₀) = ancillaInitProj a₀ := by
  ext p q
  simp only [ancillaInitProj, Matrix.diagonal_mul_diagonal]
  by_cases h : p = q
  · subst h; by_cases hp : p.1 = a₀ <;> simp [hp]
  · simp [h]

/-- Isometric embedding `V₀ : ι → α × ι` placing `α` in `|a₀⟩`. -/
def ancillaInitEmbed (a₀ : α) : Matrix (α × ι) ι ℂ :=
  Matrix.of fun p j => if p.1 = a₀ ∧ p.2 = j then 1 else 0

omit [Fintype α] in
lemma ancillaInitEmbed_mul_conj (a₀ : α) :
    (ancillaInitEmbed (ι := ι) a₀) * (ancillaInitEmbed (ι := ι) a₀)ᴴ =
      ancillaInitProj a₀ := by
  ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
  rw [Matrix.mul_apply]
  simp only [ancillaInitEmbed, ancillaInitProj, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal_apply]
  by_cases hp : (a₁, i₁) = (a₂, i₂)
  · cases hp
    by_cases ha : a₁ = a₀
    · subst ha
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    · simp [ha]
  · simp only [hp, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h1 : a₁ = a₀ ∧ i₁ = j
    · rcases h1 with ⟨rfl, rfl⟩
      have h2 : ¬ (a₂ = a₁ ∧ i₂ = i₁) := fun ⟨h2a, h2i⟩ => hp (by rw [h2a, h2i])
      simp [h2]
    · simp [h1]

lemma ancillaInitEmbed_conj_mul (a₀ : α) :
    (ancillaInitEmbed (ι := ι) a₀)ᴴ * (ancillaInitEmbed (ι := ι) a₀) = 1 := by
  ext i₁ i₂
  rw [Matrix.mul_apply]
  simp only [ancillaInitEmbed, Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (a₀, i₁)]
  · by_cases h : i₁ = i₂ <;> simp [h]
  · rintro ⟨a, j⟩ _ hne
    by_cases h1 : a = a₀ ∧ j = i₁
    · exact False.elim (hne (Prod.ext h1.1 h1.2))
    · simp [h1]
  · simp

lemma l2Norm_ancillaInitEmbed_mulVec (a₀ : α) (u : ι → ℂ) :
    l2Norm (ancillaInitEmbed a₀ *ᵥ u) = l2Norm u := by
  have hsq : ((l2Norm (ancillaInitEmbed a₀ *ᵥ u) ^ 2 : ℝ) : ℂ) = ((l2Norm u ^ 2 : ℝ) : ℂ) := by
    rw [← dotProduct_self_eq_l2Norm_sq, ← dotProduct_self_eq_l2Norm_sq,
      Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ancillaInitEmbed_conj_mul, Matrix.vecMul_one]
  have hreal := Complex.ofReal_injective hsq
  have hn1 := l2Norm_nonneg (ancillaInitEmbed a₀ *ᵥ u)
  have hn2 := l2Norm_nonneg u
  nlinarith [sq_abs (l2Norm (ancillaInitEmbed a₀ *ᵥ u)), sq_abs (l2Norm u)]

/-- Effective PSD operator `M_eff = V₀ᴴ P₁ V₀` satisfies `0 ≼ M_eff ≼ 1` for any orthogonal
projector `P₁`. -/
lemma effOp_posSemidef_and_le_one (a₀ : α) {P₁ : Matrix (α × ι) (α × ι) ℂ}
    (hP₁_herm : P₁.IsHermitian) (hP₁_idem : P₁ * P₁ = P₁) :
    let V₀ := ancillaInitEmbed (ι := ι) a₀
    (V₀ᴴ * P₁ * V₀).PosSemidef ∧ (1 - V₀ᴴ * P₁ * V₀).PosSemidef := by
  intro V₀
  have h1 : V₀ᴴ * P₁ * V₀ = (P₁ * V₀)ᴴ * (P₁ * V₀) := by
    rw [Matrix.conjTranspose_mul, hP₁_herm.eq, ← Matrix.mul_assoc, Matrix.mul_assoc V₀ᴴ P₁ P₁,
      hP₁_idem]
  have h2 : 1 - V₀ᴴ * P₁ * V₀ = ((1 - P₁) * V₀)ᴴ * ((1 - P₁) * V₀) := by
    have h1m_herm : (1 - P₁).IsHermitian := Matrix.IsHermitian.sub Matrix.isHermitian_one hP₁_herm
    have h1m_idem : (1 - P₁) * (1 - P₁) = 1 - P₁ := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP₁_idem]
      abel
    calc 1 - V₀ᴴ * P₁ * V₀
        = V₀ᴴ * V₀ - V₀ᴴ * P₁ * V₀ := by rw [ancillaInitEmbed_conj_mul]
      _ = V₀ᴴ * (1 - P₁) * V₀ := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      _ = ((1 - P₁) * V₀)ᴴ * ((1 - P₁) * V₀) := by
            rw [Matrix.conjTranspose_mul, h1m_herm.eq, ← Matrix.mul_assoc,
              Matrix.mul_assoc V₀ᴴ (1 - P₁) (1 - P₁), h1m_idem]
  exact ⟨by rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self _,
         by rw [h2]; exact Matrix.posSemidef_conjTranspose_mul_self _⟩

/-- **Exact Marriott–Watrous Spectral Filter Trace Identity**:
summing the post-`m`-step acceptance trace over all outcome records `rec : Fin m → Bool` with
`k_thresh ≤ stayCount m rec` yields the exact Binomial tail polynomial evaluated on the spectrum
of `M_eff = V₀ᴴ P₁ V₀`. -/
theorem marriottWatrous_filter_trace (a₀ : α) {P₁ : Matrix (α × ι) (α × ι) ℂ}
    (hP₁_herm : P₁.IsHermitian) (hP₁_idem : P₁ * P₁ = P₁)
    (m k_thresh : ℕ) (ξ : DensityMatrix ι) :
    let V₀ := ancillaInitEmbed (ι := ι) a₀
    let P₀ := ancillaInitProj (ι := ι) a₀
    let hM := (effOp_posSemidef_and_le_one a₀ hP₁_herm hP₁_idem).1.isHermitian
    let U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ)
    (∑ rec ∈ Finset.univ.filter (fun r : Fin m → Bool => k_thresh ≤ stayCount m r),
      (((mwStepsOp P₀ P₁ m rec * V₀)ᴴ * (mwStepsOp P₀ P₁ m rec * V₀)) * ξ.mat).trace.re) =
    ∑ i : ι, ((Uᴴ * ξ.mat * U) i i).re *
      (∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => k_thresh ≤ k),
        (Nat.choose m k : ℝ) * (hM.eigenvalues i) ^ k * (1 - hM.eigenvalues i) ^ (m - k)) := by
  intro V₀ P₀ hM U
  let M_eff := V₀ᴴ * P₁ * V₀
  have hU_mem : U ∈ Matrix.unitaryGroup ι ℂ := hM.eigenvectorUnitary.2
  have hUstar_mem : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := conjTranspose_mem_unitaryGroup hU_mem
  have hP₀_herm : P₀.IsHermitian := ancillaInitProj_isHermitian a₀
  have hP₀_idem : P₀ * P₀ = P₀ := ancillaInitProj_idem a₀
  have hV₀_P₀ : P₀ * V₀ = V₀ := by
    dsimp [P₀, V₀]
    rw [← ancillaInitEmbed_mul_conj a₀, Matrix.mul_assoc, ancillaInitEmbed_conj_mul,
      Matrix.mul_one]
  -- Eigenvectors `u_i` of `M_eff` lift to `v_i = V₀ *ᵥ u_i` satisfying `P₀ v_i = v_i` and
  -- `(P₀ * P₁) v_i = μ_i • v_i`!
  let u_vec : ι → (ι → ℂ) := fun i => (hM.eigenvectorBasis i).ofLp
  let v_vec : ι → (α × ι → ℂ) := fun i => V₀ *ᵥ u_vec i
  have hu_norm : ∀ i : ι, l2Norm (u_vec i) = 1 := fun i => by
    simp [l2Norm, toEucl, u_vec]
  have hv_norm : ∀ i : ι, l2Norm (v_vec i) = 1 := fun i => by
    dsimp [v_vec]; rw [l2Norm_ancillaInitEmbed_mulVec, hu_norm]
  have hv_P₀ : ∀ i : ι, P₀ *ᵥ v_vec i = v_vec i := fun i => by
    dsimp [v_vec]; rw [Matrix.mulVec_mulVec, hV₀_P₀]
  have hv_μ : ∀ i : ι, (P₀ * P₁) *ᵥ v_vec i = ((hM.eigenvalues i : ℝ) : ℂ) • v_vec i := by
    intro i
    dsimp [v_vec]
    have h1 : P₀ * P₁ * V₀ = V₀ * M_eff := by
      dsimp [P₀, V₀, M_eff]
      rw [← ancillaInitEmbed_mul_conj a₀]
      simp [Matrix.mul_assoc]
    rw [Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec,
      hM.mulVec_eigenvectorBasis i, Matrix.mulVec_smul]
  have hv_orth : ∀ i j : ι, i ≠ j → star (v_vec i) ⬝ᵥ v_vec j = 0 := by
    intro i j hij
    dsimp [v_vec]
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ancillaInitEmbed_conj_mul, Matrix.vecMul_one]
    have horth : inner ℂ (hM.eigenvectorBasis i) (hM.eigenvectorBasis j) = 0 :=
      hM.eigenvectorBasis.orthonormal.2 hij
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    simpa only [dotProduct, Pi.star_apply, mul_comm, u_vec] using horth
  have hU_entry : ∀ (b k : ι), U b k = u_vec k b := fun _ _ => rfl
  have hDiagEntry : ∀ (rec : Fin m → Bool) (i j : ι),
      (Uᴴ * ((mwStepsOp P₀ P₁ m rec * V₀)ᴴ * (mwStepsOp P₀ P₁ m rec * V₀)) * U) i j =
        if i = j then
          (((hM.eigenvalues i) ^ (stayCount m rec) *
            (1 - hM.eigenvalues i) ^ (m - stayCount m rec) : ℝ) : ℂ)
        else 0 := by
    intro rec i j
    let B := mwStepsOp P₀ P₁ m rec
    have hBVU : ∀ (p : α × ι) (k : ι), (B * V₀ * U) p k = (B *ᵥ v_vec k) p := by
      intro p k
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      dsimp [Matrix.mulVec, dotProduct, v_vec]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [Matrix.mul_apply]
      rfl
    have hentry :
        (Uᴴ * ((B * V₀)ᴴ * (B * V₀)) * U) i j =
          star (B *ᵥ v_vec i) ⬝ᵥ (B *ᵥ v_vec j) := by
      have hlhs : (Uᴴ * ((B * V₀)ᴴ * (B * V₀)) * U) i j =
          ((B * V₀ * U)ᴴ * (B * V₀ * U)) i j := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hlhs, Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, dotProduct, Pi.star_apply, hBVU]
    rw [hentry]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [dotProduct_self_eq_l2Norm_sq,
        l2Norm_sq_mwStepsOp_mulVec hP₀_herm hP₀_idem hP₁_herm hP₁_idem (hv_P₀ i) (hv_μ i),
        hv_norm i, one_pow, mul_one]
    · simp only [hij, ↓reduceIte]
      exact dotProduct_mwStepsOp_mulVec_orth hP₀_herm hP₀_idem hP₁_herm hP₁_idem
        (hv_P₀ i) (hv_P₀ j) (hv_μ i) (hv_μ j) (hv_orth i j hij) m rec
  have hTraceOneRec : ∀ rec : Fin m → Bool,
      ((((mwStepsOp P₀ P₁ m rec * V₀)ᴴ * (mwStepsOp P₀ P₁ m rec * V₀)) * ξ.mat).trace).re =
        ∑ i : ι, ((Uᴴ * ξ.mat * U) i i).re *
          ((hM.eigenvalues i) ^ (stayCount m rec) *
            (1 - hM.eigenvalues i) ^ (m - stayCount m rec)) := by
    intro rec
    let A := (mwStepsOp P₀ P₁ m rec * V₀)ᴴ * (mwStepsOp P₀ P₁ m rec * V₀)
    have hU_unit : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU_mem
    have hcyc : (A * ξ.mat).trace = ((Uᴴ * A * U) * (Uᴴ * ξ.mat * U)).trace := by
      calc (A * ξ.mat).trace
          = (A * (U * Uᴴ) * ξ.mat).trace := by rw [hU_unit, Matrix.mul_one]
        _ = (U * (Uᴴ * A * U * Uᴴ * ξ.mat)).trace := by
              rw [show A * (U * Uᴴ) * ξ.mat = (U * Uᴴ) * A * (U * Uᴴ) * ξ.mat by
                rw [hU_unit, Matrix.one_mul]]
              simp [Matrix.mul_assoc]
        _ = ((Uᴴ * A * U * Uᴴ * ξ.mat) * U).trace := Matrix.trace_mul_comm _ _
        _ = ((Uᴴ * A * U) * (Uᴴ * ξ.mat * U)).trace := by simp [Matrix.mul_assoc]
    rw [hcyc, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply,
      Finset.sum_eq_single i (fun j _ hji => by rw [hDiagEntry rec i j]; simp [Ne.symm hji])
        (by simp)]
    rw [hDiagEntry rec i i]
    simp only [↓reduceIte, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  simp_rw [hTraceOneRec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfilter_rw :
      (∑ rec ∈ Finset.univ.filter (fun r : Fin m → Bool => k_thresh ≤ stayCount m r),
        ((Uᴴ * ξ.mat * U) i i).re *
          ((hM.eigenvalues i) ^ (stayCount m rec) *
            (1 - hM.eigenvalues i) ^ (m - stayCount m rec))) =
      ((Uᴴ * ξ.mat * U) i i).re *
        ∑ rec : Fin m → Bool,
          (if k_thresh ≤ stayCount m rec then (1 : ℝ) else 0) *
            ((hM.eigenvalues i) ^ (stayCount m rec) *
              (1 - hM.eigenvalues i) ^ (m - stayCount m rec)) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun rec _ => by split_ifs <;> ring
  rw [hfilter_rw, sum_stayCount_binomial m (hM.eigenvalues i)
    (fun k => if k_thresh ≤ k then (1 : ℝ) else 0)]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring

end FilterTrace

/-! ## 3. Binomial Spectral Filter Bounds & End-to-End Quantitative Strong Error Reduction -/

section QuantitativeCore

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- Exact Binomial spectral filter trace of `m` alternating Marriott–Watrous steps at threshold
`k_thresh` on an effective Hermitian operator `M_eff` (`0 ≼ M_eff ≼ 1`). -/
def mwBinomFilterTrace {M_eff : Matrix ι ι ℂ} (hM : M_eff.IsHermitian)
    (m k_thresh : ℕ) (ξ : DensityMatrix ι) : ℝ :=
  let U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  ∑ i : ι, ((Uᴴ * ξ.mat * U) i i).re *
    (∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => k_thresh ≤ k),
      (Nat.choose m k : ℝ) * (hM.eigenvalues i) ^ k * (1 - hM.eigenvalues i) ^ (m - k))

omit [Fintype ι] [DecidableEq ι] [Fintype Ω] in
private lemma sum_binom_full_eq_one (m : ℕ) (μ : ℝ) :
    (∑ k ∈ Finset.range (m + 1),
      (Nat.choose m k : ℝ) * μ ^ k * (1 - μ) ^ (m - k)) = 1 := by
  have h1 : (μ + (1 - μ)) ^ m = (1 : ℝ) := by
    have : μ + (1 - μ) = 1 := by ring
    rw [this, one_pow]
  conv_rhs => rw [← h1, add_pow]
  refine Finset.sum_congr rfl fun k _ => by ring

omit [Fintype Ω] in
private lemma conj_diag_nonneg_and_sum_one (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (ξ : DensityMatrix ι) :
    (∀ i : ι, 0 ≤ ((Uᴴ * ξ.mat * U) i i).re) ∧
    (∑ i : ι, ((Uᴴ * ξ.mat * U) i i).re) = 1 := by
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := conjTranspose_mem_unitaryGroup hU
  let σ : DensityMatrix ι := ξ.conjUnitary Uᴴ hUstar
  have hmat : σ.mat = Uᴴ * ξ.mat * U := by
    dsimp [σ, DensityMatrix.conjUnitary]; simp [Matrix.conjTranspose_conjTranspose]
  refine ⟨fun i => ?_, ?_⟩
  · rw [← hmat]
    let ei : ι → ℂ := fun j => if j = i then 1 else 0
    have hpos := σ.posSemidef.dotProduct_mulVec_nonneg ei
    have hval : star ei ⬝ᵥ (σ.mat *ᵥ ei) = σ.mat i i := by
      simp [ei, dotProduct, Matrix.mulVec]
    rw [hval] at hpos
    exact (Complex.nonneg_iff.mp hpos).1
  · simp_rw [← hmat]
    have h1 := congrArg Complex.re σ.trace_one
    simpa [Matrix.trace, Complex.re_sum] using h1

omit [Fintype Ω] in
/-- Single-sample Binomial filter upper bound (NO soundness side): if `(k_thresh : ℝ) = m * τ_mw`
and `0 < Δ_mw ≤ 1`, then `mwBinomFilterTrace ≤ spectralHighTrace (τ_mw - Δ_mw) + exp(-m Δ_mw^2 / 4)`. -/
theorem mwBinomFilterTrace_le {M_eff : Matrix ι ι ℂ}
    (hM0 : M_eff.PosSemidef) (hM1 : (1 - M_eff).PosSemidef)
    (m k_thresh : ℕ) {τ_mw Δ_mw : ℝ}
    (hk : (k_thresh : ℝ) = (m : ℝ) * τ_mw) (hΔ0 : 0 < Δ_mw) (hΔ1 : Δ_mw ≤ 1)
    (ξ : DensityMatrix ι) :
    mwBinomFilterTrace hM0.isHermitian m k_thresh ξ ≤
      spectralHighTrace hM0.isHermitian (τ_mw - Δ_mw) ξ +
        Real.exp (- ((m : ℝ) * Δ_mw ^ 2 / 4)) := by
  let hM := hM0.isHermitian
  let U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  obtain ⟨hw_nn, hw_sum⟩ := conj_diag_nonneg_and_sum_one U hM.eigenvectorUnitary.2 ξ
  let B_tail : ι → ℝ := fun i =>
    ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => k_thresh ≤ k),
      (Nat.choose m k : ℝ) * (hM.eigenvalues i) ^ k * (1 - hM.eigenvalues i) ^ (m - k)
  have hμ0 : ∀ i : ι, 0 ≤ hM.eigenvalues i := fun i => hM0.eigenvalues_nonneg i
  have hμ1 : ∀ i : ι, hM.eigenvalues i ≤ 1 :=
    fun i => eigenvalues_le_one_of_one_sub_posSemidef hM0 hM1 i
  have hterm_nn : ∀ (i : ι) (k : ℕ),
      0 ≤ (Nat.choose m k : ℝ) * (hM.eigenvalues i) ^ k * (1 - hM.eigenvalues i) ^ (m - k) :=
    fun i k => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hμ0 i) k))
      (pow_nonneg (by linarith [hμ1 i]) _)
  have hB_le1 : ∀ i : ι, B_tail i ≤ 1 := fun i => by
    calc B_tail i
        ≤ ∑ k ∈ Finset.range (m + 1),
            (Nat.choose m k : ℝ) * (hM.eigenvalues i) ^ k *
              (1 - hM.eigenvalues i) ^ (m - k) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun k _ _ => hterm_nn i k)
      _ = 1 := sum_binom_full_eq_one m (hM.eigenvalues i)
  have hB_low : ∀ i : ι, hM.eigenvalues i < τ_mw - Δ_mw →
      B_tail i ≤ Real.exp (- ((m : ℝ) * Δ_mw ^ 2 / 4)) := fun i hlt => by
    have hsub : (Finset.range (m + 1)).filter (fun k : ℕ => k_thresh ≤ k) ⊆
        (Finset.range (m + 1)).filter
          (fun k : ℕ => (m : ℝ) * (hM.eigenvalues i + Δ_mw) ≤ (k : ℝ)) := by
      intro k hk_mem
      rcases Finset.mem_filter.mp hk_mem with ⟨hr, hkle⟩
      refine Finset.mem_filter.mpr ⟨hr, ?_⟩
      have hkr : (k_thresh : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkle
      rw [hk] at hkr
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : hM.eigenvalues i + Δ_mw ≤ τ_mw := by linarith
      exact le_trans (mul_le_mul_of_nonneg_left h1 hm_nn) hkr
    calc B_tail i
        ≤ ∑ k ∈ (Finset.range (m + 1)).filter
            (fun k : ℕ => (m : ℝ) * (hM.eigenvalues i + Δ_mw) ≤ (k : ℝ)),
            (Nat.choose m k : ℝ) * (hM.eigenvalues i) ^ k *
              (1 - hM.eigenvalues i) ^ (m - k) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hterm_nn i k)
      _ ≤ Real.exp (- ((m : ℝ) * Δ_mw ^ 2 / 4)) :=
            binomial_upper_tail_exp m (hμ0 i) (hμ1 i) hΔ0 hΔ1
  have hpt : ∀ i : ι,
      ((Uᴴ * ξ.mat * U) i i).re * B_tail i ≤
        (if τ_mw - Δ_mw ≤ hM.eigenvalues i then ((Uᴴ * ξ.mat * U) i i).re else 0) +
          ((Uᴴ * ξ.mat * U) i i).re * Real.exp (- ((m : ℝ) * Δ_mw ^ 2 / 4)) := by
    intro i
    have hexp_nn : 0 ≤ ((Uᴴ * ξ.mat * U) i i).re * Real.exp (- ((m : ℝ) * Δ_mw ^ 2 / 4)) :=
      mul_nonneg (hw_nn i) (le_of_lt (Real.exp_pos _))
    by_cases hhi : τ_mw - Δ_mw ≤ hM.eigenvalues i
    · simp only [hhi, ↓reduceIte]
      have h1 : ((Uᴴ * ξ.mat * U) i i).re * B_tail i ≤ ((Uᴴ * ξ.mat * U) i i).re * 1 :=
        mul_le_mul_of_nonneg_left (hB_le1 i) (hw_nn i)
      linarith
    · simp only [hhi, ↓reduceIte, zero_add]
      exact mul_le_mul_of_nonneg_left (hB_low i (lt_of_not_ge hhi)) (hw_nn i)
  calc mwBinomFilterTrace hM m k_thresh ξ
      ≤ ∑ i : ι,
          ((if τ_mw - Δ_mw ≤ hM.eigenvalues i then ((Uᴴ * ξ.mat * U) i i).re else 0) +
            ((Uᴴ * ξ.mat * U) i i).re * Real.exp (- ((m : ℝ) * Δ_mw ^ 2 / 4))) :=
          Finset.sum_le_sum fun i _ => hpt i
    _ = spectralHighTrace hM (τ_mw - Δ_mw) ξ +
          (∑ i : ι, ((Uᴴ * ξ.mat * U) i i).re) * Real.exp (- ((m : ℝ) * Δ_mw ^ 2 / 4)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          congr 1
          rw [ ← Finset.sum_filter]
          rfl
    _ = spectralHighTrace hM (τ_mw - Δ_mw) ξ + Real.exp (- ((m : ℝ) * Δ_mw ^ 2 / 4)) := by
          rw [hw_sum, one_mul]

omit [Fintype Ω] in
/-- Single-sample Binomial filter lower bound on a pure state (YES completeness side): if
`(k_thresh : ℝ) = m * τ_mw` and `0 < Δ_mw ≤ 1`, then
`1 - mwBinomFilterTrace ≤ spectralLowWeight (τ_mw + Δ_mw) ψ + exp(-m Δ_mw^2 / 4)`. -/
theorem one_sub_mwBinomFilterTrace_pure_le {M_eff : Matrix ι ι ℂ}
    (hM0 : M_eff.PosSemidef) (hM1 : (1 - M_eff).PosSemidef)
    (m k_thresh : ℕ) {τ_mw Δ_mw : ℝ}
    (hk : (k_thresh : ℝ) = (m : ℝ) * τ_mw) (hΔ0 : 0 < Δ_mw) (hΔ1 : Δ_mw ≤ 1)
    {ψ : ι → ℂ} (hψ : ∑ i : ι, ‖ψ i‖ ^ 2 = 1) :
    1 - mwBinomFilterTrace hM0.isHermitian m k_thresh (DensityMatrix.pureVec hψ) ≤
      spectralLowWeight hM0.isHermitian (τ_mw + Δ_mw) ψ +
        Real.exp (- ((m : ℝ) * Δ_mw ^ 2 / 4)) := by
  let hM := hM0.isHermitian
  let U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ)
  let ξ := DensityMatrix.pureVec hψ
  obtain ⟨hw_nn, hw_sum⟩ := conj_diag_nonneg_and_sum_one U hM.eigenvectorUnitary.2 ξ
  have hw_eq_norm : ∀ i : ι, ((Uᴴ * ξ.mat * U) i i).re = ‖(Uᴴ *ᵥ ψ) i‖ ^ 2 := by
    intro i
    have hc : (Uᴴ * ξ.mat * U) i i = (Uᴴ *ᵥ ψ) i * star ((Uᴴ *ᵥ ψ) i) := by
      simp only [ξ, DensityMatrix.pureVec, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul,
        star_star]
      conv_lhs =>
        arg 2; ext a
        rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hc]
    have hns : (Uᴴ *ᵥ ψ) i * star ((Uᴴ *ᵥ ψ) i) = ((‖(Uᴴ *ᵥ ψ) i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hns, Complex.ofReal_re]
  let B_low : ι → ℝ := fun i =>
    ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => ¬ (k_thresh ≤ k)),
      (Nat.choose m k : ℝ) * (hM.eigenvalues i) ^ k * (1 - hM.eigenvalues i) ^ (m - k)
  have hμ0 : ∀ i : ι, 0 ≤ hM.eigenvalues i := fun i => hM0.eigenvalues_nonneg i
  have hμ1 : ∀ i : ι, hM.eigenvalues i ≤ 1 :=
    fun i => eigenvalues_le_one_of_one_sub_posSemidef hM0 hM1 i
  have hterm_nn : ∀ (i : ι) (k : ℕ),
      0 ≤ (Nat.choose m k : ℝ) * (hM.eigenvalues i) ^ k * (1 - hM.eigenvalues i) ^ (m - k) :=
    fun i k => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hμ0 i) k))
      (pow_nonneg (by linarith [hμ1 i]) _)
  have hsplit_i : ∀ i : ι,
      (∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => k_thresh ≤ k),
        (Nat.choose m k : ℝ) * (hM.eigenvalues i) ^ k * (1 - hM.eigenvalues i) ^ (m - k)) +
      B_low i = 1 := fun i => by
    dsimp [B_low]
    rw [Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) (fun k : ℕ => k_thresh ≤ k)]
    exact sum_binom_full_eq_one m (hM.eigenvalues i)
  have h1_sub :
      1 - mwBinomFilterTrace hM m k_thresh ξ =
        ∑ i : ι, ((Uᴴ * ξ.mat * U) i i).re * B_low i := by
    unfold mwBinomFilterTrace
    conv_lhs => arg 1; rw [← hw_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((Uᴴ * ξ.mat * U) i i).re -
      ((Uᴴ * ξ.mat * U) i i).re *
        (∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => k_thresh ≤ k),
          (Nat.choose m k : ℝ) * (hM.eigenvalues i) ^ k * (1 - hM.eigenvalues i) ^ (m - k)) =
      ((Uᴴ * ξ.mat * U) i i).re * B_low i
    linear_combination - ((Uᴴ * ξ.mat * U) i i).re * hsplit_i i
  rw [h1_sub]
  have hBlow_le1 : ∀ i : ι, B_low i ≤ 1 := fun i => by
    have hge0 : 0 ≤ ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => k_thresh ≤ k),
        (Nat.choose m k : ℝ) * (hM.eigenvalues i) ^ k * (1 - hM.eigenvalues i) ^ (m - k) :=
      Finset.sum_nonneg fun k _ => hterm_nn i k
    linarith [hsplit_i i]
  have hBlow_hi : ∀ i : ι, ¬ (hM.eigenvalues i ≤ τ_mw + Δ_mw) →
      B_low i ≤ Real.exp (- ((m : ℝ) * Δ_mw ^ 2 / 4)) := fun i hgt => by
    have hsub : (Finset.range (m + 1)).filter (fun k : ℕ => ¬ (k_thresh ≤ k)) ⊆
        (Finset.range (m + 1)).filter
          (fun k : ℕ => (k : ℝ) ≤ (m : ℝ) * (hM.eigenvalues i - Δ_mw)) := by
      intro k hk_mem
      rcases Finset.mem_filter.mp hk_mem with ⟨hr, hknot⟩
      refine Finset.mem_filter.mpr ⟨hr, ?_⟩
      have hkr : (k : ℝ) ≤ (k_thresh : ℝ) := le_of_lt (by exact_mod_cast Nat.lt_of_not_le hknot)
      rw [hk] at hkr
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : τ_mw ≤ hM.eigenvalues i - Δ_mw := by linarith [lt_of_not_ge hgt]
      exact le_trans hkr (mul_le_mul_of_nonneg_left h1 hm_nn)
    calc B_low i
        ≤ ∑ k ∈ (Finset.range (m + 1)).filter
            (fun k : ℕ => (k : ℝ) ≤ (m : ℝ) * (hM.eigenvalues i - Δ_mw)),
            (Nat.choose m k : ℝ) * (hM.eigenvalues i) ^ k *
              (1 - hM.eigenvalues i) ^ (m - k) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hterm_nn i k)
      _ ≤ Real.exp (- ((m : ℝ) * Δ_mw ^ 2 / 4)) :=
            binomial_lower_tail_exp m (hμ0 i) (hμ1 i) hΔ0 hΔ1
  have hpt : ∀ i : ι,
      ((Uᴴ * ξ.mat * U) i i).re * B_low i ≤
        (if hM.eigenvalues i ≤ τ_mw + Δ_mw then ‖(Uᴴ *ᵥ ψ) i‖ ^ 2 else 0) +
          ((Uᴴ * ξ.mat * U) i i).re * Real.exp (- ((m : ℝ) * Δ_mw ^ 2 / 4)) := by
    intro i
    have hexp_nn : 0 ≤ ((Uᴴ * ξ.mat * U) i i).re * Real.exp (- ((m : ℝ) * Δ_mw ^ 2 / 4)) :=
      mul_nonneg (hw_nn i) (le_of_lt (Real.exp_pos _))
    by_cases hlo : hM.eigenvalues i ≤ τ_mw + Δ_mw
    · simp only [hlo, ↓reduceIte, ← hw_eq_norm i]
      have h1 : ((Uᴴ * ξ.mat * U) i i).re * B_low i ≤ ((Uᴴ * ξ.mat * U) i i).re * 1 :=
        mul_le_mul_of_nonneg_left (hBlow_le1 i) (hw_nn i)
      linarith
    · simp only [hlo, ↓reduceIte, zero_add]
      exact mul_le_mul_of_nonneg_left (hBlow_hi i hlo) (hw_nn i)
  calc (∑ i : ι, ((Uᴴ * ξ.mat * U) i i).re * B_low i)
      ≤ ∑ i : ι,
          ((if hM.eigenvalues i ≤ τ_mw + Δ_mw then ‖(Uᴴ *ᵥ ψ) i‖ ^ 2 else 0) +
            ((Uᴴ * ξ.mat * U) i i).re * Real.exp (- ((m : ℝ) * Δ_mw ^ 2 / 4))) :=
          Finset.sum_le_sum fun i _ => hpt i
    _ = spectralLowWeight hM (τ_mw + Δ_mw) ψ +
          (∑ i : ι, ((Uᴴ * ξ.mat * U) i i).re) * Real.exp (- ((m : ℝ) * Δ_mw ^ 2 / 4)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          congr 1
          rw [← Finset.sum_filter]
          rfl
    _ = spectralLowWeight hM (τ_mw + Δ_mw) ψ + Real.exp (- ((m : ℝ) * Δ_mw ^ 2 / 4)) := by
          rw [hw_sum, one_mul]

omit [Fintype Ω] in
/-- Maximally-mixed state acceptance lower bound: for any PSD operator `H_NA`, if `pureVec hψ`
achieves `(H_NA * (pureVec hψ).mat).trace.re ≥ b`, then `DensityMatrix.uniform ι` achieves
`(H_NA * (uniform ι).mat).trace.re ≥ b / |ι|`. -/
theorem trace_mul_uniform_ge_of_pureVec [Nonempty ι] {H_NA : Matrix ι ι ℂ}
    (hH_NA : H_NA.PosSemidef) {ψ : ι → ℂ} (hψ : ∑ i : ι, ‖ψ i‖ ^ 2 = 1)
    {b : ℝ} (hb : b ≤ (H_NA * (DensityMatrix.pureVec hψ).mat).trace.re) :
    b / (Fintype.card ι : ℝ) ≤ (H_NA * (DensityMatrix.uniform ι).mat).trace.re := by
  let P := (DensityMatrix.pureVec hψ).mat
  have hP_herm : P.IsHermitian := (DensityMatrix.pureVec hψ).isHermitian
  have hP_idem : P * P = P := DensityMatrix.pureVec_mul_self hψ
  have h1mP_psd : (1 - P).PosSemidef := by
    have h1 : 1 - P = (1 - P)ᴴ * (1 - P) := by
      have hh : (1 - P).IsHermitian := Matrix.IsHermitian.sub Matrix.isHermitian_one hP_herm
      rw [hh.eq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP_idem]
      abel
    rw [h1]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  have hnonneg : 0 ≤ (H_NAᴴ * (1 - P)).trace.re :=
    (hsInner_posSemidef_nonneg hH_NA h1mP_psd).1
  rw [hH_NA.isHermitian.eq, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
    Complex.sub_re] at hnonneg
  have htr_le : (H_NA * P).trace.re ≤ H_NA.trace.re := by linarith
  have hunif : (H_NA * (DensityMatrix.uniform ι).mat).trace.re =
      H_NA.trace.re / (Fintype.card ι : ℝ) := by
    simp only [DensityMatrix.uniform, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul]
    have hcast : ((Fintype.card ι : ℂ)⁻¹) = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hunif]
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact div_le_div_of_nonneg_right (le_trans hb htr_le) (le_of_lt hcard_pos)

end QuantitativeCore

/-! ## 4. Computable Integer Parameter Schedule and Master End-to-End Concentration Theorem -/

/-- Ceiling integer inverse gap `⌈den / (c_num - s_num)⌉`. -/
def strongInvGap (s_num c_num den : ℕ) : ℕ :=
  (den + (c_num - s_num) - 1) / (c_num - s_num)

/-- Integer inverse completeness error `ec_err + 2` (`ε_c = (ec_err + 2)⁻¹`). -/
def strongEcInv (ec_err : ℕ) : ℕ := ec_err + 2

/-- Integer negative-log soundness exponent `es_exp + 1` (`ε_s = exp(-(es_exp + 1))`). -/
def strongEsLog (es_exp : ℕ) : ℕ := es_exp + 1

/-- Moment order `m` for dimension-free non-commuting empirical concentration on NO instances. -/
def strongMoment (s_num c_num den es_exp : ℕ) : ℕ :=
  4 * strongInvGap s_num c_num den * (1 + strongEsLog es_exp)

/-- Target sample count `R_target` before rounding up to a power of two `R = 2^{r₀}`. -/
def strongRTarget (q s_num c_num den ec_err es_exp : ℕ) : ℕ :=
  128 * 2 ^ q * (strongInvGap s_num c_num den) ^ 2 * strongEcInv ec_err +
    32 * 4 ^ q * (strongInvGap s_num c_num den) ^ 2 * strongMoment s_num c_num den es_exp

/-- Binary logarithm `r₀ = ⌈log₂ R_target⌉` of the rounded sample count `R = 2^{r₀}`. -/
def strongLogR (q s_num c_num den ec_err es_exp : ℕ) : ℕ :=
  Nat.clog 2 (strongRTarget q s_num c_num den ec_err es_exp)

/-- Power-of-two sample count `R = 2^{r₀}` (`R_target ≤ R ≤ 2 * R_target`). -/
def strongR (q s_num c_num den ec_err es_exp : ℕ) : ℕ :=
  2 ^ strongLogR q s_num c_num den ec_err es_exp

/-- Base Marriott–Watrous multiplier `m₀` ensuring exact integer threshold `k_thresh / (2 N)`. -/
def strongM0 (q den ec_err es_exp : ℕ) : ℕ :=
  32 * 4 ^ q * den * (2 * strongEcInv ec_err + 1 + strongEsLog es_exp)

/-- Half-step Marriott–Watrous count `N` (`2 * N` alternating projector steps). -/
def strongN (q den ec_err es_exp : ℕ) : ℕ :=
  4 * 4 ^ q * den * strongM0 q den ec_err es_exp

/-- Exact integer stay-count threshold `k_thresh = (3 s_num + 5 c_num) * m₀`. -/
def strongKThresh (q s_num c_num den ec_err es_exp : ℕ) : ℕ :=
  (3 * s_num + 5 * c_num) * strongM0 q den ec_err es_exp

/-- Per-step Bell-teleportation first-hit dummy trial budget `T`. -/
def strongT (q M den ec_err : ℕ) : ℕ :=
  128 * 4 ^ q * M ^ q * den ^ 2 * strongEcInv ec_err

lemma strongInvGap_bounds {s_num c_num den : ℕ} (hsc : s_num < c_num) (hcd : c_num ≤ den) :
    1 ≤ strongInvGap s_num c_num den ∧
    strongInvGap s_num c_num den ≤ den ∧
    (den : ℝ) / ((c_num - s_num : ℕ) : ℝ) ≤ (strongInvGap s_num c_num den : ℝ) ∧
    (strongInvGap s_num c_num den : ℝ) ≤ 2 * ((den : ℝ) / ((c_num - s_num : ℕ) : ℝ)) := by
  let g := c_num - s_num
  have hg1 : 1 ≤ g := by omega
  have hgd : g ≤ den := by omega
  have hd1 : 1 ≤ den := by omega
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg1
  let Q := (den + g - 1) / g
  change 1 ≤ Q ∧ Q ≤ den ∧ (den : ℝ) / (g : ℝ) ≤ (Q : ℝ) ∧ (Q : ℝ) ≤ 2 * ((den : ℝ) / (g : ℝ))
  have hQ_low_nat : den ≤ Q * g := by
    have hdm := Nat.div_add_mod (den + g - 1) g
    have hmod : (den + g - 1) % g < g := Nat.mod_lt _ hg1
    have hmul : g * Q = Q * g := Nat.mul_comm g Q
    dsimp [Q] at *
    omega
  have hQ_hi_nat : Q * g ≤ 2 * den :=
    le_trans (Nat.div_mul_le_self (den + g - 1) g) (by omega)
  have hQ1 : 1 ≤ Q :=
    Nat.pos_of_ne_zero fun hQ0 => by
      rw [hQ0, zero_mul] at hQ_low_nat
      omega
  have hQd : Q ≤ den := by
    have hdg : den ≤ den * g := Nat.le_mul_of_pos_right den hg1
    have hlt : Q * g < (den + 1) * g :=
      lt_of_le_of_lt (Nat.div_mul_le_self (den + g - 1) g)
        (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have hlt' : Q < den + 1 := Nat.lt_of_mul_lt_mul_right hlt
    omega
  refine ⟨hQ1, hQd, ?_, ?_⟩
  · rw [div_le_iff₀ hg_pos]
    exact_mod_cast hQ_low_nat
  · rw [mul_div_assoc', le_div_iff₀ hg_pos]
    exact_mod_cast hQ_hi_nat

lemma clog2_pow_bounds {K : ℕ} (hK : 1 ≤ K) :
    Nat.clog 2 K ≤ K ∧ K ≤ 2 ^ Nat.clog 2 K ∧ 2 ^ Nat.clog 2 K ≤ 2 * K := by
  have hle_powK : K ≤ 2 ^ K := le_of_lt (Nat.lt_two_pow_self)
  have hclog_le_K : Nat.clog 2 K ≤ K :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle_powK
  have hK_le : K ≤ 2 ^ Nat.clog 2 K := Nat.le_pow_clog (by norm_num : 1 < 2) K
  have hpow_le : 2 ^ Nat.clog 2 K ≤ 2 * K := by
    cases hc : Nat.clog 2 K with
    | zero => simp; omega
    | succ d =>
        have hgt : 2 ^ d < K := by
          by_contra hle
          have hle' : K ≤ 2 ^ d := Nat.le_of_not_lt hle
          have hcd : Nat.clog 2 K ≤ d :=
            (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle'
          omega
        rw [pow_succ']
        omega
  exact ⟨hclog_le_K, hK_le, hpow_le⟩

private lemma posSemidef_ofReal_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • M).PosSemidef := by
  have heq : ((c : ℂ) • M) = c • M := by
    ext i j; simp [Complex.real_smul]
  rw [heq]
  exact hM.smul hc

/-- Positive-semidefiniteness of the scaled truncated empirical Hamiltonian
`empHam R (fun ω => 2^{-q} • (1 - (1 - p ω)^T) • E ω) S`. -/
lemma empHam_scaled_trunc_posSemidef
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {q R T : ℕ} {p : Ω → ℝ} (hp0 : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω : Ω, p ω = 1)
    {E : Ω → Matrix ι ι ℂ} (hE0 : ∀ ω, (E ω).PosSemidef) (S : Fin R → Ω) :
    (empHam R (fun ω => ((((2 : ℝ) ^ q)⁻¹ : ℝ) : ℂ) •
      ((((1 - (1 - p ω) ^ T : ℝ)) : ℂ) • E ω)) S).PosSemidef := by
  refine empHam_posSemidef (fun ω => ?_) S
  have hp_le1 : p ω ≤ 1 := by
    rw [← hp1]
    exact Finset.single_le_sum (fun x _ => hp0 x) (Finset.mem_univ ω)
  have h1t0 : 0 ≤ 1 - (1 - p ω) ^ T := by
    have hpow_le1 : (1 - p ω) ^ T ≤ 1 :=
      pow_le_one₀ (by linarith [hp_le1]) (by linarith [hp0 ω])
    linarith
  exact posSemidef_ofReal_smul (posSemidef_ofReal_smul (hE0 ω) h1t0)
    (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ q)⁻¹)

/-- Schedule-parameterized Part 1 + Part 2 (query bound + YES completeness + uniform lower bound). -/
private theorem strong_error_reduction_query_and_yes
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Ω]
    {q M s_num c_num den ec_err es_exp R T N k_th : ℕ}
    (hq : 1 ≤ q) (hqM : q ≤ M)
    (hsc : s_num < c_num) (hcd : c_num ≤ den)
    (hΩ_card : Fintype.card Ω ≤ M ^ q)
    (hR_eq : R = strongR q s_num c_num den ec_err es_exp)
    (hT_eq : T = strongT q M den ec_err)
    (hN_eq : N = strongN q den ec_err es_exp)
    (hk_th_eq : k_th = strongKThresh q s_num c_num den ec_err es_exp)
    {p : Ω → ℝ} (hp0 : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω : Ω, p ω = 1)
    {H₀ : Matrix ι ι ℂ} (hH₀_psd : H₀.PosSemidef)
    (hH₀_prob : ∀ ξ : DensityMatrix ι, (H₀ * ξ.mat).trace.re ≤ 1)
    {E : Ω → Matrix ι ι ℂ} (hE0 : ∀ ω, (E ω).PosSemidef) (hE1 : ∀ ω, (1 - E ω).PosSemidef)
    (hMeanE : meanHam p E = (((2 : ℝ) ^ q)⁻¹ : ℂ) • H₀)
    {H_NA : Matrix ι ι ℂ} (hH_NA_psd : H_NA.PosSemidef)
    (hCompiledTrace : ∀ ξ : DensityMatrix ι,
      (H_NA * ξ.mat).trace.re =
        ∑ S : Fin R → Ω, iidWeight R p S *
          mwBinomFilterTrace
            (empHam_scaled_trunc_posSemidef (q := q) (R := R) (T := T) hp0 hp1 hE0 S).isHermitian
            (2 * N) k_th ξ) :
    let c_x : ℝ := (c_num : ℝ) / (den : ℝ)
    let s_x : ℝ := (s_num : ℝ) / (den : ℝ)
    let ε_c : ℝ := ((ec_err : ℝ) + 2)⁻¹
    let ε_s : ℝ := Real.exp (- ((es_exp : ℝ) + 1))
    (((min (R * q) M : ℕ) : ℝ) ≤
      (q : ℝ) *
        (1024 * (2 : ℝ) ^ q / ((c_x - s_x) ^ 2 * ε_c) +
          2048 * (4 : ℝ) ^ q * (1 + Real.log (1 / ε_s)) / (c_x - s_x) ^ 3)) ∧
    (∀ c_in : ℝ, c_x ≤ c_in →
      (∃ ξ : DensityMatrix ι, c_in ≤ (H₀ * ξ.mat).trace.re) →
      (∃ (ψ : ι → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1),
        c_in ≤ (H₀ * (DensityMatrix.pureVec hψ).mat).trace.re ∧
        1 - ε_c ≤ (H_NA * (DensityMatrix.pureVec hψ).mat).trace.re) ∧
      (1 - ε_c) / (Fintype.card ι : ℝ) ≤ (H_NA * (DensityMatrix.uniform ι).mat).trace.re) := by
  intro c_x s_x ε_c ε_s
  let _ := hq
  let _ := hqM
  let g_num := c_num - s_num
  have hg1 : 1 ≤ g_num := by omega
  have hd1 : 1 ≤ den := by omega
  have hd_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hd1
  have hg_pos : (0 : ℝ) < (g_num : ℝ) := Nat.cast_pos.mpr hg1
  obtain ⟨hIG1, _hIGd, hIG_lo, hIG_hi⟩ := strongInvGap_bounds hsc hcd
  let IG := strongInvGap s_num c_num den
  let ec_inv := strongEcInv ec_err
  let es_log := strongEsLog es_exp
  let m_mom := strongMoment s_num c_num den es_exp
  let R_tgt := strongRTarget q s_num c_num den ec_err es_exp
  have hRtgt1 : 1 ≤ R_tgt := by
    have hpos : 0 < 128 * 2 ^ q * (strongInvGap s_num c_num den) ^ 2 * (ec_err + 2) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.two_pow_pos q))
        (Nat.pow_pos hIG1)) (by omega)
    dsimp [R_tgt, strongRTarget, strongEcInv]
    omega
  have hRtgt_le_R : R_tgt ≤ R := by
    rw [hR_eq]; exact (clog2_pow_bounds hRtgt1).2.1
  have hR_le_2Rtgt : R ≤ 2 * R_tgt := by
    rw [hR_eq]; exact (clog2_pow_bounds hRtgt1).2.2
  have hR1 : 1 ≤ R := le_trans hRtgt1 hRtgt_le_R
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
  have hΔ_eq : c_x - s_x = (g_num : ℝ) / (den : ℝ) := by
    dsimp [c_x, s_x, g_num]
    rw [← sub_div, Nat.cast_sub (le_of_lt hsc)]
  let Δ := c_x - s_x
  have hΔ_val : Δ = (g_num : ℝ) / (den : ℝ) := hΔ_eq
  have hΔ_pos : 0 < Δ := by rw [hΔ_val]; positivity
  have hΔ_le1 : Δ ≤ 1 := by
    rw [hΔ_val, div_le_one hd_pos]
    exact_mod_cast (show g_num ≤ den by omega)
  have hΔ_ge_inv_den : 1 / (den : ℝ) ≤ Δ := by
    rw [hΔ_val]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hg1) (le_of_lt hd_pos)
  have hIG_ge_invΔ : 1 / Δ ≤ (IG : ℝ) := by
    have h1 : 1 / Δ = (den : ℝ) / (g_num : ℝ) := by rw [hΔ_val, one_div_div]
    rw [h1]; exact hIG_lo
  have hIG_le_2invΔ : (IG : ℝ) ≤ 2 / Δ := by
    have h1 : 2 / Δ = 2 * ((den : ℝ) / (g_num : ℝ)) := by
      rw [hΔ_val]; field_simp [ne_of_gt hd_pos, ne_of_gt hg_pos]
    rw [h1]; exact hIG_hi
  have hec_eq : (ec_inv : ℝ) = 1 / ε_c := by
    dsimp [ec_inv, strongEcInv, ε_c]
    rw [Nat.cast_add, Nat.cast_ofNat, one_div, inv_inv]
  have hec_pos : 0 < ε_c := by dsimp [ε_c]; positivity
  have hes_pos : 0 < ε_s := Real.exp_pos _
  have hlog_es : Real.log (1 / ε_s) = (es_log : ℝ) := by
    dsimp [ε_s, es_log, strongEsLog]
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp, Nat.cast_add, Nat.cast_one]
  -- Part 1: Query upper bound!
  have hQueryBound :
      (((min (R * q) M : ℕ) : ℝ) ≤
        (q : ℝ) *
          (1024 * (2 : ℝ) ^ q / (Δ ^ 2 * ε_c) +
            2048 * (4 : ℝ) ^ q * (1 + Real.log (1 / ε_s)) / Δ ^ 3)) := by
    have hmin : ((min (R * q) M : ℕ) : ℝ) ≤ (q : ℝ) * (R : ℝ) := by
      have h1 : min (R * q) M ≤ R * q := Nat.min_le_left _ _
      have h2 : ((min (R * q) M : ℕ) : ℝ) ≤ ((R * q : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_mul, mul_comm (R : ℝ) (q : ℝ)] at h2
      exact h2
    refine le_trans hmin (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg q))
    have hR_real : (R : ℝ) ≤ 2 * (R_tgt : ℝ) := by exact_mod_cast hR_le_2Rtgt
    have hRtgt_real : (R_tgt : ℝ) =
        128 * (2 : ℝ) ^ q * (IG : ℝ) ^ 2 * (ec_inv : ℝ) +
          128 * (4 : ℝ) ^ q * (IG : ℝ) ^ 3 * (1 + (es_log : ℝ)) := by
      dsimp [R_tgt, strongRTarget, m_mom, strongMoment]
      push_cast
      ring
    have hIG_sq : (IG : ℝ) ^ 2 ≤ 4 / Δ ^ 2 := by
      calc (IG : ℝ) ^ 2 ≤ (2 / Δ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg IG) hIG_le_2invΔ 2
        _ = 4 / Δ ^ 2 := by rw [div_pow]; norm_num
    have hIG_cu : (IG : ℝ) ^ 3 ≤ 8 / Δ ^ 3 := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg IG) hIG_le_2invΔ 3
      calc (IG : ℝ) ^ 3 ≤ (2 / Δ) ^ 3 := h1
        _ = 8 / Δ ^ 3 := by rw [div_pow]; norm_num
    rw [hlog_es]
    have hterm1 :
        2 * (128 * (2 : ℝ) ^ q * (IG : ℝ) ^ 2 * (ec_inv : ℝ)) ≤
          1024 * (2 : ℝ) ^ q / (Δ ^ 2 * ε_c) := by
      rw [hec_eq]
      calc 2 * (128 * (2 : ℝ) ^ q * (IG : ℝ) ^ 2 * (1 / ε_c))
          = (256 * (2 : ℝ) ^ q * (1 / ε_c)) * (IG : ℝ) ^ 2 := by ring
        _ ≤ (256 * (2 : ℝ) ^ q * (1 / ε_c)) * (4 / Δ ^ 2) :=
            mul_le_mul_of_nonneg_left hIG_sq (by positivity)
        _ = 1024 * (2 : ℝ) ^ q / (Δ ^ 2 * ε_c) := by
            field_simp [ne_of_gt hΔ_pos, ne_of_gt hec_pos]; ring
    have hterm2 :
        2 * (128 * (4 : ℝ) ^ q * (IG : ℝ) ^ 3 * (1 + (es_log : ℝ))) ≤
          2048 * (4 : ℝ) ^ q * (1 + (es_log : ℝ)) / Δ ^ 3 := by
      calc 2 * (128 * (4 : ℝ) ^ q * (IG : ℝ) ^ 3 * (1 + (es_log : ℝ)))
          = (256 * (4 : ℝ) ^ q * (1 + (es_log : ℝ))) * (IG : ℝ) ^ 3 := by ring
        _ ≤ (256 * (4 : ℝ) ^ q * (1 + (es_log : ℝ))) * (8 / Δ ^ 3) :=
            mul_le_mul_of_nonneg_left hIG_cu (by positivity)
        _ = 2048 * (4 : ℝ) ^ q * (1 + (es_log : ℝ)) / Δ ^ 3 := by
            field_simp [ne_of_gt hΔ_pos]; ring
    linarith
  -- Shared setup for `E_T`, `M_S`, and the Marriott–Watrous threshold & tail bound!
  have hp_le1 : ∀ ω : Ω, p ω ≤ 1 := fun ω => by
    rw [← hp1]; exact Finset.single_le_sum (fun x _ => hp0 x) (Finset.mem_univ ω)
  let E_T : Ω → Matrix ι ι ℂ := fun ω => (((1 - (1 - p ω) ^ T : ℝ)) : ℂ) • E ω
  let sc : ℝ := ((2 : ℝ) ^ q)⁻¹
  have hsc_pos : 0 < sc := by dsimp [sc]; positivity
  have hsc_le1 : sc ≤ 1 := by
    dsimp [sc]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  let E_scaled : Ω → Matrix ι ι ℂ := fun ω => (sc : ℂ) • E_T ω
  have hET0 : ∀ ω : Ω, (E_T ω).PosSemidef := fun ω => by
    have h0 : 0 ≤ 1 - (1 - p ω) ^ T := by
      have : (1 - p ω) ^ T ≤ 1 := pow_le_one₀ (by linarith [hp_le1 ω]) (by linarith [hp0 ω])
      linarith
    exact posSemidef_ofReal_smul (hE0 ω) h0
  have hET1 : ∀ ω : Ω, (1 - E_T ω).PosSemidef := fun ω => by
    have ha0 : 0 ≤ (1 - p ω) ^ T := pow_nonneg (by linarith [hp_le1 ω]) T
    have hEq : 1 - E_T ω = (1 - E ω) + (((1 - p ω) ^ T : ℝ) : ℂ) • E ω := by
      ext i j; simp [E_T]; ring
    rw [hEq]
    exact (hE1 ω).add (posSemidef_ofReal_smul (hE0 ω) ha0)
  have hEsc0 : ∀ ω : Ω, (E_scaled ω).PosSemidef := fun ω =>
    posSemidef_ofReal_smul (hET0 ω) (le_of_lt hsc_pos)
  have hEsc1 : ∀ ω : Ω, (1 - E_scaled ω).PosSemidef := fun ω => by
    have hEq : 1 - E_scaled ω =
        (((1 - sc : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) + (sc : ℂ) • (1 - E_T ω) := by
      ext i j; simp [E_scaled]; ring
    rw [hEq]
    exact (posSemidef_ofReal_smul Matrix.PosSemidef.one (by linarith [hsc_le1])).add
      (posSemidef_ofReal_smul (hET1 ω) (le_of_lt hsc_pos))
  have hMS_psd : ∀ S : Fin R → Ω, (empHam R E_scaled S).PosSemidef :=
    fun S => empHam_scaled_trunc_posSemidef (q := q) (R := R) (T := T) hp0 hp1 hE0 S
  have hMS_le1 : ∀ S : Fin R → Ω, (1 - empHam R E_scaled S).PosSemidef := fun S => by
    have hEq : 1 - empHam R E_scaled S = empHam R (fun ω => 1 - E_scaled ω) S := by
      ext i j
      simp only [empHam, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      have hcard : (∑ _r : Fin R, (1 : ℂ)) = (R : ℂ) := by simp
      have hRne : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.one_apply_eq, Finset.sum_sub_distrib, hcard]
        rw [mul_sub, inv_mul_cancel₀ hRne]
      · simp [Matrix.one_apply_ne hij]
    rw [hEq]
    exact empHam_posSemidef hEsc1 S
  -- Marriott–Watrous threshold identity & exponential tail bound `exp(-(2N) Δ_mw^2 / 4)`!
  let τ_mw : ℝ := sc ^ 2 * ((3 * s_x + 5 * c_x) / 8)
  let Δ_mw : ℝ := sc ^ 2 * (Δ / 8)
  have hΔ_mw_pos : 0 < Δ_mw := by dsimp [Δ_mw]; positivity
  have hΔ_mw_le1 : Δ_mw ≤ 1 := by
    dsimp [Δ_mw]
    have hsc2 : sc ^ 2 ≤ 1 := pow_le_one₀ (le_of_lt hsc_pos) hsc_le1
    have hd8 : Δ / 8 ≤ 1 := by linarith
    calc sc ^ 2 * (Δ / 8) ≤ 1 * 1 := mul_le_mul hsc2 hd8 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hsc2_eq : sc ^ 2 = ((4 : ℝ) ^ q)⁻¹ := by
    dsimp [sc]
    rw [inv_pow, ← pow_mul, mul_comm q 2, pow_mul]
    norm_num
  have h4q_ne : (4 : ℝ) ^ q ≠ 0 := pow_ne_zero q (by norm_num)
  have hk_eq : (k_th : ℝ) = ((2 * N : ℕ) : ℝ) * τ_mw := by
    rw [hk_th_eq, hN_eq]
    dsimp [strongKThresh, strongN, τ_mw, s_x, c_x]
    rw [hsc2_eq]
    push_cast
    set F4 : ℝ := (4 : ℝ) ^ q
    set D0 : ℝ := (den : ℝ)
    set M0 : ℝ := (strongM0 q den ec_err es_exp : ℝ)
    have hD0 : D0 ≠ 0 := ne_of_gt hd_pos
    have hF0 : F4 ≠ 0 := h4q_ne
    field_simp [hD0, hF0]
    ring
  have hMW_exp_bound :
      Real.exp (- (((2 * N : ℕ) : ℝ) * Δ_mw ^ 2 / 4)) ≤ min (ε_c / 2) (ε_s / 2) := by
    have hexp_arg : (2 * (ec_inv : ℝ) + 1 + (es_log : ℝ)) ≤
        ((2 * N : ℕ) : ℝ) * Δ_mw ^ 2 / 4 := by
      have hlhs_eq : ((2 * N : ℕ) : ℝ) * Δ_mw ^ 2 / 4 =
          (g_num : ℝ) ^ 2 * (2 * (ec_inv : ℝ) + 1 + (es_log : ℝ)) := by
        rw [hN_eq]
        dsimp [strongN, strongM0, ec_inv, es_log, Δ_mw]
        rw [hsc2_eq, hΔ_val]
        push_cast
        set F4 : ℝ := (4 : ℝ) ^ q
        set D0 : ℝ := (den : ℝ)
        set L0 : ℝ := 2 * (strongEcInv ec_err : ℝ) + 1 + (strongEsLog es_exp : ℝ)
        have hD0 : D0 ≠ 0 := ne_of_gt hd_pos
        have hF0 : F4 ≠ 0 := h4q_ne
        field_simp [hD0, hF0]
        ring
      rw [hlhs_eq]
      have hg1r : (1 : ℝ) ≤ (g_num : ℝ) := by exact_mod_cast hg1
      have hg2 : (1 : ℝ) ≤ (g_num : ℝ) ^ 2 := by
        simpa [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hg1r 2
      exact le_mul_of_one_le_left (by positivity) hg2
    have hexp_le : Real.exp (- (((2 * N : ℕ) : ℝ) * Δ_mw ^ 2 / 4)) ≤
        Real.exp (- (2 * (ec_inv : ℝ) + 1 + (es_log : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    refine le_trans hexp_le (le_min ?_ ?_)
    · have h1 : Real.exp (- (2 * (ec_inv : ℝ) + 1 + (es_log : ℝ))) ≤
          Real.exp (- (2 * (ec_inv : ℝ))) :=
        Real.exp_le_exp.mpr (by
          have : (0 : ℝ) ≤ (es_log : ℝ) := Nat.cast_nonneg es_log
          linarith)
      refine le_trans h1 ?_
      rw [Real.exp_neg, hec_eq]
      have hu : 2 / ε_c ≤ Real.exp (2 * (1 / ε_c)) := by
        have ha := Real.add_one_le_exp (2 * (1 / ε_c))
        have hrew : 2 * (1 / ε_c) = 2 / ε_c := by ring
        linarith
      have hu_pos : 0 < 2 / ε_c := by positivity
      have hinv := inv_anti₀ hu_pos hu
      have hinv_lhs : (2 / ε_c)⁻¹ = ε_c / 2 := by field_simp [ne_of_gt hec_pos]
      rwa [hinv_lhs] at hinv
    · have h1 : Real.exp (- (2 * (ec_inv : ℝ) + 1 + (es_log : ℝ))) ≤
          Real.exp (- (1 + (es_log : ℝ))) :=
        Real.exp_le_exp.mpr (by
          have : (0 : ℝ) ≤ (ec_inv : ℝ) := Nat.cast_nonneg ec_inv
          linarith)
      refine le_trans h1 ?_
      have hsplit : - (1 + (es_log : ℝ)) = (- 1) + (- ((es_exp : ℝ) + 1)) := by
        dsimp [es_log, strongEsLog]; push_cast; ring
      rw [hsplit, Real.exp_add, Real.exp_neg 1]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by
        have ha := Real.add_one_le_exp (1 : ℝ)
        linarith
      have he1_inv : (Real.exp 1)⁻¹ ≤ (1 : ℝ) / 2 := by
        have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) he1
        simpa using this
      calc (Real.exp 1)⁻¹ * Real.exp (- ((es_exp : ℝ) + 1))
          ≤ (1 / 2) * ε_s := mul_le_mul_of_nonneg_right he1_inv (le_of_lt hes_pos)
        _ = ε_s / 2 := by ring
  refine ⟨hQueryBound, ?_⟩
  -- Part 2: YES completeness + shared pure witness + maximally-mixed state lower bound!
  intro c_in hcin hEx
  obtain ⟨ψ, hψ, lam₀, hlam₀_ge, hEig₀, hPureTr₀⟩ :=
    exists_top_unit_eigenvector hH₀_psd.isHermitian hEx
  have hlam₀_cx : c_x ≤ lam₀ := le_trans hcin hlam₀_ge
  have hPureAccept₀ : c_in ≤ (H₀ * (DensityMatrix.pureVec hψ).mat).trace.re := by
    rw [hPureTr₀]; exact hlam₀_ge
  -- Suffices to prove `1 - ε_c ≤ (H_NA * (pureVec hψ).mat).trace.re`!
  suffices hPureNA : 1 - ε_c ≤ (H_NA * (DensityMatrix.pureVec hψ).mat).trace.re by
    refine ⟨⟨ψ, hψ, hPureAccept₀, hPureNA⟩, ?_⟩
    exact trace_mul_uniform_ge_of_pureVec hH_NA_psd hψ hPureNA
  rw [hCompiledTrace (DensityMatrix.pureVec hψ)]
  -- `1 - ∑ S, iidWeight S * f S = ∑ S, iidWeight S * (1 - f S)`
  have h1_sub_avg :
      1 - (∑ S : Fin R → Ω, iidWeight R p S *
        mwBinomFilterTrace (hMS_psd S).isHermitian (2 * N) k_th (DensityMatrix.pureVec hψ)) =
      ∑ S : Fin R → Ω, iidWeight R p S *
        (1 - mwBinomFilterTrace (hMS_psd S).isHermitian (2 * N) k_th
          (DensityMatrix.pureVec hψ)) := by
    conv_lhs => arg 1; rw [← sum_iidWeight_eq_one (R := R) hp1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => by ring
  suffices hFailLe :
      (∑ S : Fin R → Ω, iidWeight R p S *
        (1 - mwBinomFilterTrace (hMS_psd S).isHermitian (2 * N) k_th
          (DensityMatrix.pureVec hψ))) ≤ ε_c by
    linarith
  -- Apply `one_sub_mwBinomFilterTrace_pure_le` on each sample `S`!
  have hSampleFail : ∀ S : Fin R → Ω,
      1 - mwBinomFilterTrace (hMS_psd S).isHermitian (2 * N) k_th (DensityMatrix.pureVec hψ) ≤
        spectralLowWeight (hMS_psd S).isHermitian (τ_mw + Δ_mw) ψ + ε_c / 2 := fun S => by
    have h1 := one_sub_mwBinomFilterTrace_pure_le (hMS_psd S) (hMS_le1 S) (2 * N) k_th
      hk_eq hΔ_mw_pos hΔ_mw_le1 hψ
    have h2 : Real.exp (- (((2 * N : ℕ) : ℝ) * Δ_mw ^ 2 / 4)) ≤ ε_c / 2 :=
      le_trans hMW_exp_bound (min_le_left _ _)
    linarith
  -- Bound `spectralLowWeight (hMS_psd S).isHermitian (τ_mw + Δ_mw) ψ` via `meanHam p (sc • E)`!
  let H_target : Matrix ι ι ℂ := (sc : ℂ) • meanHam p E
  let lam_sc : ℝ := sc ^ 2 * lam₀
  have hEig_target : H_target *ᵥ ψ = (lam_sc : ℂ) • ψ := by
    dsimp [H_target, lam_sc]
    rw [hMeanE, Matrix.smul_mulVec, Matrix.smul_mulVec, hEig₀]
    ext a
    simp [sc]
    ring
  have hτ_plus : τ_mw + Δ_mw = sc ^ 2 * c_x - sc ^ 2 * (Δ / 4) := by
    dsimp [τ_mw, Δ_mw, Δ]; ring
  have hc0_le_lam : sc ^ 2 * c_x ≤ lam_sc :=
    mul_le_mul_of_nonneg_left hlam₀_cx (sq_nonneg sc)
  have hgap_sc_pos : 0 < sc ^ 2 * (Δ / 4) := by positivity
  have hLow_pt : ∀ S : Fin R → Ω,
      spectralLowWeight (hMS_psd S).isHermitian (τ_mw + Δ_mw) ψ ≤
        (16 / (sc ^ 2 * Δ ^ 2)) *
          (2 * l2Norm ((empHam R E S - meanHam p E) *ᵥ ψ) ^ 2 +
           2 * l2Norm ((empHam R E_T S - empHam R E S) *ᵥ ψ) ^ 2) := fun S => by
    rw [hτ_plus]
    have hsl := spectralLowWeight_le_norm_sq_div (hMS_psd S).isHermitian
      hEig_target hc0_le_lam hgap_sc_pos
    have hfactor : empHam R E_scaled S - H_target =
        (sc : ℂ) • (empHam R E_T S - meanHam p E) := by
      ext a b
      simp only [empHam, E_scaled, H_target, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.sum_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hfactor, Matrix.smul_mulVec, l2Norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hsc_pos, mul_pow] at hsl
    have htri := l2Norm_sub_sq_le_two (empHam R E_T S *ᵥ ψ) (empHam R E S *ᵥ ψ)
      (meanHam p E *ᵥ ψ)
    rw [← Matrix.sub_mulVec, ← Matrix.sub_mulVec, ← Matrix.sub_mulVec, add_comm] at htri
    have hdiv_eq :
        sc ^ 2 * l2Norm ((empHam R E_T S - meanHam p E) *ᵥ ψ) ^ 2 /
          (sc ^ 2 * (Δ / 4)) ^ 2 =
        (16 / (sc ^ 2 * Δ ^ 2)) * l2Norm ((empHam R E_T S - meanHam p E) *ᵥ ψ) ^ 2 := by
      field_simp [ne_of_gt hsc_pos, ne_of_gt hΔ_pos]; ring
    rw [hdiv_eq] at hsl
    exact le_trans hsl (mul_le_mul_of_nonneg_left htri (by positivity))
  -- Bound the first `ℓ²` variance expectation via `expected_empirical_eigenvector_l2_sq_le`!
  have hEig_E : meanHam p E *ᵥ ψ = ((sc * lam₀ : ℝ) : ℂ) • ψ := by
    rw [hMeanE, Matrix.smul_mulVec, hEig₀]
    ext a; simp [sc]; ring
  have hlam0_le1 : lam₀ ≤ 1 := by
    rw [← hPureTr₀]; exact hH₀_prob (DensityMatrix.pureVec hψ)
  have hVar1 :
      (∑ S : Fin R → Ω, iidWeight R p S *
        l2Norm ((empHam R E S - meanHam p E) *ᵥ ψ) ^ 2) ≤ sc / (R : ℝ) := by
    have hv := expected_empirical_eigenvector_l2_sq_le hR1 hp0 hp1 hE0 hE1 hψ hEig_E
    have hmin_le : min (sc * lam₀) (1 / 4) ≤ sc :=
      le_trans (min_le_left _ _) (mul_le_of_le_one_right (le_of_lt hsc_pos) hlam0_le1)
    exact le_trans hv (div_le_div_of_nonneg_right hmin_le (le_of_lt hR_pos))
  -- Bound the truncation `ℓ²` expectation via `prob_mul_one_sub_pow_le`!
  have hψ_l2 : l2Norm ψ = 1 := by
    have hsq : l2Norm ψ ^ 2 = 1 := by rw [l2Norm_sq, hψ]
    have hsqrt := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (l2Norm_nonneg ψ), Real.sqrt_one] at hsqrt
  have hE_norm1 : ∀ ω : Ω, OpNormLe (E ω) 1 :=
    fun ω => opNormLe_one_of_posSemidef_le_one (hE0 ω) (hE1 ω)
  have hTrunc_pt : ∀ S : Fin R → Ω,
      l2Norm ((empHam R E_T S - empHam R E S) *ᵥ ψ) ^ 2 ≤
        (R : ℝ)⁻¹ * ∑ r : Fin R, (1 - p (S r)) ^ T := fun S => by
    have hvec : (empHam R E_T S - empHam R E S) *ᵥ ψ =
        (- ((R : ℂ)⁻¹)) • ∑ r : Fin R, (((1 - p (S r)) ^ T : ℝ) : ℂ) • (E (S r) *ᵥ ψ) := by
      ext a
      simp only [empHam, E_T, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec,
        Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by push_cast; ring
    have hl_le : l2Norm ((empHam R E_T S - empHam R E S) *ᵥ ψ) ≤
        (R : ℝ)⁻¹ * ∑ r : Fin R, (1 - p (S r)) ^ T := by
      rw [hvec, l2Norm_smul, norm_neg, norm_inv, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt hR_pos))
      calc l2Norm (∑ r : Fin R, (((1 - p (S r)) ^ T : ℝ) : ℂ) • (E (S r) *ᵥ ψ))
          ≤ ∑ r : Fin R, l2Norm ((((1 - p (S r)) ^ T : ℝ) : ℂ) • (E (S r) *ᵥ ψ)) :=
            l2Norm_sum_le _ _
        _ ≤ ∑ r : Fin R, (1 - p (S r)) ^ T := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [l2Norm_smul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (pow_nonneg (by linarith [hp_le1 (S r)]) T)]
            have he1 := (hE_norm1 (S r)).2 ψ
            rw [hψ_l2, mul_one] at he1
            exact mul_le_of_le_one_right (pow_nonneg (by linarith [hp_le1 (S r)]) T) he1
    have hu_le1 : (R : ℝ)⁻¹ * (∑ r : Fin R, (1 - p (S r)) ^ T) ≤ 1 := by
      have hsum_le : (∑ r : Fin R, (1 - p (S r)) ^ T) ≤ ∑ _r : Fin R, (1 : ℝ) :=
        Finset.sum_le_sum fun r _ =>
          pow_le_one₀ (by linarith [hp_le1 (S r)]) (by linarith [hp0 (S r)])
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at hsum_le
      calc (R : ℝ)⁻¹ * (∑ r : Fin R, (1 - p (S r)) ^ T)
          ≤ (R : ℝ)⁻¹ * (R : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hR_pos))
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hR_pos)
    have hl_nn := l2Norm_nonneg ((empHam R E_T S - empHam R E S) *ᵥ ψ)
    calc l2Norm ((empHam R E_T S - empHam R E S) *ᵥ ψ) ^ 2
        ≤ ((R : ℝ)⁻¹ * ∑ r : Fin R, (1 - p (S r)) ^ T) ^ 2 :=
          pow_le_pow_left₀ hl_nn hl_le 2
      _ ≤ (R : ℝ)⁻¹ * ∑ r : Fin R, (1 - p (S r)) ^ T := by
          rw [sq]
          exact mul_le_of_le_one_right (le_trans hl_nn hl_le) hu_le1
  have hTruncAvg :
      (∑ S : Fin R → Ω, iidWeight R p S *
        l2Norm ((empHam R E_T S - empHam R E S) *ᵥ ψ) ^ 2) ≤
        ((M : ℝ) ^ q) / ((T : ℝ) + 1) := by
    calc (∑ S : Fin R → Ω, iidWeight R p S *
            l2Norm ((empHam R E_T S - empHam R E S) *ᵥ ψ) ^ 2)
        ≤ ∑ S : Fin R → Ω, iidWeight R p S *
            ((R : ℝ)⁻¹ * ∑ r : Fin R, (1 - p (S r)) ^ T) :=
          Finset.sum_le_sum fun S _ =>
            mul_le_mul_of_nonneg_left (hTrunc_pt S) (iidWeight_nonneg hp0 S)
      _ = (R : ℝ)⁻¹ * ∑ r : Fin R, ∑ S : Fin R → Ω,
            iidWeight R p S * (1 - p (S r)) ^ T := by
          conv_lhs =>
            arg 2; ext S
            rw [← mul_assoc, mul_comm (iidWeight R p S) (R : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (R : ℝ)⁻¹ * ∑ _r : Fin R, ∑ ω : Ω, p ω * (1 - p ω) ^ T := by
          congr 1
          refine Finset.sum_congr rfl fun r _ =>
            sum_iidWeight_single_real hp1 r (fun ω => (1 - p ω) ^ T)
      _ = ∑ ω : Ω, p ω * (1 - p ω) ^ T := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hR_pos), one_mul]
      _ ≤ ∑ _ω : Ω, (1 / ((T : ℝ) + 1)) :=
          Finset.sum_le_sum fun ω _ => prob_mul_one_sub_pow_le (hp0 ω) (hp_le1 ω) T
      _ = (Fintype.card Ω : ℝ) / ((T : ℝ) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ ((M : ℝ) ^ q) / ((T : ℝ) + 1) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hΩ_card
  -- Combine both `ℓ²` terms to get `𝔼[spectralLowWeight] ≤ ε_c / 4 + ε_c / 4 = ε_c / 2`!
  have hTerm1_le : (32 / (sc ^ 2 * Δ ^ 2)) * (sc / (R : ℝ)) ≤ ε_c / 4 := by
    have hR_ge : 128 * (2 : ℝ) ^ q / (Δ ^ 2 * ε_c) ≤ (R : ℝ) := by
      have h1 : 128 * 2 ^ q * IG ^ 2 * ec_inv ≤ R := by
        dsimp [R_tgt, strongRTarget, IG, ec_inv, m_mom] at hRtgt_le_R ⊢
        omega
      have h1r : (128 : ℝ) * (2 : ℝ) ^ q * (IG : ℝ) ^ 2 * (ec_inv : ℝ) ≤ (R : ℝ) := by
        exact_mod_cast h1
      rw [hec_eq] at h1r
      have hIG2_lo : (1 / Δ) ^ 2 ≤ (IG : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hIG_ge_invΔ 2
      have h2 : 128 * (2 : ℝ) ^ q / (Δ ^ 2 * ε_c) ≤
          128 * (2 : ℝ) ^ q * (IG : ℝ) ^ 2 * (1 / ε_c) := by
        calc 128 * (2 : ℝ) ^ q / (Δ ^ 2 * ε_c)
            = (128 * (2 : ℝ) ^ q * (1 / ε_c)) * (1 / Δ) ^ 2 := by
              field_simp [ne_of_gt hΔ_pos, ne_of_gt hec_pos]
          _ ≤ (128 * (2 : ℝ) ^ q * (1 / ε_c)) * (IG : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hIG2_lo (by positivity)
          _ = 128 * (2 : ℝ) ^ q * (IG : ℝ) ^ 2 * (1 / ε_c) := by ring
      exact le_trans h2 h1r
    have hsc_rew : (32 / (sc ^ 2 * Δ ^ 2)) * (sc / (R : ℝ)) =
        (32 * (2 : ℝ) ^ q / Δ ^ 2) / (R : ℝ) := by
      dsimp [sc]
      have h2q_ne : (2 : ℝ) ^ q ≠ 0 := pow_ne_zero q (by norm_num)
      field_simp [h2q_ne, ne_of_gt hΔ_pos, ne_of_gt hR_pos]
    rw [hsc_rew, div_le_iff₀ hR_pos]
    calc 32 * (2 : ℝ) ^ q / Δ ^ 2
        = (ε_c / 4) * (128 * (2 : ℝ) ^ q / (Δ ^ 2 * ε_c)) := by
            field_simp [ne_of_gt hΔ_pos, ne_of_gt hec_pos]; ring
      _ ≤ (ε_c / 4) * (R : ℝ) := mul_le_mul_of_nonneg_left hR_ge (by positivity)
  have hTerm2_le :
      (32 / (sc ^ 2 * Δ ^ 2)) * (((M : ℝ) ^ q) / ((T : ℝ) + 1)) ≤ ε_c / 4 := by
    have hsc_rew : 32 / (sc ^ 2 * Δ ^ 2) = 32 * (4 : ℝ) ^ q / Δ ^ 2 := by
      dsimp [sc]
      have h4q : ((4 : ℝ) ^ q) = ((2 : ℝ) ^ q) ^ 2 := by
        rw [← pow_mul, mul_comm q 2, pow_mul]; norm_num
      rw [h4q]
      have h2q_ne : (2 : ℝ) ^ q ≠ 0 := pow_ne_zero q (by norm_num)
      field_simp [h2q_ne, ne_of_gt hΔ_pos]
    rw [hsc_rew]
    have hT1_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    have hden_ge : 1 / Δ ^ 2 ≤ (den : ℝ) ^ 2 := by
      have h1 : 1 / Δ ≤ (den : ℝ) := by
        rw [hΔ_val, one_div_div]
        exact div_le_self (Nat.cast_nonneg den) (by exact_mod_cast hg1)
      simpa [one_pow] using pow_le_pow_left₀ (by positivity) h1 2
    have hT_ge : 128 * (4 : ℝ) ^ q * (M : ℝ) ^ q / (Δ ^ 2 * ε_c) ≤ (T : ℝ) + 1 := by
      have hTr : (T : ℝ) =
          128 * (4 : ℝ) ^ q * (M : ℝ) ^ q * (den : ℝ) ^ 2 * (1 / ε_c) := by
        rw [hT_eq]
        dsimp [strongT, ec_inv]
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hec_eq]
        push_cast; ring
      have hbase : 128 * (4 : ℝ) ^ q * (M : ℝ) ^ q / (Δ ^ 2 * ε_c) ≤ (T : ℝ) := by
        rw [hTr]
        calc 128 * (4 : ℝ) ^ q * (M : ℝ) ^ q / (Δ ^ 2 * ε_c)
            = (128 * (4 : ℝ) ^ q * (M : ℝ) ^ q * (1 / ε_c)) * (1 / Δ ^ 2) := by
              field_simp [ne_of_gt hΔ_pos, ne_of_gt hec_pos]
          _ ≤ (128 * (4 : ℝ) ^ q * (M : ℝ) ^ q * (1 / ε_c)) * (den : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left hden_ge (by positivity)
          _ = 128 * (4 : ℝ) ^ q * (M : ℝ) ^ q * (den : ℝ) ^ 2 * (1 / ε_c) := by ring
      linarith
    calc (32 * (4 : ℝ) ^ q / Δ ^ 2) * ((M : ℝ) ^ q / ((T : ℝ) + 1))
        = (32 * (4 : ℝ) ^ q * (M : ℝ) ^ q / Δ ^ 2) / ((T : ℝ) + 1) := by ring
      _ ≤ ε_c / 4 := by
          rw [div_le_iff₀ hT1_pos]
          calc 32 * (4 : ℝ) ^ q * (M : ℝ) ^ q / Δ ^ 2
              = (ε_c / 4) * (128 * (4 : ℝ) ^ q * (M : ℝ) ^ q / (Δ ^ 2 * ε_c)) := by
                  field_simp [ne_of_gt hΔ_pos, ne_of_gt hec_pos]; ring
            _ ≤ (ε_c / 4) * ((T : ℝ) + 1) :=
                mul_le_mul_of_nonneg_left hT_ge (by positivity)
  -- Final assembly for `hFailLe`!
  calc (∑ S : Fin R → Ω, iidWeight R p S *
          (1 - mwBinomFilterTrace (hMS_psd S).isHermitian (2 * N) k_th
            (DensityMatrix.pureVec hψ)))
      ≤ ∑ S : Fin R → Ω, iidWeight R p S *
          (spectralLowWeight (hMS_psd S).isHermitian (τ_mw + Δ_mw) ψ + ε_c / 2) :=
        Finset.sum_le_sum fun S _ =>
          mul_le_mul_of_nonneg_left (hSampleFail S) (iidWeight_nonneg hp0 S)
    _ ≤ ∑ S : Fin R → Ω, iidWeight R p S *
          ((16 / (sc ^ 2 * Δ ^ 2)) *
            (2 * l2Norm ((empHam R E S - meanHam p E) *ᵥ ψ) ^ 2 +
             2 * l2Norm ((empHam R E_T S - empHam R E S) *ᵥ ψ) ^ 2) + ε_c / 2) :=
        Finset.sum_le_sum fun S _ =>
          mul_le_mul_of_nonneg_left (by linarith [hLow_pt S]) (iidWeight_nonneg hp0 S)
    _ = (32 / (sc ^ 2 * Δ ^ 2)) *
          (∑ S : Fin R → Ω, iidWeight R p S *
            l2Norm ((empHam R E S - meanHam p E) *ᵥ ψ) ^ 2) +
        (32 / (sc ^ 2 * Δ ^ 2)) *
          (∑ S : Fin R → Ω, iidWeight R p S *
            l2Norm ((empHam R E_T S - empHam R E S) *ᵥ ψ) ^ 2) +
        (∑ S : Fin R → Ω, iidWeight R p S) * (ε_c / 2) := by
          conv_rhs =>
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
              ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun S _ => by ring
    _ ≤ ε_c / 4 + ε_c / 4 + 1 * (ε_c / 2) := by
          rw [sum_iidWeight_eq_one hp1]
          have hc1 : 0 ≤ 32 / (sc ^ 2 * Δ ^ 2) := by positivity
          have ha := le_trans (mul_le_mul_of_nonneg_left hVar1 hc1) hTerm1_le
          have hb := le_trans (mul_le_mul_of_nonneg_left hTruncAvg hc1) hTerm2_le
          linarith
    _ = ε_c := by ring

/-- Schedule-parameterized Part 3 (NO universal mixed-state soundness `≤ ε_s`). -/
private theorem strong_error_reduction_no
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {q M s_num c_num den ec_err es_exp R T N k_th : ℕ}
    (hsc : s_num < c_num) (hcd : c_num ≤ den)
    (hR_eq : R = strongR q s_num c_num den ec_err es_exp)
    (hT_eq : T = strongT q M den ec_err)
    (hN_eq : N = strongN q den ec_err es_exp)
    (hk_th_eq : k_th = strongKThresh q s_num c_num den ec_err es_exp)
    {p : Ω → ℝ} (hp0 : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω : Ω, p ω = 1)
    {H₀ : Matrix ι ι ℂ}
    {E : Ω → Matrix ι ι ℂ} (hE0 : ∀ ω, (E ω).PosSemidef) (hE1 : ∀ ω, (1 - E ω).PosSemidef)
    (hMeanE : meanHam p E = (((2 : ℝ) ^ q)⁻¹ : ℂ) • H₀)
    {H_NA : Matrix ι ι ℂ}
    (hCompiledTrace : ∀ ξ : DensityMatrix ι,
      (H_NA * ξ.mat).trace.re =
        ∑ S : Fin R → Ω, iidWeight R p S *
          mwBinomFilterTrace
            (empHam_scaled_trunc_posSemidef (q := q) (R := R) (T := T) hp0 hp1 hE0 S).isHermitian
            (2 * N) k_th ξ) :
    let s_x : ℝ := (s_num : ℝ) / (den : ℝ)
    let ε_s : ℝ := Real.exp (- ((es_exp : ℝ) + 1))
    ∀ s_in : ℝ, s_in ≤ s_x →
      (∀ ξ : DensityMatrix ι, (H₀ * ξ.mat).trace.re ≤ s_in) →
      ∀ ξ' : DensityMatrix ι, (H_NA * ξ'.mat).trace.re ≤ ε_s := by
  intro s_x ε_s s_in hsin hNo ξ'
  let _ := hT_eq
  let c_x : ℝ := (c_num : ℝ) / (den : ℝ)
  let g_num := c_num - s_num
  have hg1 : 1 ≤ g_num := by omega
  have hd1 : 1 ≤ den := by omega
  have hd_pos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hd1
  obtain ⟨hIG1, _hIGd, hIG_lo, _hIG_hi⟩ := strongInvGap_bounds hsc hcd
  let IG := strongInvGap s_num c_num den
  let ec_inv := strongEcInv ec_err
  let es_log := strongEsLog es_exp
  let m_mom := strongMoment s_num c_num den es_exp
  let R_tgt := strongRTarget q s_num c_num den ec_err es_exp
  have hRtgt1 : 1 ≤ R_tgt := by
    have hpos : 0 < 128 * 2 ^ q * (strongInvGap s_num c_num den) ^ 2 * (ec_err + 2) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.two_pow_pos q))
        (Nat.pow_pos hIG1)) (by omega)
    dsimp [R_tgt, strongRTarget, strongEcInv]
    omega
  have hRtgt_le_R : R_tgt ≤ R := by
    rw [hR_eq]; exact (clog2_pow_bounds hRtgt1).2.1
  have hR1 : 1 ≤ R := le_trans hRtgt1 hRtgt_le_R
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR1
  have hΔ_eq : c_x - s_x = (g_num : ℝ) / (den : ℝ) := by
    dsimp [c_x, s_x, g_num]
    rw [← sub_div, Nat.cast_sub (le_of_lt hsc)]
  let Δ := c_x - s_x
  have hΔ_val : Δ = (g_num : ℝ) / (den : ℝ) := hΔ_eq
  have hΔ_pos : 0 < Δ := by rw [hΔ_val]; positivity
  have hΔ_le1 : Δ ≤ 1 := by
    rw [hΔ_val, div_le_one hd_pos]
    exact_mod_cast (show g_num ≤ den by omega)
  have hIG_ge_invΔ : 1 / Δ ≤ (IG : ℝ) := by
    have h1 : 1 / Δ = (den : ℝ) / (g_num : ℝ) := by rw [hΔ_val, one_div_div]
    rw [h1]; exact hIG_lo
  have hes_pos : 0 < ε_s := Real.exp_pos _
  have hp_le1 : ∀ ω : Ω, p ω ≤ 1 := fun ω => by
    rw [← hp1]; exact Finset.single_le_sum (fun x _ => hp0 x) (Finset.mem_univ ω)
  let E_T : Ω → Matrix ι ι ℂ := fun ω => (((1 - (1 - p ω) ^ T : ℝ)) : ℂ) • E ω
  let sc : ℝ := ((2 : ℝ) ^ q)⁻¹
  have hsc_pos : 0 < sc := by dsimp [sc]; positivity
  have hsc_le1 : sc ≤ 1 := by
    dsimp [sc]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  let E_scaled : Ω → Matrix ι ι ℂ := fun ω => (sc : ℂ) • E_T ω
  have hET0 : ∀ ω : Ω, (E_T ω).PosSemidef := fun ω => by
    have h0 : 0 ≤ 1 - (1 - p ω) ^ T := by
      have : (1 - p ω) ^ T ≤ 1 := pow_le_one₀ (by linarith [hp_le1 ω]) (by linarith [hp0 ω])
      linarith
    exact posSemidef_ofReal_smul (hE0 ω) h0
  have hET1 : ∀ ω : Ω, (1 - E_T ω).PosSemidef := fun ω => by
    have ha0 : 0 ≤ (1 - p ω) ^ T := pow_nonneg (by linarith [hp_le1 ω]) T
    have hEq : 1 - E_T ω = (1 - E ω) + (((1 - p ω) ^ T : ℝ) : ℂ) • E ω := by
      ext i j; simp [E_T]; ring
    rw [hEq]
    exact (hE1 ω).add (posSemidef_ofReal_smul (hE0 ω) ha0)
  have hEsc1 : ∀ ω : Ω, (1 - E_scaled ω).PosSemidef := fun ω => by
    have hEq : 1 - E_scaled ω =
        (((1 - sc : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) + (sc : ℂ) • (1 - E_T ω) := by
      ext i j; simp [E_scaled]; ring
    rw [hEq]
    exact (posSemidef_ofReal_smul Matrix.PosSemidef.one (by linarith [hsc_le1])).add
      (posSemidef_ofReal_smul (hET1 ω) (le_of_lt hsc_pos))
  have hMS_psd : ∀ S : Fin R → Ω, (empHam R E_scaled S).PosSemidef :=
    fun S => empHam_scaled_trunc_posSemidef (q := q) (R := R) (T := T) hp0 hp1 hE0 S
  have hMS_le1 : ∀ S : Fin R → Ω, (1 - empHam R E_scaled S).PosSemidef := fun S => by
    have hEq : 1 - empHam R E_scaled S = empHam R (fun ω => 1 - E_scaled ω) S := by
      ext i j
      simp only [empHam, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      have hcard : (∑ _r : Fin R, (1 : ℂ)) = (R : ℂ) := by simp
      have hRne : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.one_apply_eq, Finset.sum_sub_distrib, hcard]
        rw [mul_sub, inv_mul_cancel₀ hRne]
      · simp [Matrix.one_apply_ne hij]
    rw [hEq]
    exact empHam_posSemidef hEsc1 S
  let τ_mw : ℝ := sc ^ 2 * ((3 * s_x + 5 * c_x) / 8)
  let Δ_mw : ℝ := sc ^ 2 * (Δ / 8)
  have hΔ_mw_pos : 0 < Δ_mw := by dsimp [Δ_mw]; positivity
  have hΔ_mw_le1 : Δ_mw ≤ 1 := by
    dsimp [Δ_mw]
    have hsc2 : sc ^ 2 ≤ 1 := pow_le_one₀ (le_of_lt hsc_pos) hsc_le1
    have hd8 : Δ / 8 ≤ 1 := by linarith
    calc sc ^ 2 * (Δ / 8) ≤ 1 * 1 := mul_le_mul hsc2 hd8 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hsc2_eq : sc ^ 2 = ((4 : ℝ) ^ q)⁻¹ := by
    dsimp [sc]
    rw [inv_pow, ← pow_mul, mul_comm q 2, pow_mul]
    norm_num
  have h4q_ne : (4 : ℝ) ^ q ≠ 0 := pow_ne_zero q (by norm_num)
  have hk_eq : (k_th : ℝ) = ((2 * N : ℕ) : ℝ) * τ_mw := by
    rw [hk_th_eq, hN_eq]
    dsimp [strongKThresh, strongN, τ_mw, s_x, c_x]
    rw [hsc2_eq]
    push_cast
    set F4 : ℝ := (4 : ℝ) ^ q
    set D0 : ℝ := (den : ℝ)
    set M0 : ℝ := (strongM0 q den ec_err es_exp : ℝ)
    have hD0 : D0 ≠ 0 := ne_of_gt hd_pos
    have hF0 : F4 ≠ 0 := h4q_ne
    field_simp [hD0, hF0]
    ring
  have hMW_exp_es :
      Real.exp (- (((2 * N : ℕ) : ℝ) * Δ_mw ^ 2 / 4)) ≤ ε_s / 2 := by
    have hexp_arg : (1 + (es_log : ℝ)) ≤ ((2 * N : ℕ) : ℝ) * Δ_mw ^ 2 / 4 := by
      have hlhs_eq : ((2 * N : ℕ) : ℝ) * Δ_mw ^ 2 / 4 =
          (g_num : ℝ) ^ 2 * (2 * (ec_inv : ℝ) + 1 + (es_log : ℝ)) := by
        rw [hN_eq]
        dsimp [strongN, strongM0, ec_inv, es_log, Δ_mw]
        rw [hsc2_eq, hΔ_val]
        push_cast
        set F4 : ℝ := (4 : ℝ) ^ q
        set D0 : ℝ := (den : ℝ)
        set L0 : ℝ := 2 * (strongEcInv ec_err : ℝ) + 1 + (strongEsLog es_exp : ℝ)
        have hD0 : D0 ≠ 0 := ne_of_gt hd_pos
        have hF0 : F4 ≠ 0 := h4q_ne
        field_simp [hD0, hF0]
        ring
      rw [hlhs_eq]
      have hg1r : (1 : ℝ) ≤ (g_num : ℝ) := by exact_mod_cast hg1
      have hg2 : (1 : ℝ) ≤ (g_num : ℝ) ^ 2 := by
        simpa [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hg1r 2
      have h1 : 2 * (ec_inv : ℝ) + 1 + (es_log : ℝ) ≤
          (g_num : ℝ) ^ 2 * (2 * (ec_inv : ℝ) + 1 + (es_log : ℝ)) :=
        le_mul_of_one_le_left (by positivity) hg2
      have hec_nn : (0 : ℝ) ≤ (ec_inv : ℝ) := Nat.cast_nonneg ec_inv
      linarith
    have h1 : Real.exp (- (((2 * N : ℕ) : ℝ) * Δ_mw ^ 2 / 4)) ≤
        Real.exp (- (1 + (es_log : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    refine le_trans h1 ?_
    have hsplit : - (1 + (es_log : ℝ)) = (- 1) + (- ((es_exp : ℝ) + 1)) := by
      dsimp [es_log, strongEsLog]
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [hsplit, Real.exp_add, Real.exp_neg 1]
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by
      have ha := Real.add_one_le_exp (1 : ℝ); linarith
    have he1_inv : (Real.exp 1)⁻¹ ≤ (1 : ℝ) / 2 := by
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) he1; simpa using this
    calc (Real.exp 1)⁻¹ * Real.exp (- ((es_exp : ℝ) + 1))
        ≤ (1 / 2) * ε_s := mul_le_mul_of_nonneg_right he1_inv (le_of_lt hes_pos)
      _ = ε_s / 2 := by ring
  rw [hCompiledTrace ξ']
  have hSampleSound : ∀ S : Fin R → Ω,
      mwBinomFilterTrace (hMS_psd S).isHermitian (2 * N) k_th ξ' ≤
        spectralHighTrace (hMS_psd S).isHermitian (τ_mw - Δ_mw) ξ' + ε_s / 2 := fun S => by
    have h1 := mwBinomFilterTrace_le (hMS_psd S) (hMS_le1 S) (2 * N) k_th
      hk_eq hΔ_mw_pos hΔ_mw_le1 ξ'
    linarith [hMW_exp_es]
  have hτ_minus : τ_mw - Δ_mw = sc * (sc * s_x + sc * (Δ / 2)) := by
    dsimp [τ_mw, Δ_mw, Δ]; ring
  have hsx_nn : 0 ≤ s_x := by dsimp [s_x]; positivity
  have hτ_minus_pos : 0 < τ_mw - Δ_mw := by
    rw [hτ_minus]; positivity
  -- Bound `OpNormLe (meanHam p E_T) (sc * s_x)` via `E_T ≼ E`!
  have hMeanET_psd : (meanHam p E_T).PosSemidef := meanHam_posSemidef hp0 hET0
  have hMeanET_norm : OpNormLe (meanHam p E_T) (sc * s_x) := by
    refine opNormLe_of_forall_density_le hMeanET_psd (by positivity) fun ρ => ?_
    have hdiff_psd : (meanHam p E - meanHam p E_T).PosSemidef := by
      have hEq : meanHam p E - meanHam p E_T =
          meanHam p (fun ω => (((1 - p ω) ^ T : ℝ) : ℂ) • E ω) := by
        ext a b
        simp only [meanHam, E_T, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ω _ => by push_cast; ring
      rw [hEq]
      exact meanHam_posSemidef hp0 fun ω =>
        posSemidef_ofReal_smul (hE0 ω) (pow_nonneg (by linarith [hp_le1 ω]) T)
    have hnn : 0 ≤ ((meanHam p E - meanHam p E_T)ᴴ * ρ.mat).trace.re :=
      (hsInner_posSemidef_nonneg hdiff_psd ρ.posSemidef).1
    rw [hdiff_psd.isHermitian.eq, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at hnn
    have hMeanE_tr : (meanHam p E * ρ.mat).trace.re ≤ sc * s_x := by
      have hcast_sc : (((2 : ℝ) ^ q)⁻¹ : ℂ) = (sc : ℂ) := by dsimp [sc]; push_cast; rfl
      rw [hMeanE, hcast_sc, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_le_mul_of_nonneg_left (le_trans (hNo ρ) hsin) (le_of_lt hsc_pos)
    linarith
  have hET_norm1 : ∀ ω : Ω, OpNormLe (E_T ω) 1 :=
    fun ω => opNormLe_one_of_posSemidef_le_one (hET0 ω) (hET1 ω)
  have hm_le_2R : m_mom ≤ 2 * R := by
    have h1 : 32 * 4 ^ q * IG ^ 2 * m_mom ≤ R := by
      dsimp [R_tgt, strongRTarget, IG, ec_inv, m_mom] at hRtgt_le_R ⊢; omega
    have h4q : 1 ≤ 4 ^ q := Nat.one_le_pow q 4 (by norm_num)
    have hIG2 : 1 ≤ IG ^ 2 := Nat.one_le_pow 2 IG hIG1
    have h32 : 32 * m_mom ≤ 32 * 4 ^ q * IG ^ 2 * m_mom := by
      have hprod : 1 ≤ 4 ^ q * IG ^ 2 := Nat.mul_le_mul h4q hIG2
      have hm1 : 32 * 1 ≤ 32 * (4 ^ q * IG ^ 2) := Nat.mul_le_mul_left 32 hprod
      rw [Nat.mul_one, ← Nat.mul_assoc] at hm1
      exact Nat.mul_le_mul_right m_mom hm1
    omega
  have hMomNorm := opNormLe_expected_empirical_pow hR1 hm_le_2R hp0 hp1 hET_norm1 hMeanET_norm
  -- Relate `spectralHighTrace (hMS_psd S).isHermitian (τ_mw - Δ_mw) ξ'` to `(empHam R E_T S)^m_mom`!
  have hHigh_pt : ∀ S : Fin R → Ω,
      spectralHighTrace (hMS_psd S).isHermitian (τ_mw - Δ_mw) ξ' ≤
        (((empHam R E_T S) ^ m_mom) * ξ'.mat).trace.re /
          (sc * s_x + sc * (Δ / 2)) ^ m_mom := fun S => by
    have h1 := spectralHighTrace_le_pow_moment (hMS_psd S) hτ_minus_pos m_mom ξ'
    have hscale_emp : empHam R E_scaled S = (sc : ℂ) • empHam R E_T S := by
      ext a b
      simp only [empHam, E_scaled, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hpow_sc : (empHam R E_scaled S) ^ m_mom =
        (((sc ^ m_mom : ℝ) : ℂ)) • ((empHam R E_T S) ^ m_mom) := by
      rw [hscale_emp, smul_pow]; push_cast; rfl
    rw [hpow_sc, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h1
    have hden_eq : (τ_mw - Δ_mw) ^ m_mom =
        sc ^ m_mom * (sc * s_x + sc * (Δ / 2)) ^ m_mom := by
      rw [hτ_minus, mul_pow]
    rw [hden_eq] at h1
    have hsc_m_ne : sc ^ m_mom ≠ 0 := pow_ne_zero m_mom (ne_of_gt hsc_pos)
    rwa [mul_div_mul_left _ _ hsc_m_ne] at h1
  have hHighAvg :
      (∑ S : Fin R → Ω, iidWeight R p S *
        spectralHighTrace (hMS_psd S).isHermitian (τ_mw - Δ_mw) ξ') ≤ ε_s / 2 := by
    have hAvgTr :
        (∑ S : Fin R → Ω, iidWeight R p S *
          ((((empHam R E_T S) ^ m_mom) * ξ'.mat).trace.re /
            (sc * s_x + sc * (Δ / 2)) ^ m_mom)) ≤
        ((sc * s_x + Real.sqrt (2 * (m_mom : ℝ) / (R : ℝ))) /
          (sc * s_x + sc * (Δ / 2))) ^ m_mom := by
      have hsum_tr :
          (∑ S : Fin R → Ω, iidWeight R p S *
            (((empHam R E_T S) ^ m_mom) * ξ'.mat).trace.re) =
          (((∑ S : Fin R → Ω, ((iidWeight R p S : ℝ) : ℂ) • (empHam R E_T S) ^ m_mom) *
            ξ'.mat).trace).re := by
        rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      calc (∑ S : Fin R → Ω, iidWeight R p S *
              ((((empHam R E_T S) ^ m_mom) * ξ'.mat).trace.re /
                (sc * s_x + sc * (Δ / 2)) ^ m_mom))
          = (∑ S : Fin R → Ω, iidWeight R p S *
              (((empHam R E_T S) ^ m_mom) * ξ'.mat).trace.re) /
              (sc * s_x + sc * (Δ / 2)) ^ m_mom := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun S _ => (mul_div_assoc ..).symm
        _ ≤ (sc * s_x + Real.sqrt (2 * (m_mom : ℝ) / (R : ℝ))) ^ m_mom /
              (sc * s_x + sc * (Δ / 2)) ^ m_mom := by
              rw [hsum_tr]
              exact div_le_div_of_nonneg_right
                (trace_mul_density_re_le_of_opNormLe hMomNorm ξ') (by positivity)
        _ = ((sc * s_x + Real.sqrt (2 * (m_mom : ℝ) / (R : ℝ))) /
              (sc * s_x + sc * (Δ / 2))) ^ m_mom := (div_pow ..).symm
    -- Bound `√(2 * m_mom / R) ≤ sc * (Δ / 4)`!
    have hsqrt_le : Real.sqrt (2 * (m_mom : ℝ) / (R : ℝ)) ≤ sc * (Δ / 4) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ sc * (Δ / 4))]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_iff₀ hR_pos]
      have hR_ge_m : 32 * (4 : ℝ) ^ q * (IG : ℝ) ^ 2 * (m_mom : ℝ) ≤ (R : ℝ) := by
        have h1 : 32 * 4 ^ q * IG ^ 2 * m_mom ≤ R := by
          dsimp [R_tgt, strongRTarget, IG, ec_inv, m_mom] at hRtgt_le_R ⊢; omega
        exact_mod_cast h1
      have hIG2_lo : (1 / Δ) ^ 2 ≤ (IG : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hIG_ge_invΔ 2
      have h4q : ((4 : ℝ) ^ q) = ((2 : ℝ) ^ q) ^ 2 := by
        rw [← pow_mul, mul_comm q 2, pow_mul]; norm_num
      calc 2 * (m_mom : ℝ)
          = (sc * (Δ / 4)) ^ 2 * (32 * (4 : ℝ) ^ q * (1 / Δ) ^ 2 * (m_mom : ℝ)) := by
              dsimp [sc]; rw [h4q]
              have h2q_ne : (2 : ℝ) ^ q ≠ 0 := pow_ne_zero q (by norm_num)
              field_simp [h2q_ne, ne_of_gt hΔ_pos]; ring
        _ ≤ (sc * (Δ / 4)) ^ 2 * (32 * (4 : ℝ) ^ q * (IG : ℝ) ^ 2 * (m_mom : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              have : 32 * (4 : ℝ) ^ q * (m_mom : ℝ) * (1 / Δ) ^ 2 ≤
                  32 * (4 : ℝ) ^ q * (m_mom : ℝ) * (IG : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left hIG2_lo (by positivity)
              linarith
        _ ≤ (sc * (Δ / 4)) ^ 2 * (R : ℝ) :=
              mul_le_mul_of_nonneg_left hR_ge_m (sq_nonneg _)
    -- Ratio `(sc * s_x + sc * (Δ/4)) / (sc * s_x + sc * (Δ/2)) ≤ 1 - Δ/4 ≤ exp(-Δ/4)`!
    have hrat_le :
        (sc * s_x + Real.sqrt (2 * (m_mom : ℝ) / (R : ℝ))) /
          (sc * s_x + sc * (Δ / 2)) ≤ Real.exp (- (Δ / 4)) := by
      have h1 : (sc * s_x + Real.sqrt (2 * (m_mom : ℝ) / (R : ℝ))) /
          (sc * s_x + sc * (Δ / 2)) ≤
          (s_x + Δ / 4) / (s_x + Δ / 2) := by
        calc (sc * s_x + Real.sqrt (2 * (m_mom : ℝ) / (R : ℝ))) /
              (sc * s_x + sc * (Δ / 2))
            ≤ (sc * s_x + sc * (Δ / 4)) / (sc * s_x + sc * (Δ / 2)) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
          _ = (sc * (s_x + Δ / 4)) / (sc * (s_x + Δ / 2)) := by ring
          _ = (s_x + Δ / 4) / (s_x + Δ / 2) :=
              mul_div_mul_left _ _ (ne_of_gt hsc_pos)
      have hcx_le1 : c_x ≤ 1 := by
        dsimp [c_x]; rw [div_le_one hd_pos]; exact_mod_cast hcd
      have hdenom_le1 : s_x + Δ / 2 ≤ 1 := by dsimp [Δ]; linarith
      have hdenom_pos : 0 < s_x + Δ / 2 := by positivity
      have h2 : (s_x + Δ / 4) / (s_x + Δ / 2) ≤ 1 - Δ / 4 := by
        rw [div_le_iff₀ hdenom_pos]
        have hmul : (Δ / 4) * (s_x + Δ / 2) ≤ (Δ / 4) * 1 :=
          mul_le_mul_of_nonneg_left hdenom_le1 (by positivity)
        linarith
      have h3 : 1 - Δ / 4 ≤ Real.exp (- (Δ / 4)) := by
        have ha := Real.add_one_le_exp (- (Δ / 4))
        linarith
      exact le_trans h1 (le_trans h2 h3)
    have hpow_exp :
        ((sc * s_x + Real.sqrt (2 * (m_mom : ℝ) / (R : ℝ))) /
          (sc * s_x + sc * (Δ / 2))) ^ m_mom ≤ ε_s / 2 := by
      have h0 : 0 ≤ (sc * s_x + Real.sqrt (2 * (m_mom : ℝ) / (R : ℝ))) /
          (sc * s_x + sc * (Δ / 2)) := by positivity
      calc ((sc * s_x + Real.sqrt (2 * (m_mom : ℝ) / (R : ℝ))) /
              (sc * s_x + sc * (Δ / 2))) ^ m_mom
          ≤ (Real.exp (- (Δ / 4))) ^ m_mom := pow_le_pow_left₀ h0 hrat_le m_mom
        _ = Real.exp (- ((m_mom : ℝ) * (Δ / 4))) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (- (1 + (es_log : ℝ))) := by
              refine Real.exp_le_exp.mpr ?_
              have hm_eq : (m_mom : ℝ) = 4 * (IG : ℝ) * (1 + (es_log : ℝ)) := by
                have hdef : m_mom = 4 * IG * (1 + es_log) := rfl
                rw [hdef, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
                have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
                rw [h4]
              have hm_ge : 1 + (es_log : ℝ) ≤ (m_mom : ℝ) * (Δ / 4) := by
                rw [hm_eq]
                calc 1 + (es_log : ℝ)
                    = (1 + (es_log : ℝ)) * ((1 / Δ) * Δ) := by
                        field_simp [ne_of_gt hΔ_pos]
                  _ ≤ (1 + (es_log : ℝ)) * ((IG : ℝ) * Δ) := by
                        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                        exact mul_le_mul_of_nonneg_right hIG_ge_invΔ (le_of_lt hΔ_pos)
                  _ = (4 * (IG : ℝ) * (1 + (es_log : ℝ))) * (Δ / 4) := by ring
              linarith
        _ ≤ ε_s / 2 := by
              have hsplit : - (1 + (es_log : ℝ)) = (- 1) + (- ((es_exp : ℝ) + 1)) := by
                dsimp [es_log, strongEsLog]
                rw [Nat.cast_add, Nat.cast_one]
                ring
              rw [hsplit, Real.exp_add, Real.exp_neg 1]
              have he1 : (2 : ℝ) ≤ Real.exp 1 := by
                have ha := Real.add_one_le_exp (1 : ℝ); linarith
              have he1_inv : (Real.exp 1)⁻¹ ≤ (1 : ℝ) / 2 := by
                have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) he1; simpa using this
              calc (Real.exp 1)⁻¹ * Real.exp (- ((es_exp : ℝ) + 1))
                  ≤ (1 / 2) * ε_s :=
                    mul_le_mul_of_nonneg_right he1_inv (le_of_lt hes_pos)
                _ = ε_s / 2 := by ring
    calc (∑ S : Fin R → Ω, iidWeight R p S *
            spectralHighTrace (hMS_psd S).isHermitian (τ_mw - Δ_mw) ξ')
        ≤ ∑ S : Fin R → Ω, iidWeight R p S *
            ((((empHam R E_T S) ^ m_mom) * ξ'.mat).trace.re /
              (sc * s_x + sc * (Δ / 2)) ^ m_mom) :=
          Finset.sum_le_sum fun S _ =>
            mul_le_mul_of_nonneg_left (hHigh_pt S) (iidWeight_nonneg hp0 S)
      _ ≤ ε_s / 2 := le_trans hAvgTr hpow_exp
  calc (∑ S : Fin R → Ω, iidWeight R p S *
          mwBinomFilterTrace (hMS_psd S).isHermitian (2 * N) k_th ξ')
      ≤ ∑ S : Fin R → Ω, iidWeight R p S *
          (spectralHighTrace (hMS_psd S).isHermitian (τ_mw - Δ_mw) ξ' + ε_s / 2) :=
        Finset.sum_le_sum fun S _ =>
          mul_le_mul_of_nonneg_left (hSampleSound S) (iidWeight_nonneg hp0 S)
    _ = (∑ S : Fin R → Ω, iidWeight R p S *
          spectralHighTrace (hMS_psd S).isHermitian (τ_mw - Δ_mw) ξ') +
        (∑ S : Fin R → Ω, iidWeight R p S) * (ε_s / 2) := by
        conv_rhs => rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ => by ring
    _ ≤ ε_s / 2 + 1 * (ε_s / 2) := by
        rw [sum_iidWeight_eq_one hp1]
        linarith
    _ = ε_s := by ring

/-- Schedule-parameterized form of `strong_error_reduction_analytic_core` keeping `(R, T, N, k_th)`
opaque during matrix/spectral unification. -/
theorem strong_error_reduction_of_schedule
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Ω]
    {q M s_num c_num den ec_err es_exp R T N k_th : ℕ}
    (hq : 1 ≤ q) (hqM : q ≤ M)
    (hsc : s_num < c_num) (hcd : c_num ≤ den)
    (hΩ_card : Fintype.card Ω ≤ M ^ q)
    (hR_eq : R = strongR q s_num c_num den ec_err es_exp)
    (hT_eq : T = strongT q M den ec_err)
    (hN_eq : N = strongN q den ec_err es_exp)
    (hk_th_eq : k_th = strongKThresh q s_num c_num den ec_err es_exp)
    {p : Ω → ℝ} (hp0 : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω : Ω, p ω = 1)
    {H₀ : Matrix ι ι ℂ} (hH₀_psd : H₀.PosSemidef)
    (hH₀_prob : ∀ ξ : DensityMatrix ι, (H₀ * ξ.mat).trace.re ≤ 1)
    {E : Ω → Matrix ι ι ℂ} (hE0 : ∀ ω, (E ω).PosSemidef) (hE1 : ∀ ω, (1 - E ω).PosSemidef)
    (hMeanE : meanHam p E = (((2 : ℝ) ^ q)⁻¹ : ℂ) • H₀)
    {H_NA : Matrix ι ι ℂ} (hH_NA_psd : H_NA.PosSemidef)
    (hCompiledTrace : ∀ ξ : DensityMatrix ι,
      (H_NA * ξ.mat).trace.re =
        ∑ S : Fin R → Ω, iidWeight R p S *
          mwBinomFilterTrace
            (empHam_scaled_trunc_posSemidef (q := q) (R := R) (T := T) hp0 hp1 hE0 S).isHermitian
            (2 * N) k_th ξ) :
    let c_x : ℝ := (c_num : ℝ) / (den : ℝ)
    let s_x : ℝ := (s_num : ℝ) / (den : ℝ)
    let ε_c : ℝ := ((ec_err : ℝ) + 2)⁻¹
    let ε_s : ℝ := Real.exp (- ((es_exp : ℝ) + 1))
    (((min (R * q) M : ℕ) : ℝ) ≤
      (q : ℝ) *
        (1024 * (2 : ℝ) ^ q / ((c_x - s_x) ^ 2 * ε_c) +
          2048 * (4 : ℝ) ^ q * (1 + Real.log (1 / ε_s)) / (c_x - s_x) ^ 3)) ∧
    (∀ c_in : ℝ, c_x ≤ c_in →
      (∃ ξ : DensityMatrix ι, c_in ≤ (H₀ * ξ.mat).trace.re) →
      (∃ (ψ : ι → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1),
        c_in ≤ (H₀ * (DensityMatrix.pureVec hψ).mat).trace.re ∧
        1 - ε_c ≤ (H_NA * (DensityMatrix.pureVec hψ).mat).trace.re) ∧
      (1 - ε_c) / (Fintype.card ι : ℝ) ≤ (H_NA * (DensityMatrix.uniform ι).mat).trace.re) ∧
    (∀ s_in : ℝ, s_in ≤ s_x →
      (∀ ξ : DensityMatrix ι, (H₀ * ξ.mat).trace.re ≤ s_in) →
      ∀ ξ' : DensityMatrix ι, (H_NA * ξ'.mat).trace.re ≤ ε_s) := by
  have hy := strong_error_reduction_query_and_yes hq hqM hsc hcd hΩ_card hR_eq hT_eq hN_eq
    hk_th_eq hp0 hp1 hH₀_psd hH₀_prob hE0 hE1 hMeanE hH_NA_psd hCompiledTrace
  have hn := strong_error_reduction_no hsc hcd hR_eq hT_eq hN_eq hk_th_eq hp0 hp1 hE0 hE1
    hMeanE hCompiledTrace
  exact ⟨hy.1, hy.2, hn⟩

/-- **Master Quantitative Strong-Error-Reduction Theorem**:
proves the exact query upper bound, completeness (`1 - ε_c`) on a single shared top-eigenvector
pure state `pureVec hψ`, maximally-mixed lower bound `(1 - ε_c) / |ι|` when `acceptProbCompiled`
is given by a PSD operator `H_NA`, and universal mixed-state soundness (`≤ ε_s`). -/
theorem strong_error_reduction_analytic_core
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype Ω]
    {q M s_num c_num den ec_err es_exp : ℕ}
    (hq : 1 ≤ q) (hqM : q ≤ M)
    (hsc : s_num < c_num) (hcd : c_num ≤ den)
    (hΩ_card : Fintype.card Ω ≤ M ^ q)
    {p : Ω → ℝ} (hp0 : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω : Ω, p ω = 1)
    {H₀ : Matrix ι ι ℂ} (hH₀_psd : H₀.PosSemidef)
    (hH₀_prob : ∀ ξ : DensityMatrix ι, (H₀ * ξ.mat).trace.re ≤ 1)
    {E : Ω → Matrix ι ι ℂ} (hE0 : ∀ ω, (E ω).PosSemidef) (hE1 : ∀ ω, (1 - E ω).PosSemidef)
    (hMeanE : meanHam p E = (((2 : ℝ) ^ q)⁻¹ : ℂ) • H₀)
    {H_NA : Matrix ι ι ℂ} (hH_NA_psd : H_NA.PosSemidef)
    (hCompiledTrace : ∀ ξ : DensityMatrix ι,
      let R := strongR q s_num c_num den ec_err es_exp
      (H_NA * ξ.mat).trace.re =
        ∑ S : Fin R → Ω, iidWeight R p S *
          mwBinomFilterTrace
            (empHam_scaled_trunc_posSemidef (q := q) (R := R)
              (T := strongT q M den ec_err) hp0 hp1 hE0 S).isHermitian
            (2 * strongN q den ec_err es_exp)
            (strongKThresh q s_num c_num den ec_err es_exp) ξ) :
    let R := strongR q s_num c_num den ec_err es_exp
    let c_x : ℝ := (c_num : ℝ) / (den : ℝ)
    let s_x : ℝ := (s_num : ℝ) / (den : ℝ)
    let ε_c : ℝ := ((ec_err : ℝ) + 2)⁻¹
    let ε_s : ℝ := Real.exp (- ((es_exp : ℝ) + 1))
    (((min (R * q) M : ℕ) : ℝ) ≤
      (q : ℝ) *
        (1024 * (2 : ℝ) ^ q / ((c_x - s_x) ^ 2 * ε_c) +
          2048 * (4 : ℝ) ^ q * (1 + Real.log (1 / ε_s)) / (c_x - s_x) ^ 3)) ∧
    (∀ c_in : ℝ, c_x ≤ c_in →
      (∃ ξ : DensityMatrix ι, c_in ≤ (H₀ * ξ.mat).trace.re) →
      (∃ (ψ : ι → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1),
        c_in ≤ (H₀ * (DensityMatrix.pureVec hψ).mat).trace.re ∧
        1 - ε_c ≤ (H_NA * (DensityMatrix.pureVec hψ).mat).trace.re) ∧
      (1 - ε_c) / (Fintype.card ι : ℝ) ≤ (H_NA * (DensityMatrix.uniform ι).mat).trace.re) ∧
    (∀ s_in : ℝ, s_in ≤ s_x →
      (∀ ξ : DensityMatrix ι, (H₀ * ξ.mat).trace.re ≤ s_in) →
      ∀ ξ' : DensityMatrix ι, (H_NA * ξ'.mat).trace.re ≤ ε_s) :=
  strong_error_reduction_of_schedule hq hqM hsc hcd hΩ_card rfl rfl rfl rfl
    hp0 hp1 hH₀_psd hH₀_prob hE0 hE1 hMeanE hH_NA_psd hCompiledTrace

end TruthMines.Results.StrongErrorReductionQPCP
end
