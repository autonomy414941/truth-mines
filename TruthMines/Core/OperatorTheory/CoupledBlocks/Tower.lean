/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Adapted and generalized for Truth Mines (2026).
Released under Apache 2.0 license as described in TruthMines/Core/LICENSE-APACHE.
SPDX-License-Identifier: Apache-2.0

Provenance: Adapted from `Minimal/Tower.lean`, `Minimal/Limit.lean`, and `Minimal/Main.lean` in
https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces
(Lean 4.34.1 → Lean 4.35.0), retaining the Mathlib proof-tracking attributions on
`embed_e_orthonormal`, `embed_single`, `ℓ2_separable`, and `ℓ2_not_finiteDimensional`, and
generalized to cubic polynomial ideals `I1K 3` (`gam (n+1) = 40 * LconstK 3 (T n) * τ (n+1)`) so
that joint `(T^2, T^3)`-invariance suffices to exclude every proper non-zero closed subspace
(`Tower.no_invariant_subspace_of_sq_and_cube`).
-/
module

public import TruthMines.Core.OperatorTheory.CoupledBlocks.Blocks
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Coupled-Block Towers in `I₁^{(3)}`, Hilbert Embeddings into `ℓ²`, and `(T², T³)`-Transitivity

Abstract coupled-block `Tower` structure for the cubic polynomial ideal `I1K 3`, proving:
* `Tower.splitting` and `Tower.fibers` across binary sign trees `{±}^k`;
* `exists_embed`: compatible isometric embeddings `J n : K n →ₗᵢ[ℂ] ℓ2` with dense union;
* `Tower.exists_limit` and `Tower.exists_limit_op`: norm-contractive SOT limit operator `T` with
  quantitative polynomial intertwining bounds (`IsLimit.aeval_inter`, `IsLimit.aeval_norm`);
* `Tower.no_invariant_subspace_of_sq_and_cube`: because `I1K 3` consists of polynomials divisible by
  `X ^ 3` and the numerical semigroup `⟨2, 3⟩` contains every integer `r ≥ 2`, any closed subspace
  invariant under both `T ^ 2` and `T ^ 3` is `{0}` or `H` (with `Tower.no_invariant_subspace` as an
  immediate corollary).
-/

@[expose] public section

open Polynomial Module Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace TruthMines.Core.OperatorTheory.CoupledBlocks

/-- The separable complex Hilbert space `ℓ²(ℕ, ℂ)`. -/
abbrev ℓ2 : Type := lp (fun _ : ℕ => ℂ) 2

/-- Coupled-block tower over the cubic polynomial ideal `I1K 3` with split rate
`γ_{n+1} = 40 * LconstK 3 (T n) * τ (n + 1)`. -/
structure Tower where
  K : ℕ → Type
  [nacg : ∀ n, NormedAddCommGroup (K n)]
  [ips : ∀ n, InnerProductSpace ℂ (K n)]
  [fd : ∀ n, FiniteDimensional ℂ (K n)]
  T : ∀ n, K n →L[ℂ] K n
  V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)
  Vm : ∀ n, K (n + 1) →L[ℂ] K n
  Vp : ∀ n, K (n + 1) →L[ℂ] K n
  τ : ℕ → ℝ
  μ : ℕ → ℝ
  τ_pos : ∀ n, 0 < τ n
  μ_pos : ∀ n, 0 < μ n
  τ_zero : τ 0 = 1
  μ_zero : μ 0 = 1
  τ_half : ∀ n, τ (n + 1) ≤ τ n / 2
  γ_le : ∀ n k, k ≤ n → 40 * LconstK 3 (T n) * τ (n + 1) ≤ (1 / 2) ^ (n + 3) * μ k
  norm_T : ∀ n, ‖T n‖ + τ (n + 1) ≤ 1
  inter : ∀ n (v : K n), ‖T (n + 1) (V n v) - V n (T n v)‖ ≤ τ (n + 1) * ‖v‖
  aeval_le : ∀ n (p : ℂ[X]), ‖aeval (T (n + 1)) p‖ ≤ ‖aeval (T n) p‖ + ell p * τ (n + 1)
  Vm_V : ∀ n (b : K n), Vm n (V n b) = b
  Vp_V : ∀ n (b : K n), Vp n (V n b) = b
  pyth : ∀ n (v : K (n + 1)), (‖Vm n v‖ ^ 2 + ‖Vp n v‖ ^ 2) / 2 ≤ ‖v‖ ^ 2
  reach : ∀ n (v w : K (n + 1)), ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vm n v‖ → 1 / 2 ≤ ‖Vp n w‖ →
    ∃ A ∈ I1K 3 (T (n + 1)), μ (n + 1) ≤ (⟪w, A v⟫_ℂ).re
  split : ∀ n (Ap Am : K n →L[ℂ] K n), Ap ∈ I1K 3 (T n) → Am ∈ I1K 3 (T n) →
    ∃ G ∈ I1K 3 (T (n + 1)), ∀ v w : K (n + 1),
      ‖⟪w, G v⟫_ℂ - (⟪Vp n w, Ap (Vp n v)⟫_ℂ + ⟪Vm n w, Am (Vm n v)⟫_ℂ) / 2‖
        ≤ 40 * LconstK 3 (T n) * τ (n + 1) * ‖v‖ * ‖w‖
  rank_lt : ∀ n, finrank ℂ (K n) < finrank ℂ (K (n + 1))

attribute [instance] Tower.nacg Tower.ips Tower.fd

namespace Tower

variable (𝔗 : Tower)

instance (n : ℕ) : CompleteSpace (𝔗.K n) := FiniteDimensional.complete ℂ _

/-- Split error budget `γ_{n+1} = 40 * LconstK 3 (T n) * τ (n + 1)`. -/
def gam : ℕ → ℝ
  | 0 => 0
  | n + 1 => 40 * LconstK 3 (𝔗.T n) * 𝔗.τ (n + 1)

theorem gam_succ (n : ℕ) : 𝔗.gam (n + 1) = 40 * LconstK 3 (𝔗.T n) * 𝔗.τ (n + 1) := rfl

theorem gam_nonneg (m : ℕ) : 0 ≤ 𝔗.gam m := by
  cases m with
  | zero => exact le_rfl
  | succ n =>
    rw [gam_succ]
    have := one_le_LconstK 3 (𝔗.T n)
    have := 𝔗.τ_pos (n + 1)
    positivity

theorem norm_T_le_one (n : ℕ) : ‖𝔗.T n‖ ≤ 1 := by
  linarith [𝔗.norm_T n, 𝔗.τ_pos (n + 1)]

theorem τ_le_pow (n : ℕ) : 𝔗.τ n ≤ (1 / 2) ^ n := by
  induction n with
  | zero => rw [𝔗.τ_zero]; norm_num
  | succ n ih => have := 𝔗.τ_half n; rw [pow_succ]; linarith

theorem gam_le (n : ℕ) : 𝔗.gam (n + 1) ≤ 1 / 8 := by
  have h := 𝔗.γ_le n 0 (Nat.zero_le n)
  rw [𝔗.μ_zero, mul_one, ← gam_succ] at h
  exact h.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 3 ≤ n + 3)).trans
    (by norm_num))

theorem sum_gam_le (n k : ℕ) :
    ∑ j ∈ Finset.range k, 𝔗.gam (n + 1 + j) ≤ 𝔗.μ n * (1 / 4 - (1 / 2) ^ (k + 2)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h := 𝔗.γ_le (n + k) n (by omega)
    rw [← gam_succ, show n + k + 1 = n + 1 + k by ring] at h
    have h2 : (1 / 2 : ℝ) ^ (n + k + 3) * 𝔗.μ n ≤ (1 / 2) ^ (k + 1 + 2) * 𝔗.μ n :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
        (𝔗.μ_pos n).le
    have e2 : (1 / 2 : ℝ) ^ (k + 2) = 2 * (1 / 2) ^ (k + 1 + 2) := by ring
    rw [e2] at ih
    linarith

/-- Composite isometric embedding `K b → K (b + k)`. -/
def up (b : ℕ) : ∀ k : ℕ, 𝔗.K b → 𝔗.K (b + k)
  | 0 => id
  | k + 1 => fun a => 𝔗.V (b + k) (up b k a)

theorem up_succ (b k : ℕ) (a : 𝔗.K b) : 𝔗.up b (k + 1) a = 𝔗.V (b + k) (𝔗.up b k a) := rfl

theorem norm_up (b k : ℕ) (a : 𝔗.K b) : ‖𝔗.up b k a‖ = ‖a‖ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [up_succ, LinearIsometry.norm_map, ih]

private def W (n : ℕ) : Bool → (𝔗.K (n + 1) →L[ℂ] 𝔗.K n)
  | true => 𝔗.Vp n
  | false => 𝔗.Vm n

private theorem W_V (n : ℕ) (c : Bool) (b : 𝔗.K n) : 𝔗.W n c (𝔗.V n b) = b := by
  cases c
  · exact 𝔗.Vm_V n b
  · exact 𝔗.Vp_V n b

private def Vs (b : ℕ) : ∀ k : ℕ, (Fin k → Bool) → (𝔗.K (b + k) →L[ℂ] 𝔗.K b)
  | 0, _ => ContinuousLinearMap.id ℂ _
  | k + 1, s => Vs b k (Fin.tail s) ∘L 𝔗.W (b + k) (s 0)

private theorem Vs_succ_apply (b k : ℕ) (s : Fin (k + 1) → Bool) (v : 𝔗.K (b + k + 1)) :
    𝔗.Vs b (k + 1) s v = 𝔗.Vs b k (Fin.tail s) (𝔗.W (b + k) (s 0) v) := rfl

private theorem Vs_cons_apply (b k : ℕ) (c : Bool) (s : Fin k → Bool) (v : 𝔗.K (b + k + 1)) :
    𝔗.Vs b (k + 1) (Fin.cons c s) v = 𝔗.Vs b k s (𝔗.W (b + k) c v) := by
  rw [Vs_succ_apply, Fin.tail_cons, Fin.cons_zero]

private theorem Vs_up (b k : ℕ) (s : Fin k → Bool) (a : 𝔗.K b) :
    𝔗.Vs b k s (𝔗.up b k a) = a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Vs_succ_apply, up_succ, W_V, ih]

private theorem sum_cons {M : Type} [AddCommMonoid M] (k : ℕ)
    (f : (Fin (k + 1) → Bool) → M) :
    ∑ s, f s = ∑ s : Fin k → Bool, f (Fin.cons true s) +
      ∑ s : Fin k → Bool, f (Fin.cons false s) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) (fun p => f (Fin.cons p.1 p.2)) f
    (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_bool]

private theorem sum_norm_sq_Vs_le (b k : ℕ) (u : 𝔗.K (b + k)) :
    ∑ s : Fin k → Bool, ‖𝔗.Vs b k s u‖ ^ 2 ≤ 2 ^ k * ‖u‖ ^ 2 := by
  induction k with
  | zero => simp [Vs]
  | succ k ih =>
    rw [sum_cons]
    simp only [Vs_cons_apply, W]
    have h1 := ih (𝔗.Vp (b + k) u)
    have h2 := ih (𝔗.Vm (b + k) u)
    have h3 := 𝔗.pyth (b + k) u
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 ^ k)
    rw [pow_succ]
    linarith

private theorem norm_Vm_le (n : ℕ) (u : 𝔗.K (n + 1)) : ‖𝔗.Vm n u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have h := 𝔗.pyth n u
  have h2 : ‖𝔗.Vm n u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg ‖𝔗.Vp n u‖]
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

private theorem norm_Vp_le (n : ℕ) (u : 𝔗.K (n + 1)) : ‖𝔗.Vp n u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have h := 𝔗.pyth n u
  have h2 : ‖𝔗.Vp n u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg ‖𝔗.Vm n u‖]
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

def sep (n : ℕ) (Bp Bm : 𝔗.K n →L[ℂ] 𝔗.K n) : 𝔗.K (n + 1) →L[ℂ] 𝔗.K (n + 1) :=
  (1 / 2 : ℂ) • (ContinuousLinearMap.adjoint (𝔗.Vp n) ∘L Bp ∘L 𝔗.Vp n +
    ContinuousLinearMap.adjoint (𝔗.Vm n) ∘L Bm ∘L 𝔗.Vm n)

private theorem inner_sep (n : ℕ) (Bp Bm : 𝔗.K n →L[ℂ] 𝔗.K n) (v w : 𝔗.K (n + 1)) :
    ⟪w, 𝔗.sep n Bp Bm v⟫_ℂ =
      (⟪𝔗.Vp n w, Bp (𝔗.Vp n v)⟫_ℂ + ⟪𝔗.Vm n w, Bm (𝔗.Vm n v)⟫_ℂ) / 2 := by
  simp only [sep, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, inner_smul_right, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right]
  ring

private theorem sep_sub (n : ℕ) (Bp Bm Cp Cm : 𝔗.K n →L[ℂ] 𝔗.K n) :
    𝔗.sep n Bp Bm - 𝔗.sep n Cp Cm = 𝔗.sep n (Bp - Cp) (Bm - Cm) := by
  simp only [sep, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, ← smul_sub]
  congr 1
  abel

private theorem opNorm_le_of_inner_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (B : E →L[ℂ] E) {c : ℝ} (hc : 0 ≤ c) (h : ∀ v w : E, ‖⟪w, B v⟫_ℂ‖ ≤ c * ‖v‖ * ‖w‖) :
    ‖B‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  have h1 := h v (B v)
  have h2 : ‖B v‖ ^ 2 ≤ ‖⟪B v, B v⟫_ℂ‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (B v)]
    exact Complex.re_le_norm _
  by_cases h0 : ‖B v‖ = 0
  · rw [h0]; positivity
  · have hp : 0 < ‖B v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

private theorem cs2 {a1 a2 b1 b2 A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a1 ^ 2 + a2 ^ 2 ≤ A ^ 2) (hb : b1 ^ 2 + b2 ^ 2 ≤ B ^ 2) :
    a1 * b1 + a2 * b2 ≤ A * B := by
  have h3 : (a1 * b1 + a2 * b2) ^ 2 ≤ (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by
    nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]
  have h4 : (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) ≤ A ^ 2 * B ^ 2 :=
    mul_le_mul ha hb (by positivity) (by positivity)
  have h5 : (a1 * b1 + a2 * b2) ^ 2 ≤ (A * B) ^ 2 := by rw [mul_pow]; exact h3.trans h4
  exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq h5 (mul_nonneg hA hB))

private theorem inner_sep_le (n : ℕ) (Bp Bm : 𝔗.K n →L[ℂ] 𝔗.K n) {M : ℝ}
    (hp : ‖Bp‖ ≤ M) (hm : ‖Bm‖ ≤ M) (v w : 𝔗.K (n + 1)) :
    ‖⟪w, 𝔗.sep n Bp Bm v⟫_ℂ‖ ≤ M * ‖v‖ * ‖w‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hp
  rw [inner_sep, norm_div, Complex.norm_ofNat]
  have e1 : ‖⟪𝔗.Vp n w, Bp (𝔗.Vp n v)⟫_ℂ‖ ≤ ‖𝔗.Vp n w‖ * (M * ‖𝔗.Vp n v‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((Bp.le_opNorm _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))) (norm_nonneg _))
  have e2 : ‖⟪𝔗.Vm n w, Bm (𝔗.Vm n v)⟫_ℂ‖ ≤ ‖𝔗.Vm n w‖ * (M * ‖𝔗.Vm n v‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((Bm.le_opNorm _).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))) (norm_nonneg _))
  have e3 := norm_add_le ⟪𝔗.Vp n w, Bp (𝔗.Vp n v)⟫_ℂ ⟪𝔗.Vm n w, Bm (𝔗.Vm n v)⟫_ℂ
  have hv := 𝔗.pyth n v
  have hw := 𝔗.pyth n w
  have key : ‖𝔗.Vp n w‖ * ‖𝔗.Vp n v‖ + ‖𝔗.Vm n w‖ * ‖𝔗.Vm n v‖ ≤
      (Real.sqrt 2 * ‖w‖) * (Real.sqrt 2 * ‖v‖) :=
    cs2 (by positivity) (by positivity)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have key' : M * (‖𝔗.Vp n w‖ * ‖𝔗.Vp n v‖ + ‖𝔗.Vm n w‖ * ‖𝔗.Vm n v‖) ≤ M * (2 * ‖w‖ * ‖v‖) := by
    refine mul_le_mul_of_nonneg_left (key.trans_eq ?_) hM
    rw [show Real.sqrt 2 * ‖w‖ * (Real.sqrt 2 * ‖v‖) =
      (Real.sqrt 2 * Real.sqrt 2) * ‖w‖ * ‖v‖ by ring, hsq]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith

private theorem norm_sep_le (n : ℕ) (Bp Bm : 𝔗.K n →L[ℂ] 𝔗.K n) {M : ℝ}
    (hp : ‖Bp‖ ≤ M) (hm : ‖Bm‖ ≤ M) : ‖𝔗.sep n Bp Bm‖ ≤ M :=
  opNorm_le_of_inner_le _ ((norm_nonneg _).trans hp) (𝔗.inner_sep_le n Bp Bm hp hm)

private theorem split_op (n : ℕ) (Ap Am : 𝔗.K n →L[ℂ] 𝔗.K n) (hAp : Ap ∈ I1K 3 (𝔗.T n))
    (hAm : Am ∈ I1K 3 (𝔗.T n)) :
    ∃ G ∈ I1K 3 (𝔗.T (n + 1)), ‖G - 𝔗.sep n Ap Am‖ ≤ 𝔗.gam (n + 1) := by
  obtain ⟨G, hG, h⟩ := 𝔗.split n Ap Am hAp hAm
  refine ⟨G, hG, opNorm_le_of_inner_le _ (𝔗.gam_nonneg _) fun v w => ?_⟩
  rw [_root_.sub_apply, inner_sub_right, inner_sep, gam_succ]
  exact h v w

/-- Binary-tree averaged operator `C = E_s (V^s)* A_s V^s` across sign strings `s : Fin k → Bool`. -/
def Cop (b : ℕ) :
    ∀ k : ℕ, ((Fin k → Bool) → (𝔗.K b →L[ℂ] 𝔗.K b)) → (𝔗.K (b + k) →L[ℂ] 𝔗.K (b + k))
  | 0, A => A Fin.elim0
  | k + 1, A => 𝔗.sep (b + k) (Cop b k fun s => A (Fin.cons true s))
      (Cop b k fun s => A (Fin.cons false s))

private theorem inner_Cop (b k : ℕ) (A : (Fin k → Bool) → (𝔗.K b →L[ℂ] 𝔗.K b))
    (v w : 𝔗.K (b + k)) :
    ⟪w, 𝔗.Cop b k A v⟫_ℂ = (∑ s, ⟪𝔗.Vs b k s w, A s (𝔗.Vs b k s v)⟫_ℂ) / 2 ^ k := by
  induction k with
  | zero =>
    simp only [Cop, Vs, pow_zero, div_one, ContinuousLinearMap.id_apply]
    rw [Fintype.sum_unique]
    rfl
  | succ k ih =>
    simp only [Cop]
    refine (𝔗.inner_sep (b + k) _ _ v w).trans ?_
    rw [ih, ih, sum_cons]
    simp only [Vs_cons_apply, W]
    rw [pow_succ]
    field_simp

/-- Accumulated split error `ρ_{b+k} = ∑_{j < k} γ_{b+1+j}`. -/
def rho (b k : ℕ) : ℝ := ∑ j ∈ Finset.range k, 𝔗.gam (b + 1 + j)

private theorem rho_zero (b : ℕ) : 𝔗.rho b 0 = 0 := by simp [rho]

private theorem rho_succ (b k : ℕ) :
    𝔗.rho b (k + 1) = 𝔗.rho b k + 𝔗.gam (b + k + 1) := by
  rw [rho, Finset.sum_range_succ, show b + 1 + k = b + k + 1 by ring]; rfl

theorem splitting (b k : ℕ) (A : (Fin k → Bool) → (𝔗.K b →L[ℂ] 𝔗.K b))
    (hA : ∀ s, A s ∈ I1K 3 (𝔗.T b)) :
    ∃ A' ∈ I1K 3 (𝔗.T (b + k)), ‖A' - 𝔗.Cop b k A‖ ≤ 𝔗.rho b k := by
  induction k with
  | zero => exact ⟨A Fin.elim0, hA _, by simp [Cop, rho_zero]⟩
  | succ k ih =>
    obtain ⟨Ap, hAp, hp⟩ := ih (fun s => A (Fin.cons true s)) (fun _ => hA _)
    obtain ⟨Am, hAm, hm⟩ := ih (fun s => A (Fin.cons false s)) (fun _ => hA _)
    obtain ⟨G, hG, hG'⟩ := 𝔗.split_op (b + k) Ap Am hAp hAm
    refine ⟨G, hG, ?_⟩
    have h1 : ‖𝔗.sep (b + k) Ap Am - 𝔗.Cop b (k + 1) A‖ ≤ 𝔗.rho b k := by
      simp only [Cop]
      rw [sep_sub]
      exact 𝔗.norm_sep_le _ _ _ hp hm
    rw [rho_succ]
    calc ‖G - 𝔗.Cop b (k + 1) A‖
        = ‖(G - 𝔗.sep (b + k) Ap Am) + (𝔗.sep (b + k) Ap Am - 𝔗.Cop b (k + 1) A)‖ := by
          congr 1; abel
      _ ≤ ‖G - 𝔗.sep (b + k) Ap Am‖ + ‖𝔗.sep (b + k) Ap Am - 𝔗.Cop b (k + 1) A‖ :=
        norm_add_le _ _
      _ ≤ 𝔗.gam (b + k + 1) + 𝔗.rho b k := add_le_add hG' h1
      _ = 𝔗.rho b k + 𝔗.gam (b + k + 1) := add_comm _ _

private theorem sqrt2_lt : Real.sqrt 2 < 3 / 2 := by
  rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem fibers (b k : ℕ) (a0 b0 : 𝔗.K b) (ha1 : ‖a0‖ ≤ 1) (ha2 : 7 / 8 ≤ ‖a0‖)
    (hb1 : ‖b0‖ ≤ 1) (hb2 : 7 / 8 ≤ ‖b0‖) (v w : 𝔗.K (b + 1 + k))
    (hv : ‖v - 𝔗.up (b + 1) k (𝔗.V b a0)‖ ≤ 1 / 8)
    (hw : ‖w - 𝔗.up (b + 1) k (𝔗.V b b0)‖ ≤ 1 / 8) :
    ∃ A : (Fin k → Bool) → (𝔗.K (b + 1) →L[ℂ] 𝔗.K (b + 1)),
      (∀ s, A s ∈ I1K 3 (𝔗.T (b + 1))) ∧
        𝔗.μ (b + 1) / 2 ≤ (⟪w, 𝔗.Cop (b + 1) k A v⟫_ℂ).re := by
  classical
  set a := 𝔗.V b a0 with ha_def
  set bb := 𝔗.V b b0 with hb_def
  set μ := 𝔗.μ (b + 1)
  have hμ : 0 < μ := 𝔗.μ_pos _
  have hna : ‖a‖ = ‖a0‖ := (𝔗.V b).norm_map a0
  have hnb : ‖bb‖ = ‖b0‖ := (𝔗.V b).norm_map b0
  let good : (Fin k → Bool) → Prop := fun s =>
    ‖𝔗.Vs (b + 1) k s v - a‖ < 1 / 4 ∧ ‖𝔗.Vs (b + 1) k s w - bb‖ < 1 / 4
  have hgood : ∀ s, good s → ∃ As ∈ I1K 3 (𝔗.T (b + 1)),
      μ ≤ (⟪𝔗.Vs (b + 1) k s w, As (𝔗.Vs (b + 1) k s v)⟫_ℂ).re := by
    rintro s ⟨h1, h2⟩
    refine 𝔗.reach b _ _ ?_ ?_ ?_ ?_
    · have := norm_le_norm_add_norm_sub' (𝔗.Vs (b + 1) k s v) a; linarith
    · have := norm_le_norm_add_norm_sub' (𝔗.Vs (b + 1) k s w) bb; linarith
    · have e1 : 𝔗.Vm b (𝔗.Vs (b + 1) k s v) = a0 + 𝔗.Vm b (𝔗.Vs (b + 1) k s v - a) := by
        rw [map_sub, ha_def, 𝔗.Vm_V]; abel
      have e2 := 𝔗.norm_Vm_le b (𝔗.Vs (b + 1) k s v - a)
      have e3 := norm_sub_norm_le a0 (-(𝔗.Vm b (𝔗.Vs (b + 1) k s v - a)))
      rw [sub_neg_eq_add, ← e1, norm_neg] at e3
      nlinarith [sqrt2_lt, Real.sqrt_nonneg 2]
    · have e1 : 𝔗.Vp b (𝔗.Vs (b + 1) k s w) = b0 + 𝔗.Vp b (𝔗.Vs (b + 1) k s w - bb) := by
        rw [map_sub, hb_def, 𝔗.Vp_V]; abel
      have e2 := 𝔗.norm_Vp_le b (𝔗.Vs (b + 1) k s w - bb)
      have e3 := norm_sub_norm_le b0 (-(𝔗.Vp b (𝔗.Vs (b + 1) k s w - bb)))
      rw [sub_neg_eq_add, ← e1, norm_neg] at e3
      nlinarith [sqrt2_lt, Real.sqrt_nonneg 2]
  let A : (Fin k → Bool) → (𝔗.K (b + 1) →L[ℂ] 𝔗.K (b + 1)) := fun s =>
    if h : good s then Classical.choose (hgood s h) else 0
  have hA : ∀ s, A s ∈ I1K 3 (𝔗.T (b + 1)) := by
    intro s
    by_cases h : good s
    · simp only [A, h, ↓reduceDIte]; exact (Classical.choose_spec (hgood s h)).1
    · simp only [A, h, ↓reduceDIte]; exact zero_mem_I1K 3 _
  refine ⟨A, hA, ?_⟩
  have hpt : ∀ s,
      μ * (1 - 16 * ‖𝔗.Vs (b + 1) k s v - a‖ ^ 2 - 16 * ‖𝔗.Vs (b + 1) k s w - bb‖ ^ 2)
        ≤ (⟪𝔗.Vs (b + 1) k s w, A s (𝔗.Vs (b + 1) k s v)⟫_ℂ).re := by
    intro s
    by_cases h : good s
    · simp only [A, h, ↓reduceDIte]
      refine le_trans ?_ (Classical.choose_spec (hgood s h)).2
      nlinarith [sq_nonneg ‖𝔗.Vs (b + 1) k s v - a‖, sq_nonneg ‖𝔗.Vs (b + 1) k s w - bb‖]
    · simp only [A, h, ↓reduceDIte, ContinuousLinearMap.zero_apply, inner_zero_right,
        Complex.zero_re]
      rcases not_and_or.mp h with h1 | h1 <;> rw [not_lt] at h1
      · have : (1 / 4 : ℝ) ^ 2 ≤ ‖𝔗.Vs (b + 1) k s v - a‖ ^ 2 :=
          pow_le_pow_left₀ (by norm_num) h1 2
        nlinarith [sq_nonneg ‖𝔗.Vs (b + 1) k s w - bb‖]
      · have : (1 / 4 : ℝ) ^ 2 ≤ ‖𝔗.Vs (b + 1) k s w - bb‖ ^ 2 :=
          pow_le_pow_left₀ (by norm_num) h1 2
        nlinarith [sq_nonneg ‖𝔗.Vs (b + 1) k s v - a‖]
  have hva : ∑ s : Fin k → Bool, ‖𝔗.Vs (b + 1) k s v - a‖ ^ 2 ≤ 2 ^ k * (1 / 8) ^ 2 := by
    have e : ∀ s, 𝔗.Vs (b + 1) k s v - a = 𝔗.Vs (b + 1) k s (v - 𝔗.up (b + 1) k a) := by
      intro s; rw [map_sub, Vs_up]
    simp only [e]
    exact (𝔗.sum_norm_sq_Vs_le (b + 1) k _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (by positivity))
  have hwb : ∑ s : Fin k → Bool, ‖𝔗.Vs (b + 1) k s w - bb‖ ^ 2 ≤ 2 ^ k * (1 / 8) ^ 2 := by
    have e : ∀ s, 𝔗.Vs (b + 1) k s w - bb = 𝔗.Vs (b + 1) k s (w - 𝔗.up (b + 1) k bb) := by
      intro s; rw [map_sub, Vs_up]
    simp only [e]
    exact (𝔗.sum_norm_sq_Vs_le (b + 1) k _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) (by positivity))
  rw [inner_Cop, Complex.div_re, Complex.re_sum]
  have h2k : (2 : ℂ) ^ k = ((2 ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [h2k, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal]
  simp only [mul_zero, zero_div, add_zero]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hpt s
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [nsmul_eq_mul, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_one] at hsum
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have pa := mul_le_mul_of_nonneg_left hva hμ.le
  have pb := mul_le_mul_of_nonneg_left hwb hμ.le
  have h1 : μ * 2 ^ k / 2 ≤ ∑ s, (⟪𝔗.Vs (b + 1) k s w, A s (𝔗.Vs (b + 1) k s v)⟫_ℂ).re := by
    linarith
  rw [le_div_iff₀ (by positivity)]
  have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
  linarith

end Tower

/-! ## Compatible isometric embeddings into `ℓ²` and limit operator -/

section Embed

/-- Compatible isometric embeddings `J n : K n →ₗᵢ[ℂ] H` with dense union in `H`. -/
structure IsEmbed {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : ℕ → Type} [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
    (V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)) (J : ∀ n, K n →ₗᵢ[ℂ] H) : Prop where
  comp : ∀ n (v : K n), J (n + 1) (V n v) = J n v
  dense : ∀ (x : H) (δ : ℝ), 0 < δ → ∃ N, ∀ n, N ≤ n → ∃ v : K n, ‖x - J n v‖ ≤ δ

private theorem embed_extend {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (V : E →ₗᵢ[ℂ] F) (h : finrank ℂ E ≤ finrank ℂ F)
    (b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E) :
    ∃ b' : OrthonormalBasis (Fin (finrank ℂ F)) ℂ F, ∀ i, b' (Fin.castLE h i) = V (b i) := by
  classical
  let v : Fin (finrank ℂ F) → F := fun j =>
    if hj : j.val < finrank ℂ E then V (b ⟨j.val, hj⟩) else 0
  let s : Set (Fin (finrank ℂ F)) := {j | j.val < finrank ℂ E}
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i.val < finrank ℂ E := hi
    have hj' : j.val < finrank ℂ E := hj
    have h1 : s.domRestrict v ⟨i, hi⟩ = V (b ⟨i.val, hi'⟩) := dif_pos hi'
    have h2 : s.domRestrict v ⟨j, hj⟩ = V (b ⟨j.val, hj'⟩) := dif_pos hj'
    rw [h1, h2, LinearIsometry.inner_map_map, orthonormal_iff_ite.mp b.orthonormal]
    simp [Fin.ext_iff]
  obtain ⟨b', hb'⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b', fun i => ?_⟩
  have hi : (Fin.castLE h i).val < finrank ℂ E := i.isLt
  rw [hb' _ hi]
  exact dif_pos hi

private def embed_e (i : ℕ) : lp (fun _ : ℕ => ℂ) 2 := lp.single 2 i (1 : ℂ)

-- The following two proofs track proofs in Mathlib: that of `embed_e_orthonormal` tracks the proof
-- of `HilbertBasis.orthonormal`, and that of `embed_single` tracks the `lp.single_smul` step in
-- the proof of `HilbertBasis.hasSum_repr_symm`, both in
-- Mathlib/Analysis/InnerProductSpace/l2Space.lean:
--   Copyright (c) 2022 Heather Macbeth. All rights reserved.
--   Released under Apache 2.0 license as described in the file LICENSE.
--   Authors: Heather Macbeth
private theorem embed_e_orthonormal : Orthonormal ℂ embed_e := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold embed_e
  rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
  split_ifs <;> simp

private theorem embed_single (i : ℕ) (a : ℂ) :
    (lp.single 2 i a : lp (fun _ : ℕ => ℂ) 2) = a • embed_e i := by
  unfold embed_e
  rw [← lp.single_smul, smul_eq_mul, mul_one]

private theorem embed_iso {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℂ E) :
    ∃ J : E →ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2, ∀ i, J (b i) = embed_e i.val := by
  let f : E →ₗ[ℂ] lp (fun _ : ℕ => ℂ) 2 := b.toBasis.constr ℂ fun i => embed_e i.val
  have hf : ∀ i, f (b.toBasis i) = embed_e i.val := fun i => b.toBasis.constr_basis ℂ _ i
  have h1 : Orthonormal ℂ b.toBasis := by
    rw [OrthonormalBasis.coe_toBasis]; exact b.orthonormal
  have h2 : Orthonormal ℂ (f ∘ b.toBasis) := by
    have : f ∘ b.toBasis = embed_e ∘ Fin.val := funext hf
    rw [this]
    exact embed_e_orthonormal.comp _ Fin.val_injective
  exact ⟨f.isometryOfOrthonormal h1 h2, fun i => hf i⟩

/-- Constructs compatible isometric embeddings `J n : K n →ₗᵢ[ℂ] ℓ2` with dense union whenever
`finrank ℂ (K n)` strictly increases. -/
theorem exists_embed (K : ℕ → Type) [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℂ (K n)] [∀ n, FiniteDimensional ℂ (K n)]
    (V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)) (hV : ∀ n, finrank ℂ (K n) < finrank ℂ (K (n + 1))) :
    ∃ J : ∀ n, K n →ₗᵢ[ℂ] ℓ2, IsEmbed V J := by
  have hle : ∀ n, n ≤ finrank ℂ (K n) := fun n =>
    (strictMono_nat_of_lt_succ (f := fun n => finrank ℂ (K n)) hV).le_apply
  choose nxt hnxt using fun n => embed_extend (V n) (hV n).le
  let b : ∀ n, OrthonormalBasis (Fin (finrank ℂ (K n))) ℂ (K n) := fun n =>
    Nat.rec (motive := fun n => OrthonormalBasis (Fin (finrank ℂ (K n))) ℂ (K n))
      (stdOrthonormalBasis ℂ (K 0)) nxt n
  have hb : ∀ n i, b (n + 1) (Fin.castLE (hV n).le i) = V n (b n i) := fun n i =>
    hnxt n (b n) i
  choose J hJ using fun n => embed_iso (b n)
  refine ⟨J, ?_, ?_⟩
  · intro n v
    have : (J (n + 1)).toLinearMap ∘ₗ (V n).toLinearMap = (J n).toLinearMap := by
      refine (b n).toBasis.ext fun i => ?_
      change J (n + 1) (V n (b n i)) = J n (b n i)
      rw [← hb, hJ, hJ]
      rfl
    exact LinearMap.congr_fun this v
  · intro x δ hδ
    have hs := (lp.hasSum_single (p := 2) (by simp) x).tendsto_sum_nat
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs δ hδ
    refine ⟨N, fun n hn => ?_⟩
    have hmem : (∑ i ∈ Finset.range N, (lp.single 2 i (x i) : lp (fun _ : ℕ => ℂ) 2)) ∈
        LinearMap.range (J n).toLinearMap := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have hi' : i < finrank ℂ (K n) := (Finset.mem_range.mp hi).trans_le (hn.trans (hle n))
      rw [embed_single]
      exact Submodule.smul_mem _ _ ⟨b n ⟨i, hi'⟩, hJ n ⟨i, hi'⟩⟩
    obtain ⟨v, hv⟩ := hmem
    refine ⟨v, ?_⟩
    have hv' : J n v = _ := hv
    rw [hv', ← dist_eq_norm, dist_comm]
    exact (hN N le_rfl).le

end Embed

section Proj

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def adj (J : E →ₗᵢ[ℂ] H) : H →L[ℂ] E := ContinuousLinearMap.adjoint J.toContinuousLinearMap

private theorem adj_J (J : E →ₗᵢ[ℂ] H) (v : E) : adj J (J v) = v := by
  apply ext_inner_right ℂ
  intro w
  rw [adj, ContinuousLinearMap.adjoint_inner_left]
  exact J.inner_map_map v w

private theorem inner_adj (J : E →ₗᵢ[ℂ] H) (x : H) (w : E) : ⟪w, adj J x⟫_ℂ = ⟪J w, x⟫_ℂ := by
  rw [adj, ContinuousLinearMap.adjoint_inner_right]; rfl

private theorem norm_adj_le (J : E →ₗᵢ[ℂ] H) (x : H) : ‖adj J x‖ ≤ ‖x‖ := by
  have h1 : ‖adj J‖ ≤ 1 := by
    rw [adj, LinearIsometryEquiv.norm_map]
    exact J.norm_toContinuousLinearMap_le
  simpa using (adj J).le_of_opNorm_le h1 x

private def proj (J : E →ₗᵢ[ℂ] H) (x : H) : H := J (adj J x)

private theorem inner_sub_proj (J : E →ₗᵢ[ℂ] H) (x : H) (u : E) :
    ⟪J u, x - proj J x⟫_ℂ = 0 := by
  rw [proj, inner_sub_right, ← inner_adj, ← J.inner_map_map, sub_self]

private theorem norm_sub_proj_le (J : E →ₗᵢ[ℂ] H) (x : H) (u : E) :
    ‖x - proj J x‖ ≤ ‖x - J u‖ := by
  have h : x - J u = (x - proj J x) + J (adj J x - u) := by
    rw [map_sub, proj]; abel
  have horth : ⟪x - proj J x, J (adj J x - u)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_sub_proj, map_zero]
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [← h] at hp
  nlinarith [sq_nonneg ‖J (adj J x - u)‖, norm_nonneg (x - J u), norm_nonneg (x - proj J x)]

private theorem norm_proj_eq (J : E →ₗᵢ[ℂ] H) (x : H) : ‖proj J x‖ = ‖adj J x‖ := J.norm_map _

end Proj

namespace Tower

variable (𝔗 : Tower) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem τ_tendsto : Tendsto (fun n => 𝔗.τ (n + 1)) atTop (𝓝 0) := by
  have hle : ∀ n, 𝔗.τ (n + 1) ≤ (1 / 2) ^ (n + 1) := fun n => 𝔗.τ_le_pow (n + 1)
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
  exact squeeze_zero (fun _ => (𝔗.τ_pos _).le) hle hlim

omit [CompleteSpace H] in
private theorem exists_up' (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J)
    (n : ℕ) (v : 𝔗.K n) (m : ℕ) (hm : n ≤ m) :
    ∃ w : 𝔗.K m, J m w = J n v ∧
      ‖J m (𝔗.T m w) - J n (𝔗.T n v)‖ ≤ (2 * 𝔗.τ (n + 1) - 2 * 𝔗.τ (m + 1)) * ‖v‖ := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨v, rfl, by simp⟩
  | succ m _ ih =>
    obtain ⟨w, hw, hb⟩ := ih
    refine ⟨𝔗.V m w, by rw [hJ.comp, hw], ?_⟩
    have hnorm : ‖w‖ = ‖v‖ := by
      rw [← (J m).norm_map w, hw, (J n).norm_map]
    have h1 : ‖J (m + 1) (𝔗.T (m + 1) (𝔗.V m w)) - J m (𝔗.T m w)‖ ≤ 𝔗.τ (m + 1) * ‖v‖ := by
      rw [← hJ.comp m (𝔗.T m w), ← map_sub, LinearIsometry.norm_map, ← hnorm]
      exact 𝔗.inter m w
    have h2 := norm_sub_le_norm_sub_add_norm_sub (J (m + 1) (𝔗.T (m + 1) (𝔗.V m w)))
      (J m (𝔗.T m w)) (J n (𝔗.T n v))
    have h3 : 2 * 𝔗.τ (m + 1 + 1) * ‖v‖ ≤ 𝔗.τ (m + 1) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (by linarith [𝔗.τ_half (m + 1)]) (norm_nonneg v)
    linarith

private theorem exists_compress (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (n : ℕ) :
    ∃ A : H →L[ℂ] H, (∀ x, ‖A x‖ ≤ ‖x‖) ∧ ∀ v, A (J n v) = J n (𝔗.T n v) := by
  refine ⟨(J n).toContinuousLinearMap ∘L 𝔗.T n ∘L adj (J n), ?_, ?_⟩
  · intro x
    have h3 := (𝔗.T n).le_of_opNorm_le (𝔗.norm_T_le_one n) (adj (J n) x)
    have h2 := norm_adj_le (J n) x
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map]
    linarith
  · intro v
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, adj_J]

theorem exists_limit_op (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) :
    ∃ T : H →L[ℂ] H, ‖T‖ ≤ 1 ∧
      ∀ n (v : 𝔗.K n), ‖T (J n v) - J n (𝔗.T n v)‖ ≤ 2 * 𝔗.τ (n + 1) * ‖v‖ := by
  choose A hA hAJ using 𝔗.exists_compress J
  have key : ∀ n (v : 𝔗.K n) m, n ≤ m →
      ‖A m (J n v) - J n (𝔗.T n v)‖ ≤ 2 * 𝔗.τ (n + 1) * ‖v‖ := by
    intro n v m hm
    obtain ⟨w, hw, hb⟩ := 𝔗.exists_up' J hJ n v m hm
    rw [← hw, hAJ]
    have : 0 ≤ 𝔗.τ (m + 1) * ‖v‖ := mul_nonneg (𝔗.τ_pos _).le (norm_nonneg v)
    linarith
  have hC : ∀ x, CauchySeq (fun m => A m x) := by
    intro x
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := hJ.dense x (ε / 3) (by linarith)
    have hs : Tendsto (fun n => 2 * 𝔗.τ (n + 1) * (‖x‖ + ε / 3)) atTop (𝓝 0) := by
      simpa using (𝔗.τ_tendsto.const_mul 2).mul_const (‖x‖ + ε / 3)
    obtain ⟨n, hn1, hn2⟩ :=
      ((hs.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by linarith))).and
        (eventually_ge_atTop N)).exists
    obtain ⟨v, hv⟩ := hN n hn2
    refine ⟨n, fun m hm => ?_⟩
    have hvn : ‖v‖ ≤ ‖x‖ + ε / 3 := by
      rw [← (J n).norm_map v]
      have := norm_sub_norm_le (J n v) x
      rw [norm_sub_rev] at this
      linarith
    have h1 := key n v m hm
    have h2 := hA m (x - J n v)
    have h3 := hA n (x - J n v)
    have h4 : 2 * 𝔗.τ (n + 1) * ‖v‖ ≤ 2 * 𝔗.τ (n + 1) * (‖x‖ + ε / 3) :=
      mul_le_mul_of_nonneg_left hvn (by linarith [𝔗.τ_pos (n + 1)])
    have h5 : A m x - A n x =
        A m (x - J n v) + (A m (J n v) - J n (𝔗.T n v)) - A n (x - J n v) := by
      rw [map_sub, map_sub, hAJ]; abel
    rw [dist_eq_norm, h5]
    have h6 := norm_sub_le (A m (x - J n v) + (A m (J n v) - J n (𝔗.T n v))) (A n (x - J n v))
    have h7 := norm_add_le (A m (x - J n v)) (A m (J n v) - J n (𝔗.T n v))
    linarith
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hC x)
  let L : H →ₗ[ℂ] H :=
    { toFun := f
      map_add' := fun x y => by
        refine tendsto_nhds_unique (hf (x + y)) ?_
        simpa only [map_add] using (hf x).add (hf y)
      map_smul' := fun a x => by
        refine tendsto_nhds_unique (hf (a • x)) ?_
        simpa only [map_smul, RingHom.id_apply] using (hf x).const_smul a }
  have hL : ∀ x, ‖L x‖ ≤ 1 * ‖x‖ := by
    intro x
    rw [one_mul]
    exact le_of_tendsto' (hf x).norm (fun m => hA m x)
  refine ⟨L.mkContinuous 1 hL, L.mkContinuous_norm_le zero_le_one hL, fun n v => ?_⟩
  refine le_of_tendsto ((hf (J n v)).sub_const (J n (𝔗.T n v))).norm ?_
  filter_upwards [eventually_ge_atTop n] with m hm using key n v m hm

private theorem aeval_chain (p : ℂ[X]) (n m : ℕ) (hm : n ≤ m) :
    ‖aeval (𝔗.T m) p‖ ≤
      ‖aeval (𝔗.T n) p‖ + 2 * (ell p * 𝔗.τ (n + 1)) - 2 * (ell p * 𝔗.τ (m + 1)) := by
  induction m, hm using Nat.le_induction with
  | base => linarith
  | succ m _ ih =>
    have h1 := 𝔗.aeval_le m p
    have h2 : ell p * 𝔗.τ (m + 1 + 1) ≤ ell p * (𝔗.τ (m + 1) / 2) :=
      mul_le_mul_of_nonneg_left (𝔗.τ_half (m + 1)) (ell_nonneg p)
    linarith

/-- Quantitative polynomial intertwining and norm bounds characterizing the limit contraction `T`
of a coupled-block tower `𝔗`. -/
structure IsLimit (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (T : H →L[ℂ] H) : Prop where
  norm_le : ‖T‖ ≤ 1
  aeval_inter : ∀ n (p : ℂ[X]) (v : 𝔗.K n),
    ‖aeval T p (J n v) - J n (aeval (𝔗.T n) p v)‖ ≤ 2 * (ell p * 𝔗.τ (n + 1)) * ‖v‖
  aeval_norm : ∀ n (p : ℂ[X]), ‖aeval T p‖ ≤ ‖aeval (𝔗.T n) p‖ + 2 * (ell p * 𝔗.τ (n + 1))

omit [CompleteSpace H] in
private theorem isLimit_of_inter (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J)
    (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1)
    (hi : ∀ n (v : 𝔗.K n), ‖T (J n v) - J n (𝔗.T n v)‖ ≤ 2 * 𝔗.τ (n + 1) * ‖v‖) :
    𝔗.IsLimit J T := by
  have hinter : ∀ n (p : ℂ[X]) (v : 𝔗.K n),
      ‖aeval T p (J n v) - J n (aeval (𝔗.T n) p v)‖ ≤ 2 * (ell p * 𝔗.τ (n + 1)) * ‖v‖ := by
    intro n p v
    have h1 : ‖T ∘L (J n).toContinuousLinearMap - (J n).toContinuousLinearMap ∘L 𝔗.T n‖ ≤
        2 * 𝔗.τ (n + 1) :=
      ContinuousLinearMap.opNorm_le_bound _ (by linarith [𝔗.τ_pos (n + 1)]) (fun w => hi n w)
    have h2 := norm_aeval_intertwine T (𝔗.T n) (J n).toContinuousLinearMap hT
      (𝔗.norm_T_le_one n) p
    have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 (ell_nonneg p))
    have h4 := ContinuousLinearMap.le_of_opNorm_le _ h3 v
    calc _ ≤ ell p * (2 * 𝔗.τ (n + 1)) * ‖v‖ := h4
      _ = _ := by ring
  refine ⟨hT, hinter, fun n p => ?_⟩
  set C := ‖aeval (𝔗.T n) p‖ + 2 * (ell p * 𝔗.τ (n + 1)) with hCdef
  have hC : 0 ≤ C := by
    have := mul_nonneg (ell_nonneg p) (𝔗.τ_pos (n + 1)).le
    have := norm_nonneg (aeval (𝔗.T n) p)
    linarith
  have hlev : ∀ m, n ≤ m → ∀ v : 𝔗.K m, ‖aeval T p (J m v)‖ ≤ C * ‖J m v‖ := by
    intro m hm v
    have h1 := hinter m p v
    have h2 := ContinuousLinearMap.le_of_opNorm_le _ (𝔗.aeval_chain p n m hm) v
    have h3 := norm_sub_norm_le (aeval T p (J m v)) (J m (aeval (𝔗.T m) p v))
    rw [LinearIsometry.norm_map] at h3 ⊢
    rw [← hCdef] at h2
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ hC (fun x => ?_)
  have hclosed : IsClosed {x : H | ‖aeval T p x‖ ≤ C * ‖x‖} :=
    isClosed_le (aeval T p).continuous.norm (continuous_const.mul continuous_norm)
  have hx : x ∈ closure {x : H | ‖aeval T p x‖ ≤ C * ‖x‖} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hJ.dense x (ε / 2) (by linarith)
    obtain ⟨v, hv⟩ := hN (max N n) (le_max_left _ _)
    refine ⟨J _ v, hlev _ (le_max_right _ _) v, ?_⟩
    rw [dist_eq_norm]
    linarith
  rwa [hclosed.closure_eq] at hx

theorem exists_limit (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) :
    ∃ T : H →L[ℂ] H, 𝔗.IsLimit J T := by
  obtain ⟨T, hT, hi⟩ := 𝔗.exists_limit_op J hJ
  exact ⟨T, 𝔗.isLimit_of_inter J hJ T hT hi⟩

omit [CompleteSpace H] in
theorem J_up (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) (n k : ℕ) (v : 𝔗.K n) :
    J (n + k) (𝔗.up n k v) = J n v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [up_succ]; exact (hJ.comp (n + k) _).trans ih

private theorem adj_J_up (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) (n k : ℕ) (v : 𝔗.K n) :
    adj (J (n + k)) (J n v) = 𝔗.up n k v := by
  rw [← 𝔗.J_up J hJ n k v, adj_J]

private theorem proj_tendsto (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) (x : H) :
    Tendsto (fun N => ‖x - proj (J N) x‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hJ.dense x (ε / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨v, hv⟩ := hN n hn
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  exact lt_of_le_of_lt ((norm_sub_proj_le (J n) x v).trans hv) (by linarith)

omit [CompleteSpace H] in
private theorem pow_mem_of_sq_and_cube (T : H →L[ℂ] H) (M : Submodule ℂ H)
    (h2 : ∀ x ∈ M, (T ^ 2) x ∈ M) (h3 : ∀ x ∈ M, (T ^ 3) x ∈ M) :
    ∀ r : ℕ, 2 ≤ r → ∀ x ∈ M, (T ^ r) x ∈ M := by
  have hsem : ∀ r : ℕ, 2 ≤ r → ∃ a b : ℕ, r = 2 * a + 3 * b := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact ⟨1, 0, rfl⟩
    | succ r hr ih =>
      obtain ⟨a, b, hab⟩ := ih
      rcases b with _ | b
      · have ha : 1 ≤ a := by omega
        exact ⟨a - 1, 1, by omega⟩
      · exact ⟨a + 2, b, by omega⟩
  have hpow2 : ∀ a : ℕ, ∀ x ∈ M, (T ^ (2 * a)) x ∈ M := by
    intro a
    induction a with
    | zero => intro x hx; simpa using hx
    | succ a ih =>
      intro x hx
      rw [Nat.mul_succ, pow_add, ContinuousLinearMap.mul_apply]
      exact ih _ (h2 x hx)
  have hpow3 : ∀ b : ℕ, ∀ x ∈ M, (T ^ (3 * b)) x ∈ M := by
    intro b
    induction b with
    | zero => intro x hx; simpa using hx
    | succ b ih =>
      intro x hx
      rw [Nat.mul_succ, pow_add, ContinuousLinearMap.mul_apply]
      exact ih _ (h3 x hx)
  intro r hr x hx
  obtain ⟨a, b, rfl⟩ := hsem r hr
  rw [pow_add, ContinuousLinearMap.mul_apply]
  exact hpow2 a _ (hpow3 b x hx)

omit [CompleteSpace H] in
private theorem aeval_X3_mul_mem_of_sq_and_cube (T : H →L[ℂ] H) (M : Submodule ℂ H)
    (h2 : ∀ x ∈ M, (T ^ 2) x ∈ M) (h3 : ∀ x ∈ M, (T ^ 3) x ∈ M)
    (p : ℂ[X]) (x : H) (hx : x ∈ M) : aeval T (X ^ 3 * p) x ∈ M := by
  have hpow := pow_mem_of_sq_and_cube T M h2 h3
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, map_add, ContinuousLinearMap.add_apply]
    exact M.add_mem hp hq
  | monomial j a =>
    have hmon : (X : ℂ[X]) ^ 3 * monomial j a = monomial (j + 3) a := by
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_add,
        add_comm 3 j]
    rw [hmon, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      ContinuousLinearMap.smul_apply]
    exact M.smul_mem a (hpow (j + 3) (by omega) x hx)

omit [CompleteSpace H] in
private theorem exists_unit (M : Submodule ℂ H) (h : M ≠ ⊥) : ∃ x ∈ M, ‖x‖ = 1 := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, M.smul_mem _ hx, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hpos).le,
    inv_mul_cancel₀ hpos.ne']

private theorem limit_step (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) (T : H →L[ℂ] H)
    (hT : 𝔗.IsLimit J T) (ξ ζ : H) (hξ : ‖ξ‖ = 1) (hζ : ‖ζ‖ = 1)
    (horth : ∀ p : ℂ[X], ⟪ζ, aeval T (X ^ 3 * p) ξ⟫_ℂ = 0) (b : ℕ)
    (hb1 : ‖ξ - proj (J b) ξ‖ ≤ 1 / 8) (hb2 : ‖ζ - proj (J b) ζ‖ ≤ 1 / 8) (k : ℕ) :
    𝔗.μ (b + 1) / 4 ≤
      2 * (‖ξ - proj (J (b + 1 + k)) ξ‖ + ‖ζ - proj (J (b + 1 + k)) ζ‖) := by
  have ha1 : ‖adj (J b) ξ‖ ≤ 1 := (norm_adj_le (J b) ξ).trans hξ.le
  have hb1' : ‖adj (J b) ζ‖ ≤ 1 := (norm_adj_le (J b) ζ).trans hζ.le
  have ha2 : 7 / 8 ≤ ‖adj (J b) ξ‖ := by
    have := norm_sub_norm_le ξ (ξ - proj (J b) ξ)
    rw [sub_sub_cancel, norm_proj_eq, hξ] at this
    linarith
  have hb2' : 7 / 8 ≤ ‖adj (J b) ζ‖ := by
    have := norm_sub_norm_le ζ (ζ - proj (J b) ζ)
    rw [sub_sub_cancel, norm_proj_eq, hζ] at this
    linarith
  have hv1 : ‖adj (J (b + 1 + k)) ξ‖ ≤ 1 := (norm_adj_le _ ξ).trans hξ.le
  have hw1 : ‖adj (J (b + 1 + k)) ζ‖ ≤ 1 := (norm_adj_le _ ζ).trans hζ.le
  have hup : ∀ x : H, adj (J (b + 1 + k)) (proj (J b) x) =
      𝔗.up (b + 1) k (𝔗.V b (adj (J b) x)) := by
    intro x
    rw [proj, ← hJ.comp b, 𝔗.adj_J_up J hJ (b + 1) k]
  have hva : ‖adj (J (b + 1 + k)) ξ - 𝔗.up (b + 1) k (𝔗.V b (adj (J b) ξ))‖ ≤ 1 / 8 := by
    rw [← hup, ← map_sub]
    exact (norm_adj_le _ _).trans hb1
  have hwb : ‖adj (J (b + 1 + k)) ζ - 𝔗.up (b + 1) k (𝔗.V b (adj (J b) ζ))‖ ≤ 1 / 8 := by
    rw [← hup, ← map_sub]
    exact (norm_adj_le _ _).trans hb2
  obtain ⟨A, hA, hC⟩ := 𝔗.fibers b k _ _ ha1 ha2 hb1' hb2' _ _ hva hwb
  obtain ⟨A', hA', hAC⟩ := 𝔗.splitting (b + 1) k A hA
  obtain ⟨p, hp, hpL⟩ := (LconstK_spec 3 (𝔗.T (b + 1 + k))).2 A' hA'
  have hellq : ell (X ^ 3 * p) ≤ 3 * LconstK 3 (𝔗.T (b + 1 + k)) := by
    have h3 := ell_X_pow_mul_le (m := 3) (by omega) p
    push_cast at h3
    linarith
  have hγ : 2 * (ell (X ^ 3 * p) * 𝔗.τ (b + 1 + k + 1)) ≤ 𝔗.gam (b + 1 + k + 1) := by
    rw [gam_succ]
    have h1 := mul_le_mul_of_nonneg_right hellq (𝔗.τ_pos (b + 1 + k + 1)).le
    have h2 : 0 ≤ LconstK 3 (𝔗.T (b + 1 + k)) * 𝔗.τ (b + 1 + k + 1) :=
      mul_nonneg (by linarith [one_le_LconstK 3 (𝔗.T (b + 1 + k))]) (𝔗.τ_pos _).le
    linarith
  have hγ1 := 𝔗.gam_le (b + 1 + k)
  have hqT : ‖aeval T (X ^ 3 * p)‖ ≤ 2 := by
    have h1 := hT.aeval_norm (b + 1 + k) (X ^ 3 * p)
    rw [← hp] at h1
    linarith [hA'.2]
  have hinter := hT.aeval_inter (b + 1 + k) (X ^ 3 * p) (adj (J (b + 1 + k)) ξ)
  rw [← hp] at hinter
  have hid : ⟪ζ, aeval T (X ^ 3 * p) ξ⟫_ℂ =
      ⟪ζ - J (b + 1 + k) (adj (J (b + 1 + k)) ζ), aeval T (X ^ 3 * p) ξ⟫_ℂ +
      ⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
        aeval T (X ^ 3 * p) (ξ - J (b + 1 + k) (adj (J (b + 1 + k)) ξ))⟫_ℂ +
      ⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
        aeval T (X ^ 3 * p) (J (b + 1 + k) (adj (J (b + 1 + k)) ξ)) -
          J (b + 1 + k) (A' (adj (J (b + 1 + k)) ξ))⟫_ℂ +
      ⟪adj (J (b + 1 + k)) ζ, (A' - 𝔗.Cop (b + 1) k A) (adj (J (b + 1 + k)) ξ)⟫_ℂ +
      ⟪adj (J (b + 1 + k)) ζ, 𝔗.Cop (b + 1) k A (adj (J (b + 1 + k)) ξ)⟫_ℂ := by
    rw [_root_.sub_apply, inner_sub_right (𝕜 := ℂ) (adj (J (b + 1 + k)) ζ),
      ← (J (b + 1 + k)).inner_map_map (adj (J (b + 1 + k)) ζ) (A' _)]
    simp only [inner_sub_left, inner_sub_right, map_sub]
    ring
  have e1 : ‖⟪ζ - J (b + 1 + k) (adj (J (b + 1 + k)) ζ), aeval T (X ^ 3 * p) ξ⟫_ℂ‖ ≤
      ‖ζ - proj (J (b + 1 + k)) ζ‖ * 2 := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have := (aeval T (X ^ 3 * p)).le_of_opNorm_le hqT ξ
    rwa [hξ, mul_one] at this
  have e2 : ‖⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
      aeval T (X ^ 3 * p) (ξ - J (b + 1 + k) (adj (J (b + 1 + k)) ξ))⟫_ℂ‖ ≤
      1 * (2 * ‖ξ - proj (J (b + 1 + k)) ξ‖) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one)
    · rw [(J _).norm_map]; exact hw1
    · exact (aeval T (X ^ 3 * p)).le_of_opNorm_le hqT _
  have e3 : ‖⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
      aeval T (X ^ 3 * p) (J (b + 1 + k) (adj (J (b + 1 + k)) ξ)) -
        J (b + 1 + k) (A' (adj (J (b + 1 + k)) ξ))⟫_ℂ‖ ≤ 1 * (𝔗.gam (b + 1 + k + 1) * 1) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one)
    · rw [(J _).norm_map]; exact hw1
    · refine hinter.trans ?_
      exact mul_le_mul hγ hv1 (norm_nonneg _) (𝔗.gam_nonneg _)
  have e4 : ‖⟪adj (J (b + 1 + k)) ζ, (A' - 𝔗.Cop (b + 1) k A) (adj (J (b + 1 + k)) ξ)⟫_ℂ‖ ≤
      1 * (𝔗.rho (b + 1) k * 1) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul hw1 ?_ (norm_nonneg _) zero_le_one)
    exact ((A' - 𝔗.Cop (b + 1) k A).le_opNorm _).trans
      (mul_le_mul hAC hv1 (norm_nonneg _) ((norm_nonneg _).trans hAC))
  have hρ : 𝔗.rho (b + 1) k + 𝔗.gam (b + 1 + k + 1) ≤ 𝔗.μ (b + 1) / 4 := by
    have h := 𝔗.sum_gam_le (b + 1) (k + 1)
    rw [Finset.sum_range_succ, show b + 1 + 1 + k = b + 1 + k + 1 by ring] at h
    have : (0 : ℝ) < (1 / 2) ^ (k + 1 + 2) := by positivity
    rw [rho]
    nlinarith [𝔗.μ_pos (b + 1)]
  have h0 := horth p
  rw [hid] at h0
  have hre := congrArg Complex.re h0
  rw [Complex.zero_re, Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re] at hre
  have r1 := Complex.abs_re_le_norm
    ⟪ζ - J (b + 1 + k) (adj (J (b + 1 + k)) ζ), aeval T (X ^ 3 * p) ξ⟫_ℂ
  have r2 := Complex.abs_re_le_norm ⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
      aeval T (X ^ 3 * p) (ξ - J (b + 1 + k) (adj (J (b + 1 + k)) ξ))⟫_ℂ
  have r3 := Complex.abs_re_le_norm ⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
      aeval T (X ^ 3 * p) (J (b + 1 + k) (adj (J (b + 1 + k)) ξ)) -
        J (b + 1 + k) (A' (adj (J (b + 1 + k)) ξ))⟫_ℂ
  have r4 := Complex.abs_re_le_norm
    ⟪adj (J (b + 1 + k)) ζ, (A' - 𝔗.Cop (b + 1) k A) (adj (J (b + 1 + k)) ξ)⟫_ℂ
  rw [abs_le] at r1 r2 r3 r4
  linarith [r1.1, r2.1, r3.1, r4.1]

/-- **Joint `(T², T³)`-transitivity for any `I1K 3` tower**: every closed subspace `M ⊆ H`
invariant under both `T ^ 2` and `T ^ 3` is `{0}` or `H`. -/
theorem no_invariant_subspace_of_sq_and_cube (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J)
    (T : H →L[ℂ] H) (hT : 𝔗.IsLimit J T) (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (hinv2 : ∀ x ∈ M, (T ^ 2) x ∈ M) (hinv3 : ∀ x ∈ M, (T ^ 3) x ∈ M) : M = ⊥ ∨ M = ⊤ := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hbot, htop⟩ := hcon
  have : CompleteSpace M := hM.completeSpace_coe
  have horth : Mᗮ ≠ ⊥ := fun h => htop (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨ξ, hξM, hξ⟩ := exists_unit M hbot
  obtain ⟨ζ, hζM, hζ⟩ := exists_unit Mᗮ horth
  have hq : ∀ p : ℂ[X], ⟪ζ, aeval T (X ^ 3 * p) ξ⟫_ℂ = 0 := fun p =>
    Submodule.inner_left_of_mem_orthogonal
      (aeval_X3_mul_mem_of_sq_and_cube T M hinv2 hinv3 p ξ hξM) hζM
  have h1 := 𝔗.proj_tendsto J hJ ξ
  have h2 := 𝔗.proj_tendsto J hJ ζ
  obtain ⟨b, hb⟩ := ((h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).and
    (h2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))).exists
  have hμ := 𝔗.μ_pos (b + 1)
  have hshift : Tendsto (fun k : ℕ => b + 1 + k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun n => ⟨n, fun k hk => by omega⟩
  have h3 : Tendsto (fun k => 2 * (‖ξ - proj (J (b + 1 + k)) ξ‖ + ‖ζ - proj (J (b + 1 + k)) ζ‖))
      atTop (𝓝 0) := by
    have := ((h1.comp hshift).add (h2.comp hshift)).const_mul 2
    simpa [Function.comp_def] using this
  have h4 := ge_of_tendsto' h3 fun k => 𝔗.limit_step J hJ T hT ξ ζ hξ hζ hq b hb.1.le hb.2.le k
  linarith

/-- Any closed `T`-invariant subspace of `H` is `{0}` or `H`. -/
theorem no_invariant_subspace (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J)
    (T : H →L[ℂ] H) (hT : 𝔗.IsLimit J T) (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (hinv : ∀ x ∈ M, T x ∈ M) : M = ⊥ ∨ M = ⊤ :=
  𝔗.no_invariant_subspace_of_sq_and_cube J hJ T hT M hM
    (fun x hx => by rw [sq, ContinuousLinearMap.mul_apply]; exact hinv _ (hinv x hx))
    (fun x hx => by
      rw [pow_succ, sq, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
      exact hinv _ (hinv _ (hinv x hx)))

end Tower

-- The density step `hd` in the following proof of `ℓ2_separable` tracks the proof of
-- `HilbertBasis.dense_span` and the `lp.hasSum_single` and `lp.single_smul` steps in that of
-- `HilbertBasis.hasSum_repr_symm`, and the orthonormality step in `ℓ2_not_finiteDimensional` tracks
-- the proof of `HilbertBasis.orthonormal`, all in Mathlib,
-- Mathlib/Analysis/InnerProductSpace/l2Space.lean:
--   Copyright (c) 2022 Heather Macbeth. All rights reserved.
--   Released under Apache 2.0 license as described in the file LICENSE.
--   Authors: Heather Macbeth
theorem ℓ2_separable : TopologicalSpace.SeparableSpace ℓ2 := by
  have hd : Dense ((Submodule.span ℂ
      (Set.range fun i : ℕ => (lp.single 2 i (1 : ℂ) : ℓ2))) : Set ℓ2) := by
    intro x
    have hs := (lp.hasSum_single (p := 2) (by simp) x).tendsto_sum_nat
    refine mem_closure_of_tendsto hs (Filter.Eventually.of_forall fun _ => ?_)
    refine Submodule.sum_mem _ fun i _ => ?_
    have : (lp.single 2 i (x i) : ℓ2) = (x i) • lp.single 2 i (1 : ℂ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h := (Set.countable_range fun i : ℕ => (lp.single 2 i (1 : ℂ) : ℓ2)).isSeparable.span
    (R := ℂ)
  rw [← TopologicalSpace.isSeparable_univ_iff, ← hd.closure_eq]
  exact h.closure

theorem ℓ2_not_finiteDimensional : ¬ FiniteDimensional ℂ ℓ2 := by
  intro _
  have ho : Orthonormal ℂ (fun i : ℕ => (lp.single 2 i (1 : ℂ) : ℓ2)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
    split_ifs <;> simp
  exact Module.Finite.not_linearIndependent_of_infinite _ ho.linearIndependent

end TruthMines.Core.OperatorTheory.CoupledBlocks
