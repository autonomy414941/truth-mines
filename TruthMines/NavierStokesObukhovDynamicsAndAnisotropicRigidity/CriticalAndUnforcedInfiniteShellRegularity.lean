import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Sequences
import TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity.SuperLacunaryGlobalRegularityAndThreshold

/-!
# Critical & Super-Threshold `K = ∞` Global Regularity (`b ≥ α / 2`) and Unforced Window Smoothing (`α < 2 b + 1`)

Pure-kernel Lean 4 theorems advancing the theory of the infinite-shell (`K = ∞`) viscous Obukhov
shell system on double-exponential frequency scales `N_k = N₀^(b^k)` (cf. Stan Palasek,
*Finite-time blow-up in an elementary model of the 3D Navier–Stokes equations*,
`arXiv:2605.13827v1`, May 2026):

1. **Global `[0, ∞)` Existence, Uniqueness, and `𝒞^∞` Regularity Across All `b ≥ α / 2`, Including
   the Critical Energy-Supercritical Boundary `b = α / 2` (`α = 2 b > 2`)**
   (`doubleExp_infinite_shell_global_unique_smooth_solution_of_alpha_le_2b`):
   - At `b = α / 2`, `N_{k-1}^α = N_k²` is scale-critical against viscous dissipation `ν N_k²`, so
     subcritical Young absorption (`superLacunaryGrowthCeiling`) diverges to `+∞`.
   - Using a **Cesàro enstrophy-depletion tail-energy Lyapunov functional** over shells
     `j ∈ {M + 1, …, 2 M}`, we prove `K`-uniform high-shell kinetic energy smallness
     `R_{2M}(t) ≤ ν² / 8` (`|X_m(t)| ≤ ν / 2` for all `m ≥ 2 M`), absorbing critical high-shell
     stretching into `(ν / 2) N_{m+1}^{2s+2} X_{m+1}²` with zero loss.
   - Combining radially retracted Picard–Lindelöf global Galerkin solvability, countable-product
     Tychonoff–Arzelà–Ascoli `K → ∞` compactness, finite-cutoff Grönwall uniqueness in `𝒞^{α+1}`,
     and `[0, n + 1]` gluing establishes a **unique global `[0, ∞)` `𝒞^∞` solution** of the forced
     `K = ∞` viscous Obukhov ODE for arbitrary-sign, arbitrarily large `𝒞^∞` initial data and any
     continuous locally uniformly smooth forcing `f` (closing the `b = α / 2` phase boundary and
     settling Palasek Fig. 1 Footnote 2's smooth-forcing conjecture throughout `b ≥ α / 2`).
2. **Instantaneous Gaussian-in-Frequency Smoothing & Uniform Unforced-Window Obstruction Across All
   `α < 2 b + 1` (`b > (α - 1) / 2`)**
   (`doubleExp_infinite_shell_unforced_window_gevrey_smoothing_of_alpha_lt_2b_add_1`,
   `no_uniform_unforced_window_for_nonneg_viscous_blowup_of_alpha_lt_2b_add_1`,
   `not_unforced_nonneg_viscous_doubleExp_blowup_of_alpha_lt_2b_add_1`):
   - Along any nonnegative (`X_k ≥ 0`) `C¹` `K = ∞` trajectory on `[t₁, T_*]` (`t₁ < T_*`) with
     finite initial kinetic energy at `t₁` and `f_k(t) ≤ 0` (in particular `f ≡ 0`), single-shell
     enstrophy integration and an integrating-factor bound prove instantaneous Gaussian-in-frequency
     decay `0 ≤ X_k(T_*) ≤ √(2 E₀) exp(-(ν (T_* - t₁) / 2) N_k²)` for `k ≥ k_*` (hence
     `X(T_*) ∈ 𝒞^∞` even from rough `ℓ²` data at `t₁`) whenever `α < 2 b + 1`.
   - Rules out any uniform pre-blowup unforced window `[T_* - δ, T_*]` (`δ > 0`) for nonnegative
     blow-up solutions in `max(1, (α - 1)/2) < b < α / 2` (proving `inf_k δ_k = 0` in Palasek's
     Theorem 1.3 is unavoidable) and reduces the unforced nonnegative blow-up problem strictly to
     the hyper-supercritical remainder `α ≥ 2 b + 1` (`α > 3`, `1 < b ≤ (α - 1) / 2`).
-/

set_option autoImplicit false

namespace TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators BoundedContinuousFunction NNReal Topology

/-! ## Section 1: Double-exponential geometric series, Besov-to-Sobolev bounds, and scale growth -/

/-- Truncated tail kinetic energy `R_j(X) = (1 / 2) ∑_{k=j}^K X_k²`. -/
noncomputable def shellTailEnergy (j K : ℕ) (X : ℕ → ℝ) : ℝ :=
  ((1 : ℝ) / 2) * ∑ k ∈ Finset.Ico j (K + 1), (X k) ^ 2

theorem shellTailEnergy_nonneg (j K : ℕ) (X : ℕ → ℝ) : 0 ≤ shellTailEnergy j K X := by
  unfold shellTailEnergy
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem shellTailEnergy_eq_zero_of_lt {j K : ℕ} (h : K < j) (X : ℕ → ℝ) :
    shellTailEnergy j K X = 0 := by
  unfold shellTailEnergy
  have hemp : Finset.Ico j (K + 1) = ∅ := Finset.Ico_eq_empty (by omega)
  rw [hemp, Finset.sum_empty, mul_zero]

theorem shellTailEnergy_antitone {i j : ℕ} (hij : i ≤ j) (K : ℕ) (X : ℕ → ℝ) :
    shellTailEnergy j K X ≤ shellTailEnergy i K X := by
  unfold shellTailEnergy
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro k hk
  simp only [Finset.mem_Ico] at hk ⊢
  exact ⟨le_trans hij hk.1, hk.2⟩

theorem abs_mode_le_sqrt_two_mul_shellTailEnergy {j m K : ℕ} (hjm : j ≤ m) (hmK : m ≤ K)
    (X : ℕ → ℝ) :
    |X m| ≤ Real.sqrt (2 * shellTailEnergy j K X) := by
  have hm_mem : m ∈ Finset.Ico j (K + 1) := Finset.mem_Ico.mpr ⟨hjm, Nat.lt_succ_of_le hmK⟩
  have hle : (X m) ^ 2 ≤ ∑ k ∈ Finset.Ico j (K + 1), (X k) ^ 2 :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _) hm_mem
  have h2 : (X m) ^ 2 ≤ 2 * shellTailEnergy j K X := by unfold shellTailEnergy; linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h2

theorem shellTailEnergy_eq_sub_shellEnergy {j K : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K)
    (X : ℕ → ℝ) :
    shellTailEnergy j K X = shellEnergy K X - shellEnergy (j - 1) X := by
  unfold shellTailEnergy shellEnergy
  have hj_eq : (j - 1) + 1 = j := Nat.sub_add_cancel hj1
  rw [hj_eq]
  have hsplit := Finset.sum_range_add_sum_Ico (fun k => (X k) ^ 2) (Nat.le_succ_of_le hjK)
  linarith

/-- Elementary Bernoulli inequality `1 + k (b - 1) ≤ b^k` for `b > 1`. -/
theorem one_add_nat_mul_sub_le_pow {b : ℝ} (hb : 1 < b) (k : ℕ) :
    1 + (k : ℝ) * (b - 1) ≤ b ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hb_nn : 0 ≤ b := by linarith
    have hstep : 1 + ((m + 1 : ℕ) : ℝ) * (b - 1) ≤ b * (1 + (m : ℝ) * (b - 1)) := by
      push_cast
      have hsq : 0 ≤ (m : ℝ) * (b - 1) ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg _)
      nlinarith
    calc 1 + ((m + 1 : ℕ) : ℝ) * (b - 1)
        ≤ b * (1 + (m : ℝ) * (b - 1)) := hstep
      _ ≤ b * b ^ m := mul_le_mul_of_nonneg_left ih hb_nn
      _ = b ^ (m + 1) := by rw [pow_succ]; ring

/-- Finite geometric partial sum bound `∑_{k=0}^K q^k ≤ 1 / (1 - q)` for `0 ≤ q < 1`. -/
theorem sum_pow_le_one_div_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), q ^ k ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  have hid : (1 - q) * ∑ k ∈ Finset.range (K + 1), q ^ k = 1 - q ^ (K + 1) := by
    induction K with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  rw [le_div_iff₀ h1q, mul_comm]
  have hpow_nn : 0 ≤ q ^ (K + 1) := pow_nonneg hq0 (K + 1)
  linarith

/-- Explicit geometric decay ratio `q(N₀, b) = (N₀^(2 (b - 1)))⁻¹ ∈ (0, 1)` on `doubleExpScale`. -/
noncomputable def doubleExpGeomRatio (N₀ b : ℝ) : ℝ :=
  (N₀ ^ (2 * (b - 1)))⁻¹

theorem doubleExpGeomRatio_bounds {N₀ b : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) :
    0 < doubleExpGeomRatio N₀ b ∧ doubleExpGeomRatio N₀ b < 1 := by
  unfold doubleExpGeomRatio
  have hgt : 1 < N₀ ^ (2 * (b - 1)) := Real.one_lt_rpow hN₀ (by linarith)
  exact ⟨inv_pos.mpr (lt_trans zero_lt_one hgt), inv_lt_one_of_one_lt₀ hgt⟩

theorem doubleExpScale_inv_sq_le_geom {N₀ b : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (k : ℕ) :
    (((doubleExpScale N₀ b hN₀ hb).N k) ^ 2)⁻¹ ≤ (doubleExpGeomRatio N₀ b) ^ k := by
  have hNpos : 0 < N₀ := lt_trans zero_lt_one hN₀
  have hbern := one_add_nat_mul_sub_le_pow hb k
  have hexp_le : (2 * (b - 1)) * (k : ℝ) ≤ b ^ k * 2 := by linarith
  have hrpow_le : (N₀ ^ (2 * (b - 1))) ^ k ≤ ((doubleExpScale N₀ b hN₀ hb).N k) ^ 2 := by
    change (N₀ ^ (2 * (b - 1))) ^ k ≤ (N₀ ^ (b ^ k)) ^ 2
    rw [← Real.rpow_natCast (N₀ ^ (2 * (b - 1))) k, ← Real.rpow_natCast (N₀ ^ (b ^ k)) 2,
      ← Real.rpow_mul hNpos.le, ← Real.rpow_mul hNpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hN₀.le (by push_cast; linarith)
  unfold doubleExpGeomRatio
  rw [inv_pow]
  exact inv_anti₀ (pow_pos (Real.rpow_pos_of_pos hNpos _) k) hrpow_le

/-- Uniform-in-`K` Sobolev `H^s` bound from a Besov `𝒞^{s+1}` bound on `doubleExpScale`. -/
theorem doubleExp_shellSobolevEnergy_le_of_besov_succ
    {N₀ b : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (s : ℝ) {M : ℝ} (_hM : 0 ≤ M)
    (Y : ℕ → ℝ) (hY : ∀ k : ℕ, shellBesovTerm (doubleExpScale N₀ b hN₀ hb) (s + 1) Y k ≤ M)
    (K : ℕ) :
    shellSobolevEnergy (doubleExpScale N₀ b hN₀ hb) s K Y ≤
      M ^ 2 / (2 * (1 - doubleExpGeomRatio N₀ b)) := by
  let S := doubleExpScale N₀ b hN₀ hb
  have hq := doubleExpGeomRatio_bounds hN₀ hb
  have hterm : ∀ k ∈ Finset.range (K + 1),
      (S.N k) ^ (2 * s) * (Y k) ^ 2 ≤ M ^ 2 * (doubleExpGeomRatio N₀ b) ^ k := by
    intro k _
    have hNk_pos : 0 < S.N k := S.pos k
    have hbesov := hY k
    have hnn : 0 ≤ shellBesovTerm S (s + 1) Y k :=
      mul_nonneg (Real.rpow_pos_of_pos hNk_pos _).le (abs_nonneg _)
    have hsq_le : (shellBesovTerm S (s + 1) Y k) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ hnn hbesov 2
    have hid : (S.N k) ^ (2 * s) * (Y k) ^ 2 =
        (shellBesovTerm S (s + 1) Y k) ^ 2 * ((S.N k) ^ 2)⁻¹ := by
      unfold shellBesovTerm
      rw [mul_pow, sq_abs, ← Real.rpow_natCast ((S.N k) ^ (s + 1)) 2,
        ← Real.rpow_mul hNk_pos.le]
      have hexp : (s + 1) * (2 : ℕ) = 2 * s + 2 := by push_cast; ring
      rw [hexp, Real.rpow_add hNk_pos, Real.rpow_two]
      have hsq_ne : (S.N k) ^ 2 ≠ 0 := (pow_pos hNk_pos 2).ne'
      field_simp [hsq_ne]
    rw [hid]
    exact mul_le_mul hsq_le (doubleExpScale_inv_sq_le_geom hN₀ hb k)
      (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg M)
  unfold shellSobolevEnergy
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hgeom := sum_pow_le_one_div_one_sub hq.1.le hq.2 K
  have h1q : 0 < 1 - doubleExpGeomRatio N₀ b := by linarith
  have hcomb : ((1 : ℝ) / 2) * ∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (Y k) ^ 2 ≤
      ((1 : ℝ) / 2) * (M ^ 2 * (1 / (1 - doubleExpGeomRatio N₀ b))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_trans hsum (mul_le_mul_of_nonneg_left hgeom (sq_nonneg M))
  have hrhs : ((1 : ℝ) / 2) * (M ^ 2 * (1 / (1 - doubleExpGeomRatio N₀ b))) =
      M ^ 2 / (2 * (1 - doubleExpGeomRatio N₀ b)) := by
    field_simp [h1q.ne']
  linarith

/-- Uniform-in-`K` tail kinetic energy decay `R_{M+1}(Y) ≤ B₂² / (2 (1 - q) N_{M+1}²)` from `𝒞^2`. -/
theorem doubleExp_shellTailEnergy_le_of_besov2
    {N₀ b : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) {B₂ : ℝ} (_hB₂ : 0 ≤ B₂)
    (Y : ℕ → ℝ) (hY : ∀ k : ℕ, shellBesovTerm (doubleExpScale N₀ b hN₀ hb) 2 Y k ≤ B₂)
    (M K : ℕ) :
    shellTailEnergy (M + 1) K Y ≤
      B₂ ^ 2 / (2 * (1 - doubleExpGeomRatio N₀ b) *
        ((doubleExpScale N₀ b hN₀ hb).N (M + 1)) ^ 2) := by
  let S := doubleExpScale N₀ b hN₀ hb
  have hq := doubleExpGeomRatio_bounds hN₀ hb
  have hNM_pos : 0 < (S.N (M + 1)) ^ 2 := pow_pos (S.pos (M + 1)) 2
  have hterm : ∀ k ∈ Finset.Ico (M + 1) (K + 1),
      (Y k) ^ 2 ≤ (B₂ ^ 2 / (S.N (M + 1)) ^ 2) * (doubleExpGeomRatio N₀ b) ^ k := by
    intro k hk
    have hMk : M + 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hNM_le : (S.N (M + 1)) ^ 2 ≤ (S.N k) ^ 2 := by
      rcases eq_or_lt_of_le hMk with rfl | hlt
      · exact le_rfl
      · exact pow_le_pow_left₀ (S.pos (M + 1)).le (S.strictMono hlt).le 2
    have hbesov := hY k
    have hnn : 0 ≤ shellBesovTerm S 2 Y k :=
      mul_nonneg (Real.rpow_pos_of_pos (S.pos k) _).le (abs_nonneg _)
    have hsq_le : (shellBesovTerm S 2 Y k) ^ 2 ≤ B₂ ^ 2 := pow_le_pow_left₀ hnn hbesov 2
    have hid : (Y k) ^ 2 =
        ((shellBesovTerm S 2 Y k) ^ 2 / (S.N k) ^ 2) * ((S.N k) ^ 2)⁻¹ := by
      unfold shellBesovTerm
      rw [Real.rpow_two, mul_pow, sq_abs]
      have hne : S.N k ≠ 0 := (S.pos k).ne'
      field_simp [hne]
    rw [hid]
    have hdiv_le : (shellBesovTerm S 2 Y k) ^ 2 / (S.N k) ^ 2 ≤ B₂ ^ 2 / (S.N (M + 1)) ^ 2 := by
      exact le_trans (div_le_div_of_nonneg_right hsq_le (sq_nonneg _))
        (div_le_div_of_nonneg_left (sq_nonneg B₂) hNM_pos hNM_le)
    exact mul_le_mul hdiv_le (doubleExpScale_inv_sq_le_geom hN₀ hb k)
      (inv_nonneg.mpr (sq_nonneg _)) (div_nonneg (sq_nonneg B₂) hNM_pos.le)
  unfold shellTailEnergy
  have hsum1 := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum1
  have hsub : ∑ k ∈ Finset.Ico (M + 1) (K + 1), (doubleExpGeomRatio N₀ b) ^ k ≤
      ∑ k ∈ Finset.range (K + 1), (doubleExpGeomRatio N₀ b) ^ k := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => pow_nonneg hq.1.le k)
    intro k hk
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  have hgeom := le_trans hsub (sum_pow_le_one_div_one_sub hq.1.le hq.2 K)
  have h1q : 0 < 1 - doubleExpGeomRatio N₀ b := by linarith
  have hcomb : ((1 : ℝ) / 2) * ∑ k ∈ Finset.Ico (M + 1) (K + 1), (Y k) ^ 2 ≤
      ((1 : ℝ) / 2) * ((B₂ ^ 2 / (S.N (M + 1)) ^ 2) * (1 / (1 - doubleExpGeomRatio N₀ b))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_trans hsum1 (mul_le_mul_of_nonneg_left hgeom (div_nonneg (sq_nonneg B₂) hNM_pos.le))
  have hrhs :
      ((1 : ℝ) / 2) * ((B₂ ^ 2 / (S.N (M + 1)) ^ 2) * (1 / (1 - doubleExpGeomRatio N₀ b))) =
      B₂ ^ 2 / (2 * (1 - doubleExpGeomRatio N₀ b) * (S.N (M + 1)) ^ 2) := by
    field_simp [h1q.ne', hNM_pos.ne']
  linarith

/-- Explicit Archimedean growth of `(S.N m)^γ` for any `γ > 0` on `doubleExpScale`. -/
theorem exists_doubleExpScale_rpow_ge {N₀ b γ : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b)
    (hγ : 0 < γ) (C : ℝ) :
    ∃ M : ℕ, ∀ m ≥ M, C ≤ ((doubleExpScale N₀ b hN₀ hb).N m) ^ γ := by
  have hNpos : 0 < N₀ := lt_trans zero_lt_one hN₀
  have hlog : 0 < Real.log N₀ := Real.log_pos hN₀
  have hslope : 0 < γ * Real.log N₀ * (b - 1) := mul_pos (mul_pos hγ hlog) (by linarith)
  refine ⟨Nat.ceil (max 0 C / (γ * Real.log N₀ * (b - 1))), fun m hm => ?_⟩
  have hm_ge : max 0 C / (γ * Real.log N₀ * (b - 1)) ≤ (m : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hm)
  have hmul : max 0 C ≤ (m : ℝ) * (γ * Real.log N₀ * (b - 1)) :=
    (div_le_iff₀ hslope).mp hm_ge
  have hbern := one_add_nat_mul_sub_le_pow hb m
  have hexp_eq : ((doubleExpScale N₀ b hN₀ hb).N m) ^ γ =
      Real.exp (γ * Real.log N₀ * b ^ m) := by
    change (N₀ ^ (b ^ m)) ^ γ = Real.exp (γ * Real.log N₀ * b ^ m)
    rw [← Real.rpow_mul hNpos.le, Real.rpow_def_of_pos hNpos]
    congr 1; ring
  rw [hexp_eq]
  have h1 : (m : ℝ) * (γ * Real.log N₀ * (b - 1)) ≤ γ * Real.log N₀ * b ^ m := by
    have := mul_le_mul_of_nonneg_left hbern (mul_pos hγ hlog).le
    nlinarith [mul_pos hγ hlog]
  have h2 : 1 + γ * Real.log N₀ * b ^ m ≤ Real.exp (γ * Real.log N₀ * b ^ m) := by
    linarith [Real.add_one_le_exp (γ * Real.log N₀ * b ^ m)]
  have hC : C ≤ max 0 C := le_max_right 0 C
  linarith

/-! ## Section 2: Cesàro tail-energy depletion and uniform `H^s` bounds across `α ≤ 2 b` (`b ≥ α / 2`) -/

/-- Across the entire critical and super-threshold regime `α ≤ 2 b` (`b ≥ α / 2`), every adjacent
scale pair satisfies `(S.N (j - 1))^α ≤ (S.N j)^2` (with exact equality at `α = 2 b`). -/
theorem doubleExpScale_prev_rpow_le_sq_of_alpha_le_2b
    {N₀ b α : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (hαb : α ≤ 2 * b) {j : ℕ} (hj : 1 ≤ j) :
    ((doubleExpScale N₀ b hN₀ hb).N (j - 1)) ^ α ≤ ((doubleExpScale N₀ b hN₀ hb).N j) ^ 2 := by
  let S := doubleExpScale N₀ b hN₀ hb
  rw [doubleExpScale_prev_rpow_eq hN₀ hb α hj, ← Real.rpow_natCast (S.N j) 2]
  have hdiv : α / b ≤ ((2 : ℕ) : ℝ) := by
    have hb_pos : 0 < b := lt_trans zero_lt_one hb
    rw [div_le_iff₀ hb_pos]
    push_cast; linarith
  exact Real.rpow_le_rpow_of_exponent_le (S.one_lt j).le hdiv

/-- Exact differentiated tail kinetic energy balance for any `1 ≤ j ≤ K`: subtracting the `(j - 1)`
prefix energy from the full `K`-Galerkin energy isolates the single boundary flux
`(S.N (j - 1))^α X_{j-1} X_j²`. -/
theorem galerkinObukhov_shellTailEnergy_hasDerivAt (S : ScaleSequence) (ν α : ℝ)
    {j K : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K) (X f : ℝ → ℕ → ℝ) (t : ℝ)
    (hODE : ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun τ => X τ k) (obukhovPhysicalRHS S ν α K (X t) (f t) k) t) :
    HasDerivAt (fun τ => shellTailEnergy j K (X τ))
      (-ν * (∑ k ∈ Finset.Ico j (K + 1), (S.N k) ^ 2 * (X t k) ^ 2) +
        (S.N (j - 1)) ^ α * X t (j - 1) * (X t j) ^ 2 +
        ∑ k ∈ Finset.Ico j (K + 1), X t k * f t k) t := by
  have hdK := galerkinObukhov_shellEnergy_hasDerivAt S ν α K X f t hODE
  let f_mod : ℝ → ℕ → ℝ := fun τ k =>
    f τ k - (if k = j - 1 then (S.N (j - 1)) ^ α * (X τ j) ^ 2 else 0)
  have hODE_jm1 : ∀ k ∈ Finset.range ((j - 1) + 1),
      HasDerivAt (fun τ => X τ k) (obukhovPhysicalRHS S ν α (j - 1) (X t) (f_mod t) k) t := by
    intro k hk
    have hk_lt_j : k < j := by
      have : (j - 1) + 1 = j := Nat.sub_add_cancel hj1
      rw [this] at hk
      exact Finset.mem_range.mp hk
    have hk_mem_K : k ∈ Finset.range (K + 1) :=
      Finset.mem_range.mpr (lt_of_lt_of_le hk_lt_j (Nat.le_succ_of_le hjK))
    have hRHS_eq : obukhovPhysicalRHS S ν α K (X t) (f t) k =
        obukhovPhysicalRHS S ν α (j - 1) (X t) (f_mod t) k := by
      unfold obukhovPhysicalRHS
      dsimp [f_mod]
      have hk_lt_K : k < K := lt_of_lt_of_le hk_lt_j hjK
      by_cases hkeq : k = j - 1
      · subst hkeq
        have hnlt : ¬ (j - 1 < j - 1) := Nat.lt_irrefl _
        have hsub1 : (j - 1) + 1 = j := Nat.sub_add_cancel hj1
        simp only [hk_lt_K, hnlt, ↓reduceIte, hsub1]
        ring
      · have hk_lt_jm1 : k < j - 1 := by omega
        simp only [hk_lt_K, hk_lt_jm1, hkeq, ↓reduceIte]
        ring
    rw [← hRHS_eq]
    exact hODE k hk_mem_K
  have hd_jm1 := galerkinObukhov_shellEnergy_hasDerivAt S ν α (j - 1) X f_mod t hODE_jm1
  have hfn_eq : (fun τ => shellTailEnergy j K (X τ)) =
      (fun τ => shellEnergy K (X τ) - shellEnergy (j - 1) (X τ)) := by
    funext τ; exact shellTailEnergy_eq_sub_shellEnergy hj1 hjK (X τ)
  rw [hfn_eq]
  convert hdK.sub hd_jm1 using 1
  have hj_eq : (j - 1) + 1 = j := Nat.sub_add_cancel hj1
  unfold shellEnstrophy
  rw [hj_eq]
  have hjK1 : j ≤ K + 1 := by omega
  have hsplit_enst := Finset.sum_range_add_sum_Ico
    (fun k => (S.N k) ^ 2 * (X t k) ^ 2) hjK1
  have hsplit_xf := Finset.sum_range_add_sum_Ico
    (fun k => X t k * f t k) hjK1
  have hf_mod_sum :
      (∑ k ∈ Finset.range j, X t k * f_mod t k) =
        (∑ k ∈ Finset.range j, X t k * f t k) -
          (S.N (j - 1)) ^ α * X t (j - 1) * (X t j) ^ 2 := by
    have hmem : j - 1 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
    have hexpand :
        (∑ k ∈ Finset.range j, X t k * f_mod t k) =
          (∑ k ∈ Finset.range j, X t k * f t k) -
            ∑ k ∈ Finset.range j,
              (if k = j - 1 then X t k * ((S.N (j - 1)) ^ α * (X t j) ^ 2) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [f_mod]
      split_ifs <;> ring
    rw [hexpand, Finset.sum_ite_eq' (Finset.range j) (j - 1)]
    simp only [hmem, ↓reduceIte]
    ring
  rw [hf_mod_sum, ← hsplit_enst, ← hsplit_xf]
  ring

/-- **Cesàro Enstrophy-Depletion Tail-Energy Bound Across All `α ≤ 2 b` (`b ≥ α / 2`)**:
along any signed `C¹` Galerkin solution on `[0, T]`, Cesàro-averaging `R_j(t)` over
`j ∈ {M + 1, …, 2 M}` (`M ≥ 1`) cancels the scale-critical boundary flux against total enstrophy
dissipation, yielding a `K`-uniform bound on `R_{2M}(t)` for all `t ∈ [0, T]`. -/
theorem cesaro_tail_energy_depletion_of_alpha_le_2b
    {N₀ b ν α E₀ F_en T : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (hν : 0 < ν)
    (hαb : α ≤ 2 * b) (hE₀ : 0 ≤ E₀) (hFen : 0 ≤ F_en) (hT : 0 ≤ T)
    {M : ℕ} (hM : 1 ≤ M) (K : ℕ) (X f : ℝ → ℕ → ℝ)
    (hODE : ∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun τ => X τ k)
        (obukhovPhysicalRHS (doubleExpScale N₀ b hN₀ hb) ν α K (X t) (f t) k) t)
    (hE_init : shellEnergy K (X 0) ≤ E₀)
    (hf_en : ∀ t ∈ Set.Icc 0 T, shellEnergy K (f t) ≤ F_en) :
    let S := doubleExpScale N₀ b hN₀ hb
    let E_max := E₀ + (T / (ν * (S.N 0) ^ 2)) * F_en
    ∀ t ∈ Set.Icc 0 T,
      shellTailEnergy (2 * M) K (X t) ≤
        shellTailEnergy (M + 1) K (X 0) +
          (2 * Real.sqrt (2 * E_max) * E_max) / (ν * (M : ℝ)) +
          (T * F_en) / (ν * (S.N (M + 1)) ^ 2) := by
  dsimp only
  let S := doubleExpScale N₀ b hN₀ hb
  let E_max : ℝ := E₀ + (T / (ν * (S.N 0) ^ 2)) * F_en
  have hEmax_nn : 0 ≤ E_max :=
    add_nonneg hE₀ (mul_nonneg (div_nonneg hT (mul_nonneg hν.le (sq_nonneg _))) hFen)
  have hapriori : ∀ t ∈ Set.Icc 0 T, shellEnergy K (X t) ≤ E_max := by
    intro t ht
    have h1 := forced_galerkinObukhov_a_priori_energy_bound S hν hT hFen K X f hODE hf_en t ht
    dsimp [E_max]; linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hM)
  let J : Finset ℕ := Finset.Ico (M + 1) (2 * M + 1)
  have hJ_card : (J.card : ℝ) = (M : ℝ) := by
    dsimp [J]
    rw [Nat.card_Ico]
    have : (2 * M + 1) - (M + 1) = M := by omega
    rw [this]
  let AvgTail : ℝ → ℝ := fun t => ((1 : ℝ) / (M : ℝ)) * ∑ j ∈ J, shellTailEnergy j K (X t)
  let A_amp : ℝ := Real.sqrt (2 * E_max)
  have hA_nn : 0 ≤ A_amp := Real.sqrt_nonneg _
  let c_M : ℝ := (2 * A_amp) / (ν * (M : ℝ))
  have hcM_nn : 0 ≤ c_M := div_nonneg (mul_nonneg two_pos.le hA_nn) (mul_nonneg hν.le hM_pos.le)
  let r_tail : ℝ := F_en / (ν * (S.N (M + 1)) ^ 2)
  let r_en : ℝ := F_en / (ν * (S.N 0) ^ 2)
  let rate : ℝ := r_tail + c_M * r_en
  have hrate_nn : 0 ≤ rate := by
    dsimp [rate, r_tail, r_en]
    have h1 : 0 ≤ F_en / (ν * (S.N (M + 1)) ^ 2) :=
      div_nonneg hFen (mul_nonneg hν.le (sq_nonneg _))
    have h2 : 0 ≤ F_en / (ν * (S.N 0) ^ 2) :=
      div_nonneg hFen (mul_nonneg hν.le (sq_nonneg _))
    positivity
  let Υ : ℝ → ℝ := fun t => AvgTail t + c_M * shellEnergy K (X t) - rate * t
  -- Single-j tail derivative and upper bound
  have htail_j_deriv : ∀ t ∈ Set.Icc 0 T, ∀ j ∈ J,
      ∃ d_j : ℝ,
        HasDerivAt (fun τ => shellTailEnergy j K (X τ)) d_j t ∧
        d_j ≤ A_amp * (if j ≤ K then (S.N j) ^ 2 * (X t j) ^ 2 else 0) + r_tail := by
    intro t ht j hj
    have hj_bounds : M + 1 ≤ j ∧ j < 2 * M + 1 := Finset.mem_Ico.mp hj
    have hj1 : 1 ≤ j := by omega
    by_cases hjK : j ≤ K
    · refine ⟨_, galerkinObukhov_shellTailEnergy_hasDerivAt S ν α hj1 hjK X f t (hODE t ht), ?_⟩
      simp only [hjK, ↓reduceIte]
      -- Bound boundary flux: N_{j-1}^α X_{j-1} X_j² ≤ A_amp N_j² X_j²
      have hprev_le : (S.N (j - 1)) ^ α ≤ (S.N j) ^ 2 :=
        doubleExpScale_prev_rpow_le_sq_of_alpha_le_2b hN₀ hb hαb hj1
      have hjm1_le : j - 1 ≤ K := by omega
      have hXjm1 : |X t (j - 1)| ≤ A_amp :=
        le_trans (abs_mode_le_sqrt_two_mul_shellEnergy hjm1_le (X t))
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hapriori t ht) two_pos.le))
      have hflux_le :
          (S.N (j - 1)) ^ α * X t (j - 1) * (X t j) ^ 2 ≤
            A_amp * ((S.N j) ^ 2 * (X t j) ^ 2) := by
        have h1 : X t (j - 1) ≤ |X t (j - 1)| := le_abs_self _
        have h2 : 0 ≤ (S.N (j - 1)) ^ α := (Real.rpow_pos_of_pos (S.pos (j - 1)) α).le
        have hm1 : (S.N (j - 1)) ^ α * X t (j - 1) ≤ (S.N j) ^ 2 * A_amp := by
          calc (S.N (j - 1)) ^ α * X t (j - 1)
              ≤ (S.N (j - 1)) ^ α * |X t (j - 1)| := mul_le_mul_of_nonneg_left h1 h2
            _ ≤ (S.N j) ^ 2 * A_amp := mul_le_mul hprev_le hXjm1 (abs_nonneg _) (sq_nonneg _)
        have hm2 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg (X t j))
        linarith
      -- Bound forcing minus tail enstrophy dissipation
      have hforce_tail :
          -ν * (∑ k ∈ Finset.Ico j (K + 1), (S.N k) ^ 2 * (X t k) ^ 2) +
            (∑ k ∈ Finset.Ico j (K + 1), X t k * f t k) ≤ r_tail := by
        have hNM_pos : 0 < S.N (M + 1) := S.pos (M + 1)
        have hterm : ∀ k ∈ Finset.Ico j (K + 1),
            X t k * f t k - ν * ((S.N k) ^ 2 * (X t k) ^ 2) ≤
              (1 / (2 * ν * (S.N (M + 1)) ^ 2)) * (f t k) ^ 2 := by
          intro k hk
          have hMk : M + 1 ≤ k := le_trans hj_bounds.1 (Finset.mem_Ico.mp hk).1
          have hNk_pos : 0 < S.N k := S.pos k
          have hNM_le : S.N (M + 1) ≤ S.N k := by
            rcases eq_or_lt_of_le hMk with rfl | hlt
            · exact le_rfl
            · exact (S.strictMono hlt).le
          have hsq : 0 ≤ (ν * S.N k * X t k - f t k / (2 * S.N k)) ^ 2 / ν :=
            div_nonneg (sq_nonneg _) hν.le
          have h1 : X t k * f t k - ν * ((S.N k) ^ 2 * (X t k) ^ 2) ≤
              (f t k) ^ 2 / (4 * ν * (S.N k) ^ 2) := by
            have hexp :
                (f t k) ^ 2 / (4 * ν * (S.N k) ^ 2) -
                  (X t k * f t k - ν * ((S.N k) ^ 2 * (X t k) ^ 2)) =
                (ν * S.N k * X t k - f t k / (2 * S.N k)) ^ 2 / ν := by
              field_simp [hNk_pos.ne', hν.ne']
              ring
            linarith
          have h2 : (f t k) ^ 2 / (4 * ν * (S.N k) ^ 2) ≤
              (1 / (2 * ν * (S.N (M + 1)) ^ 2)) * (f t k) ^ 2 := by
            have hden : 2 * ν * (S.N (M + 1)) ^ 2 ≤ 4 * ν * (S.N k) ^ 2 := by
              have := pow_le_pow_left₀ hNM_pos.le hNM_le 2
              nlinarith
            rw [one_div_mul_eq_div]
            exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
          exact le_trans h1 h2
        have hsum := Finset.sum_le_sum hterm
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
        have hsub_f : ∑ k ∈ Finset.Ico j (K + 1), (f t k) ^ 2 ≤ 2 * shellEnergy K (f t) := by
          unfold shellEnergy
          have hs : ∑ k ∈ Finset.Ico j (K + 1), (f t k) ^ 2 ≤
              ∑ k ∈ Finset.range (K + 1), (f t k) ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
            intro k hk; exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
          linarith
        have hcomb : (1 / (2 * ν * (S.N (M + 1)) ^ 2)) *
            ∑ k ∈ Finset.Ico j (K + 1), (f t k) ^ 2 ≤ r_tail := by
          dsimp [r_tail]
          have hc : 0 ≤ 1 / (2 * ν * (S.N (M + 1)) ^ 2) := by positivity
          have hm1 := mul_le_mul_of_nonneg_left hsub_f hc
          have hm2 : (1 / (2 * ν * (S.N (M + 1)) ^ 2)) * (2 * shellEnergy K (f t)) =
              shellEnergy K (f t) / (ν * (S.N (M + 1)) ^ 2) := by
            field_simp [hν.ne', (pow_pos hNM_pos 2).ne']
          rw [hm2] at hm1
          exact le_trans hm1 (div_le_div_of_nonneg_right (hf_en t ht) (by positivity))
        linarith
      linarith
    · have hlt : K < j := Nat.lt_of_not_ge hjK
      refine ⟨0, ?_, ?_⟩
      · have hfn : (fun τ => shellTailEnergy j K (X τ)) = fun _ => 0 := by
          funext τ; exact shellTailEnergy_eq_zero_of_lt hlt (X τ)
        rw [hfn]; exact hasDerivAt_const t 0
      · simp only [hjK, ↓reduceIte, mul_zero, zero_add]
        dsimp [r_tail]
        exact div_nonneg hFen (mul_nonneg hν.le (sq_nonneg _))
  -- Differentiate Υ on [0, T] and show Υ' ≤ 0
  have hΥ_deriv : ∀ t ∈ Set.Icc 0 T, ∃ d : ℝ, HasDerivAt Υ d t ∧ d ≤ 0 := by
    intro t ht
    choose d_fn hd_fn hd_le using fun (j : ℕ) (hj : j ∈ J) => htail_j_deriv t ht j hj
    let d_j : ℕ → ℝ := fun j => if hj : j ∈ J then d_fn j hj else 0
    have hterm_d : ∀ j ∈ J, HasDerivAt (fun τ => shellTailEnergy j K (X τ)) (d_j j) t := by
      intro j hj
      dsimp [d_j]; simp only [hj, ↓reduceDIte]
      exact hd_fn j hj
    have hsum_d : HasDerivAt (fun τ => ∑ j ∈ J, shellTailEnergy j K (X τ))
        (∑ j ∈ J, d_j j) t :=
      (HasDerivAt.sum hterm_d).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ => by simp)
    have hAvg_d : HasDerivAt AvgTail (((1 : ℝ) / (M : ℝ)) * ∑ j ∈ J, d_j j) t :=
      hsum_d.const_mul ((1 : ℝ) / (M : ℝ))
    have hE_d := galerkinObukhov_shellEnergy_hasDerivAt S ν α K X f t (hODE t ht)
    have hlin_d : HasDerivAt (fun τ => rate * τ) rate t := by
      simpa using (hasDerivAt_id t).const_mul rate
    refine ⟨_, (hAvg_d.add (hE_d.const_mul c_M)).sub hlin_d, ?_⟩
    -- Bound AvgTail'
    have hsum_dj_le :
        ∑ j ∈ J, d_j j ≤ A_amp * shellEnstrophy S K (X t) + (M : ℝ) * r_tail := by
      have h1 : ∑ j ∈ J, d_j j ≤
          ∑ j ∈ J, (A_amp * (if j ≤ K then (S.N j) ^ 2 * (X t j) ^ 2 else 0) + r_tail) := by
        refine Finset.sum_le_sum fun j hj => ?_
        dsimp [d_j]; simp only [hj, ↓reduceDIte]; exact hd_le j hj
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hJ_card] at h1
      have h2 : ∑ j ∈ J, (if j ≤ K then (S.N j) ^ 2 * (X t j) ^ 2 else 0) ≤
          shellEnstrophy S K (X t) := by
        rw [← Finset.sum_filter]
        unfold shellEnstrophy
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro j hj
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
      nlinarith
    have hAvg_le : ((1 : ℝ) / (M : ℝ)) * ∑ j ∈ J, d_j j ≤
        (A_amp / (M : ℝ)) * shellEnstrophy S K (X t) + r_tail := by
      have hm := mul_le_mul_of_nonneg_left hsum_dj_le (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
      have hr : ((1 : ℝ) / (M : ℝ)) * (A_amp * shellEnstrophy S K (X t) + (M : ℝ) * r_tail) =
          (A_amp / (M : ℝ)) * shellEnstrophy S K (X t) + r_tail := by
        field_simp [hM_pos.ne']
      linarith
    -- Bound global energy derivative: -ν enstrophy + ∑ X_k f_k ≤ -(ν / 2) enstrophy + r_en
    have hE_rate :
        -ν * shellEnstrophy S K (X t) + (∑ k ∈ Finset.range (K + 1), X t k * f t k) ≤
          -(ν / 2) * shellEnstrophy S K (X t) + r_en := by
      have habs := weighted_forcing_dissipation_absorption S hν 0 K (X t) (f t)
      have hE0_f : shellSobolevEnergy S 0 K (f t) = shellEnergy K (f t) := by
        unfold shellSobolevEnergy shellEnergy; congr 1
        refine Finset.sum_congr rfl fun k _ => ?_; simp
      have hxf : (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * (0 : ℝ)) * (X t k * f t k)) =
          ∑ k ∈ Finset.range (K + 1), X t k * f t k :=
        Finset.sum_congr rfl fun k _ => by simp
      have hen : (∑ k ∈ Finset.range (K + 1),
          (S.N k) ^ (2 * (0 : ℝ)) * ((S.N k) ^ 2 * (X t k) ^ 2)) = shellEnstrophy S K (X t) :=
        Finset.sum_congr rfl fun k _ => by simp
      rw [hE0_f, hxf, hen] at habs
      have hfen_le : (1 / (ν * (S.N 0) ^ 2)) * shellEnergy K (f t) ≤ r_en := by
        dsimp [r_en]; rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_right (hf_en t ht) (by positivity)
      linarith
    have hcE_le := mul_le_mul_of_nonneg_left hE_rate hcM_nn
    have hcM_cancel : c_M * (-(ν / 2) * shellEnstrophy S K (X t) + r_en) =
        -(A_amp / (M : ℝ)) * shellEnstrophy S K (X t) + c_M * r_en := by
      dsimp [c_M]
      field_simp [hν.ne', hM_pos.ne']
    rw [hcM_cancel] at hcE_le
    dsimp [rate]
    linarith
  have hanti : AntitoneOn Υ (Set.Icc 0 T) := by
    have hcont : ContinuousOn Υ (Set.Icc 0 T) := by
      intro t ht; rcases hΥ_deriv t ht with ⟨d, hd, _⟩; exact hd.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ Υ (interior (Set.Icc 0 T)) := by
      intro t ht; rcases hΥ_deriv t (interior_subset ht) with ⟨d, hd, _⟩
      exact hd.differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff ?_
    intro t ht; rcases hΥ_deriv t (interior_subset ht) with ⟨d, hd, hd_le⟩
    rw [hd.deriv]; exact hd_le
  intro t ht
  have hΥ_le : Υ t ≤ Υ 0 := hanti ⟨le_rfl, hT⟩ ht ht.1
  -- Compare AvgTail t ≥ shellTailEnergy (2*M) K (X t) and AvgTail 0 ≤ shellTailEnergy (M+1) K (X 0)
  have hAvg_ge : shellTailEnergy (2 * M) K (X t) ≤ AvgTail t := by
    dsimp [AvgTail]
    have hsum_ge : (M : ℝ) * shellTailEnergy (2 * M) K (X t) ≤
        ∑ j ∈ J, shellTailEnergy j K (X t) := by
      rw [← hJ_card, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_le : j ≤ 2 * M := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      exact shellTailEnergy_antitone hj_le K (X t)
    have hm := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
    have hcancel : ((1 : ℝ) / (M : ℝ)) * ((M : ℝ) * shellTailEnergy (2 * M) K (X t)) =
        shellTailEnergy (2 * M) K (X t) := by field_simp [hM_pos.ne']
    linarith
  have hAvg0_le : AvgTail 0 ≤ shellTailEnergy (M + 1) K (X 0) := by
    dsimp [AvgTail]
    have hsum_le : ∑ j ∈ J, shellTailEnergy j K (X 0) ≤
        (M : ℝ) * shellTailEnergy (M + 1) K (X 0) := by
      rw [← hJ_card, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun j hj => ?_
      exact shellTailEnergy_antitone (Finset.mem_Ico.mp hj).1 K (X 0)
    have hm := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (M : ℝ))
    have hcancel : ((1 : ℝ) / (M : ℝ)) * ((M : ℝ) * shellTailEnergy (M + 1) K (X 0)) =
        shellTailEnergy (M + 1) K (X 0) := by field_simp [hM_pos.ne']
    linarith
  have hEt_nn : 0 ≤ c_M * shellEnergy K (X t) := mul_nonneg hcM_nn (shellEnergy_nonneg K (X t))
  have hE0_le : c_M * shellEnergy K (X 0) ≤ c_M * E₀ :=
    mul_le_mul_of_nonneg_left hE_init hcM_nn
  have hrt_le : rate * t ≤ rate * T := mul_le_mul_of_nonneg_left ht.2 hrate_nn
  dsimp [Υ] at hΥ_le
  have hcomb : shellTailEnergy (2 * M) K (X t) ≤
      shellTailEnergy (M + 1) K (X 0) + c_M * E₀ + rate * T := by
    linarith
  have hrhs_eq : c_M * E₀ + rate * T =
      (2 * A_amp * E_max) / (ν * (M : ℝ)) + (T * F_en) / (ν * (S.N (M + 1)) ^ 2) := by
    dsimp [rate, r_tail, r_en, c_M, E_max]
    have hN0_ne : (S.N 0) ^ 2 ≠ 0 := (pow_pos (S.pos 0) 2).ne'
    have hNM_ne : (S.N (M + 1)) ^ 2 ≠ 0 := (pow_pos (S.pos (M + 1)) 2).ne'
    field_simp [hν.ne', hM_pos.ne', hN0_ne, hNM_ne]
    ring
  linarith

/-- **Cutoff-Uniform Arbitrary-Sign Galerkin `H^s` Bound Across All `α ≤ 2 b` (Including `α = 2 b`)**:
whenever a `K`-uniform high-shell threshold `M_cut` gives `shellTailEnergy M_cut K (X t) ≤ ν² / 8`
on `[0, T]`, high-shell modes `m ≥ M_cut` satisfy `|X_m(t)| ≤ ν / 2` and are absorbed into viscous
dissipation with zero loss even at the scale-critical boundary `α = 2 b`, yielding an `s`-independent
exponential growth rate `Λ_crit = N_{M_cut}² √(2 E_max)`. -/
theorem critical_and_super_2b_galerkin_sobolev_bound
    {N₀ b ν α s E_max F_s T : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (hν : 0 < ν)
    (hαb : α ≤ 2 * b) (hs : 0 ≤ s) (_hEmax : 0 ≤ E_max) (hFs : 0 ≤ F_s) (hT : 0 ≤ T)
    (M_cut K : ℕ) (X f : ℝ → ℕ → ℝ)
    (hODE : ∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun τ => X τ k)
        (obukhovPhysicalRHS (doubleExpScale N₀ b hN₀ hb) ν α K (X t) (f t) k) t)
    (hE_traj : ∀ t ∈ Set.Icc 0 T, shellEnergy K (X t) ≤ E_max)
    (hTail_small : ∀ t ∈ Set.Icc 0 T, shellTailEnergy M_cut K (X t) ≤ ν ^ 2 / 8)
    (hf_sob : ∀ t ∈ Set.Icc 0 T,
      shellSobolevEnergy (doubleExpScale N₀ b hN₀ hb) s K (f t) ≤ F_s) :
    let S := doubleExpScale N₀ b hN₀ hb
    let Λ_crit := (S.N M_cut) ^ 2 * Real.sqrt (2 * E_max)
    ∀ t ∈ Set.Icc 0 T,
      shellSobolevEnergy S s K (X t) ≤
        Real.exp (2 * Λ_crit * T) *
          (shellSobolevEnergy S s K (X 0) + (T / (ν * (S.N 0) ^ 2)) * F_s) := by
  dsimp only
  let S := doubleExpScale N₀ b hN₀ hb
  let Λ : ℝ := (S.N M_cut) ^ 2 * Real.sqrt (2 * E_max)
  have hΛ_nn : 0 ≤ Λ := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  let R_s : ℝ := (1 / (ν * (S.N 0) ^ 2)) * F_s
  have hRs_nn : 0 ≤ R_s :=
    mul_nonneg (div_nonneg zero_le_one (mul_nonneg hν.le (sq_nonneg _))) hFs
  let Φ : ℝ → ℝ := fun t => Real.exp (-(2 * Λ) * t) * shellSobolevEnergy S s K (X t) - R_s * t
  have hΦ_deriv : ∀ t ∈ Set.Icc 0 T, ∃ d : ℝ, HasDerivAt Φ d t ∧ d ≤ 0 := by
    intro t ht
    have hexp_d :
        HasDerivAt (fun τ => Real.exp (-(2 * Λ) * τ)) (Real.exp (-(2 * Λ) * t) * (-(2 * Λ))) t :=
      ((hasDerivAt_id t).const_mul (-(2 * Λ))).exp |> fun h => by simpa using h
    have hsob_d := galerkinObukhov_shellSobolevEnergy_hasDerivAt S ν α s K X f t (hODE t ht)
    have hlin_d : HasDerivAt (fun τ => R_s * τ) R_s t := by
      simpa using (hasDerivAt_id t).const_mul R_s
    refine ⟨_, (hexp_d.mul hsob_d).sub hlin_d, ?_⟩
    -- Pair each stretching term m ∈ range K with -(ν / 2) N_{m+1}^(2s+2) X_{m+1}²
    have hstretch_le :
        -(ν / 2) * (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X t k) ^ 2)) +
          (∑ m ∈ Finset.range K,
            ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) *
              (S.N m) ^ α * X t m * (X t (m + 1)) ^ 2) ≤
        2 * Λ * shellSobolevEnergy S s K (X t) := by
      have hdiss_split :
          (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X t k) ^ 2)) =
          (S.N 0) ^ (2 * s) * ((S.N 0) ^ 2 * (X t 0) ^ 2) +
            ∑ m ∈ Finset.range K,
              (S.N (m + 1)) ^ (2 * s) * ((S.N (m + 1)) ^ 2 * (X t (m + 1)) ^ 2) :=
        (Finset.sum_range_succ' (fun k => (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X t k) ^ 2)) K).trans
          (add_comm _ _)
      have hd0_nn : 0 ≤ (ν / 2) * ((S.N 0) ^ (2 * s) * ((S.N 0) ^ 2 * (X t 0) ^ 2)) :=
        mul_nonneg (by positivity)
          (mul_nonneg (Real.rpow_pos_of_pos (S.pos 0) (2 * s)).le (by positivity))
      have hsob_split :
          2 * Λ * shellSobolevEnergy S s K (X t) =
          Λ * ((S.N 0) ^ (2 * s) * (X t 0) ^ 2) +
            ∑ m ∈ Finset.range K, Λ * ((S.N (m + 1)) ^ (2 * s) * (X t (m + 1)) ^ 2) := by
        unfold shellSobolevEnergy
        have h1 :
            2 * Λ * (((1 : ℝ) / 2) * ∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X t k) ^ 2) =
            Λ * ∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X t k) ^ 2 := by ring
        rw [h1, Finset.sum_range_succ', mul_add, Finset.mul_sum, add_comm]
      have h0_le : 0 ≤ Λ * ((S.N 0) ^ (2 * s) * (X t 0) ^ 2) :=
        mul_nonneg hΛ_nn (mul_nonneg (Real.rpow_pos_of_pos (S.pos 0) (2 * s)).le (sq_nonneg _))
      have hpair : ∀ m ∈ Finset.range K,
          -(ν / 2) * ((S.N (m + 1)) ^ (2 * s) * ((S.N (m + 1)) ^ 2 * (X t (m + 1)) ^ 2)) +
            ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) *
              (S.N m) ^ α * X t m * (X t (m + 1)) ^ 2 ≤
          Λ * ((S.N (m + 1)) ^ (2 * s) * (X t (m + 1)) ^ 2) := by
        intro m hm
        have hmK : m ≤ K := le_of_lt (Finset.mem_range.mp hm)
        have hdiff_nn : 0 ≤ (S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s) := by
          have := Real.rpow_le_rpow (S.pos m).le (S.le_succ m) (by linarith : 0 ≤ 2 * s)
          linarith
        have hdiff_le : (S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s) ≤ (S.N (m + 1)) ^ (2 * s) := by
          linarith [Real.rpow_pos_of_pos (S.pos m) (2 * s)]
        have hprev_le : (S.N m) ^ α ≤ (S.N (m + 1)) ^ 2 := by
          simpa using doubleExpScale_prev_rpow_le_sq_of_alpha_le_2b hN₀ hb hαb
            (Nat.succ_le_succ (Nat.zero_le m))
        have hstr_upper :
            ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) *
              (S.N m) ^ α * X t m * (X t (m + 1)) ^ 2 ≤
            (S.N (m + 1)) ^ (2 * s) * ((S.N (m + 1)) ^ 2 * (X t (m + 1)) ^ 2) * |X t m| := by
          have h1 : X t m ≤ |X t m| := le_abs_self _
          have h2 : 0 ≤ (S.N m) ^ α := (Real.rpow_pos_of_pos (S.pos m) α).le
          have hm1 :
              ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) * (S.N m) ^ α * X t m ≤
              (S.N (m + 1)) ^ (2 * s) * (S.N (m + 1)) ^ 2 * |X t m| := by
            calc ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) * (S.N m) ^ α * X t m
                ≤ ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) * (S.N m) ^ α * |X t m| :=
                  mul_le_mul_of_nonneg_left h1 (mul_nonneg hdiff_nn h2)
              _ ≤ ((S.N (m + 1)) ^ (2 * s) * (S.N (m + 1)) ^ 2) * |X t m| :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul hdiff_le hprev_le h2 (Real.rpow_pos_of_pos (S.pos (m + 1)) _).le)
                    (abs_nonneg _)
          have hm2 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg (X t (m + 1)))
          linarith
        by_cases hm_cut : M_cut ≤ m
        · -- High shells m ≥ M_cut: |X t m| ≤ ν / 2, completely absorbed by -(ν / 2) dissipation!
          have hXm_small : |X t m| ≤ ν / 2 := by
            have h1 := abs_mode_le_sqrt_two_mul_shellTailEnergy hm_cut hmK (X t)
            have h2 : 2 * shellTailEnergy M_cut K (X t) ≤ (ν / 2) ^ 2 := by
              have := hTail_small t ht; linarith
            calc |X t m| ≤ Real.sqrt (2 * shellTailEnergy M_cut K (X t)) := h1
              _ ≤ Real.sqrt ((ν / 2) ^ 2) := Real.sqrt_le_sqrt h2
              _ = ν / 2 := Real.sqrt_sq (by positivity)
          have hw_nn : 0 ≤ (S.N (m + 1)) ^ (2 * s) * ((S.N (m + 1)) ^ 2 * (X t (m + 1)) ^ 2) :=
            mul_nonneg (Real.rpow_pos_of_pos (S.pos (m + 1)) _).le (by positivity)
          have habs := mul_le_mul_of_nonneg_left hXm_small hw_nn
          have hΛw_nn : 0 ≤ Λ * ((S.N (m + 1)) ^ (2 * s) * (X t (m + 1)) ^ 2) :=
            mul_nonneg hΛ_nn (mul_nonneg (Real.rpow_pos_of_pos (S.pos (m + 1)) _).le (sq_nonneg _))
          linarith
        · -- Low shells m < M_cut: m + 1 ≤ M_cut, so N_{m+1}² |X_m| ≤ N_{M_cut}² √(2 E_max) = Λ
          have hm1_le : m + 1 ≤ M_cut := by omega
          have hN_le : (S.N (m + 1)) ^ 2 ≤ (S.N M_cut) ^ 2 := by
            rcases eq_or_lt_of_le hm1_le with rfl | hlt
            · exact le_rfl
            · exact pow_le_pow_left₀ (S.pos (m + 1)).le (S.strictMono hlt).le 2
          have hXm : |X t m| ≤ Real.sqrt (2 * E_max) :=
            le_trans (abs_mode_le_sqrt_two_mul_shellEnergy hmK (X t))
              (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hE_traj t ht) two_pos.le))
          have hprod_le : (S.N (m + 1)) ^ 2 * |X t m| ≤ Λ :=
            mul_le_mul hN_le hXm (abs_nonneg _) (sq_nonneg _)
          have hw_nn : 0 ≤ (S.N (m + 1)) ^ (2 * s) * (X t (m + 1)) ^ 2 :=
            mul_nonneg (Real.rpow_pos_of_pos (S.pos (m + 1)) _).le (sq_nonneg _)
          have hmul := mul_le_mul_of_nonneg_left hprod_le hw_nn
          have hd_nn : 0 ≤ (ν / 2) *
              ((S.N (m + 1)) ^ (2 * s) * ((S.N (m + 1)) ^ 2 * (X t (m + 1)) ^ 2)) :=
            mul_nonneg (by positivity)
              (mul_nonneg (Real.rpow_pos_of_pos (S.pos (m + 1)) _).le (by positivity))
          linarith
      have hsum_pair := Finset.sum_le_sum hpair
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_pair
      rw [hdiss_split, hsob_split]
      linarith
    have hforce_le :
        (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X t k * f t k)) -
          (ν / 2) * (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X t k) ^ 2)) ≤
        R_s := by
      refine le_trans (weighted_forcing_dissipation_absorption S hν s K (X t) (f t)) ?_
      exact mul_le_mul_of_nonneg_left (hf_sob t ht)
        (div_nonneg zero_le_one (mul_nonneg hν.le (sq_nonneg _)))
    have hsob_rate :
        -ν * (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X t k) ^ 2)) +
          (∑ m ∈ Finset.range K,
            ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) *
              (S.N m) ^ α * X t m * (X t (m + 1)) ^ 2) +
          (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X t k * f t k)) ≤
        2 * Λ * shellSobolevEnergy S s K (X t) + R_s := by
      linarith
    have hexp_le_one : Real.exp (-(2 * Λ) * t) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [ht.1]
    have hexp_pos : 0 < Real.exp (-(2 * Λ) * t) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left hsob_rate hexp_pos.le
    have hRs_exp : Real.exp (-(2 * Λ) * t) * R_s ≤ R_s := by nlinarith
    linarith
  have hanti : AntitoneOn Φ (Set.Icc 0 T) := by
    have hcont : ContinuousOn Φ (Set.Icc 0 T) := by
      intro t ht; rcases hΦ_deriv t ht with ⟨d, hd, _⟩; exact hd.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ Φ (interior (Set.Icc 0 T)) := by
      intro t ht; rcases hΦ_deriv t (interior_subset ht) with ⟨d, hd, _⟩
      exact hd.differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff ?_
    intro t ht; rcases hΦ_deriv t (interior_subset ht) with ⟨d, hd, hd_le⟩
    rw [hd.deriv]; exact hd_le
  intro t ht
  have hΦ_le : Φ t ≤ Φ 0 := hanti ⟨le_rfl, hT⟩ ht ht.1
  have hΦ0 : Φ 0 = shellSobolevEnergy S s K (X 0) := by dsimp [Φ]; simp
  rw [hΦ0] at hΦ_le
  have h1 : Real.exp (-(2 * Λ) * t) * shellSobolevEnergy S s K (X t) ≤
      shellSobolevEnergy S s K (X 0) + R_s * T := by
    have hrt : R_s * t ≤ R_s * T := mul_le_mul_of_nonneg_left ht.2 hRs_nn
    dsimp [Φ] at hΦ_le; linarith
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * Λ * t)).le
  have hexp_cancel :
      Real.exp (2 * Λ * t) * (Real.exp (-(2 * Λ) * t) * shellSobolevEnergy S s K (X t)) =
        shellSobolevEnergy S s K (X t) := by
    rw [← mul_assoc, ← Real.exp_add]
    have : 2 * Λ * t + -(2 * Λ) * t = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  rw [hexp_cancel] at hmul
  have hexp_mono : Real.exp (2 * Λ * t) ≤ Real.exp (2 * Λ * T) :=
    Real.exp_le_exp.mpr (by nlinarith [ht.2])
  have hrhs_nn : 0 ≤ shellSobolevEnergy S s K (X 0) + R_s * T :=
    add_nonneg (shellSobolevEnergy_nonneg S s K (X 0)) (mul_nonneg hRs_nn hT)
  have h2 := le_trans hmul (mul_le_mul_of_nonneg_right hexp_mono hrhs_nn)
  have hrew : R_s * T = (T / (ν * (S.N 0) ^ 2)) * F_s := by dsimp [R_s]; ring
  rwa [hrew] at h2

/-! ## Section 3: Radially retracted Picard–Lindelöf global Galerkin solver, `K → ∞` limit, uniqueness, and `[0, ∞)` smooth solution -/

/-- Clamping of `t ∈ ℝ` onto `[a, b]`. -/
def clampIcc (a b t : ℝ) : ℝ :=
  max a (min b t)

theorem continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clampIcc_mem_Icc {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    clampIcc a b t ∈ Set.Icc a b := by
  unfold clampIcc
  exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

theorem clampIcc_eq_of_mem {a b t : ℝ} (ht : t ∈ Set.Icc a b) :
    clampIcc a b t = t := by
  unfold clampIcc
  rw [min_eq_right ht.2, max_eq_right ht.1]

theorem clampIcc_eq_left_of_le {a b t : ℝ} (hab : a ≤ b) (ht : t ≤ a) :
    clampIcc a b t = a := by
  unfold clampIcc
  rw [min_eq_right (le_trans ht hab), max_eq_left ht]

/-- Helper embedding `Fin (K + 1) → ℝ` into `ℕ → ℝ` by zero-padding above `K`. -/
def finToShellSeq {K : ℕ} (u : Fin (K + 1) → ℝ) (k : ℕ) : ℝ :=
  if h : k < K + 1 then u ⟨k, h⟩ else 0

theorem abs_finToShellSeq_le_norm {K : ℕ} (u : Fin (K + 1) → ℝ) (k : ℕ) :
    |finToShellSeq u k| ≤ ‖u‖ := by
  unfold finToShellSeq
  split_ifs with h
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm u ⟨k, h⟩
  · simp

theorem abs_finToShellSeq_sub_le {K : ℕ} (u w : Fin (K + 1) → ℝ) (k : ℕ) :
    |finToShellSeq u k - finToShellSeq w k| ≤ ‖u - w‖ := by
  unfold finToShellSeq
  split_ifs with h
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - w) ⟨k, h⟩
  · simp

/-- **Global `[0, T]` Finite-Galerkin `C¹` Solution Existence for Arbitrary-Sign Data & Forcing**:
solves the `K`-Galerkin physical viscous Obukhov ODE on `[0, T]` via `IsPicardLindelof` using the
radial energy retraction `ρ(u) = (E_max + 1) / max (E_max + 1) (e_K(u))`, which preserves exact
convective orthogonality `∑ u_k B_K(ρ u, ρ u)_k = 0` everywhere on `ℝ^{K+1}` and collapses to
`ρ(u(t)) ≡ 1` along the trajectory by the a priori energy law. -/
theorem galerkin_physical_obukhov_global_solution_on_Icc
    (S : ScaleSequence) {ν α E₀ F_en T : ℝ} (hν : 0 < ν) (hE₀ : 0 ≤ E₀)
    (hFen : 0 ≤ F_en) (hT : 0 ≤ T) (K : ℕ) (X₀ : ℕ → ℝ) (f : ℝ → ℕ → ℝ)
    (hf_cont : ∀ k ≤ K, Continuous (fun t => f t k))
    (hE_init : shellEnergy K X₀ ≤ E₀)
    (hf_en : ∀ t ∈ Set.Icc 0 T, shellEnergy K (f t) ≤ F_en) :
    ∃ X : ℝ → ℕ → ℝ,
      (∀ k ≤ K, X 0 k = X₀ k) ∧
      (∀ t : ℝ, ∀ k : ℕ, K < k → X t k = 0) ∧
      (∀ t ∈ Set.Icc 0 T, shellEnergy K (X t) ≤ E₀ + (T / (ν * (S.N 0) ^ 2)) * F_en) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.range (K + 1),
        HasDerivAt (fun τ => X τ k) (obukhovPhysicalRHS S ν α K (X t) (f t) k) t) := by
  let E_max : ℝ := E₀ + (T / (ν * (S.N 0) ^ 2)) * F_en
  have hEmax_nn : 0 ≤ E_max :=
    add_nonneg hE₀ (mul_nonneg (div_nonneg hT (mul_nonneg hν.le (sq_nonneg _))) hFen)
  let E_cut : ℝ := E_max + 1
  have hEcut_ge1 : 1 ≤ E_cut := by dsimp [E_cut]; linarith
  have hEcut_pos : 0 < E_cut := lt_of_lt_of_le zero_lt_one hEcut_ge1
  let ρ_rad : (Fin (K + 1) → ℝ) → ℝ := fun u =>
    E_cut / max E_cut (shellEnergy K (finToShellSeq u))
  have hρ_bounds : ∀ u : Fin (K + 1) → ℝ, 0 < ρ_rad u ∧ ρ_rad u ≤ 1 := by
    intro u
    dsimp [ρ_rad]
    have hden : E_cut ≤ max E_cut (shellEnergy K (finToShellSeq u)) := le_max_left _ _
    have hden_pos : 0 < max E_cut (shellEnergy K (finToShellSeq u)) :=
      lt_of_lt_of_le hEcut_pos hden
    exact ⟨div_pos hEcut_pos hden_pos, (div_le_one hden_pos).mpr hden⟩
  let vSeq : (Fin (K + 1) → ℝ) → ℕ → ℝ := fun u k => ρ_rad u * finToShellSeq u k
  let R_v : ℝ := Real.sqrt (2 * E_cut)
  have hRv_nn : 0 ≤ R_v := Real.sqrt_nonneg _
  have hvSeq_abs : ∀ (u : Fin (K + 1) → ℝ) (k : ℕ), |vSeq u k| ≤ R_v := by
    intro u k
    by_cases hk : k ≤ K
    · have hu_le := abs_mode_le_sqrt_two_mul_shellEnergy hk (finToShellSeq u)
      have hρu := hρ_bounds u
      have hsq : (vSeq u k) ^ 2 ≤ 2 * E_cut := by
        dsimp [vSeq]
        rw [mul_pow]
        have h1 : (finToShellSeq u k) ^ 2 ≤ 2 * shellEnergy K (finToShellSeq u) := by
          have hk_mem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
          have hs := Finset.single_le_sum (fun j _ => sq_nonneg (finToShellSeq u j)) hk_mem
          unfold shellEnergy; linarith
        have h2 : ρ_rad u * (2 * shellEnergy K (finToShellSeq u)) ≤ 2 * E_cut := by
          dsimp [ρ_rad]
          have hden : E_cut ≤ max E_cut (shellEnergy K (finToShellSeq u)) := le_max_left _ _
          have hden_pos : 0 < max E_cut (shellEnergy K (finToShellSeq u)) :=
            lt_of_lt_of_le hEcut_pos hden
          have hnum : shellEnergy K (finToShellSeq u) ≤
              max E_cut (shellEnergy K (finToShellSeq u)) := le_max_right _ _
          have hdiv : E_cut / max E_cut (shellEnergy K (finToShellSeq u)) *
              (2 * shellEnergy K (finToShellSeq u)) ≤
              E_cut / max E_cut (shellEnergy K (finToShellSeq u)) *
                (2 * max E_cut (shellEnergy K (finToShellSeq u))) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_pos hEcut_pos hden_pos).le
          have hcancel : E_cut / max E_cut (shellEnergy K (finToShellSeq u)) *
              (2 * max E_cut (shellEnergy K (finToShellSeq u))) = 2 * E_cut := by
            field_simp [hden_pos.ne']
          linarith
        calc (ρ_rad u) ^ 2 * (finToShellSeq u k) ^ 2
            ≤ (ρ_rad u) ^ 2 * (2 * shellEnergy K (finToShellSeq u)) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = ρ_rad u * (ρ_rad u * (2 * shellEnergy K (finToShellSeq u))) := by ring
          _ ≤ 1 * (2 * E_cut) :=
              mul_le_mul hρu.2 h2
                (mul_nonneg hρu.1.le (mul_nonneg two_pos.le (shellEnergy_nonneg _ _)))
                zero_le_one
          _ = 2 * E_cut := one_mul _
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    · have hnot : ¬ k < K + 1 := by omega
      dsimp [vSeq, finToShellSeq]
      simp [hnot, hRv_nn]
  let f_clamp : ℝ → ℕ → ℝ := fun t k => f (clampIcc 0 T t) k
  have hf_clamp_abs : ∀ (t : ℝ) {k : ℕ}, k ≤ K → |f_clamp t k| ≤ Real.sqrt (2 * F_en) := by
    intro t k hk
    dsimp [f_clamp]
    have hmem := clampIcc_mem_Icc hT t
    exact le_trans (abs_mode_le_sqrt_two_mul_shellEnergy hk (f (clampIcc 0 T t)))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hf_en _ hmem) two_pos.le))
  let G : ℝ → (Fin (K + 1) → ℝ) → (Fin (K + 1) → ℝ) := fun t u i =>
    obukhovPhysicalRHS S ν α K (vSeq u) (fun k => ρ_rad u * f_clamp t k) i.1
  let N_max : ℝ := S.N (K + 1)
  have hN_le : ∀ i : Fin (K + 1), (S.N i.1) ^ 2 ≤ N_max ^ 2 := fun i =>
    pow_le_pow_left₀ (S.pos i.1).le (S.strictMono i.2).le 2
  let Nα_max : ℝ := ∑ j ∈ Finset.range (K + 1), (S.N j) ^ α
  have hNα_nn : 0 ≤ Nα_max := Finset.sum_nonneg fun j _ => (Real.rpow_pos_of_pos (S.pos j) α).le
  have hNα_le : ∀ j ≤ K, (S.N j) ^ α ≤ Nα_max := fun j hj =>
    Finset.single_le_sum (fun m _ => (Real.rpow_pos_of_pos (S.pos m) α).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  let F_amp : ℝ := Real.sqrt (2 * F_en)
  let L_val : ℝ := ν * N_max ^ 2 * R_v + 2 * Nα_max * R_v ^ 2 + F_amp
  have hL_nn : 0 ≤ L_val := by
    dsimp [L_val, F_amp]
    positivity
  let L_nn : ℝ≥0 := ⟨L_val, hL_nn⟩
  let a_nn : ℝ≥0 := L_nn * ⟨T + 2, by positivity⟩
  let u₀ : Fin (K + 1) → ℝ := fun i => X₀ i.1
  let R_ball : ℝ := ‖u₀‖ + (a_nn : ℝ)
  have hRball_nn : 0 ≤ R_ball := add_nonneg (norm_nonneg _) a_nn.2
  let L_ρ : ℝ := ((K + 1 : ℕ) : ℝ) * R_ball
  have hLρ_nn : 0 ≤ L_ρ := by positivity
  let L_v : ℝ := L_ρ * R_ball + 1
  have hLv_nn : 0 ≤ L_v := by positivity
  let Lip_val : ℝ := ν * N_max ^ 2 * L_v + 4 * Nα_max * R_v * L_v + F_amp * L_ρ
  have hLip_nn : 0 ≤ Lip_val := by
    dsimp [Lip_val, F_amp]
    positivity
  let Lip_nn : ℝ≥0 := ⟨Lip_val, hLip_nn⟩
  -- Lipschitz helper for ρ_rad and vSeq on closedBall u₀ a_nn
  have hball_norm : ∀ u ∈ Metric.closedBall u₀ (a_nn : ℝ), ‖u‖ ≤ R_ball := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have h1 : ‖u‖ ≤ ‖u₀‖ + ‖u - u₀‖ := by
      simpa using norm_add_le u₀ (u - u₀)
    dsimp [R_ball]; linarith
  have hρ_lip : ∀ u ∈ Metric.closedBall u₀ (a_nn : ℝ), ∀ w ∈ Metric.closedBall u₀ (a_nn : ℝ),
      |ρ_rad u - ρ_rad w| ≤ L_ρ * ‖u - w‖ := by
    intro u hu w hw
    have hu_b := hball_norm u hu
    have hw_b := hball_norm w hw
    -- Energy difference bound
    have he_diff : |shellEnergy K (finToShellSeq u) - shellEnergy K (finToShellSeq w)| ≤
        L_ρ * ‖u - w‖ := by
      unfold shellEnergy
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), ← Finset.sum_sub_distrib]
      have hterm : ∀ k ∈ Finset.range (K + 1),
          |(finToShellSeq u k) ^ 2 - (finToShellSeq w k) ^ 2| ≤ (2 * R_ball) * ‖u - w‖ := by
        intro k _
        have hrew : (finToShellSeq u k) ^ 2 - (finToShellSeq w k) ^ 2 =
            (finToShellSeq u k + finToShellSeq w k) * (finToShellSeq u k - finToShellSeq w k) := by ring
        rw [hrew, abs_mul]
        have hsum : |finToShellSeq u k + finToShellSeq w k| ≤ 2 * R_ball := by
          refine le_trans (abs_add_le _ _) ?_
          linarith [le_trans (abs_finToShellSeq_le_norm u k) hu_b,
            le_trans (abs_finToShellSeq_le_norm w k) hw_b]
        exact mul_le_mul hsum (abs_finToShellSeq_sub_le u w k) (abs_nonneg _) (by positivity)
      have hsum_le := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hterm)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
      dsimp [L_ρ]
      linarith
    -- |E_cut / D_u - E_cut / D_w| ≤ |D_w - D_u| ≤ |e_u - e_w|
    set D_u := max E_cut (shellEnergy K (finToShellSeq u))
    set D_w := max E_cut (shellEnergy K (finToShellSeq w))
    have hDu : E_cut ≤ D_u := le_max_left _ _
    have hDw : E_cut ≤ D_w := le_max_left _ _
    have hDu_pos : 0 < D_u := lt_of_lt_of_le hEcut_pos hDu
    have hDw_pos : 0 < D_w := lt_of_lt_of_le hEcut_pos hDw
    have hmax_lip : |D_w - D_u| ≤
        |shellEnergy K (finToShellSeq u) - shellEnergy K (finToShellSeq w)| := by
      dsimp [D_u, D_w]
      rcases le_total E_cut (shellEnergy K (finToShellSeq u)) with h1 | h1 <;>
        rcases le_total E_cut (shellEnergy K (finToShellSeq w)) with h2 | h2
      · rw [max_eq_right h1, max_eq_right h2, abs_sub_comm]
      · rw [max_eq_right h1, max_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left h1, max_eq_right h2, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _
    have hquot : |ρ_rad u - ρ_rad w| ≤ |D_w - D_u| := by
      dsimp [ρ_rad]
      have hrew : E_cut / D_u - E_cut / D_w = (E_cut / (D_u * D_w)) * (D_w - D_u) := by
        field_simp [hDu_pos.ne', hDw_pos.ne']
      rw [hrew, abs_mul, abs_of_pos (div_pos hEcut_pos (mul_pos hDu_pos hDw_pos))]
      have hcoef : E_cut / (D_u * D_w) ≤ 1 := by
        rw [div_le_one (mul_pos hDu_pos hDw_pos)]
        calc E_cut = E_cut * 1 := (mul_one E_cut).symm
          _ ≤ D_u * D_w := mul_le_mul hDu (le_trans hEcut_ge1 hDw) zero_le_one hDu_pos.le
      calc (E_cut / (D_u * D_w)) * |D_w - D_u|
          ≤ 1 * |D_w - D_u| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
        _ = |D_w - D_u| := one_mul _
    exact le_trans hquot (le_trans hmax_lip he_diff)
  have hvSeq_lip : ∀ u ∈ Metric.closedBall u₀ (a_nn : ℝ), ∀ w ∈ Metric.closedBall u₀ (a_nn : ℝ),
      ∀ k : ℕ, |vSeq u k - vSeq w k| ≤ L_v * ‖u - w‖ := by
    intro u hu w hw k
    dsimp [vSeq]
    have hrew : ρ_rad u * finToShellSeq u k - ρ_rad w * finToShellSeq w k =
        (ρ_rad u - ρ_rad w) * finToShellSeq u k +
          ρ_rad w * (finToShellSeq u k - finToShellSeq w k) := by ring
    rw [hrew]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, abs_of_pos (hρ_bounds w).1]
    have h1 := mul_le_mul (hρ_lip u hu w hw)
      (le_trans (abs_finToShellSeq_le_norm u k) (hball_norm u hu))
      (abs_nonneg _) (mul_nonneg hLρ_nn (norm_nonneg _))
    have h2 := mul_le_mul (hρ_bounds w).2 (abs_finToShellSeq_sub_le u w k)
      (abs_nonneg _) zero_le_one
    dsimp [L_v]; linarith
  let tmin : ℝ := -1
  let tmax : ℝ := T + 1
  have ht0_mem : (0 : ℝ) ∈ Set.Icc tmin tmax :=
    ⟨by dsimp [tmin]; norm_num, by dsimp [tmax]; linarith⟩
  let t₀ : Set.Icc tmin tmax := ⟨0, ht0_mem⟩
  have hPL : IsPicardLindelof G t₀ u₀ a_nn 0 L_nn Lip_nn := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- LipschitzOnWith Lip_nn (G t) (closedBall u₀ a_nn)
      intro t _
      refine LipschitzOnWith.of_dist_le_mul fun u hu w hw => ?_
      rw [dist_eq_norm, dist_eq_norm]
      refine pi_norm_le_iff_of_nonneg (mul_nonneg hLip_nn (norm_nonneg _)) |>.mpr fun i => ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      dsimp [G, obukhovPhysicalRHS]
      have hiK : i.1 ≤ K := Nat.lt_succ_iff.mp i.2
      have h1 : |(-ν * (S.N i.1) ^ 2 * vSeq u i.1) - (-ν * (S.N i.1) ^ 2 * vSeq w i.1)| ≤
          (ν * N_max ^ 2 * L_v) * ‖u - w‖ := by
        have hrew : (-ν * (S.N i.1) ^ 2 * vSeq u i.1) - (-ν * (S.N i.1) ^ 2 * vSeq w i.1) =
            -(ν * (S.N i.1) ^ 2 * (vSeq u i.1 - vSeq w i.1)) := by ring
        rw [hrew, abs_neg, abs_mul, abs_mul, abs_of_pos hν, abs_of_nonneg (sq_nonneg _)]
        have hc : ν * (S.N i.1) ^ 2 ≤ ν * N_max ^ 2 :=
          mul_le_mul_of_nonneg_left (hN_le i) hν.le
        calc ν * (S.N i.1) ^ 2 * |vSeq u i.1 - vSeq w i.1|
            ≤ (ν * N_max ^ 2) * (L_v * ‖u - w‖) :=
              mul_le_mul hc (hvSeq_lip u hu w hw i.1) (abs_nonneg _) (by positivity)
          _ = (ν * N_max ^ 2 * L_v) * ‖u - w‖ := by ring
      have h2 :
          |(if i.1 = 0 then 0 else (S.N (i.1 - 1)) ^ α * vSeq u (i.1 - 1) * vSeq u i.1) -
            (if i.1 = 0 then 0 else (S.N (i.1 - 1)) ^ α * vSeq w (i.1 - 1) * vSeq w i.1)| ≤
          (2 * Nα_max * R_v * L_v) * ‖u - w‖ := by
        split_ifs with hi0
        · simp; positivity
        · have him1_le : i.1 - 1 ≤ K := by omega
          have hrew :
              (S.N (i.1 - 1)) ^ α * vSeq u (i.1 - 1) * vSeq u i.1 -
                (S.N (i.1 - 1)) ^ α * vSeq w (i.1 - 1) * vSeq w i.1 =
              (S.N (i.1 - 1)) ^ α *
                ((vSeq u (i.1 - 1) - vSeq w (i.1 - 1)) * vSeq u i.1 +
                  vSeq w (i.1 - 1) * (vSeq u i.1 - vSeq w i.1)) := by ring
          rw [hrew, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos _) α)]
          have hinner :
              |(vSeq u (i.1 - 1) - vSeq w (i.1 - 1)) * vSeq u i.1 +
                vSeq w (i.1 - 1) * (vSeq u i.1 - vSeq w i.1)| ≤
              (2 * R_v * L_v) * ‖u - w‖ := by
            refine le_trans (abs_add_le _ _) ?_
            rw [abs_mul (vSeq u (i.1 - 1) - vSeq w (i.1 - 1)), abs_mul (vSeq w (i.1 - 1))]
            have ha := mul_le_mul (hvSeq_lip u hu w hw (i.1 - 1)) (hvSeq_abs u i.1)
              (abs_nonneg _) (mul_nonneg hLv_nn (norm_nonneg _))
            have hb := mul_le_mul (hvSeq_abs w (i.1 - 1)) (hvSeq_lip u hu w hw i.1)
              (abs_nonneg _) hRv_nn
            linarith
          calc (S.N (i.1 - 1)) ^ α *
                  |(vSeq u (i.1 - 1) - vSeq w (i.1 - 1)) * vSeq u i.1 +
                    vSeq w (i.1 - 1) * (vSeq u i.1 - vSeq w i.1)|
              ≤ Nα_max * ((2 * R_v * L_v) * ‖u - w‖) :=
                mul_le_mul (hNα_le (i.1 - 1) him1_le) hinner (abs_nonneg _) hNα_nn
            _ = (2 * Nα_max * R_v * L_v) * ‖u - w‖ := by ring
      have h3 :
          |(if i.1 < K then (S.N i.1) ^ α * (vSeq u (i.1 + 1)) ^ 2 else 0) -
            (if i.1 < K then (S.N i.1) ^ α * (vSeq w (i.1 + 1)) ^ 2 else 0)| ≤
          (2 * Nα_max * R_v * L_v) * ‖u - w‖ := by
        split_ifs with hi_lt
        · have hrew :
              (S.N i.1) ^ α * (vSeq u (i.1 + 1)) ^ 2 - (S.N i.1) ^ α * (vSeq w (i.1 + 1)) ^ 2 =
              (S.N i.1) ^ α * (vSeq u (i.1 + 1) + vSeq w (i.1 + 1)) *
                (vSeq u (i.1 + 1) - vSeq w (i.1 + 1)) := by ring
          rw [hrew, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos i.1) α)]
          have hsum : |vSeq u (i.1 + 1) + vSeq w (i.1 + 1)| ≤ 2 * R_v := by
            refine le_trans (abs_add_le _ _) ?_
            linarith [hvSeq_abs u (i.1 + 1), hvSeq_abs w (i.1 + 1)]
          have hc : (S.N i.1) ^ α * |vSeq u (i.1 + 1) + vSeq w (i.1 + 1)| ≤ 2 * Nα_max * R_v := by
            calc (S.N i.1) ^ α * |vSeq u (i.1 + 1) + vSeq w (i.1 + 1)|
                ≤ Nα_max * (2 * R_v) := mul_le_mul (hNα_le i.1 hiK) hsum (abs_nonneg _) hNα_nn
              _ = 2 * Nα_max * R_v := by ring
          calc (S.N i.1) ^ α * |vSeq u (i.1 + 1) + vSeq w (i.1 + 1)| *
                  |vSeq u (i.1 + 1) - vSeq w (i.1 + 1)|
              ≤ (2 * Nα_max * R_v) * (L_v * ‖u - w‖) :=
                mul_le_mul hc (hvSeq_lip u hu w hw (i.1 + 1)) (abs_nonneg _) (by positivity)
            _ = (2 * Nα_max * R_v * L_v) * ‖u - w‖ := by ring
        · simp; positivity
      have h4 : |ρ_rad u * f_clamp t i.1 - ρ_rad w * f_clamp t i.1| ≤
          (F_amp * L_ρ) * ‖u - w‖ := by
        rw [← sub_mul, abs_mul]
        have hm := mul_le_mul (hρ_lip u hu w hw) (hf_clamp_abs t hiK)
          (abs_nonneg _) (mul_nonneg hLρ_nn (norm_nonneg _))
        dsimp [F_amp]; linarith
      set A1 := -ν * (S.N i.1) ^ 2 * vSeq u i.1
      set A2 := if i.1 = 0 then 0 else (S.N (i.1 - 1)) ^ α * vSeq u (i.1 - 1) * vSeq u i.1
      set A3 := if i.1 < K then (S.N i.1) ^ α * (vSeq u (i.1 + 1)) ^ 2 else 0
      set A4 := ρ_rad u * f_clamp t i.1
      set B1 := -ν * (S.N i.1) ^ 2 * vSeq w i.1
      set B2 := if i.1 = 0 then 0 else (S.N (i.1 - 1)) ^ α * vSeq w (i.1 - 1) * vSeq w i.1
      set B3 := if i.1 < K then (S.N i.1) ^ α * (vSeq w (i.1 + 1)) ^ 2 else 0
      set B4 := ρ_rad w * f_clamp t i.1
      have hrew : (A1 + A2 - A3 + A4) - (B1 + B2 - B3 + B4) =
          ((A1 - B1) + (A2 - B2) - (A3 - B3)) + (A4 - B4) := by ring
      rw [hrew]
      have hab1 := abs_add_le ((A1 - B1) + (A2 - B2) - (A3 - B3)) (A4 - B4)
      have hab2 := abs_sub ((A1 - B1) + (A2 - B2)) (A3 - B3)
      have hab3 := abs_add_le (A1 - B1) (A2 - B2)
      change |((A1 - B1) + (A2 - B2) - (A3 - B3)) + (A4 - B4)| ≤ Lip_val * ‖u - w‖
      dsimp [Lip_val]; linarith
    · -- Continuous in t
      intro u _
      refine (continuous_pi fun i => ?_).continuousOn
      dsimp [G, obukhovPhysicalRHS, f_clamp]
      have hfc : Continuous (fun t => f (clampIcc 0 T t) i.1) :=
        (hf_cont i.1 (Nat.lt_succ_iff.mp i.2)).comp (continuous_clampIcc 0 T)
      exact continuous_const.add (continuous_const.mul hfc)
    · -- Bounded by L_nn
      intro t _ u _
      refine pi_norm_le_iff_of_nonneg hL_nn |>.mpr fun i => ?_
      rw [Real.norm_eq_abs]
      dsimp [G, obukhovPhysicalRHS]
      have hiK : i.1 ≤ K := Nat.lt_succ_iff.mp i.2
      have h1 : |-ν * (S.N i.1) ^ 2 * vSeq u i.1| ≤ ν * N_max ^ 2 * R_v := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hν, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hN_le i) hν.le)
          (hvSeq_abs u i.1) (abs_nonneg _) (by positivity)
      have h2 : |(if i.1 = 0 then 0 else (S.N (i.1 - 1)) ^ α * vSeq u (i.1 - 1) * vSeq u i.1)| ≤
          Nα_max * R_v ^ 2 := by
        split_ifs with hi0
        · simp; positivity
        · have him1 : i.1 - 1 ≤ K := by omega
          rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos _) α)]
          have hprod : |vSeq u (i.1 - 1)| * |vSeq u i.1| ≤ R_v ^ 2 := by
            rw [sq]; exact mul_le_mul (hvSeq_abs u (i.1 - 1)) (hvSeq_abs u i.1) (abs_nonneg _) hRv_nn
          calc (S.N (i.1 - 1)) ^ α * |vSeq u (i.1 - 1)| * |vSeq u i.1|
              = (S.N (i.1 - 1)) ^ α * (|vSeq u (i.1 - 1)| * |vSeq u i.1|) := by ring
            _ ≤ Nα_max * R_v ^ 2 := mul_le_mul (hNα_le _ him1) hprod (by positivity) hNα_nn
      have h3 : |(if i.1 < K then (S.N i.1) ^ α * (vSeq u (i.1 + 1)) ^ 2 else 0)| ≤
          Nα_max * R_v ^ 2 := by
        split_ifs
        · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos i.1) α), abs_pow]
          exact mul_le_mul (hNα_le i.1 hiK)
            (pow_le_pow_left₀ (abs_nonneg _) (hvSeq_abs u (i.1 + 1)) 2) (by positivity) hNα_nn
        · simp; positivity
      have h4 : |ρ_rad u * f_clamp t i.1| ≤ F_amp := by
        rw [abs_mul, abs_of_pos (hρ_bounds u).1]
        calc ρ_rad u * |f_clamp t i.1|
            ≤ 1 * F_amp := mul_le_mul (hρ_bounds u).2 (hf_clamp_abs t hiK) (abs_nonneg _) zero_le_one
          _ = F_amp := one_mul _
      set A1 := -ν * (S.N i.1) ^ 2 * vSeq u i.1
      set A2 := if i.1 = 0 then 0 else (S.N (i.1 - 1)) ^ α * vSeq u (i.1 - 1) * vSeq u i.1
      set A3 := if i.1 < K then (S.N i.1) ^ α * (vSeq u (i.1 + 1)) ^ 2 else 0
      set A4 := ρ_rad u * f_clamp t i.1
      have hab1 := abs_add_le (A1 + A2 - A3) A4
      have hab2 := abs_sub (A1 + A2) A3
      have hab3 := abs_add_le A1 A2
      change |A1 + A2 - A3 + A4| ≤ L_val
      dsimp [L_val]; linarith
    · -- Interval validity
      dsimp [a_nn, L_nn, tmax, tmin, t₀]
      rw [sub_zero, sub_zero, max_eq_left (by linarith)]
      change L_val * (T + 1) ≤ L_val * (T + 2)
      exact mul_le_mul_of_nonneg_left (by linarith) hL_nn
  obtain ⟨u, hu0, hu_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  let X : ℝ → ℕ → ℝ := fun t k => finToShellSeq (u t) k
  have hX0 : ∀ k ≤ K, X 0 k = X₀ k := by
    intro k hk
    have hk' : k < K + 1 := Nat.lt_succ_of_le hk
    dsimp [X, finToShellSeq]; simp only [hk', ↓reduceDIte]
    exact congr_fun hu0 ⟨k, hk'⟩
  have hX_gt : ∀ t : ℝ, ∀ k : ℕ, K < k → X t k = 0 := by
    intro t k hk
    have hnot : ¬ k < K + 1 := by omega
    dsimp [X, finToShellSeq]; simp [hnot]
  have hX_G_deriv : ∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun τ => X τ k)
        (obukhovPhysicalRHS S ν α K (vSeq (u t)) (fun j => ρ_rad (u t) * f t j) k) t := by
    intro t ht k hk
    have hk_lt : k < K + 1 := Finset.mem_range.mp hk
    have ht_big : t ∈ Set.Icc tmin tmax :=
      ⟨by dsimp [tmin]; linarith [ht.1], by dsimp [tmax]; linarith [ht.2]⟩
    have hnhds : Set.Icc tmin tmax ∈ 𝓝 t :=
      Icc_mem_nhds (by dsimp [tmin]; linarith [ht.1]) (by dsimp [tmax]; linarith [ht.2])
    have hu_hd : HasDerivAt u (G t (u t)) t := (hu_deriv t ht_big).hasDerivAt hnhds
    have hcoord : HasDerivAt (fun τ => u τ ⟨k, hk_lt⟩) (G t (u t) ⟨k, hk_lt⟩) t :=
      (hasDerivAt_pi.mp hu_hd) ⟨k, hk_lt⟩
    have hfn_eq : (fun τ => X τ k) = (fun τ => u τ ⟨k, hk_lt⟩) := by
      funext τ; dsimp [X, finToShellSeq]; simp [hk_lt]
    rw [hfn_eq]
    have hG_eq : G t (u t) ⟨k, hk_lt⟩ =
        obukhovPhysicalRHS S ν α K (vSeq (u t)) (fun j => ρ_rad (u t) * f t j) k := by
      dsimp [G, f_clamp]
      rw [clampIcc_eq_of_mem ht]
    rwa [← hG_eq]
  -- A priori energy bound along X(t) removes radial retraction ρ_rad(u(t)) ≡ 1 on [0, T]
  let r_en : ℝ := F_en / (ν * (S.N 0) ^ 2)
  let Ψ : ℝ → ℝ := fun t => shellEnergy K (X t) - r_en * t
  have hΨ_deriv : ∀ t ∈ Set.Icc 0 T, ∃ d : ℝ, HasDerivAt Ψ d t ∧ d ≤ 0 := by
    intro t ht
    have hterm_sq : ∀ k ∈ Finset.range (K + 1),
        HasDerivAt (fun τ => (X τ k) ^ 2)
          (2 * X t k * obukhovPhysicalRHS S ν α K (vSeq (u t)) (fun j => ρ_rad (u t) * f t j) k) t := by
      intro k hk
      convert (hX_G_deriv t ht k hk).pow 2 using 1; ring
    have hsum : HasDerivAt (fun τ => ∑ k ∈ Finset.range (K + 1), (X τ k) ^ 2)
        (∑ k ∈ Finset.range (K + 1),
          2 * X t k * obukhovPhysicalRHS S ν α K (vSeq (u t)) (fun j => ρ_rad (u t) * f t j) k) t :=
      (HasDerivAt.sum hterm_sq).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ => by simp)
    have hEd : HasDerivAt (fun τ => shellEnergy K (X τ))
        (∑ k ∈ Finset.range (K + 1),
          X t k * obukhovPhysicalRHS S ν α K (vSeq (u t)) (fun j => ρ_rad (u t) * f t j) k) t := by
      unfold shellEnergy
      convert hsum.const_mul ((1 : ℝ) / 2) using 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
    have hlin : HasDerivAt (fun τ => r_en * τ) r_en t := by
      simpa using (hasDerivAt_id t).const_mul r_en
    refine ⟨_, hEd.sub hlin, ?_⟩
    have hρt := hρ_bounds (u t)
    -- Rewrite X t k = (1 / ρ_rad (u t)) * vSeq (u t) k
    have hX_eq_v : ∀ k : ℕ, X t k = (1 / ρ_rad (u t)) * vSeq (u t) k := by
      intro k; dsimp [X, vSeq]; field_simp [hρt.1.ne']
    have hsum_id :
        (∑ k ∈ Finset.range (K + 1),
          X t k * obukhovPhysicalRHS S ν α K (vSeq (u t)) (fun j => ρ_rad (u t) * f t j) k) =
        -(1 / ρ_rad (u t)) * ν * shellEnstrophy S K (vSeq (u t)) +
          ∑ k ∈ Finset.range (K + 1), vSeq (u t) k * f t k := by
      have hflux := galerkinObukhov_physical_nonlinear_flux_eq_zero S α (vSeq (u t)) K
      unfold obukhovPhysicalRHS shellEnstrophy
      have hstep :
          (∑ k ∈ Finset.range (K + 1),
            X t k *
              (-ν * (S.N k) ^ 2 * vSeq (u t) k +
                (if k = 0 then 0 else (S.N (k - 1)) ^ α * vSeq (u t) (k - 1) * vSeq (u t) k) -
                (if k < K then (S.N k) ^ α * (vSeq (u t) (k + 1)) ^ 2 else 0) +
                ρ_rad (u t) * f t k)) =
          -(1 / ρ_rad (u t)) * ν * (∑ k ∈ Finset.range (K + 1), (S.N k) ^ 2 * (vSeq (u t) k) ^ 2) +
            (1 / ρ_rad (u t)) *
              (∑ k ∈ Finset.range (K + 1),
                vSeq (u t) k *
                  ((if k = 0 then 0 else (S.N (k - 1)) ^ α * vSeq (u t) (k - 1) * vSeq (u t) k) -
                   (if k < K then (S.N k) ^ α * (vSeq (u t) (k + 1)) ^ 2 else 0))) +
            ∑ k ∈ Finset.range (K + 1), vSeq (u t) k * f t k := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hX_eq_v k]
        field_simp [hρt.1.ne']
        ring
      rw [hstep, hflux, mul_zero, add_zero]
    rw [hsum_id]
    have hinv_ge1 : 1 ≤ 1 / ρ_rad (u t) := (one_le_div hρt.1).mpr hρt.2
    have henst_nn : 0 ≤ ν * shellEnstrophy S K (vSeq (u t)) :=
      mul_nonneg hν.le (Finset.sum_nonneg fun k _ => by positivity)
    have hdiss_le : -(1 / ρ_rad (u t)) * ν * shellEnstrophy S K (vSeq (u t)) ≤
        -ν * shellEnstrophy S K (vSeq (u t)) := by
      have hm := mul_le_mul_of_nonneg_right hinv_ge1 henst_nn
      linarith
    have habs := weighted_forcing_dissipation_absorption S hν 0 K (vSeq (u t)) (f t)
    have hE0_f : shellSobolevEnergy S 0 K (f t) = shellEnergy K (f t) := by
      unfold shellSobolevEnergy shellEnergy; congr 1
      refine Finset.sum_congr rfl fun k _ => ?_; simp
    have hxf : (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * (0 : ℝ)) * (vSeq (u t) k * f t k)) =
        ∑ k ∈ Finset.range (K + 1), vSeq (u t) k * f t k :=
      Finset.sum_congr rfl fun k _ => by simp
    have hen : (∑ k ∈ Finset.range (K + 1),
        (S.N k) ^ (2 * (0 : ℝ)) * ((S.N k) ^ 2 * (vSeq (u t) k) ^ 2)) =
        shellEnstrophy S K (vSeq (u t)) :=
      Finset.sum_congr rfl fun k _ => by simp
    rw [hE0_f, hxf, hen] at habs
    have hfen_le : (1 / (ν * (S.N 0) ^ 2)) * shellEnergy K (f t) ≤ r_en := by
      dsimp [r_en]; rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (hf_en t ht) (by positivity)
    have hv_en_nn : 0 ≤ (ν / 2) * shellEnstrophy S K (vSeq (u t)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => by positivity)
    linarith
  have hanti : AntitoneOn Ψ (Set.Icc 0 T) := by
    have hcont : ContinuousOn Ψ (Set.Icc 0 T) := by
      intro t ht; rcases hΨ_deriv t ht with ⟨d, hd, _⟩; exact hd.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ Ψ (interior (Set.Icc 0 T)) := by
      intro t ht; rcases hΨ_deriv t (interior_subset ht) with ⟨d, hd, _⟩
      exact hd.differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff ?_
    intro t ht; rcases hΨ_deriv t (interior_subset ht) with ⟨d, hd, hd_le⟩
    rw [hd.deriv]; exact hd_le
  have hE0_eq : shellEnergy K (X 0) = shellEnergy K X₀ := by
    unfold shellEnergy; congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hX0 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hE_traj : ∀ t ∈ Set.Icc 0 T, shellEnergy K (X t) ≤ E_max := by
    intro t ht
    have hle := hanti ⟨le_rfl, hT⟩ ht ht.1
    dsimp [Ψ] at hle
    rw [hE0_eq] at hle
    have hrt : r_en * t ≤ r_en * T :=
      mul_le_mul_of_nonneg_left ht.2 (div_nonneg hFen (mul_nonneg hν.le (sq_nonneg _)))
    have hrT : r_en * T = (T / (ν * (S.N 0) ^ 2)) * F_en := by dsimp [r_en]; ring
    dsimp [E_max]; linarith
  refine ⟨X, hX0, hX_gt, hE_traj, fun t ht k hk => ?_⟩
  have hρ_one : ρ_rad (u t) = 1 := by
    dsimp [ρ_rad]
    have hle : shellEnergy K (finToShellSeq (u t)) ≤ E_cut := by
      change shellEnergy K (X t) ≤ E_cut
      have := hE_traj t ht; dsimp [E_cut]; linarith
    rw [max_eq_left hle, div_self hEcut_pos.ne']
  have hv_eq : vSeq (u t) = X t := by
    funext j; dsimp [vSeq, X]; rw [hρ_one, one_mul]
  have hf_eq : (fun j => ρ_rad (u t) * f t j) = f t := by
    funext j; rw [hρ_one, one_mul]
  have hd := hX_G_deriv t ht k hk
  rwa [hv_eq, hf_eq] at hd

/-- **Compact-Interval `[0, T]` Infinite-Shell (`K = ∞`) Smooth Solution Existence Across `α ≤ 2 b`**:
passes the global `C¹` `K`-Galerkin solutions on `[0, T]` (`T > 0`) to a subsequence `K_m → ∞` via
`BoundedContinuousFunction.arzela_ascoli₂` and `CompactSpace.tendsto_subseq`, using the Cesàro
tail-energy bound (`cesaro_tail_energy_depletion_of_alpha_le_2b`) and cutoff-uniform Sobolev bound
(`critical_and_super_2b_galerkin_sobolev_bound`) to obtain an exact two-sided `HasDerivAt` `K = ∞`
solution on `[0, T]` remaining uniformly in `𝒞^∞`. -/
theorem doubleExp_infinite_shell_smooth_solution_on_Icc_of_alpha_le_2b
    {N₀ b ν α E₀ T : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (hν : 0 < ν)
    (hαb : α ≤ 2 * b) (hE₀ : 0 ≤ E₀) (hT : 0 < T)
    (X₀ : ℕ → ℝ) (f : ℝ → ℕ → ℝ)
    (hX₀_smooth : InShellSmooth (doubleExpScale N₀ b hN₀ hb) X₀)
    (hX₀_en : HasInfiniteShellEnergyBound E₀ X₀)
    (hf_cont : ∀ k : ℕ, Continuous (fun t => f t k))
    (hf_smooth : ∀ σ > (0 : ℝ), ∃ M_f ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
        shellBesovTerm (doubleExpScale N₀ b hN₀ hb) σ (f t) k ≤ M_f) :
    let S := doubleExpScale N₀ b hN₀ hb
    ∃ X : ℝ → ℕ → ℝ,
      (∀ k : ℕ, X 0 k = X₀ k) ∧
      (∀ t ≤ (0 : ℝ), ∀ k : ℕ,
        X t k = X₀ k + ∫ τ in (0 : ℝ)..t, obukhovInfinitePhysicalRHS S ν α X₀ (f τ) k) ∧
      (∀ k : ℕ, Continuous (fun t => X t k)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
        HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) ∧
      (∀ σ > (0 : ℝ), ∃ B_σ ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
        shellBesovTerm S σ (X t) k ≤ B_σ) ∧
      (∀ t ∈ Set.Icc 0 T, InShellSmooth S (X t)) ∧
      (∃ E_max ≥ E₀, (∀ K : ℕ, ∀ t ∈ Set.Icc 0 T, f t K = 0 → True) ∧
        (∀ t ∈ Set.Icc 0 T, HasInfiniteShellEnergyBound E_max (X t)) ∧
        ((∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, f t k = 0) →
          ∀ t ∈ Set.Icc 0 T, HasInfiniteShellEnergyBound E₀ (X t))) := by
  dsimp only
  classical
  let S := doubleExpScale N₀ b hN₀ hb
  have hq := doubleExpGeomRatio_bounds hN₀ hb
  -- Uniform L² forcing bound F_en on [0, T] (with F_en = 0 if f ≡ 0 on [0, T])
  obtain ⟨M_f1, hMf1_nn, hf1⟩ := hf_smooth 1 zero_lt_one
  let F_en : ℝ :=
    if (∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, f t k = 0) then 0
    else M_f1 ^ 2 / (2 * (1 - doubleExpGeomRatio N₀ b))
  have hFen_nn : 0 ≤ F_en := by
    dsimp [F_en]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (by linarith [hq.2])
  have hf_en_all : ∀ (K : ℕ), ∀ t ∈ Set.Icc 0 T, shellEnergy K (f t) ≤ F_en := by
    intro K t ht
    dsimp [F_en]
    split_ifs with hzero
    · unfold shellEnergy
      have hs : ∑ k ∈ Finset.range (K + 1), (f t k) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hzero t ht k]; norm_num
      rw [hs, mul_zero]
    · have hE0_eq : shellEnergy K (f t) = shellSobolevEnergy S 0 K (f t) := by
        unfold shellEnergy shellSobolevEnergy; congr 1
        refine Finset.sum_congr rfl fun k _ => ?_; simp
      rw [hE0_eq]
      have hf1' : ∀ k : ℕ, shellBesovTerm S (0 + 1) (f t) k ≤ M_f1 := by
        intro k; simpa using hf1 t ht k
      exact doubleExp_shellSobolevEnergy_le_of_besov_succ hN₀ hb 0 hMf1_nn (f t) hf1' K
  let E_max : ℝ := E₀ + (T / (ν * (S.N 0) ^ 2)) * F_en
  have hEmax_ge : E₀ ≤ E_max := by
    dsimp [E_max]
    have : 0 ≤ (T / (ν * (S.N 0) ^ 2)) * F_en :=
      mul_nonneg (div_nonneg hT.le (mul_nonneg hν.le (sq_nonneg _))) hFen_nn
    linarith
  have hEmax_nn : 0 ≤ E_max := le_trans hE₀ hEmax_ge
  -- Step 1: Global [0, T] C¹ Galerkin solution X_seq K for every K : ℕ
  have hgal : ∀ K : ℕ, ∃ X : ℝ → ℕ → ℝ,
      (∀ k ≤ K, X 0 k = X₀ k) ∧
      (∀ t : ℝ, ∀ k : ℕ, K < k → X t k = 0) ∧
      (∀ t ∈ Set.Icc 0 T, shellEnergy K (X t) ≤ E_max) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.range (K + 1),
        HasDerivAt (fun τ => X τ k) (obukhovPhysicalRHS S ν α K (X t) (f t) k) t) := by
    intro K
    exact galerkin_physical_obukhov_global_solution_on_Icc S hν hE₀ hFen_nn hT.le K X₀ f
      (fun k _ => hf_cont k) (hX₀_en K) (hf_en_all K)
  choose X_seq hX0 hX_gt hX_en hX_deriv using hgal
  -- Step 2: Explicit K-independent Cesàro threshold M_ces ≥ 1 giving R_{2 M_ces}(X_seq K t) ≤ ν² / 8
  obtain ⟨B₂, hB₂_nn, hX₀_b2⟩ := hX₀_smooth 2 two_pos
  have h1q_pos : 0 < 1 - doubleExpGeomRatio N₀ b := by linarith [hq.2]
  let C_init : ℝ := B₂ ^ 2 / (2 * (1 - doubleExpGeomRatio N₀ b) * (ν ^ 2 / 24))
  let C_force : ℝ := (T * F_en) / (ν * (ν ^ 2 / 24))
  obtain ⟨M₁, hM₁⟩ := exists_doubleExpScale_rpow_ge hN₀ hb two_pos (max C_init C_force + 1)
  let M₂ : ℕ := Nat.ceil ((2 * Real.sqrt (2 * E_max) * E_max) / (ν * (ν ^ 2 / 24))) + 1
  let M_ces : ℕ := max 1 (max M₁ M₂)
  have hMces_ge1 : 1 ≤ M_ces := le_max_left _ _
  have hTail_small : ∀ (K : ℕ), ∀ t ∈ Set.Icc 0 T,
      shellTailEnergy (2 * M_ces) K (X_seq K t) ≤ ν ^ 2 / 8 := by
    intro K t ht
    have hE0K : shellEnergy K (X_seq K 0) ≤ E₀ := by
      have heq : shellEnergy K (X_seq K 0) = shellEnergy K X₀ := by
        unfold shellEnergy; congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hX0 K k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      rw [heq]; exact hX₀_en K
    have hces := cesaro_tail_energy_depletion_of_alpha_le_2b hN₀ hb hν hαb hE₀ hFen_nn hT.le
      hMces_ge1 K (X_seq K) f (hX_deriv K) hE0K (hf_en_all K) t ht
    -- Bound each of the 3 terms in hces by ν² / 24
    have hM1_le : M₁ ≤ M_ces + 1 :=
      le_trans (le_trans (le_max_left M₁ M₂) (le_max_right 1 _)) (Nat.le_succ _)
    have hNM_ge : max C_init C_force + 1 ≤ (S.N (M_ces + 1)) ^ 2 := by
      have hr := hM₁ (M_ces + 1) hM1_le
      rwa [Real.rpow_two] at hr
    have hNM_pos : 0 < (S.N (M_ces + 1)) ^ 2 := pow_pos (S.pos _) 2
    have hν24 : 0 < ν ^ 2 / 24 := by positivity
    -- Term 1: shellTailEnergy (M_ces + 1) K (X_seq K 0) ≤ ν² / 24
    have hterm1 : shellTailEnergy (M_ces + 1) K (X_seq K 0) ≤ ν ^ 2 / 24 := by
      have htail_le_X0 : shellTailEnergy (M_ces + 1) K (X_seq K 0) ≤
          shellTailEnergy (M_ces + 1) K X₀ := by
        unfold shellTailEnergy
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (by positivity)
        have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
        rw [hX0 K k hkK]
      have hb2 := doubleExp_shellTailEnergy_le_of_besov2 hN₀ hb hB₂_nn X₀ hX₀_b2 M_ces K
      have hC1 : C_init ≤ (S.N (M_ces + 1)) ^ 2 :=
        le_trans (le_max_left _ _) (by linarith)
      have hdiv1 : B₂ ^ 2 / (2 * (1 - doubleExpGeomRatio N₀ b) * (S.N (M_ces + 1)) ^ 2) ≤
          ν ^ 2 / 24 := by
        rw [div_le_iff₀ (mul_pos (mul_pos two_pos h1q_pos) hNM_pos)]
        have hm : B₂ ^ 2 ≤ (ν ^ 2 / 24) * (2 * (1 - doubleExpGeomRatio N₀ b)) * C_init := by
          dsimp [C_init]
          field_simp [h1q_pos.ne', hν24.ne']
          ring_nf; exact le_rfl
        have hm2 := mul_le_mul_of_nonneg_left hC1
          (by positivity : (0 : ℝ) ≤ (ν ^ 2 / 24) * (2 * (1 - doubleExpGeomRatio N₀ b)))
        linarith
      exact le_trans htail_le_X0 (le_trans hb2 hdiv1)
    -- Term 2: (2 * √(2 E_max) * E_max) / (ν * M_ces) ≤ ν² / 24
    have hterm2 : (2 * Real.sqrt (2 * E_max) * E_max) / (ν * (M_ces : ℝ)) ≤ ν ^ 2 / 24 := by
      have hM2_le : M₂ ≤ M_ces := le_trans (le_max_right M₁ M₂) (le_max_right 1 _)
      have hM_cast : (2 * Real.sqrt (2 * E_max) * E_max) / (ν * (ν ^ 2 / 24)) ≤ (M_ces : ℝ) := by
        have h1 : (2 * Real.sqrt (2 * E_max) * E_max) / (ν * (ν ^ 2 / 24)) ≤ (M₂ : ℝ) := by
          dsimp [M₂]; push_cast
          linarith [Nat.le_ceil ((2 * Real.sqrt (2 * E_max) * E_max) / (ν * (ν ^ 2 / 24)))]
        exact le_trans h1 (Nat.cast_le.mpr hM2_le)
      have hM_pos : (0 : ℝ) < (M_ces : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hMces_ge1)
      rw [div_le_iff₀ (mul_pos hν hM_pos)]
      have hm := (div_le_iff₀ (mul_pos hν hν24)).mp hM_cast
      linarith
    -- Term 3: (T * F_en) / (ν * N_{M_ces + 1}²) ≤ ν² / 24
    have hterm3 : (T * F_en) / (ν * (S.N (M_ces + 1)) ^ 2) ≤ ν ^ 2 / 24 := by
      have hC3 : C_force ≤ (S.N (M_ces + 1)) ^ 2 :=
        le_trans (le_max_right _ _) (by linarith)
      rw [div_le_iff₀ (mul_pos hν hNM_pos)]
      have hm : T * F_en = (ν ^ 2 / 24) * ν * C_force := by
        dsimp [C_force]; field_simp [hν.ne', hν24.ne']
      have hm2 := mul_le_mul_of_nonneg_left hC3 (by positivity : (0 : ℝ) ≤ (ν ^ 2 / 24) * ν)
      linarith
    linarith
  -- Step 3: Uniform H^σ / 𝒞^σ bounds across ALL K : ℕ on [0, T] for every σ > 0
  have hUnif_besov : ∀ σ > (0 : ℝ), ∃ B_σ ≥ (0 : ℝ),
      ∀ (K : ℕ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (X_seq K t) k ≤ B_σ := by
    intro σ hσ
    obtain ⟨M_X0, hMX0_nn, hX0_s⟩ := hX₀_smooth (σ + 1) (by linarith)
    obtain ⟨M_fs, hMfs_nn, hfs⟩ := hf_smooth (σ + 1) (by linarith)
    let H₀ : ℝ := M_X0 ^ 2 / (2 * (1 - doubleExpGeomRatio N₀ b))
    let F_s : ℝ := M_fs ^ 2 / (2 * (1 - doubleExpGeomRatio N₀ b))
    have hFs_nn : 0 ≤ F_s := div_nonneg (sq_nonneg _) (by positivity)
    let Λ_crit : ℝ := (S.N (2 * M_ces)) ^ 2 * Real.sqrt (2 * E_max)
    let H_max : ℝ := Real.exp (2 * Λ_crit * T) * (H₀ + (T / (ν * (S.N 0) ^ 2)) * F_s)
    refine ⟨Real.sqrt (2 * H_max), Real.sqrt_nonneg _, fun K t ht k => ?_⟩
    by_cases hk : k ≤ K
    · have hsob_init : shellSobolevEnergy S σ K (X_seq K 0) ≤ H₀ := by
        have heq : shellSobolevEnergy S σ K (X_seq K 0) = shellSobolevEnergy S σ K X₀ := by
          unfold shellSobolevEnergy; congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hX0 K j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
        rw [heq]
        exact doubleExp_shellSobolevEnergy_le_of_besov_succ hN₀ hb σ hMX0_nn X₀ hX0_s K
      have hf_sob : ∀ τ ∈ Set.Icc 0 T, shellSobolevEnergy S σ K (f τ) ≤ F_s := fun τ hτ =>
        doubleExp_shellSobolevEnergy_le_of_besov_succ hN₀ hb σ hMfs_nn (f τ) (hfs τ hτ) K
      have hsob_t := critical_and_super_2b_galerkin_sobolev_bound hN₀ hb hν hαb hσ.le
        hEmax_nn hFs_nn hT.le (2 * M_ces) K (X_seq K) f (hX_deriv K) (hX_en K)
        (hTail_small K) hf_sob t ht
      have hsob_le : shellSobolevEnergy S σ K (X_seq K t) ≤ H_max := by
        dsimp [H_max]
        refine le_trans hsob_t ?_
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      exact le_trans (shellBesovTerm_le_sqrt_two_mul_shellSobolevEnergy S σ hk (X_seq K t))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsob_le two_pos.le))
    · have hgt : K < k := Nat.lt_of_not_ge hk
      unfold shellBesovTerm
      rw [hX_gt K t k hgt, abs_zero, mul_zero]
      exact Real.sqrt_nonneg _
  -- Step 4: Countable-product Tychonoff–Arzelà–Ascoli compactness on I = Set.Icc 0 T
  let I := Set.Icc 0 T
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let R_amp : ℝ := Real.sqrt (2 * E_max)
  have hRamp_nn : 0 ≤ R_amp := Real.sqrt_nonneg _
  have hX_abs : ∀ (K : ℕ) (t : ℝ), t ∈ I → ∀ k : ℕ, |X_seq K t k| ≤ R_amp := by
    intro K t ht k
    by_cases hk : k ≤ K
    · exact le_trans (abs_mode_le_sqrt_two_mul_shellEnergy hk (X_seq K t))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hX_en K t ht) two_pos.le))
    · rw [hX_gt K t k (Nat.lt_of_not_ge hk), abs_zero]; exact hRamp_nn
  have hf_I_abs : ∀ t ∈ I, ∀ k : ℕ, |f t k| ≤ M_f1 := by
    intro t ht k
    have hb1 := hf1 t ht k
    unfold shellBesovTerm at hb1
    rw [Real.rpow_one] at hb1
    have h1 : 1 * |f t k| ≤ S.N k * |f t k| :=
      mul_le_mul_of_nonneg_right (S.one_lt k).le (abs_nonneg _)
    linarith
  let Lip : ℕ → ℝ := fun k =>
    ν * (S.N k) ^ 2 * R_amp + (S.N (k - 1)) ^ α * R_amp ^ 2 + (S.N k) ^ α * R_amp ^ 2 + M_f1
  have hLip_nn : ∀ k : ℕ, 0 ≤ Lip k := fun k => by
    dsimp [Lip]
    have := (Real.rpow_pos_of_pos (S.pos (k - 1)) α).le
    have := (Real.rpow_pos_of_pos (S.pos k) α).le
    positivity
  let LipNN : ℕ → ℝ≥0 := fun k => ⟨Lip k, hLip_nn k⟩
  have hX_deriv_le : ∀ (K : ℕ) (t : ℝ), t ∈ I → ∀ k : ℕ,
      ∃ d : ℝ, HasDerivAt (fun τ => X_seq K τ k) d t ∧ |d| ≤ Lip k := by
    intro K t ht k
    by_cases hk : k ≤ K
    · have hk_mem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      refine ⟨_, hX_deriv K t ht k hk_mem, ?_⟩
      unfold obukhovPhysicalRHS
      have h1 : |-ν * (S.N k) ^ 2 * X_seq K t k| ≤ ν * (S.N k) ^ 2 * R_amp := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hν, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hX_abs K t ht k) (by positivity)
      have h2 : |(if k = 0 then 0 else (S.N (k - 1)) ^ α * X_seq K t (k - 1) * X_seq K t k)| ≤
          (S.N (k - 1)) ^ α * R_amp ^ 2 := by
        split_ifs
        · simp; exact mul_nonneg (Real.rpow_pos_of_pos (S.pos _) α).le (sq_nonneg _)
        · rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos _) α)]
          have hp : |X_seq K t (k - 1)| * |X_seq K t k| ≤ R_amp ^ 2 := by
            rw [sq]; exact mul_le_mul (hX_abs K t ht (k - 1)) (hX_abs K t ht k) (abs_nonneg _) hRamp_nn
          calc (S.N (k - 1)) ^ α * |X_seq K t (k - 1)| * |X_seq K t k|
              = (S.N (k - 1)) ^ α * (|X_seq K t (k - 1)| * |X_seq K t k|) := by ring
            _ ≤ (S.N (k - 1)) ^ α * R_amp ^ 2 :=
              mul_le_mul_of_nonneg_left hp (Real.rpow_pos_of_pos (S.pos _) α).le
      have h3 : |(if k < K then (S.N k) ^ α * (X_seq K t (k + 1)) ^ 2 else 0)| ≤
          (S.N k) ^ α * R_amp ^ 2 := by
        split_ifs
        · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos k) α), abs_pow]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (hX_abs K t ht (k + 1)) 2)
            (Real.rpow_pos_of_pos (S.pos k) α).le
        · simp; exact mul_nonneg (Real.rpow_pos_of_pos (S.pos k) α).le (sq_nonneg _)
      have h4 := hf_I_abs t ht k
      set A1 := -ν * (S.N k) ^ 2 * X_seq K t k
      set A2 := if k = 0 then 0 else (S.N (k - 1)) ^ α * X_seq K t (k - 1) * X_seq K t k
      set A3 := if k < K then (S.N k) ^ α * (X_seq K t (k + 1)) ^ 2 else 0
      have hab1 := abs_add_le (A1 + A2 - A3) (f t k)
      have hab2 := abs_sub (A1 + A2) A3
      have hab3 := abs_add_le A1 A2
      dsimp [Lip]; linarith
    · have hgt : K < k := Nat.lt_of_not_ge hk
      refine ⟨0, ?_, by simpa using hLip_nn k⟩
      have hfn : (fun τ => X_seq K τ k) = fun _ => 0 := by
        funext τ; exact hX_gt K τ k hgt
      rw [hfn]; exact hasDerivAt_const t 0
  have hcont_eval : ∀ x : I, Continuous (fun g : I →ᵇ ℝ => g x) := fun x =>
    (LipschitzWith.mk_one fun _ _ => BoundedContinuousFunction.dist_coe_le_dist x).continuous
  let A : ℕ → Set (I →ᵇ ℝ) := fun k =>
    { g : I →ᵇ ℝ | (∀ x : I, g x ∈ Set.Icc (-R_amp) R_amp) ∧ LipschitzWith (LipNN k) g }
  have hA_compact : ∀ k : ℕ, IsCompact (A k) := by
    intro k
    refine BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc (-R_amp) R_amp) isCompact_Icc (A k)
      ?_ ?_ ?_
    · have hcl1 : IsClosed { g : I →ᵇ ℝ | ∀ x : I, g x ∈ Set.Icc (-R_amp) R_amp } := by
        have heq : { g : I →ᵇ ℝ | ∀ x : I, g x ∈ Set.Icc (-R_amp) R_amp } =
            ⋂ x : I, (fun g : I →ᵇ ℝ => g x) ⁻¹' Set.Icc (-R_amp) R_amp := by
          ext g; simp
        rw [heq]; exact isClosed_iInter fun x => isClosed_Icc.preimage (hcont_eval x)
      have hcl2 : IsClosed { g : I →ᵇ ℝ | LipschitzWith (LipNN k) g } := by
        have heq : { g : I →ᵇ ℝ | LipschitzWith (LipNN k) g } =
            ⋂ (x : I) (y : I),
              { g : I →ᵇ ℝ | dist (g x) (g y) ≤ (LipNN k : ℝ) * dist x y } := by
          ext g; simp only [Set.mem_iInter]
          exact ⟨fun hg x y => hg.dist_le_mul x y, fun hg => LipschitzWith.of_dist_le_mul hg⟩
        rw [heq]
        exact isClosed_iInter fun x => isClosed_iInter fun y =>
          isClosed_le ((hcont_eval x).dist (hcont_eval y)) continuous_const
      exact hcl1.inter hcl2
    · intro g x hg; exact hg.1 x
    · intro x
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      refine ⟨ε / (Lip k + 1), div_pos hε (by linarith [hLip_nn k]), fun y hy ⟨g, hg⟩ => ?_⟩
      have hlip : dist (g x) (g y) ≤ Lip k * dist x y := hg.2.dist_le_mul x y
      rw [dist_comm y x] at hy
      have h1 : Lip k * dist x y ≤ Lip k * (ε / (Lip k + 1)) :=
        mul_le_mul_of_nonneg_left hy.le (hLip_nn k)
      have h2 : Lip k * (ε / (Lip k + 1)) < (Lip k + 1) * (ε / (Lip k + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith [hLip_nn k]))
      have h3 : (Lip k + 1) * (ε / (Lip k + 1)) = ε :=
        mul_div_cancel₀ ε (by linarith [hLip_nn k])
      exact lt_of_le_of_lt hlip (by linarith)
  have hA_cs : ∀ k : ℕ, CompactSpace (A k) := fun k => isCompact_iff_compactSpace.mp (hA_compact k)
  have hX_lip : ∀ (K k : ℕ), LipschitzOnWith (LipNN k) (fun t => X_seq K t k) I := by
    intro K k
    refine (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_deriv_le (𝕜 := ℝ)
      (fun t ht => by rcases hX_deriv_le K t ht k with ⟨d, hd, _⟩; exact hd.differentiableAt)
      (fun t ht => ?_)
    rcases hX_deriv_le K t ht k with ⟨d, hd, hd_le⟩
    rw [hd.deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
    exact hd_le
  let Φ : ℕ → ∀ k : ℕ, A k := fun K k =>
    ⟨BoundedContinuousFunction.mkOfCompact
      ⟨fun t : I => X_seq K t.1 k, (hX_lip K k).continuousOn.domRestrict⟩,
      ⟨fun t => abs_le.mp (hX_abs K t.1 t.2 k),
        LipschitzWith.of_dist_le_mul fun t₁ t₂ =>
          (hX_lip K k).dist_le_mul t₁.1 t₁.2 t₂.1 t₂.2⟩⟩
  obtain ⟨Φ_lim, φ, hφ_mono, hφ_tendsto⟩ := CompactSpace.tendsto_subseq Φ
  have hcoord_unif : ∀ k : ℕ,
      Tendsto (fun m : ℕ => ((Φ (φ m) k : A k) : I →ᵇ ℝ)) atTop (𝓝 ((Φ_lim k : A k) : I →ᵇ ℝ)) := by
    intro k
    exact continuous_subtype_val.tendsto _ |>.comp ((tendsto_pi_nhds.mp hφ_tendsto) k)
  have hpt_tendsto : ∀ (k : ℕ) (t : ℝ) (ht : t ∈ I),
      Tendsto (fun m : ℕ => X_seq (φ m) t k) atTop (𝓝 (((Φ_lim k : A k) : I →ᵇ ℝ) ⟨t, ht⟩)) := by
    intro k t ht
    exact (hcont_eval ⟨t, ht⟩).tendsto _ |>.comp (hcoord_unif k)
  let X_lim_ext : ℝ → ℕ → ℝ := fun t k =>
    ((Φ_lim k : A k) : I →ᵇ ℝ) ⟨clampIcc 0 T t, clampIcc_mem_Icc hT.le t⟩
  have hX_lim_ext_cont : ∀ k : ℕ, Continuous (fun t => X_lim_ext t k) := by
    intro k
    dsimp [X_lim_ext]
    exact ((Φ_lim k : A k) : I →ᵇ ℝ).continuous.comp
      ((continuous_clampIcc 0 T).subtype_mk _)
  let g_lim : ℝ → ℕ → ℝ := fun τ k =>
    obukhovInfinitePhysicalRHS S ν α (X_lim_ext τ) (f τ) k
  have hg_lim_cont : ∀ k : ℕ, Continuous (fun τ => g_lim τ k) := by
    intro k
    dsimp [g_lim, obukhovInfinitePhysicalRHS]
    have hc1 : Continuous (fun τ => -ν * (S.N k) ^ 2 * X_lim_ext τ k) :=
      continuous_const.mul (hX_lim_ext_cont k)
    have hc2 : Continuous (fun τ =>
        if k = 0 then (0 : ℝ) else (S.N (k - 1)) ^ α * X_lim_ext τ (k - 1) * X_lim_ext τ k) := by
      by_cases hk0 : k = 0
      · simp only [hk0, ↓reduceIte]; exact continuous_const
      · simp only [hk0, ↓reduceIte]
        exact (continuous_const.mul (hX_lim_ext_cont (k - 1))).mul (hX_lim_ext_cont k)
    have hc3 : Continuous (fun τ => (S.N k) ^ α * (X_lim_ext τ (k + 1)) ^ 2) :=
      continuous_const.mul ((hX_lim_ext_cont (k + 1)).pow 2)
    exact ((hc1.add hc2).sub hc3).add (hf_cont k)
  let X_sol : ℝ → ℕ → ℝ := fun t k => X₀ k + ∫ τ in (0 : ℝ)..t, g_lim τ k
  have h0_I : (0 : ℝ) ∈ I := ⟨le_rfl, hT.le⟩
  have hX_lim_zero : ∀ k : ℕ, X_lim_ext 0 k = X₀ k := by
    intro k
    have hpt := hpt_tendsto k 0 h0_I
    have hev : ∀ᶠ m : ℕ in atTop, X_seq (φ m) 0 k = X₀ k := by
      filter_upwards [Filter.eventually_ge_atTop k] with m hm
      exact hX0 (φ m) k (le_trans hm (hφ_mono.id_le m))
    have heq := tendsto_nhds_unique hpt (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
    dsimp [X_lim_ext]
    have htc0 : (⟨clampIcc 0 T 0, clampIcc_mem_Icc hT.le 0⟩ : I) = ⟨0, h0_I⟩ := by
      ext; exact clampIcc_eq_of_mem h0_I
    rw [htc0, heq]
  have hX_sol_eq_lim : ∀ t ∈ I, ∀ k : ℕ, X_sol t k = X_lim_ext t k := by
    intro t ht k
    have huIcc_sub : Set.uIcc 0 t ⊆ I := by
      rw [Set.uIcc_of_le ht.1]
      exact fun τ hτ => ⟨hτ.1, le_trans hτ.2 ht.2⟩
    have hint_tendsto :
        Tendsto (fun m : ℕ =>
          ∫ τ in (0 : ℝ)..t,
            obukhovPhysicalRHS S ν α (φ m) (X_seq (φ m) τ) (f τ) k)
          atTop (𝓝 (∫ τ in (0 : ℝ)..t, g_lim τ k)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let C_lip : ℝ :=
        ν * (S.N k) ^ 2 + 2 * (S.N (k - 1)) ^ α * R_amp + 2 * (S.N k) ^ α * R_amp + 1
      have hClip_pos : 0 < C_lip := by
        dsimp [C_lip]
        have := (Real.rpow_pos_of_pos (S.pos (k - 1)) α).le
        have := (Real.rpow_pos_of_pos (S.pos k) α).le
        positivity
      let δ : ℝ := ε / (C_lip * (T + 1))
      have hδ_pos : 0 < δ := div_pos hε (mul_pos hClip_pos (by linarith))
      rcases (Metric.tendsto_atTop.mp (hcoord_unif k)) δ hδ_pos with ⟨M1, hM1⟩
      rcases (Metric.tendsto_atTop.mp (hcoord_unif (k - 1))) δ hδ_pos with ⟨M2, hM2⟩
      rcases (Metric.tendsto_atTop.mp (hcoord_unif (k + 1))) δ hδ_pos with ⟨M3, hM3⟩
      refine ⟨max (k + 1) (max M1 (max M2 M3)), fun m hm => ?_⟩
      have hm_k1 : k + 1 ≤ m := le_trans (le_max_left _ _) hm
      have hm1 : M1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
      have hm2 : M2 ≤ m :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
      have hm3 : M3 ≤ m :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
      have hk_lt_φ : k < φ m := lt_of_lt_of_le (Nat.lt_succ_self k) (le_trans hm_k1 (hφ_mono.id_le m))
      have hdiff_le : ∀ τ ∈ Set.uIcc 0 t,
          ‖obukhovPhysicalRHS S ν α (φ m) (X_seq (φ m) τ) (f τ) k - g_lim τ k‖ ≤ C_lip * δ := by
        intro τ hτ
        have hτI : τ ∈ I := huIcc_sub hτ
        rw [obukhovPhysicalRHS_eq_infinite_of_lt S ν α hk_lt_φ]
        have htcτ : (⟨clampIcc 0 T τ, clampIcc_mem_Icc hT.le τ⟩ : I) = ⟨τ, hτI⟩ := by
          ext; exact clampIcc_eq_of_mem hτI
        have hdk : |X_seq (φ m) τ k - X_lim_ext τ k| ≤ δ := by
          dsimp [X_lim_ext]; rw [htcτ]
          have hd := BoundedContinuousFunction.dist_coe_le_dist (⟨τ, hτI⟩ : I)
            (f := ((Φ (φ m) k : A k) : I →ᵇ ℝ)) (g := ((Φ_lim k : A k) : I →ᵇ ℝ))
          rw [Real.dist_eq] at hd; exact le_trans hd (hM1 m hm1).le
        have hdkm : |X_seq (φ m) τ (k - 1) - X_lim_ext τ (k - 1)| ≤ δ := by
          dsimp [X_lim_ext]; rw [htcτ]
          have hd := BoundedContinuousFunction.dist_coe_le_dist (⟨τ, hτI⟩ : I)
            (f := ((Φ (φ m) (k - 1) : A (k - 1)) : I →ᵇ ℝ))
            (g := ((Φ_lim (k - 1) : A (k - 1)) : I →ᵇ ℝ))
          rw [Real.dist_eq] at hd; exact le_trans hd (hM2 m hm2).le
        have hdkp : |X_seq (φ m) τ (k + 1) - X_lim_ext τ (k + 1)| ≤ δ := by
          dsimp [X_lim_ext]; rw [htcτ]
          have hd := BoundedContinuousFunction.dist_coe_le_dist (⟨τ, hτI⟩ : I)
            (f := ((Φ (φ m) (k + 1) : A (k + 1)) : I →ᵇ ℝ))
            (g := ((Φ_lim (k + 1) : A (k + 1)) : I →ᵇ ℝ))
          rw [Real.dist_eq] at hd; exact le_trans hd (hM3 m hm3).le
        have hlim_abs : ∀ j : ℕ, |X_lim_ext τ j| ≤ R_amp := by
          intro j; dsimp [X_lim_ext]; rw [htcτ]
          exact abs_le.mpr ((Φ_lim j).2.1 ⟨τ, hτI⟩)
        rw [Real.norm_eq_abs]
        dsimp [g_lim, obukhovInfinitePhysicalRHS]
        have h1 : |(-ν * (S.N k) ^ 2 * X_seq (φ m) τ k) - (-ν * (S.N k) ^ 2 * X_lim_ext τ k)| ≤
            (ν * (S.N k) ^ 2) * δ := by
          have hrew : (-ν * (S.N k) ^ 2 * X_seq (φ m) τ k) - (-ν * (S.N k) ^ 2 * X_lim_ext τ k) =
              -(ν * (S.N k) ^ 2 * (X_seq (φ m) τ k - X_lim_ext τ k)) := by ring
          rw [hrew, abs_neg, abs_mul, abs_mul, abs_of_pos hν, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left hdk (by positivity)
        have h2 :
            |(if k = 0 then 0 else (S.N (k - 1)) ^ α * X_seq (φ m) τ (k - 1) * X_seq (φ m) τ k) -
              (if k = 0 then 0 else (S.N (k - 1)) ^ α * X_lim_ext τ (k - 1) * X_lim_ext τ k)| ≤
            (2 * (S.N (k - 1)) ^ α * R_amp) * δ := by
          split_ifs
          · simp
            exact mul_nonneg
              (mul_nonneg (mul_nonneg two_pos.le (Real.rpow_pos_of_pos (S.pos _) α).le) hRamp_nn)
              hδ_pos.le
          · have hrew :
                (S.N (k - 1)) ^ α * X_seq (φ m) τ (k - 1) * X_seq (φ m) τ k -
                  (S.N (k - 1)) ^ α * X_lim_ext τ (k - 1) * X_lim_ext τ k =
                (S.N (k - 1)) ^ α *
                  ((X_seq (φ m) τ (k - 1) - X_lim_ext τ (k - 1)) * X_seq (φ m) τ k +
                    X_lim_ext τ (k - 1) * (X_seq (φ m) τ k - X_lim_ext τ k)) := by ring
            rw [hrew, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos _) α)]
            have hinner :
                |(X_seq (φ m) τ (k - 1) - X_lim_ext τ (k - 1)) * X_seq (φ m) τ k +
                  X_lim_ext τ (k - 1) * (X_seq (φ m) τ k - X_lim_ext τ k)| ≤
                (2 * R_amp) * δ := by
              refine le_trans (abs_add_le _ _) ?_
              rw [abs_mul (X_seq (φ m) τ (k - 1) - X_lim_ext τ (k - 1)),
                abs_mul (X_lim_ext τ (k - 1))]
              have ha := mul_le_mul hdkm (hX_abs (φ m) τ hτI k) (abs_nonneg _) hδ_pos.le
              have hb' := mul_le_mul (hlim_abs (k - 1)) hdk (abs_nonneg _) hRamp_nn
              linarith
            calc (S.N (k - 1)) ^ α *
                    |(X_seq (φ m) τ (k - 1) - X_lim_ext τ (k - 1)) * X_seq (φ m) τ k +
                      X_lim_ext τ (k - 1) * (X_seq (φ m) τ k - X_lim_ext τ k)|
                ≤ (S.N (k - 1)) ^ α * ((2 * R_amp) * δ) :=
                  mul_le_mul_of_nonneg_left hinner (Real.rpow_pos_of_pos (S.pos _) α).le
              _ = (2 * (S.N (k - 1)) ^ α * R_amp) * δ := by ring
        have h3 : |(S.N k) ^ α * (X_seq (φ m) τ (k + 1)) ^ 2 -
            (S.N k) ^ α * (X_lim_ext τ (k + 1)) ^ 2| ≤ (2 * (S.N k) ^ α * R_amp) * δ := by
          have hrew : (S.N k) ^ α * (X_seq (φ m) τ (k + 1)) ^ 2 -
              (S.N k) ^ α * (X_lim_ext τ (k + 1)) ^ 2 =
              (S.N k) ^ α * (X_seq (φ m) τ (k + 1) + X_lim_ext τ (k + 1)) *
                (X_seq (φ m) τ (k + 1) - X_lim_ext τ (k + 1)) := by ring
          rw [hrew, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos k) α)]
          have hs : |X_seq (φ m) τ (k + 1) + X_lim_ext τ (k + 1)| ≤ 2 * R_amp := by
            refine le_trans (abs_add_le _ _) ?_
            linarith [hX_abs (φ m) τ hτI (k + 1), hlim_abs (k + 1)]
          have hc : (S.N k) ^ α * |X_seq (φ m) τ (k + 1) + X_lim_ext τ (k + 1)| ≤
              2 * (S.N k) ^ α * R_amp := by
            calc (S.N k) ^ α * |X_seq (φ m) τ (k + 1) + X_lim_ext τ (k + 1)|
                ≤ (S.N k) ^ α * (2 * R_amp) :=
                  mul_le_mul_of_nonneg_left hs (Real.rpow_pos_of_pos (S.pos k) α).le
              _ = 2 * (S.N k) ^ α * R_amp := by ring
          exact mul_le_mul hc hdkp (abs_nonneg _)
            (mul_nonneg (mul_nonneg two_pos.le (Real.rpow_pos_of_pos (S.pos k) α).le) hRamp_nn)
        set A1 := -ν * (S.N k) ^ 2 * X_seq (φ m) τ k
        set A2 := if k = 0 then 0 else (S.N (k - 1)) ^ α * X_seq (φ m) τ (k - 1) * X_seq (φ m) τ k
        set A3 := (S.N k) ^ α * (X_seq (φ m) τ (k + 1)) ^ 2
        set B1 := -ν * (S.N k) ^ 2 * X_lim_ext τ k
        set B2 := if k = 0 then 0 else (S.N (k - 1)) ^ α * X_lim_ext τ (k - 1) * X_lim_ext τ k
        set B3 := (S.N k) ^ α * (X_lim_ext τ (k + 1)) ^ 2
        have hrew : (A1 + A2 - A3 + f τ k) - (B1 + B2 - B3 + f τ k) =
            (A1 - B1) + (A2 - B2) - (A3 - B3) := by ring
        rw [hrew]
        have hab12 := abs_add_le (A1 - B1) (A2 - B2)
        have hab123 := abs_sub (A1 - B1 + (A2 - B2)) (A3 - B3)
        dsimp [C_lip]; linarith
      have hint1 : IntervalIntegrable
          (fun τ => obukhovPhysicalRHS S ν α (φ m) (X_seq (φ m) τ) (f τ) k) volume 0 t := by
        refine ContinuousOn.intervalIntegrable (ContinuousOn.mono ?_ huIcc_sub)
        unfold obukhovPhysicalRHS
        have hcx : ∀ j : ℕ, ContinuousOn (fun τ => X_seq (φ m) τ j) I :=
          fun j => (hX_lip (φ m) j).continuousOn
        have hc1 : ContinuousOn (fun τ => -ν * (S.N k) ^ 2 * X_seq (φ m) τ k) I :=
          continuousOn_const.mul (hcx k)
        have hc2 : ContinuousOn (fun τ =>
            if k = 0 then (0 : ℝ)
            else (S.N (k - 1)) ^ α * X_seq (φ m) τ (k - 1) * X_seq (φ m) τ k) I := by
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceIte]; exact continuousOn_const
          · simp only [hk0, ↓reduceIte]
            exact (continuousOn_const.mul (hcx (k - 1))).mul (hcx k)
        have hc3 : ContinuousOn (fun τ =>
            if k < φ m then (S.N k) ^ α * (X_seq (φ m) τ (k + 1)) ^ 2 else 0) I := by
          by_cases hkK : k < φ m
          · simp only [hkK, ↓reduceIte]; exact continuousOn_const.mul ((hcx (k + 1)).pow 2)
          · simp only [hkK, ↓reduceIte]; exact continuousOn_const
        exact ((hc1.add hc2).sub hc3).add (hf_cont k).continuousOn
      have hint2 : IntervalIntegrable (fun τ => g_lim τ k) volume 0 t :=
        (hg_lim_cont k).intervalIntegrable 0 t
      rw [dist_eq_norm, ← intervalIntegral.integral_sub hint1 hint2]
      have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const (C := C_lip * δ)
        (f := fun τ => obukhovPhysicalRHS S ν α (φ m) (X_seq (φ m) τ) (f τ) k - g_lim τ k)
        (a := 0) (b := t) (fun τ hτ => hdiff_le τ (Set.uIoc_subset_uIcc hτ))
      have habs_t : |t - 0| ≤ T := by
        rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
      have h1 : C_lip * δ * |t - 0| ≤ C_lip * δ * T :=
        mul_le_mul_of_nonneg_left habs_t (by positivity)
      have h2 : C_lip * δ * T < C_lip * δ * (T + 1) :=
        mul_lt_mul_of_pos_left (by linarith) (mul_pos hClip_pos hδ_pos)
      have h3 : C_lip * δ * (T + 1) = ε := by
        dsimp [δ]; field_simp [hClip_pos.ne', (by linarith : T + 1 ≠ 0)]
      exact lt_of_le_of_lt hnorm_int (by linarith)
    have hftc_ev : ∀ᶠ m : ℕ in atTop,
        X₀ k + ∫ τ in (0 : ℝ)..t,
          obukhovPhysicalRHS S ν α (φ m) (X_seq (φ m) τ) (f τ) k =
        X_seq (φ m) t k := by
      filter_upwards [Filter.eventually_ge_atTop k] with m hm
      have hk_le : k ≤ φ m := le_trans hm (hφ_mono.id_le m)
      have hk_mem : k ∈ Finset.range (φ m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)
      have hint : IntervalIntegrable
          (fun τ => obukhovPhysicalRHS S ν α (φ m) (X_seq (φ m) τ) (f τ) k) volume 0 t := by
        refine ContinuousOn.intervalIntegrable (ContinuousOn.mono ?_ huIcc_sub)
        unfold obukhovPhysicalRHS
        have hcx : ∀ j : ℕ, ContinuousOn (fun τ => X_seq (φ m) τ j) I :=
          fun j => (hX_lip (φ m) j).continuousOn
        have hc1 : ContinuousOn (fun τ => -ν * (S.N k) ^ 2 * X_seq (φ m) τ k) I :=
          continuousOn_const.mul (hcx k)
        have hc2 : ContinuousOn (fun τ =>
            if k = 0 then (0 : ℝ)
            else (S.N (k - 1)) ^ α * X_seq (φ m) τ (k - 1) * X_seq (φ m) τ k) I := by
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceIte]; exact continuousOn_const
          · simp only [hk0, ↓reduceIte]
            exact (continuousOn_const.mul (hcx (k - 1))).mul (hcx k)
        have hc3 : ContinuousOn (fun τ =>
            if k < φ m then (S.N k) ^ α * (X_seq (φ m) τ (k + 1)) ^ 2 else 0) I := by
          by_cases hkK : k < φ m
          · simp only [hkK, ↓reduceIte]; exact continuousOn_const.mul ((hcx (k + 1)).pow 2)
          · simp only [hkK, ↓reduceIte]; exact continuousOn_const
        exact ((hc1.add hc2).sub hc3).add (hf_cont k).continuousOn
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun τ => X_seq (φ m) τ k)
        (f' := fun τ => obukhovPhysicalRHS S ν α (φ m) (X_seq (φ m) τ) (f τ) k)
        (a := 0) (b := t)
        (fun τ hτ => hX_deriv (φ m) τ (huIcc_sub hτ) k hk_mem) hint
      rw [hftc, hX0 (φ m) k hk_le]; ring
    have hlhs : Tendsto (fun m : ℕ => X_seq (φ m) t k) atTop (𝓝 (X_sol t k)) :=
      (tendsto_const_nhds.add hint_tendsto).congr' hftc_ev
    have hrhs : Tendsto (fun m : ℕ => X_seq (φ m) t k) atTop (𝓝 (X_lim_ext t k)) := by
      have htc : (⟨clampIcc 0 T t, clampIcc_mem_Icc hT.le t⟩ : I) = ⟨t, ht⟩ := by
        ext; exact clampIcc_eq_of_mem ht
      dsimp [X_lim_ext]; rw [htc]; exact hpt_tendsto k t ht
    exact tendsto_nhds_unique hlhs hrhs
  -- Pass uniform Besov and kinetic-energy bounds to X_sol on I = [0, T]
  have hX_sol_besov : ∀ σ > (0 : ℝ), ∃ B_σ ≥ (0 : ℝ),
      ∀ t ∈ I, ∀ k : ℕ, shellBesovTerm S σ (X_sol t) k ≤ B_σ := by
    intro σ hσ
    obtain ⟨B_σ, hB_nn, hB⟩ := hUnif_besov σ hσ
    refine ⟨B_σ, hB_nn, fun t ht k => ?_⟩
    have hterm_eq : shellBesovTerm S σ (X_sol t) k = shellBesovTerm S σ (X_lim_ext t) k := by
      unfold shellBesovTerm; rw [hX_sol_eq_lim t ht k]
    rw [hterm_eq]
    have htc : (⟨clampIcc 0 T t, clampIcc_mem_Icc hT.le t⟩ : I) = ⟨t, ht⟩ := by
      ext; exact clampIcc_eq_of_mem ht
    have hpt : Tendsto (fun m : ℕ => shellBesovTerm S σ (X_seq (φ m) t) k) atTop
        (𝓝 (shellBesovTerm S σ (X_lim_ext t) k)) := by
      unfold shellBesovTerm
      dsimp [X_lim_ext]; rw [htc]
      exact (continuous_const.mul continuous_abs).tendsto _ |>.comp (hpt_tendsto k t ht)
    exact le_of_tendsto hpt (Filter.Eventually.of_forall fun m => hB (φ m) t ht k)
  have hX_sol_en : ∀ t ∈ I, HasInfiniteShellEnergyBound E_max (X_sol t) := by
    intro t ht K_fix
    have htc : (⟨clampIcc 0 T t, clampIcc_mem_Icc hT.le t⟩ : I) = ⟨t, ht⟩ := by
      ext; exact clampIcc_eq_of_mem ht
    have hsum_tendsto : Tendsto (fun m : ℕ => shellEnergy K_fix (X_seq (φ m) t)) atTop
        (𝓝 (shellEnergy K_fix (X_sol t))) := by
      unfold shellEnergy
      refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ => ?_)
      rw [hX_sol_eq_lim t ht j]
      dsimp [X_lim_ext]; rw [htc]
      exact (continuous_pow 2).tendsto _ |>.comp (hpt_tendsto j t ht)
    have hev : ∀ᶠ m : ℕ in atTop, shellEnergy K_fix (X_seq (φ m) t) ≤ E_max := by
      filter_upwards [Filter.eventually_ge_atTop K_fix] with m hm
      have hle_φ : K_fix ≤ φ m := le_trans hm (hφ_mono.id_le m)
      have hsub : shellEnergy K_fix (X_seq (φ m) t) ≤ shellEnergy (φ m) (X_seq (φ m) t) := by
        unfold shellEnergy
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_succ hle_φ)) (fun _ _ _ => sq_nonneg _)
      exact le_trans hsub (hX_en (φ m) t ht)
    exact le_of_tendsto hsum_tendsto hev
  refine ⟨X_sol, ?_, ?_, ?_, ?_, hX_sol_besov, ?_, ?_⟩
  · intro k; dsimp [X_sol]; rw [intervalIntegral.integral_same, add_zero]
  · intro t ht_neg k
    dsimp [X_sol]; congr 1
    refine intervalIntegral.integral_congr fun τ hτ => ?_
    rw [Set.uIcc_of_ge ht_neg] at hτ
    have hX_eq : X_lim_ext τ = X₀ := by
      funext j
      have htc : clampIcc 0 T τ = 0 := clampIcc_eq_left_of_le hT.le hτ.2
      have hsub_eq : (⟨clampIcc 0 T τ, clampIcc_mem_Icc hT.le τ⟩ : I) = ⟨0, h0_I⟩ := by
        ext; exact htc
      have hsub_0 : (⟨clampIcc 0 T 0, clampIcc_mem_Icc hT.le 0⟩ : I) = ⟨0, h0_I⟩ := by
        ext; exact clampIcc_eq_of_mem h0_I
      have hz := hX_lim_zero j
      dsimp [X_lim_ext] at hz ⊢
      rw [hsub_eq, ← hsub_0, hz]
    dsimp [g_lim]; rw [hX_eq]
  · intro k
    dsimp [X_sol]
    have hc := hg_lim_cont k
    exact continuous_iff_continuousAt.mpr fun t =>
      ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
        (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt).const_add (X₀ k)).continuousAt
  · intro t ht k
    have hc := hg_lim_cont k
    have hd := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt).const_add (X₀ k)
    have hg_eq : g_lim t k = obukhovInfinitePhysicalRHS S ν α (X_sol t) (f t) k := by
      dsimp [g_lim]; unfold obukhovInfinitePhysicalRHS
      rw [hX_sol_eq_lim t ht k, hX_sol_eq_lim t ht (k - 1), hX_sol_eq_lim t ht (k + 1)]
    change HasDerivAt (fun τ => X_sol τ k) _ t
    rwa [← hg_eq]
  · intro t ht s hs
    obtain ⟨B_s, hBs_nn, hBs⟩ := hX_sol_besov s hs
    exact ⟨B_s, hBs_nn, hBs t ht⟩
  · refine ⟨E_max, hEmax_ge, fun _ _ _ _ => trivial, hX_sol_en, fun hzero t ht => ?_⟩
    have hFen_zero : F_en = 0 := by dsimp [F_en]; exact if_pos hzero
    have hEmax_eq : E_max = E₀ := by dsimp [E_max]; rw [hFen_zero, mul_zero, add_zero]
    rw [← hEmax_eq]; exact hX_sol_en t ht

/-- **Finite-Cutoff Grönwall Uniqueness of `K = ∞` Solutions in `L^∞([0, T]; 𝒞^{α + 1})`**:
any two `C¹` solutions `X, Y` of the full infinite-shell physical Obukhov ODE on `[0, T]` with the
same initial data `X 0 = Y 0` and uniform `𝒞^{α + 1}` bounds on `[0, T]` coincide everywhere on
`[0, T] × ℕ` (valid for all `ν ≥ 0, α ≥ 0` and arbitrary forcing `f`). -/
theorem doubleExp_infinite_shell_uniqueness_on_Icc
    {N₀ b ν α B T : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (hν : 0 ≤ ν) (hα : 0 ≤ α)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (X Y f : ℝ → ℕ → ℝ)
    (hinit : ∀ k : ℕ, X 0 k = Y 0 k)
    (hX_ode : ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
      HasDerivAt (fun τ => X τ k)
        (obukhovInfinitePhysicalRHS (doubleExpScale N₀ b hN₀ hb) ν α (X t) (f t) k) t)
    (hY_ode : ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
      HasDerivAt (fun τ => Y τ k)
        (obukhovInfinitePhysicalRHS (doubleExpScale N₀ b hN₀ hb) ν α (Y t) (f t) k) t)
    (hXY_besov : ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
      shellBesovTerm (doubleExpScale N₀ b hN₀ hb) (α + 1) (X t) k ≤ B ∧
      shellBesovTerm (doubleExpScale N₀ b hN₀ hb) (α + 1) (Y t) k ≤ B) :
    ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, X t k = Y t k := by
  let S := doubleExpScale N₀ b hN₀ hb
  let D : ℝ → ℕ → ℝ := fun t k => X t k - Y t k
  have hXY_α : ∀ t ∈ Set.Icc 0 T, ∀ j : ℕ,
      (S.N j) ^ α * |X t j| ≤ B ∧ (S.N j) ^ α * |Y t j| ≤ B ∧ |D t j| ≤ 2 * B / S.N j := by
    intro t ht j
    have hNj_pos : 0 < S.N j := S.pos j
    have hNj_ge1 : 1 ≤ S.N j := (S.one_lt j).le
    have hα_ge1 : 1 ≤ (S.N j) ^ α := Real.one_le_rpow hNj_ge1 hα
    have hpow_split : (S.N j) ^ (α + 1) = (S.N j) ^ α * S.N j :=
      Real.rpow_add_one hNj_pos.ne' α
    rcases hXY_besov t ht j with ⟨hXb, hYb⟩
    unfold shellBesovTerm at hXb hYb
    rw [hpow_split] at hXb hYb
    have hX1 : (S.N j) ^ α * |X t j| ≤ B := by
      have hm : ((S.N j) ^ α * |X t j|) * 1 ≤ (S.N j) ^ α * S.N j * |X t j| := by
        calc ((S.N j) ^ α * |X t j|) * 1
            ≤ ((S.N j) ^ α * |X t j|) * S.N j :=
              mul_le_mul_of_nonneg_left hNj_ge1
                (mul_nonneg (Real.rpow_pos_of_pos hNj_pos α).le (abs_nonneg _))
          _ = (S.N j) ^ α * S.N j * |X t j| := by ring
      linarith
    have hY1 : (S.N j) ^ α * |Y t j| ≤ B := by
      have hm : ((S.N j) ^ α * |Y t j|) * 1 ≤ (S.N j) ^ α * S.N j * |Y t j| := by
        calc ((S.N j) ^ α * |Y t j|) * 1
            ≤ ((S.N j) ^ α * |Y t j|) * S.N j :=
              mul_le_mul_of_nonneg_left hNj_ge1
                (mul_nonneg (Real.rpow_pos_of_pos hNj_pos α).le (abs_nonneg _))
          _ = (S.N j) ^ α * S.N j * |Y t j| := by ring
      linarith
    have hD1 : |D t j| ≤ 2 * B / S.N j := by
      rw [le_div_iff₀ hNj_pos]
      have habs : |X t j - Y t j| * S.N j ≤ |X t j| * S.N j + |Y t j| * S.N j := by
        have := mul_le_mul_of_nonneg_right (abs_sub (X t j) (Y t j)) hNj_pos.le
        linarith
      have hxN : |X t j| * S.N j ≤ (S.N j) ^ α * S.N j * |X t j| := by
        calc |X t j| * S.N j = 1 * (S.N j * |X t j|) := by ring
          _ ≤ (S.N j) ^ α * (S.N j * |X t j|) :=
            mul_le_mul_of_nonneg_right hα_ge1 (mul_nonneg hNj_pos.le (abs_nonneg _))
          _ = (S.N j) ^ α * S.N j * |X t j| := by ring
      have hyN : |Y t j| * S.N j ≤ (S.N j) ^ α * S.N j * |Y t j| := by
        calc |Y t j| * S.N j = 1 * (S.N j * |Y t j|) := by ring
          _ ≤ (S.N j) ^ α * (S.N j * |Y t j|) :=
            mul_le_mul_of_nonneg_right hα_ge1 (mul_nonneg hNj_pos.le (abs_nonneg _))
          _ = (S.N j) ^ α * S.N j * |Y t j| := by ring
      dsimp [D]; linarith
    exact ⟨hX1, hY1, hD1⟩
  -- Truncated difference sum bound for arbitrary cutoff K : ℕ
  have htrunc_bound : ∀ (K : ℕ), ∀ t ∈ Set.Icc 0 T,
      ∑ k ∈ Finset.range (K + 1), (D t k) ^ 2 ≤
        Real.exp (8 * B * T) * ((8 * B ^ 3 * T) / (S.N (K + 1)) ^ 2) := by
    intro K
    let err_K : ℝ := (8 * B ^ 3) / (S.N (K + 1)) ^ 2
    have herr_nn : 0 ≤ err_K := div_nonneg (by positivity) (sq_nonneg _)
    let W : ℝ → ℝ := fun t =>
      Real.exp (-(8 * B) * t) * (∑ k ∈ Finset.range (K + 1), (D t k) ^ 2) - err_K * t
    have hW_deriv : ∀ t ∈ Set.Icc 0 T, ∃ d : ℝ, HasDerivAt W d t ∧ d ≤ 0 := by
      intro t ht
      have hexp_d : HasDerivAt (fun τ => Real.exp (-(8 * B) * τ))
          (Real.exp (-(8 * B) * t) * (-(8 * B))) t :=
        ((hasDerivAt_id t).const_mul (-(8 * B))).exp |> fun h => by simpa using h
      let rhs_diff : ℕ → ℝ := fun k =>
        obukhovInfinitePhysicalRHS S ν α (X t) (f t) k -
          obukhovInfinitePhysicalRHS S ν α (Y t) (f t) k
      have hterm_d : ∀ k ∈ Finset.range (K + 1),
          HasDerivAt (fun τ => (D τ k) ^ 2) (2 * D t k * rhs_diff k) t := by
        intro k _
        have hdD : HasDerivAt (fun τ => D τ k) (rhs_diff k) t :=
          (hX_ode t ht k).sub (hY_ode t ht k)
        convert hdD.pow 2 using 1; ring
      have hsum_d : HasDerivAt (fun τ => ∑ k ∈ Finset.range (K + 1), (D τ k) ^ 2)
          (∑ k ∈ Finset.range (K + 1), 2 * D t k * rhs_diff k) t :=
        (HasDerivAt.sum hterm_d).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun τ => by simp)
      have hlin_d : HasDerivAt (fun τ => err_K * τ) err_K t := by
        simpa using (hasDerivAt_id t).const_mul err_K
      refine ⟨_, (hexp_d.mul hsum_d).sub hlin_d, ?_⟩
      -- Pointwise bound on 2 * D t k * rhs_diff k
      have hpt : ∀ k ∈ Finset.range (K + 1),
          2 * D t k * rhs_diff k ≤
            5 * B * (D t k) ^ 2 +
              B * (if k = 0 then 0 else (D t (k - 1)) ^ 2) +
              2 * B * (D t (k + 1)) ^ 2 := by
        intro k _
        dsimp [rhs_diff, obukhovInfinitePhysicalRHS]
        have hdiss : -2 * ν * (S.N k) ^ 2 * (D t k) ^ 2 ≤ 0 := by
          have : 0 ≤ 2 * ν * (S.N k) ^ 2 * (D t k) ^ 2 := by positivity
          linarith
        -- Bound high-high-low difference: -2 D_k N_k^α (X_{k+1}² - Y_{k+1}²) ≤ 2 B (D_k² + D_{k+1}²)
        have hhhl :
            -2 * D t k * ((S.N k) ^ α * (X t (k + 1)) ^ 2 - (S.N k) ^ α * (Y t (k + 1)) ^ 2) ≤
            2 * B * (D t k) ^ 2 + 2 * B * (D t (k + 1)) ^ 2 := by
          have hrew :
              -2 * D t k * ((S.N k) ^ α * (X t (k + 1)) ^ 2 - (S.N k) ^ α * (Y t (k + 1)) ^ 2) =
              -((S.N k) ^ α * (X t (k + 1) + Y t (k + 1))) * (2 * D t k * D t (k + 1)) := by
            dsimp [D]; ring
          rw [hrew]
          have hNk_le : (S.N k) ^ α ≤ (S.N (k + 1)) ^ α :=
            Real.rpow_le_rpow (S.pos k).le (S.le_succ k) hα
          rcases hXY_α t ht (k + 1) with ⟨hXkp, hYkp, _⟩
          have hcoef : |(S.N k) ^ α * (X t (k + 1) + Y t (k + 1))| ≤ 2 * B := by
            rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos k) α)]
            calc (S.N k) ^ α * |X t (k + 1) + Y t (k + 1)|
                ≤ (S.N (k + 1)) ^ α * (|X t (k + 1)| + |Y t (k + 1)|) :=
                  mul_le_mul hNk_le (abs_add_le _ _) (abs_nonneg _)
                    (Real.rpow_pos_of_pos (S.pos (k + 1)) α).le
              _ ≤ 2 * B := by linarith
          have hab : |2 * D t k * D t (k + 1)| ≤ (D t k) ^ 2 + (D t (k + 1)) ^ 2 := by
            have h1 : 2 * |D t k| * |D t (k + 1)| ≤ (D t k) ^ 2 + (D t (k + 1)) ^ 2 := by
              have hsq := sq_nonneg (|D t k| - |D t (k + 1)|)
              nlinarith [sq_abs (D t k), sq_abs (D t (k + 1))]
            have h2 : |2 * D t k * D t (k + 1)| = 2 * |D t k| * |D t (k + 1)| := by
              rw [abs_mul, abs_mul, abs_of_pos two_pos]
            linarith
          have hle_abs := le_abs_self (-((S.N k) ^ α * (X t (k + 1) + Y t (k + 1))) *
            (2 * D t k * D t (k + 1)))
          rw [abs_mul, abs_neg] at hle_abs
          have hm := mul_le_mul hcoef hab (abs_nonneg _) (by positivity)
          linarith
        by_cases hk0 : k = 0
        · simp only [hk0, ↓reduceIte]
          have hexp :
              2 * D t 0 *
                ((-ν * (S.N 0) ^ 2 * X t 0 + 0 - (S.N 0) ^ α * (X t 1) ^ 2 + f t 0) -
                 (-ν * (S.N 0) ^ 2 * Y t 0 + 0 - (S.N 0) ^ α * (Y t 1) ^ 2 + f t 0)) =
              -2 * ν * (S.N 0) ^ 2 * (D t 0) ^ 2 +
                (-2 * D t 0 * ((S.N 0) ^ α * (X t 1) ^ 2 - (S.N 0) ^ α * (Y t 1) ^ 2)) := by
            dsimp [D]; ring
          rw [hexp]
          have hd0 : -2 * ν * (S.N 0) ^ 2 * (D t 0) ^ 2 ≤ 0 := by simpa [hk0] using hdiss
          have hh0 : -2 * D t 0 * ((S.N 0) ^ α * (X t 1) ^ 2 - (S.N 0) ^ α * (Y t 1) ^ 2) ≤
              2 * B * (D t 0) ^ 2 + 2 * B * (D t 1) ^ 2 := by simpa [hk0] using hhhl
          have h3B : 0 ≤ 3 * B * (D t 0) ^ 2 := by positivity
          linarith
        · simp only [hk0, ↓reduceIte]
          have hfwd :
              2 * D t k *
                ((S.N (k - 1)) ^ α * X t (k - 1) * X t k -
                  (S.N (k - 1)) ^ α * Y t (k - 1) * Y t k) ≤
              3 * B * (D t k) ^ 2 + B * (D t (k - 1)) ^ 2 := by
            have hrew :
                2 * D t k *
                  ((S.N (k - 1)) ^ α * X t (k - 1) * X t k -
                    (S.N (k - 1)) ^ α * Y t (k - 1) * Y t k) =
                2 * ((S.N (k - 1)) ^ α * X t (k - 1)) * (D t k) ^ 2 +
                  ((S.N (k - 1)) ^ α * Y t k) * (2 * D t (k - 1) * D t k) := by
              dsimp [D]; ring
            rw [hrew]
            rcases hXY_α t ht (k - 1) with ⟨hXkm, _, _⟩
            rcases hXY_α t ht k with ⟨_, hYk, _⟩
            have h1 : 2 * ((S.N (k - 1)) ^ α * X t (k - 1)) * (D t k) ^ 2 ≤
                2 * B * (D t k) ^ 2 := by
              have hc : (S.N (k - 1)) ^ α * X t (k - 1) ≤ B := by
                calc (S.N (k - 1)) ^ α * X t (k - 1)
                    ≤ (S.N (k - 1)) ^ α * |X t (k - 1)| :=
                      mul_le_mul_of_nonneg_left (le_abs_self _)
                        (Real.rpow_pos_of_pos (S.pos _) α).le
                  _ ≤ B := hXkm
              nlinarith [sq_nonneg (D t k)]
            have hkm_le_k : (S.N (k - 1)) ^ α ≤ (S.N k) ^ α := by
              have hsub : k - 1 < k := by omega
              exact Real.rpow_le_rpow (S.pos _).le (S.strictMono hsub).le hα
            have hYcoef : |(S.N (k - 1)) ^ α * Y t k| ≤ B := by
              rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos _) α)]
              exact le_trans (mul_le_mul_of_nonneg_right hkm_le_k (abs_nonneg _)) hYk
            have hab : |2 * D t (k - 1) * D t k| ≤ (D t (k - 1)) ^ 2 + (D t k) ^ 2 := by
              have hsq := sq_nonneg (|D t (k - 1)| - |D t k|)
              have h2 : |2 * D t (k - 1) * D t k| = 2 * |D t (k - 1)| * |D t k| := by
                rw [abs_mul, abs_mul, abs_of_pos two_pos]
              nlinarith [sq_abs (D t (k - 1)), sq_abs (D t k)]
            have hle_abs := le_abs_self (((S.N (k - 1)) ^ α * Y t k) * (2 * D t (k - 1) * D t k))
            rw [abs_mul] at hle_abs
            have hm := mul_le_mul hYcoef hab (abs_nonneg _) hB
            linarith
          have hexp :
              2 * D t k *
                ((-ν * (S.N k) ^ 2 * X t k + (S.N (k - 1)) ^ α * X t (k - 1) * X t k -
                    (S.N k) ^ α * (X t (k + 1)) ^ 2 + f t k) -
                 (-ν * (S.N k) ^ 2 * Y t k + (S.N (k - 1)) ^ α * Y t (k - 1) * Y t k -
                    (S.N k) ^ α * (Y t (k + 1)) ^ 2 + f t k)) =
              -2 * ν * (S.N k) ^ 2 * (D t k) ^ 2 +
                2 * D t k *
                  ((S.N (k - 1)) ^ α * X t (k - 1) * X t k -
                    (S.N (k - 1)) ^ α * Y t (k - 1) * Y t k) +
                (-2 * D t k *
                  ((S.N k) ^ α * (X t (k + 1)) ^ 2 - (S.N k) ^ α * (Y t (k + 1)) ^ 2)) := by
            dsimp [D]; ring
          rw [hexp]
          linarith
      -- Sum hpt over k ∈ Finset.range (K + 1)
      have hsum_pt := Finset.sum_le_sum hpt
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum] at hsum_pt
      have hshift_prev :
          ∑ k ∈ Finset.range (K + 1), (if k = 0 then (0 : ℝ) else (D t (k - 1)) ^ 2) ≤
            ∑ k ∈ Finset.range (K + 1), (D t k) ^ 2 := by
        rw [Finset.sum_range_succ']
        simp only [↓reduceIte, add_zero, Nat.add_sub_cancel]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.le_succ K)) (fun _ _ _ => sq_nonneg _)
      have hshift_next :
          ∑ k ∈ Finset.range (K + 1), (D t (k + 1)) ^ 2 ≤
            (∑ k ∈ Finset.range (K + 1), (D t k) ^ 2) + (D t (K + 1)) ^ 2 := by
        have h1 : ∑ k ∈ Finset.range (K + 1), (D t (k + 1)) ^ 2 =
            (∑ k ∈ Finset.range K, (D t (k + 1)) ^ 2) + (D t (K + 1)) ^ 2 :=
          Finset.sum_range_succ (fun k => (D t (k + 1)) ^ 2) K
        have h2 : (D t 0) ^ 2 + ∑ k ∈ Finset.range K, (D t (k + 1)) ^ 2 =
            ∑ k ∈ Finset.range (K + 1), (D t k) ^ 2 := by
          rw [Finset.sum_range_succ', add_comm]
        linarith [sq_nonneg (D t 0)]
      have hbdy : 2 * B * (D t (K + 1)) ^ 2 ≤ err_K := by
        rcases hXY_α t ht (K + 1) with ⟨_, _, hDK1⟩
        have hsq : (D t (K + 1)) ^ 2 ≤ (2 * B / S.N (K + 1)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hDK1 2
        have hm := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * B)
        have hrew : 2 * B * (2 * B / S.N (K + 1)) ^ 2 = err_K := by
          dsimp [err_K]; rw [div_pow]; ring
        linarith
      have hrate_total :
          ∑ k ∈ Finset.range (K + 1), 2 * D t k * rhs_diff k ≤
            8 * B * (∑ k ∈ Finset.range (K + 1), (D t k) ^ 2) + err_K := by
        nlinarith
      have hexp_pos : 0 < Real.exp (-(8 * B) * t) := Real.exp_pos _
      have hexp_le1 : Real.exp (-(8 * B) * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [ht.1]
      have hmul := mul_le_mul_of_nonneg_left hrate_total hexp_pos.le
      have herr_exp : Real.exp (-(8 * B) * t) * err_K ≤ err_K := by nlinarith
      linarith
    have hanti : AntitoneOn W (Set.Icc 0 T) := by
      have hcont : ContinuousOn W (Set.Icc 0 T) := by
        intro t ht; rcases hW_deriv t ht with ⟨d, hd, _⟩; exact hd.continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ W (interior (Set.Icc 0 T)) := by
        intro t ht; rcases hW_deriv t (interior_subset ht) with ⟨d, hd, _⟩
        exact hd.differentiableAt.differentiableWithinAt
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff ?_
      intro t ht; rcases hW_deriv t (interior_subset ht) with ⟨d, hd, hd_le⟩
      rw [hd.deriv]; exact hd_le
    intro t ht
    have hW_le : W t ≤ W 0 := hanti ⟨le_rfl, hT⟩ ht ht.1
    have hW0 : W 0 = 0 := by
      dsimp [W, D]
      have hs0 : ∑ k ∈ Finset.range (K + 1), (X 0 k - Y 0 k) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hinit k, sub_self, zero_pow (by decide)]
      rw [hs0]; ring
    rw [hW0] at hW_le
    have h1 : Real.exp (-(8 * B) * t) * (∑ k ∈ Finset.range (K + 1), (D t k) ^ 2) ≤ err_K * T := by
      have hert : err_K * t ≤ err_K * T := mul_le_mul_of_nonneg_left ht.2 herr_nn
      dsimp [W] at hW_le; linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (8 * B * t)).le
    have hcancel : Real.exp (8 * B * t) *
        (Real.exp (-(8 * B) * t) * (∑ k ∈ Finset.range (K + 1), (D t k) ^ 2)) =
        ∑ k ∈ Finset.range (K + 1), (D t k) ^ 2 := by
      rw [← mul_assoc, ← Real.exp_add]
      have : 8 * B * t + -(8 * B) * t = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    rw [hcancel] at hmul
    have hexp_mono : Real.exp (8 * B * t) ≤ Real.exp (8 * B * T) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2])
    have h2 := le_trans hmul (mul_le_mul_of_nonneg_right hexp_mono (mul_nonneg herr_nn hT))
    have hrew : err_K * T = (8 * B ^ 3 * T) / (S.N (K + 1)) ^ 2 := by dsimp [err_K]; ring
    rwa [hrew] at h2
  -- Send K → ∞ using exists_doubleExpScale_rpow_ge to conclude D t k₀ = 0
  intro t ht k₀
  by_contra hne
  have hpos : 0 < (D t k₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  let num : ℝ := Real.exp (8 * B * T) * (8 * B ^ 3 * T)
  let C_target : ℝ := num / ((D t k₀) ^ 2 / 2) + 1
  obtain ⟨M, hM⟩ := exists_doubleExpScale_rpow_ge hN₀ hb two_pos C_target
  let K : ℕ := max k₀ M
  have hk₀_le : k₀ ≤ K := le_max_left _ _
  have hsingle : (D t k₀) ^ 2 ≤ ∑ k ∈ Finset.range (K + 1), (D t k) ^ 2 :=
    Finset.single_le_sum (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀_le))
  have htr := le_trans hsingle (htrunc_bound K t ht)
  have hNK1_ge : C_target ≤ (S.N (K + 1)) ^ 2 := by
    have hr := hM (K + 1) (le_trans (le_max_right _ _) (Nat.le_succ _))
    rwa [Real.rpow_two] at hr
  have hNK1_pos : 0 < (S.N (K + 1)) ^ 2 := pow_pos (S.pos _) 2
  have hnum_nn : 0 ≤ num := by dsimp [num]; positivity
  have hhalf : Real.exp (8 * B * T) * ((8 * B ^ 3 * T) / (S.N (K + 1)) ^ 2) ≤ (D t k₀) ^ 2 / 2 := by
    have hrew : Real.exp (8 * B * T) * ((8 * B ^ 3 * T) / (S.N (K + 1)) ^ 2) =
        num / (S.N (K + 1)) ^ 2 := by dsimp [num]; ring
    rw [hrew, div_le_iff₀ hNK1_pos]
    have h1 : num ≤ ((D t k₀) ^ 2 / 2) * C_target := by
      dsimp [C_target]
      rw [mul_add, mul_div_cancel₀ _ (half_pos hpos).ne', mul_one]
      linarith [half_pos hpos]
    have h2 := mul_le_mul_of_nonneg_left hNK1_ge (half_pos hpos).le
    linarith
  linarith

/-- **Global `[0, ∞)` Existence, Uniqueness, and `𝒞^∞` Regularity of the Forced Infinite-Shell
(`K = ∞`) Viscous Obukhov System Across All `α ≤ 2 b` (`b ≥ α / 2`, Including `b = α / 2`)**:
for every `N₀ > 1`, `b > 1`, `ν > 0`, `0 < α ≤ 2 b`, arbitrary-sign finite-energy `𝒞^∞` initial data
`X₀`, and continuous locally uniformly smooth forcing `f`, there exists a global `C¹` infinite-shell
trajectory `X : ℝ → ℕ → ℝ` solving the exact `K = ∞` physical Obukhov ODE for all `t ≥ 0` with
`X(t) ∈ 𝒞^∞` and locally uniformly bounded kinetic energy (monotone `≤ E₀` whenever `f ≡ 0`), and
`X` is unique on `[0, ∞)` among all `C¹` solutions locally bounded in `𝒞^{α + 1}`. -/
theorem doubleExp_infinite_shell_global_unique_smooth_solution_of_alpha_le_2b
    {N₀ b ν α E₀ : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (hν : 0 < ν)
    (hα : 0 < α) (hαb : α ≤ 2 * b) (hE₀ : 0 ≤ E₀)
    (X₀ : ℕ → ℝ) (f : ℝ → ℕ → ℝ)
    (hX₀_smooth : InShellSmooth (doubleExpScale N₀ b hN₀ hb) X₀)
    (hX₀_en : HasInfiniteShellEnergyBound E₀ X₀)
    (hf_cont : ∀ k : ℕ, Continuous (fun t => f t k))
    (hf_loc_smooth : ∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ M_f ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
        shellBesovTerm (doubleExpScale N₀ b hN₀ hb) σ (f t) k ≤ M_f) :
    let S := doubleExpScale N₀ b hN₀ hb
    ∃ X : ℝ → ℕ → ℝ,
      (∀ k : ℕ, X 0 k = X₀ k) ∧
      (∀ k : ℕ, Continuous (fun t => X t k)) ∧
      (∀ t ≥ (0 : ℝ), ∀ k : ℕ,
        HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) ∧
      (∀ t ≥ (0 : ℝ), InShellSmooth S (X t)) ∧
      (∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ B_σ ≥ (0 : ℝ),
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (X t) k ≤ B_σ) ∧
      (∀ T > (0 : ℝ), ∃ E_T ≥ E₀, ∀ t ∈ Set.Icc 0 T, HasInfiniteShellEnergyBound E_T (X t)) ∧
      ((∀ t ≥ (0 : ℝ), ∀ k : ℕ, f t k = 0) →
        ∀ t ≥ (0 : ℝ), HasInfiniteShellEnergyBound E₀ (X t)) ∧
      (∀ (T : ℝ) (Y : ℝ → ℕ → ℝ), 0 ≤ T →
        (∀ k : ℕ, Y 0 k = X₀ k) →
        (∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
          HasDerivAt (fun τ => Y τ k) (obukhovInfinitePhysicalRHS S ν α (Y t) (f t) k) t) →
        (∃ B_Y ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
          shellBesovTerm S (α + 1) (Y t) k ≤ B_Y) →
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, Y t k = X t k) := by
  dsimp only
  let S := doubleExpScale N₀ b hN₀ hb
  -- For each horizon n : ℕ, solve on [0, n + 1]
  have hhorizon : ∀ n : ℕ,
      ∃ X : ℝ → ℕ → ℝ,
        (∀ k : ℕ, X 0 k = X₀ k) ∧
        (∀ t ≤ (0 : ℝ), ∀ k : ℕ,
          X t k = X₀ k + ∫ τ in (0 : ℝ)..t, obukhovInfinitePhysicalRHS S ν α X₀ (f τ) k) ∧
        (∀ k : ℕ, Continuous (fun t => X t k)) ∧
        (∀ t ∈ Set.Icc 0 ((n : ℝ) + 1), ∀ k : ℕ,
          HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) ∧
        (∀ σ > (0 : ℝ), ∃ B_σ ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 ((n : ℝ) + 1), ∀ k : ℕ,
          shellBesovTerm S σ (X t) k ≤ B_σ) ∧
        (∀ t ∈ Set.Icc 0 ((n : ℝ) + 1), InShellSmooth S (X t)) ∧
        (∃ E_max ≥ E₀, (∀ K : ℕ, ∀ t ∈ Set.Icc 0 ((n : ℝ) + 1), f t K = 0 → True) ∧
          (∀ t ∈ Set.Icc 0 ((n : ℝ) + 1), HasInfiniteShellEnergyBound E_max (X t)) ∧
          ((∀ t ∈ Set.Icc 0 ((n : ℝ) + 1), ∀ k : ℕ, f t k = 0) →
            ∀ t ∈ Set.Icc 0 ((n : ℝ) + 1), HasInfiniteShellEnergyBound E₀ (X t))) := by
    intro n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact doubleExp_infinite_shell_smooth_solution_on_Icc_of_alpha_le_2b hN₀ hb hν hαb hE₀ hn1
      X₀ f hX₀_smooth hX₀_en hf_cont (hf_loc_smooth ((n : ℝ) + 1) hn1)
  choose X_h hXh_0 hXh_neg hXh_cont hXh_ode hXh_besov hXh_smooth hXh_en using hhorizon
  -- Consistency across all n ≤ m on (-∞, n + 1]
  have hcompat : ∀ {n m : ℕ}, n ≤ m → ∀ t ≤ (n : ℝ) + 1, ∀ k : ℕ,
      X_h n t k = X_h m t k := by
    intro n m hnm t ht k
    rcases le_or_gt t 0 with ht0 | ht0
    · rw [hXh_neg n t ht0 k, hXh_neg m t ht0 k]
    · have hsub_nm : Set.Icc 0 ((n : ℝ) + 1) ⊆ Set.Icc 0 ((m : ℝ) + 1) := by
        intro τ hτ
        have hnm_r : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
        exact ⟨hτ.1, by linarith [hτ.2]⟩
      obtain ⟨Bn, hBn_nn, hBn⟩ := hXh_besov n (α + 1) (by linarith)
      obtain ⟨Bm, hBm_nn, hBm⟩ := hXh_besov m (α + 1) (by linarith)
      refine doubleExp_infinite_shell_uniqueness_on_Icc (B := max Bn Bm) hN₀ hb hν.le hα.le
        (le_max_of_le_left hBn_nn) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
        (X_h n) (X_h m) f
        (fun j => by rw [hXh_0 n j, hXh_0 m j])
        (hXh_ode n)
        (fun τ hτ j => hXh_ode m τ (hsub_nm hτ) j)
        (fun τ hτ j => ⟨le_trans (hBn τ hτ j) (le_max_left _ _),
          le_trans (hBm τ (hsub_nm hτ) j) (le_max_right _ _)⟩)
        t ⟨ht0.le, ht⟩ k
  have hcompat_any : ∀ (n m : ℕ) (t : ℝ), t ≤ (n : ℝ) + 1 → t ≤ (m : ℝ) + 1 → ∀ k : ℕ,
      X_h n t k = X_h m t k := by
    intro n m t htn htm k
    rcases le_total n m with h | h
    · exact hcompat h t htn k
    · exact (hcompat h t htm k).symm
  -- Glue globally onto ℝ: for t : ℝ, pick horizon idx(t) = Nat.floor (max 0 t) + 1
  let idx : ℝ → ℕ := fun t => Nat.floor (max 0 t) + 1
  have h_le_idx : ∀ t : ℝ, t ≤ (idx t : ℝ) + 1 := by
    intro t
    dsimp [idx]; push_cast
    have h1 : t ≤ max 0 t := le_max_right 0 t
    have h2 : max 0 t < (Nat.floor (max 0 t) : ℝ) + 1 := Nat.lt_floor_add_one (max 0 t)
    linarith
  let X_glob : ℝ → ℕ → ℝ := fun t k => X_h (idx t) t k
  have hX_glob_eq_on : ∀ (N : ℕ) (t : ℝ), t ≤ (N : ℝ) + 1 → ∀ k : ℕ,
      X_glob t k = X_h N t k := by
    intro N t ht k
    exact hcompat_any (idx t) N t (h_le_idx t) ht k
  -- Every t₀ : ℝ has open neighborhood Iio ((N : ℝ) + 1) on which X_glob agrees with X_h N
  have hev_eq : ∀ (t₀ : ℝ) (k : ℕ),
      let N := idx (t₀ + 1)
      t₀ ≤ (N : ℝ) + 1 ∧ ((fun τ => X_glob τ k) =ᶠ[𝓝 t₀] (fun τ => X_h N τ k)) := by
    intro t₀ k N
    have hlt : t₀ < (N : ℝ) + 1 := by
      have := h_le_idx (t₀ + 1)
      change t₀ + 1 ≤ (N : ℝ) + 1 at this
      linarith
    refine ⟨hlt.le, ?_⟩
    filter_upwards [Iio_mem_nhds hlt] with τ hτ
    exact hX_glob_eq_on N τ (le_of_lt hτ) k
  refine ⟨X_glob, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; rw [hX_glob_eq_on 0 0 (by norm_num) k, hXh_0 0 k]
  · intro k
    refine continuous_iff_continuousAt.mpr fun t₀ => ?_
    exact ((hXh_cont (idx (t₀ + 1)) k).continuousAt).congr (hev_eq t₀ k).2.symm
  · intro t₀ ht₀ k
    let N := idx (t₀ + 1)
    have hmem : t₀ ∈ Set.Icc 0 ((N : ℝ) + 1) := ⟨ht₀, (hev_eq t₀ k).1⟩
    have hd := (hXh_ode N t₀ hmem k).congr_of_eventuallyEq (hev_eq t₀ k).2
    have hrhs_eq : obukhovInfinitePhysicalRHS S ν α (X_h N t₀) (f t₀) k =
        obukhovInfinitePhysicalRHS S ν α (X_glob t₀) (f t₀) k := by
      have hvec : X_h N t₀ = X_glob t₀ := by
        funext j; exact (hX_glob_eq_on N t₀ hmem.2 j).symm
      rw [hvec]
    rwa [hrhs_eq] at hd
  · intro t ht
    let N := idx t
    have hvec : X_glob t = X_h N t := by
      funext j; exact hX_glob_eq_on N t (h_le_idx t) j
    rw [hvec]
    exact hXh_smooth N t ⟨ht, h_le_idx t⟩
  · intro T hT σ hσ
    let N := idx T
    have hT_le : T ≤ (N : ℝ) + 1 := h_le_idx T
    obtain ⟨B_σ, hB_nn, hB⟩ := hXh_besov N σ hσ
    refine ⟨B_σ, hB_nn, fun t ht k => ?_⟩
    have htN : t ∈ Set.Icc 0 ((N : ℝ) + 1) := ⟨ht.1, le_trans ht.2 hT_le⟩
    have hvec : X_glob t = X_h N t := by
      funext j; exact hX_glob_eq_on N t htN.2 j
    rw [hvec]; exact hB t htN k
  · intro T hT
    let N := idx T
    have hT_le : T ≤ (N : ℝ) + 1 := h_le_idx T
    rcases hXh_en N with ⟨E_T, hET_ge, _, hET, _⟩
    refine ⟨E_T, hET_ge, fun t ht => ?_⟩
    have htN : t ∈ Set.Icc 0 ((N : ℝ) + 1) := ⟨ht.1, le_trans ht.2 hT_le⟩
    have hvec : X_glob t = X_h N t := by
      funext j; exact hX_glob_eq_on N t htN.2 j
    rw [hvec]; exact hET t htN
  · intro hzero t ht
    let N := idx t
    rcases hXh_en N with ⟨_, _, _, _, hE0_unforced⟩
    have hvec : X_glob t = X_h N t := by
      funext j; exact hX_glob_eq_on N t (h_le_idx t) j
    rw [hvec]
    exact hE0_unforced (fun τ hτ k => hzero τ hτ.1 k) t ⟨ht, h_le_idx t⟩
  · intro T Y hT hY0 hY_ode hY_besov t ht k
    rcases hY_besov with ⟨B_Y, hBY_nn, hBY⟩
    let N := idx T
    have hT_le : T ≤ (N : ℝ) + 1 := h_le_idx T
    obtain ⟨B_X, hBX_nn, hBX⟩ := hXh_besov N (α + 1) (by linarith)
    refine doubleExp_infinite_shell_uniqueness_on_Icc (B := max B_Y B_X) hN₀ hb hν.le hα.le
      (le_max_of_le_left hBY_nn) hT Y X_glob f
      (fun j => by rw [hY0 j, hX_glob_eq_on 0 0 (by norm_num) j, hXh_0 0 j])
      hY_ode
      (fun τ hτ j => by
        let M := idx (τ + 1)
        have hmem : τ ∈ Set.Icc 0 ((M : ℝ) + 1) := ⟨hτ.1, (hev_eq τ j).1⟩
        have hd := (hXh_ode M τ hmem j).congr_of_eventuallyEq (hev_eq τ j).2
        have hvec : X_h M τ = X_glob τ := by
          funext m; exact (hX_glob_eq_on M τ hmem.2 m).symm
        rwa [hvec] at hd)
      (fun τ hτ j => by
        have hτN : τ ∈ Set.Icc 0 ((N : ℝ) + 1) := ⟨hτ.1, le_trans hτ.2 hT_le⟩
        have hvec : X_glob τ = X_h N τ := by
          funext m; exact hX_glob_eq_on N τ hτN.2 m
        refine ⟨le_trans (hBY τ hτ j) (le_max_left _ _), ?_⟩
        rw [hvec]; exact le_trans (hBX τ hτN j) (le_max_right _ _))
      t ht k

/-! ## Section 4: Instantaneous Gaussian-in-frequency smoothing & unforced blow-up obstructions (`α < 2 b + 1`) -/

/-- Exact differentiated `K`-prefix kinetic energy along any `C¹` solution of the **full `K = ∞`**
physical Obukhov ODE: includes the top-shell cascade flux `-(S.N K)^α X_K X_{K+1}²`, which has
favorable nonpositive sign whenever `X_K ≥ 0` without requiring high-frequency decay a priori. -/
theorem infiniteObukhov_prefix_shellEnergy_hasDerivAt (S : ScaleSequence) (ν α : ℝ) (K : ℕ)
    (X f : ℝ → ℕ → ℝ) (t : ℝ)
    (hODE : ∀ k : ℕ,
      HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) :
    HasDerivAt (fun τ => shellEnergy K (X τ))
      (-ν * shellEnstrophy S K (X t) -
        (S.N K) ^ α * X t K * (X t (K + 1)) ^ 2 +
        ∑ k ∈ Finset.range (K + 1), X t k * f t k) t := by
  let f_mod : ℝ → ℕ → ℝ := fun τ k =>
    f τ k - (if k = K then (S.N K) ^ α * (X τ (K + 1)) ^ 2 else 0)
  have hODE_K : ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun τ => X τ k) (obukhovPhysicalRHS S ν α K (X t) (f_mod t) k) t := by
    intro k hk
    have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hRHS_eq : obukhovInfinitePhysicalRHS S ν α (X t) (f t) k =
        obukhovPhysicalRHS S ν α K (X t) (f_mod t) k := by
      unfold obukhovInfinitePhysicalRHS obukhovPhysicalRHS
      dsimp [f_mod]
      rcases eq_or_lt_of_le hk_le with rfl | hlt
      · have hnlt : ¬ (k < k) := Nat.lt_irrefl k
        simp only [hnlt, ↓reduceIte]; ring
      · have hne : k ≠ K := ne_of_lt hlt
        simp only [hlt, hne, ↓reduceIte]; ring
    rw [← hRHS_eq]; exact hODE k
  have hd := galerkinObukhov_shellEnergy_hasDerivAt S ν α K X f_mod t hODE_K
  convert hd using 1
  have hmem : K ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_self K)
  have hexp :
      (∑ k ∈ Finset.range (K + 1), X t k * f_mod t k) =
        (∑ k ∈ Finset.range (K + 1), X t k * f t k) -
          ∑ k ∈ Finset.range (K + 1),
            (if k = K then X t k * ((S.N K) ^ α * (X t (K + 1)) ^ 2) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [f_mod]; split_ifs <;> ring
  rw [hexp, Finset.sum_ite_eq' (Finset.range (K + 1)) K]
  simp only [hmem, ↓reduceIte]; ring

/-- **Instantaneous Gaussian-in-Frequency `𝒞^∞` Smoothing on Unforced / Nonpositively-Forced Windows
Across All `α < 2 b + 1` (`b > (α - 1) / 2`)**:
along any nonnegative (`X_k(t) ≥ 0`) `C¹` solution of the full `K = ∞` viscous Obukhov ODE on
`[t₁, T_*]` (`t₁ < T_*`) with finite initial kinetic energy `HasInfiniteShellEnergyBound E₀ (X t₁)`
(requiring no initial smoothness beyond `ℓ²`) and nonpositive forcing `f_k(t) ≤ 0` (in particular
`f ≡ 0`), whenever `α < 2 b + 1`:
1. `HasInfiniteShellEnergyBound E₀ (X t)` holds throughout `[t₁, T_*]`;
2. At `T_*`, high shells obey explicit Gaussian-in-frequency decay
   `X_k(T_*) ≤ √(2 E₀) exp(-(ν (T_* - t₁) / 2) N_k²)` for all `k ≥ k_*`;
3. `X(T_*) ∈ 𝒞^∞` (`InShellSmooth S (X T_*)`) and `ℰ_{s,K}(X(T_*))` is uniformly bounded in `K` for
   every `s > 0`. -/
theorem doubleExp_infinite_shell_unforced_window_gevrey_smoothing_of_alpha_lt_2b_add_1
    {N₀ b ν α E₀ t₁ T_star : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (hν : 0 < ν)
    (_hα : 0 < α) (hα2b1 : α < 2 * b + 1) (hE₀ : 0 ≤ E₀) (ht : t₁ < T_star)
    (X f : ℝ → ℕ → ℝ)
    (hODE : ∀ t ∈ Set.Icc t₁ T_star, ∀ k : ℕ,
      HasDerivAt (fun τ => X τ k)
        (obukhovInfinitePhysicalRHS (doubleExpScale N₀ b hN₀ hb) ν α (X t) (f t) k) t)
    (hX_nn : ∀ t ∈ Set.Icc t₁ T_star, ∀ k : ℕ, 0 ≤ X t k)
    (hf_np : ∀ t ∈ Set.Icc t₁ T_star, ∀ k : ℕ, f t k ≤ 0)
    (hE_init : HasInfiniteShellEnergyBound E₀ (X t₁)) :
    let S := doubleExpScale N₀ b hN₀ hb
    (∀ t ∈ Set.Icc t₁ T_star, HasInfiniteShellEnergyBound E₀ (X t)) ∧
    (∃ k_star : ℕ, ∀ k ≥ k_star,
      X T_star k ≤ Real.sqrt (2 * E₀) * Real.exp (-(ν * (T_star - t₁) / 2) * (S.N k) ^ 2)) ∧
    InShellSmooth S (X T_star) ∧
    (∀ s > (0 : ℝ), ∃ H_s ≥ (0 : ℝ), ∀ K : ℕ, shellSobolevEnergy S s K (X T_star) ≤ H_s) := by
  dsimp only
  let S := doubleExpScale N₀ b hN₀ hb
  have hΔt : 0 < T_star - t₁ := sub_pos.mpr ht
  -- Continuous clamped extension X_cl j τ = X (clampIcc t₁ T_star τ) j on ℝ
  have hX_contOn : ∀ j : ℕ, ContinuousOn (fun t => X t j) (Set.Icc t₁ T_star) := by
    intro j t ht_mem
    exact (hODE t ht_mem j).continuousAt.continuousWithinAt
  let X_cl : ℕ → ℝ → ℝ := fun j τ => X (clampIcc t₁ T_star τ) j
  have hX_cl_cont : ∀ j : ℕ, Continuous (X_cl j) := fun j =>
    (hX_contOn j).comp_continuous (continuous_clampIcc t₁ T_star)
      (fun τ => clampIcc_mem_Icc ht.le τ)
  have hX_cl_nn : ∀ (j : ℕ) (τ : ℝ), 0 ≤ X_cl j τ := fun j τ =>
    hX_nn _ (clampIcc_mem_Icc ht.le τ) j
  -- Step 1: Prefix energy monotonicity + single-shell integrated enstrophy on [t₁, T_star]
  have hE_and_L2 : ∀ (j : ℕ), ∀ t ∈ Set.Icc t₁ T_star,
      shellEnergy j (X t) ≤ E₀ ∧
      ∫ τ in t₁..t, (X_cl j τ) ^ 2 ≤ E₀ / (ν * (S.N j) ^ 2) := by
    intro j
    let g_j : ℝ → ℝ := fun τ => (X_cl j τ) ^ 2
    have hg_cont : Continuous g_j := (hX_cl_cont j).pow 2
    let F_j : ℝ → ℝ := fun t => ∫ τ in t₁..t, g_j τ
    let Φ_j : ℝ → ℝ := fun t => shellEnergy j (X t) + ν * (S.N j) ^ 2 * F_j t
    have hΦ_deriv : ∀ t ∈ Set.Icc t₁ T_star, ∃ d : ℝ, HasDerivAt Φ_j d t ∧ d ≤ 0 := by
      intro t ht_mem
      have hEd := infiniteObukhov_prefix_shellEnergy_hasDerivAt S ν α j X f t (hODE t ht_mem)
      have hFd : HasDerivAt F_j (g_j t) t :=
        intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable t₁ t)
          (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
      refine ⟨_, hEd.add (hFd.const_mul (ν * (S.N j) ^ 2)), ?_⟩
      have hgj_eq : g_j t = (X t j) ^ 2 := by
        dsimp [g_j, X_cl]; rw [clampIcc_eq_of_mem ht_mem]
      rw [hgj_eq]
      have hsingle_enst : (S.N j) ^ 2 * (X t j) ^ 2 ≤ shellEnstrophy S j (X t) := by
        unfold shellEnstrophy
        exact Finset.single_le_sum (fun m _ => mul_nonneg (sq_nonneg (S.N m)) (sq_nonneg (X t m)))
          (Finset.mem_range.mpr (Nat.lt_succ_self j))
      have hbdy_nn : 0 ≤ (S.N j) ^ α * X t j * (X t (j + 1)) ^ 2 :=
        mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (S.pos j) α).le (hX_nn t ht_mem j))
          (sq_nonneg _)
      have hforce_np : ∑ k ∈ Finset.range (j + 1), X t k * f t k ≤ 0 :=
        Finset.sum_nonpos fun k _ =>
          mul_nonpos_of_nonneg_of_nonpos (hX_nn t ht_mem k) (hf_np t ht_mem k)
      have hν_enst := mul_le_mul_of_nonneg_left hsingle_enst hν.le
      linarith
    have hanti : AntitoneOn Φ_j (Set.Icc t₁ T_star) := by
      have hcont : ContinuousOn Φ_j (Set.Icc t₁ T_star) := by
        intro t ht_mem; rcases hΦ_deriv t ht_mem with ⟨d, hd, _⟩
        exact hd.continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ Φ_j (interior (Set.Icc t₁ T_star)) := by
        intro t ht_mem; rcases hΦ_deriv t (interior_subset ht_mem) with ⟨d, hd, _⟩
        exact hd.differentiableAt.differentiableWithinAt
      refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ T_star) hcont hdiff ?_
      intro t ht_mem; rcases hΦ_deriv t (interior_subset ht_mem) with ⟨d, hd, hd_le⟩
      rw [hd.deriv]; exact hd_le
    intro t ht_mem
    have hle := hanti ⟨le_rfl, ht.le⟩ ht_mem ht_mem.1
    have hΦ_t1 : Φ_j t₁ = shellEnergy j (X t₁) := by
      dsimp [Φ_j, F_j]; rw [intervalIntegral.integral_same, mul_zero, add_zero]
    rw [hΦ_t1] at hle
    have hF_nn : 0 ≤ F_j t :=
      intervalIntegral.integral_nonneg ht_mem.1 (fun τ _ => sq_nonneg _)
    have hEt_nn : 0 ≤ shellEnergy j (X t) := shellEnergy_nonneg j (X t)
    have hEt1 : shellEnergy j (X t₁) ≤ E₀ := hE_init j
    have h1 : shellEnergy j (X t) ≤ E₀ := by
      dsimp [Φ_j] at hle
      have : 0 ≤ ν * (S.N j) ^ 2 * F_j t := mul_nonneg (by positivity) hF_nn
      linarith
    have h2 : F_j t ≤ E₀ / (ν * (S.N j) ^ 2) := by
      rw [le_div_iff₀ (mul_pos hν (pow_pos (S.pos j) 2))]
      dsimp [Φ_j] at hle
      linarith
    exact ⟨h1, h2⟩
  have hE_traj : ∀ t ∈ Set.Icc t₁ T_star, HasInfiniteShellEnergyBound E₀ (X t) :=
    fun t ht_mem K => (hE_and_L2 K t ht_mem).1
  have hmode_le : ∀ t ∈ Set.Icc t₁ T_star, ∀ k : ℕ, X t k ≤ Real.sqrt (2 * E₀) := by
    intro t ht_mem k
    have habs := le_trans (abs_mode_le_sqrt_two_mul_shellEnergy (le_rfl : k ≤ k) (X t))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hE_traj t ht_mem k) two_pos.le))
    exact le_trans (le_abs_self _) habs
  -- Step 2: Single-shell L¹_t integral bound via AM-GM inside the interval integral
  have hL1_bound : ∀ (j : ℕ), ∀ t ∈ Set.Icc t₁ T_star,
      ∫ τ in t₁..t, X_cl j τ ≤ (1 / S.N j) * Real.sqrt (E₀ * (t - t₁) / ν) := by
    intro j t ht_mem
    rcases eq_or_lt_of_le ht_mem.1 with rfl | ht_gt
    · rw [intervalIntegral.integral_same, sub_self, mul_zero, zero_div, Real.sqrt_zero, mul_zero]
    · rcases eq_or_lt_of_le hE₀ with rfl | hE₀_pos
      · -- E₀ = 0 implies X_cl j ≡ 0
        have hzero_fn : ∀ τ : ℝ, X_cl j τ = 0 := by
          intro τ
          have hm := clampIcc_mem_Icc ht.le τ
          have hle0 := hmode_le _ hm j
          rw [mul_zero, Real.sqrt_zero] at hle0
          exact le_antisymm hle0 (hX_cl_nn j τ)
        have hfn : X_cl j = fun _ => 0 := funext hzero_fn
        rw [hfn, intervalIntegral.integral_zero, zero_mul, zero_div, Real.sqrt_zero, mul_zero]
      · have hNj_pos : 0 < S.N j := S.pos j
        have hdt_pos : 0 < t - t₁ := sub_pos.mpr ht_gt
        let A : ℝ := Real.sqrt (E₀ / (ν * (S.N j) ^ 2 * (t - t₁)))
        have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
        have hA_sq : A ^ 2 = E₀ / (ν * (S.N j) ^ 2 * (t - t₁)) :=
          Real.sq_sqrt (by positivity)
        have hamgm : ∀ τ ∈ Set.Icc t₁ t, X_cl j τ ≤ (X_cl j τ) ^ 2 / (2 * A) + A / 2 := by
          intro τ _
          have hsq : 0 ≤ (X_cl j τ - A) ^ 2 / (2 * A) := div_nonneg (sq_nonneg _) (by positivity)
          have hexp : ((X_cl j τ) ^ 2 / (2 * A) + A / 2) - X_cl j τ =
              (X_cl j τ - A) ^ 2 / (2 * A) := by
            field_simp [hA_pos.ne']; ring
          linarith
        have hint_lhs : IntervalIntegrable (X_cl j) volume t₁ t :=
          (hX_cl_cont j).intervalIntegrable t₁ t
        have hint_sq : IntervalIntegrable (fun τ => (X_cl j τ) ^ 2) volume t₁ t :=
          ((hX_cl_cont j).pow 2).intervalIntegrable t₁ t
        have hint_rhs : IntervalIntegrable (fun τ => (X_cl j τ) ^ 2 / (2 * A) + A / 2) volume t₁ t :=
          (hint_sq.div_const (2 * A)).add intervalIntegrable_const
        have hmono := intervalIntegral.integral_mono_on ht_gt.le hint_lhs hint_rhs hamgm
        rw [intervalIntegral.integral_add (hint_sq.div_const (2 * A)) intervalIntegrable_const,
          intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hL2 := (hE_and_L2 j t ht_mem).2
        have hdiv_le : (∫ τ in t₁..t, (X_cl j τ) ^ 2) / (2 * A) ≤
            (E₀ / (ν * (S.N j) ^ 2)) / (2 * A) :=
          div_le_div_of_nonneg_right hL2 (by positivity)
        have halg1 : (E₀ / (ν * (S.N j) ^ 2)) / (2 * A) + (t - t₁) * (A / 2) = A * (t - t₁) := by
          have hE_eq : E₀ / (ν * (S.N j) ^ 2) = A ^ 2 * (t - t₁) := by
            rw [hA_sq]; field_simp [hν.ne', (pow_pos hNj_pos 2).ne', hdt_pos.ne']
          rw [hE_eq]; field_simp [hA_pos.ne']; ring
        have halg2 : A * (t - t₁) = (1 / S.N j) * Real.sqrt (E₀ * (t - t₁) / ν) := by
          have hlhs_nn : 0 ≤ A * (t - t₁) := by positivity
          have hrhs_nn : 0 ≤ (1 / S.N j) * Real.sqrt (E₀ * (t - t₁) / ν) := by positivity
          rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hrhs_nn]
          congr 1
          rw [mul_pow, mul_pow, hA_sq, Real.sq_sqrt (by positivity)]
          field_simp [hν.ne', hNj_pos.ne', hdt_pos.ne']
        linarith
  -- Step 3: Integrating factor on shell k ≥ 1
  have hint_factor : ∀ {k : ℕ}, 1 ≤ k →
      X T_star k ≤
        Real.sqrt (2 * E₀) *
          Real.exp (-ν * (S.N k) ^ 2 * (T_star - t₁) +
            (S.N (k - 1)) ^ (α - 1) * Real.sqrt (E₀ * (T_star - t₁) / ν)) := by
    intro k hk1
    let I_km1 : ℝ → ℝ := fun t => ∫ τ in t₁..t, X_cl (k - 1) τ
    let μ : ℝ → ℝ := fun t => ν * (S.N k) ^ 2 * (t - t₁) - (S.N (k - 1)) ^ α * I_km1 t
    let Ψ_k : ℝ → ℝ := fun t => Real.exp (μ t) * X t k
    have hΨ_deriv : ∀ t ∈ Set.Icc t₁ T_star, ∃ d : ℝ, HasDerivAt Ψ_k d t ∧ d ≤ 0 := by
      intro t ht_mem
      have hId : HasDerivAt I_km1 (X_cl (k - 1) t) t :=
        intervalIntegral.integral_hasDerivAt_right ((hX_cl_cont (k - 1)).intervalIntegrable t₁ t)
          ((hX_cl_cont (k - 1)).stronglyMeasurableAtFilter volume (𝓝 t))
          (hX_cl_cont (k - 1)).continuousAt
      have hlin : HasDerivAt (fun τ => ν * (S.N k) ^ 2 * (τ - t₁)) (ν * (S.N k) ^ 2) t := by
        simpa using ((hasDerivAt_id t).sub_const t₁).const_mul (ν * (S.N k) ^ 2)
      have hμd : HasDerivAt μ (ν * (S.N k) ^ 2 - (S.N (k - 1)) ^ α * X_cl (k - 1) t) t :=
        hlin.sub (hId.const_mul ((S.N (k - 1)) ^ α))
      have hXd := hODE t ht_mem k
      refine ⟨_, hμd.exp.mul hXd, ?_⟩
      have hcl_eq : X_cl (k - 1) t = X t (k - 1) := by
        dsimp [X_cl]; rw [clampIcc_eq_of_mem ht_mem]
      rw [hcl_eq]
      unfold obukhovInfinitePhysicalRHS
      have hk0 : k ≠ 0 := by omega
      simp only [hk0, ↓reduceIte]
      have hcore :
          Real.exp (μ t) * (ν * (S.N k) ^ 2 - (S.N (k - 1)) ^ α * X t (k - 1)) * X t k +
            Real.exp (μ t) *
              (-ν * (S.N k) ^ 2 * X t k + (S.N (k - 1)) ^ α * X t (k - 1) * X t k -
                (S.N k) ^ α * (X t (k + 1)) ^ 2 + f t k) =
          Real.exp (μ t) * (-(S.N k) ^ α * (X t (k + 1)) ^ 2 + f t k) := by ring
      rw [hcore]
      have hnp : -(S.N k) ^ α * (X t (k + 1)) ^ 2 + f t k ≤ 0 := by
        have h1 : 0 ≤ (S.N k) ^ α * (X t (k + 1)) ^ 2 :=
          mul_nonneg (Real.rpow_pos_of_pos (S.pos k) α).le (sq_nonneg _)
        have h2 := hf_np t ht_mem k
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hnp
    have hanti : AntitoneOn Ψ_k (Set.Icc t₁ T_star) := by
      have hcont : ContinuousOn Ψ_k (Set.Icc t₁ T_star) := by
        intro t ht_mem; rcases hΨ_deriv t ht_mem with ⟨d, hd, _⟩
        exact hd.continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ Ψ_k (interior (Set.Icc t₁ T_star)) := by
        intro t ht_mem; rcases hΨ_deriv t (interior_subset ht_mem) with ⟨d, hd, _⟩
        exact hd.differentiableAt.differentiableWithinAt
      refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ T_star) hcont hdiff ?_
      intro t ht_mem; rcases hΨ_deriv t (interior_subset ht_mem) with ⟨d, hd, hd_le⟩
      rw [hd.deriv]; exact hd_le
    have hle := hanti ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht.le
    have hΨ_t1 : Ψ_k t₁ = X t₁ k := by
      dsimp [Ψ_k, μ, I_km1]
      rw [sub_self, mul_zero, intervalIntegral.integral_same, mul_zero, sub_zero, Real.exp_zero,
        one_mul]
    rw [hΨ_t1] at hle
    have hmul := mul_le_mul_of_nonneg_left
      (le_trans hle (hmode_le t₁ ⟨le_rfl, ht.le⟩ k)) (Real.exp_pos (-μ T_star)).le
    have hcancel : Real.exp (-μ T_star) * (Real.exp (μ T_star) * X T_star k) = X T_star k := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    dsimp [Ψ_k] at hmul
    rw [hcancel] at hmul
    have hexp_mono : Real.exp (-μ T_star) ≤
        Real.exp (-ν * (S.N k) ^ 2 * (T_star - t₁) +
          (S.N (k - 1)) ^ (α - 1) * Real.sqrt (E₀ * (T_star - t₁) / ν)) := by
      refine Real.exp_le_exp.mpr ?_
      dsimp [μ]
      have hI := hL1_bound (k - 1) T_star ⟨ht.le, le_rfl⟩
      have hm := mul_le_mul_of_nonneg_left hI (Real.rpow_pos_of_pos (S.pos (k - 1)) α).le
      have hrpow_id : (S.N (k - 1)) ^ α * ((1 / S.N (k - 1)) * Real.sqrt (E₀ * (T_star - t₁) / ν)) =
          (S.N (k - 1)) ^ (α - 1) * Real.sqrt (E₀ * (T_star - t₁) / ν) := by
        have hpos := S.pos (k - 1)
        rw [Real.rpow_sub_one hpos.ne' α]
        field_simp [hpos.ne']
      rw [hrpow_id] at hm
      linarith
    exact le_trans hmul (mul_le_mul_of_nonneg_right hexp_mono (Real.sqrt_nonneg _)) |> fun h => by
      simpa [mul_comm] using h
  -- Step 4: High-shell viscous dominance under α < 2 b + 1 gives Gaussian decay in N_k
  have hb_pos : 0 < b := lt_trans zero_lt_one hb
  let γ : ℝ := (2 * b + 1 - α) / b
  have hγ_pos : 0 < γ := div_pos (by linarith) hb_pos
  let c_gauss : ℝ := ν * (T_star - t₁) / 2
  have hc_pos : 0 < c_gauss := by dsimp [c_gauss]; positivity
  let C_amp : ℝ := Real.sqrt (E₀ * (T_star - t₁) / ν)
  obtain ⟨M_abs, hM_abs⟩ := exists_doubleExpScale_rpow_ge hN₀ hb hγ_pos (C_amp / c_gauss)
  let k_star : ℕ := max 1 M_abs
  have hgauss : ∀ k ≥ k_star,
      X T_star k ≤ Real.sqrt (2 * E₀) * Real.exp (-c_gauss * (S.N k) ^ 2) := by
    intro k hk
    have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
    have hkM : M_abs ≤ k := le_trans (le_max_right _ _) hk
    have hif := hint_factor hk1
    have hpow_ge := hM_abs k hkM
    have hprev : (S.N (k - 1)) ^ (α - 1) = (S.N k) ^ ((α - 1) / b) :=
      doubleExpScale_prev_rpow_eq hN₀ hb (α - 1) hk1
    have hsq_split : (S.N k) ^ 2 = (S.N k) ^ ((α - 1) / b) * (S.N k) ^ γ := by
      rw [← Real.rpow_add (S.pos k), ← Real.rpow_two]
      congr 1; dsimp [γ]; field_simp [hb_pos.ne']; ring
    have habs_stretch : (S.N (k - 1)) ^ (α - 1) * C_amp ≤ c_gauss * (S.N k) ^ 2 := by
      rw [hprev, hsq_split]
      have hm1 : C_amp ≤ c_gauss * (S.N k) ^ γ := by
        rw [mul_comm]; exact (div_le_iff₀ hc_pos).mp hpow_ge
      have hm2 := mul_le_mul_of_nonneg_left hm1
        (Real.rpow_pos_of_pos (S.pos k) ((α - 1) / b)).le
      linarith
    have hexp_le :
        Real.exp (-ν * (S.N k) ^ 2 * (T_star - t₁) + (S.N (k - 1)) ^ (α - 1) * C_amp) ≤
          Real.exp (-c_gauss * (S.N k) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      dsimp [c_gauss] at habs_stretch ⊢
      linarith
    exact le_trans hif (mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _))
  -- Step 5: Deduce InShellSmooth S (X T_star) and uniform H^s bounds from Gaussian decay
  have hsmooth : InShellSmooth S (X T_star) := by
    intro s hs
    let m : ℕ := Nat.ceil s + 1
    have hm_pos : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
    have hm_r_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm_pos)
    have hs_le_2m : s ≤ 2 * (m : ℝ) := by
      dsimp [m]; push_cast
      have := Nat.le_ceil s
      have : (0 : ℝ) ≤ (Nat.ceil s : ℝ) := Nat.cast_nonneg _
      linarith
    let B_high : ℝ := Real.sqrt (2 * E₀) * ((m : ℝ) / c_gauss) ^ m
    let B_low : ℝ := (S.N k_star) ^ s * Real.sqrt (2 * E₀)
    refine ⟨max B_low B_high, le_max_of_le_left (by
      have := (Real.rpow_pos_of_pos (S.pos k_star) s).le; positivity), fun k => ?_⟩
    unfold shellBesovTerm
    rw [abs_of_nonneg (hX_nn T_star ⟨ht.le, le_rfl⟩ k)]
    by_cases hk : k_star ≤ k
    · refine le_trans ?_ (le_max_right B_low B_high)
      have hg := hgauss k hk
      -- Use ((c_gauss / m) * N_k^2)^m ≤ (1 + (c_gauss / m) * N_k^2)^m ≤ exp(c_gauss * N_k^2)
      have h1 : ((c_gauss / (m : ℝ)) * (S.N k) ^ 2) ^ m ≤ Real.exp (c_gauss * (S.N k) ^ 2) := by
        have hstep1 : (c_gauss / (m : ℝ)) * (S.N k) ^ 2 ≤
            Real.exp ((c_gauss / (m : ℝ)) * (S.N k) ^ 2) :=
          le_trans (by linarith : _ ≤ (c_gauss / (m : ℝ)) * (S.N k) ^ 2 + 1)
            (Real.add_one_le_exp _)
        have hstep2 := pow_le_pow_left₀ (by positivity) hstep1 m
        rw [← Real.exp_nat_mul] at hstep2
        have hexp_eq : (m : ℝ) * ((c_gauss / (m : ℝ)) * (S.N k) ^ 2) = c_gauss * (S.N k) ^ 2 := by
          field_simp [hm_r_pos.ne']
        rwa [hexp_eq] at hstep2
      have hpow_le : (S.N k) ^ s ≤ ((S.N k) ^ 2) ^ m := by
        rw [← pow_mul, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (S.one_lt k).le (by push_cast; exact hs_le_2m)
      have hexp_bound : (S.N k) ^ s * Real.exp (-c_gauss * (S.N k) ^ 2) ≤
          ((m : ℝ) / c_gauss) ^ m := by
        rw [mul_pow] at h1
        have h2 : ((S.N k) ^ 2) ^ m * Real.exp (-c_gauss * (S.N k) ^ 2) ≤
            ((m : ℝ) / c_gauss) ^ m := by
          have hm1 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-c_gauss * (S.N k) ^ 2)).le
          have hcancel : Real.exp (c_gauss * (S.N k) ^ 2) * Real.exp (-c_gauss * (S.N k) ^ 2) = 1 := by
            rw [← Real.exp_add]
            have : c_gauss * (S.N k) ^ 2 + -c_gauss * (S.N k) ^ 2 = 0 := by ring
            rw [this, Real.exp_zero]
          rw [hcancel] at hm1
          have hm2 := mul_le_mul_of_nonneg_left hm1
            (pow_nonneg (div_pos hm_r_pos hc_pos).le m)
          have hmc_cancel :
              ((m : ℝ) / c_gauss) ^ m *
                (((c_gauss / (m : ℝ)) ^ m * ((S.N k) ^ 2) ^ m) *
                  Real.exp (-c_gauss * (S.N k) ^ 2)) =
              ((S.N k) ^ 2) ^ m * Real.exp (-c_gauss * (S.N k) ^ 2) := by
            have hprod_one : ((m : ℝ) / c_gauss) ^ m * (c_gauss / (m : ℝ)) ^ m = 1 := by
              rw [← mul_pow]
              have hbase : ((m : ℝ) / c_gauss) * (c_gauss / (m : ℝ)) = 1 := by
                field_simp [hc_pos.ne', hm_r_pos.ne']
              rw [hbase, one_pow]
            calc ((m : ℝ) / c_gauss) ^ m *
                    (((c_gauss / (m : ℝ)) ^ m * ((S.N k) ^ 2) ^ m) *
                      Real.exp (-c_gauss * (S.N k) ^ 2))
                = (((m : ℝ) / c_gauss) ^ m * (c_gauss / (m : ℝ)) ^ m) *
                    (((S.N k) ^ 2) ^ m * Real.exp (-c_gauss * (S.N k) ^ 2)) := by ring
              _ = ((S.N k) ^ 2) ^ m * Real.exp (-c_gauss * (S.N k) ^ 2) := by
                rw [hprod_one, one_mul]
          rw [hmc_cancel, mul_one] at hm2
          exact hm2
        exact le_trans (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le) h2
      calc (S.N k) ^ s * X T_star k
          ≤ (S.N k) ^ s * (Real.sqrt (2 * E₀) * Real.exp (-c_gauss * (S.N k) ^ 2)) :=
            mul_le_mul_of_nonneg_left hg (Real.rpow_pos_of_pos (S.pos k) s).le
        _ = Real.sqrt (2 * E₀) * ((S.N k) ^ s * Real.exp (-c_gauss * (S.N k) ^ 2)) := by ring
        _ ≤ B_high := mul_le_mul_of_nonneg_left hexp_bound (Real.sqrt_nonneg _)
    · refine le_trans ?_ (le_max_left B_low B_high)
      have hlt : k < k_star := Nat.lt_of_not_ge hk
      have hN_le : (S.N k) ^ s ≤ (S.N k_star) ^ s :=
        Real.rpow_le_rpow (S.pos k).le (S.strictMono hlt).le hs.le
      exact mul_le_mul hN_le (hmode_le T_star ⟨ht.le, le_rfl⟩ k)
        (hX_nn T_star ⟨ht.le, le_rfl⟩ k) (Real.rpow_pos_of_pos (S.pos k_star) s).le
  refine ⟨hE_traj, ⟨k_star, hgauss⟩, hsmooth, fun s hs => ?_⟩
  obtain ⟨M_s1, hMs1_nn, hs1⟩ := hsmooth (s + 1) (by linarith)
  refine ⟨M_s1 ^ 2 / (2 * (1 - doubleExpGeomRatio N₀ b)),
    div_nonneg (sq_nonneg _) (by linarith [(doubleExpGeomRatio_bounds hN₀ hb).2]),
    fun K => doubleExp_shellSobolevEnergy_le_of_besov_succ hN₀ hb s hMs1_nn (X T_star) hs1 K⟩

/-- **Machine-Checked Obstruction to Uniform Pre-Blowup Unforced Windows (`α < 2 b + 1`)**:
although `doubleExp_infinite_shell_dynamical_blowup_of_b_lt_half_alpha` produces for every
`1 < b < α / 2` a positive finite-energy `K = ∞` viscous blow-up solution on `[-T₀, 0]` whose
forcing vanishes on `[-δ_k, 0]` (`δ_k > 0`) for each individual mode `k ∈ ℕ`, whenever
`α < 2 b + 1` (covering the entire forced blow-up strip `max(1, (α - 1) / 2) < b < α / 2`), **no**
nonnegative finite-energy `C¹` `K = ∞` solution blowing up out of `𝒞^s` at `T_*` can have
`f_k(t) ≤ 0` (in particular `f_k(t) = 0`) across all shells on any uniform pre-blowup window
`[T_* - δ, T_*]` (`δ > 0`). Thus `inf_{k ∈ ℕ} δ_k = 0` in Palasek's Theorem 1.3 is unavoidable. -/
theorem no_uniform_unforced_window_for_nonneg_viscous_blowup_of_alpha_lt_2b_add_1
    {N₀ b ν α s E₀ T_star δ : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (hν : 0 < ν)
    (hα : 0 < α) (hα2b1 : α < 2 * b + 1) (hs : 0 < s) (hE₀ : 0 ≤ E₀) (hδ : 0 < δ)
    (X f : ℝ → ℕ → ℝ)
    (hODE : ∀ t ∈ Set.Icc (T_star - δ) T_star, ∀ k : ℕ,
      HasDerivAt (fun τ => X τ k)
        (obukhovInfinitePhysicalRHS (doubleExpScale N₀ b hN₀ hb) ν α (X t) (f t) k) t)
    (hX_nn : ∀ t ∈ Set.Icc (T_star - δ) T_star, ∀ k : ℕ, 0 ≤ X t k)
    (hE_init : HasInfiniteShellEnergyBound E₀ (X (T_star - δ)))
    (hblowup : ¬ InShellBesov (doubleExpScale N₀ b hN₀ hb) s (X T_star)) :
    ¬ (∀ t ∈ Set.Icc (T_star - δ) T_star, ∀ k : ℕ, f t k ≤ 0) := by
  intro hf_np
  have hlt : T_star - δ < T_star := by linarith
  have hsm := (doubleExp_infinite_shell_unforced_window_gevrey_smoothing_of_alpha_lt_2b_add_1
    hN₀ hb hν hα hα2b1 hE₀ hlt X f hODE hX_nn hf_np hE_init).2.2.1
  exact hblowup (hsm s hs)

/-- **Non-Weakening Reduction of Unforced (`f ≡ 0`) Nonnegative Viscous Double-Exponential Blow-Up**:
refutes the existence of any finite-energy nonnegative (`X_k(t) ≥ 0`) `C¹` `K = ∞` viscous
trajectory blowing up out of `𝒞^s` in finite time under identically zero forcing (`f ≡ 0`)
throughout the entire regime `α < 2 b + 1` (which holds automatically for **all** `b > 1` whenever
`α ≤ 3`, including the full 3D Navier–Stokes exponent range `α ∈ [1, 5 / 2]`, and for all
`b > (α - 1) / 2` when `α > 3`), reducing the unforced nonnegative blow-up problem strictly to the
hyper-supercritical open regime `α ≥ 2 b + 1` (`α > 3` and `1 < b ≤ (α - 1) / 2`). -/
theorem not_unforced_nonneg_viscous_doubleExp_blowup_of_alpha_lt_2b_add_1
    {N₀ b ν α s : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (hν : 0 < ν)
    (hα : 0 < α) (hα2b1 : α < 2 * b + 1) (hs : 0 < s) :
    let S := doubleExpScale N₀ b hN₀ hb
    ¬ (∃ T₀ > (0 : ℝ), ∃ E₀ ≥ (0 : ℝ), ∃ X : ℝ → ℕ → ℝ,
        (∀ t ∈ Set.Icc (-T₀) 0, ∀ k : ℕ, 0 ≤ X t k) ∧
        (∀ t ∈ Set.Icc (-T₀) 0, ∀ k : ℕ,
          HasDerivAt (fun τ => X τ k)
            (obukhovInfinitePhysicalRHS S ν α (X t) (fun _ => 0) k) t) ∧
        HasInfiniteShellEnergyBound E₀ (X (-T₀)) ∧
        ¬ InShellBesov S s (X 0)) := by
  dsimp only
  rintro ⟨T₀, hT₀, E₀, hE₀, X, hX_nn, hODE, hE_init, hblowup⟩
  have hODE' : ∀ t ∈ Set.Icc (0 - T₀) 0, ∀ k : ℕ,
      HasDerivAt (fun τ => X τ k)
        (obukhovInfinitePhysicalRHS (doubleExpScale N₀ b hN₀ hb) ν α
          (X t) ((fun _ _ => (0 : ℝ)) t) k) t := by
    simpa [zero_sub] using hODE
  have hX_nn' : ∀ t ∈ Set.Icc (0 - T₀) 0, ∀ k : ℕ, 0 ≤ X t k := by
    simpa [zero_sub] using hX_nn
  have hE_init' : HasInfiniteShellEnergyBound E₀ (X (0 - T₀)) := by
    simpa [zero_sub] using hE_init
  exact no_uniform_unforced_window_for_nonneg_viscous_blowup_of_alpha_lt_2b_add_1
    hN₀ hb hν hα hα2b1 hs hE₀ hT₀ X (fun _ _ => 0) hODE' hX_nn' hE_init' hblowup
    (fun _ _ _ => le_rfl)

end TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity
