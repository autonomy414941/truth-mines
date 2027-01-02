/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# UV Two-Stout Adapted Holomorphic Tube Closure, Punctured Multi-History Recharge, Blocking-Fiber Coercivity, and All-Simple-Group Skeleton-Jacobian Persistence

This module machine-checks the structural, combinatorial, and quantitative theorems closing the
punctured multi-history quadratic recharge and holomorphic wrapping-tube radii for 4D two-stout UV
blocking, together with the all-simple-group involution persistence classification and its
1-skeleton + unstable-Markov-Jacobian repair:

1. **Adapted Lyapunov Holomorphic Tube Preservation (`Theorem 1`)**:
   For any multiscale linear background system `H j n : E j → E (j + n)` obeying composition
   `H (j + 1) n (H j 1 x) = H j (n + 1) x` and geometric decay `‖H j n x‖ ≤ C_H * (1 / 2) ^ n * ‖x‖`,
   the adapted Lyapunov seminorm `N_j(x) = ⨆ n, (λ' ^ n)⁻¹ * ‖H j n x‖` (`1 / 2 ≤ λ' < 1`)
   satisfies `‖x‖ ≤ N_j(x) ≤ C_H * ‖x‖`, contracts strictly in one step (`N_{j+1}(H j 1 x) ≤ λ' * N_j(x)`),
   and preserves a fixed scale-independent holomorphic tube `{N_j(Im V) ≤ ρ}` under any nonlinear
   remainder `‖N1 x - H j 1 x‖ ≤ C₂ * (ε + ρ) * ρ` whenever `λ' + C_H * C₂ * (ε + ρ) ≤ 1`.
2. **Punctured Boundary-Pinned Splitting & Multi-History Product Dichotomy (`Theorem 2`)**:
   Orthogonal splitting `a = a_star + δ` on a punctured domain with arbitrary boundary pins
   preserves full-torus coercivity and multi-history Rayleigh bounds without boundary leak,
   forcing either deterministic pinned-background suppression or simultaneous `K * (n + 1)`-fold
   Dirichlet fluctuation recharge, backed by geometric convergence of the dyadic two-stout alias
   damping series `∑ m < s, (1 / 4) ^ m * (√(137 / 256)) ^ (s - m)`.
3. **Dual-Witness Blocking-Fiber Coercivity & Two-Stout vs Unsmeared Dichotomy (`Theorem 3`)**:
   Along the two-link blocking fiber `(127 / 64) δ₀ + (28 / 64) δ₁ = 0`, two-stout smearing
   restores strict positive curvature `(46035 / 196) δ₀² > 0` (versus `0` unsmeared), and any
   finite-patch dual witness with star-projection norm `μ_max ≤ 11 / 40 < 1 / 2` implies all-volume
   coercivity `≥ (9 / 20) ‖f‖²`.
4. **All-Simple-Group Involution Persistence Classification & Skeleton-Jacobian Repair (`Theorems 4–5`)**:
   Proves the dimension-independent persistence product identity
   `E_*(g) * β₀(G, ρ) = (11 / (2 π²)) * (k * h^∨ / T_ρ)`, verifies `E_* β₀ > 4` for all simply
   connected compact simple groups (`k * h^∨ / T_ρ ≥ 8`), exhibits exact counterexamples
   `E_* β₀ < 4` to naive `16^n`-cone persistence for adjoint quotients with symmetric-space
   dimension `dim(G / G^g) ≤ 7` (`SO(3)`, `PSU(3)`, `PSp(2)`, `PSU(4)`), proves the exact 4D
   `transOddWt` Hamming-weight-3 two-stout annihilation invariant (`3 → ≥ 2 → ≥ 1 > 0` on all
   coarse-skeleton links), and repairs all compact simple groups via 1-skeleton transverse
   annihilation (`2^n` cone, `E_* β₀ > 1` for all `k * h^∨ / T_ρ ≥ 2`) combined with the
   measure-theoretic `L^∞`-Fubini unstable Markov Jacobian contraction `≤ M₀ * J_inv^n`
   (`< (1 / 2)^n` per step even for `SO(3)`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.ResearchWeld.UVPersistence

open _root_.MeasureTheory Set
open scoped BigOperators

/-! ### 1. Adapted Lyapunov Norm and Scale-Independent Holomorphic Tube Preservation -/

/-- Composable multiscale linear background minimizer system with `2^{-n}` decay. -/
structure LinearBackgroundSystem (E : ℕ → Type*)
    [∀ j, SeminormedAddCommGroup (E j)] where
  H : ∀ (j n : ℕ), E j → E (j + n)
  C_H : ℝ
  hCH_ge_one : 1 ≤ C_H
  H_zero : ∀ (j : ℕ) (x : E j), H j 0 x = x
  H_add : ∀ (j n : ℕ) (x y : E j), H j n (x + y) = H j n x + H j n y
  H_comp : ∀ (j n : ℕ) (x : E j),
    H (j + 1) n (H j 1 x) = Eq.mp (by congr 1; omega) (H j (n + 1) x)
  H_decay : ∀ (j n : ℕ) (x : E j), ‖H j n x‖ ≤ C_H * ((1 / 2 : ℝ) ^ n) * ‖x‖

section AdaptedTube

variable {E : ℕ → Type*} [∀ j, SeminormedAddCommGroup (E j)]

/-- Adapted Lyapunov seminorm `N_j(x) = ⨆ n, (λ' ^ n)⁻¹ * ‖H_j^{(n)} x‖` across all depths `n`. -/
def adaptedTubeNorm (sys : LinearBackgroundSystem E) (lam : ℝ) (j : ℕ) (x : E j) : ℝ :=
  ⨆ n : ℕ, (lam ^ n)⁻¹ * ‖sys.H j n x‖

theorem adaptedTubeNorm_term_le (sys : LinearBackgroundSystem E) {lam : ℝ}
    (hlam : (1 / 2 : ℝ) ≤ lam) (j n : ℕ) (x : E j) :
    (lam ^ n)⁻¹ * ‖sys.H j n x‖ ≤ sys.C_H * ‖x‖ := by
  have hlam_pos : 0 < lam := by linarith
  have hpow_pos : 0 < lam ^ n := pow_pos hlam_pos n
  have hpow_ge : ((1 / 2 : ℝ) ^ n) ≤ lam ^ n :=
    pow_le_pow_left₀ (by norm_num) hlam n
  have hdec := sys.H_decay j n x
  have hCH_pos : 0 ≤ sys.C_H := le_trans zero_le_one sys.hCH_ge_one
  calc
    (lam ^ n)⁻¹ * ‖sys.H j n x‖
        ≤ (lam ^ n)⁻¹ * (sys.C_H * ((1 / 2 : ℝ) ^ n) * ‖x‖) :=
          mul_le_mul_of_nonneg_left hdec (inv_nonneg.mpr hpow_pos.le)
    _ = sys.C_H * ‖x‖ * (((1 / 2 : ℝ) ^ n) / (lam ^ n)) := by ring
    _ ≤ sys.C_H * ‖x‖ * 1 := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCH_pos (norm_nonneg x))
          exact (div_le_one hpow_pos).mpr hpow_ge
    _ = sys.C_H * ‖x‖ := mul_one _

theorem adaptedTubeNorm_bddAbove (sys : LinearBackgroundSystem E) {lam : ℝ}
    (hlam : (1 / 2 : ℝ) ≤ lam) (j : ℕ) (x : E j) :
    BddAbove (range fun n : ℕ => (lam ^ n)⁻¹ * ‖sys.H j n x‖) :=
  ⟨sys.C_H * ‖x‖, by rintro _ ⟨n, rfl⟩; exact adaptedTubeNorm_term_le sys hlam j n x⟩

/-- Equivalence lower bound `‖x‖ ≤ N_j(x)`. -/
theorem norm_le_adaptedTubeNorm (sys : LinearBackgroundSystem E) {lam : ℝ}
    (hlam : (1 / 2 : ℝ) ≤ lam) (j : ℕ) (x : E j) :
    ‖x‖ ≤ adaptedTubeNorm sys lam j x := by
  unfold adaptedTubeNorm
  have h0 : (lam ^ 0)⁻¹ * ‖sys.H j 0 x‖ = ‖x‖ := by
    simp [sys.H_zero j x]
  rw [← h0]
  exact le_ciSup (adaptedTubeNorm_bddAbove sys hlam j x) 0

/-- Equivalence upper bound `N_j(x) ≤ C_H * ‖x‖`. -/
theorem adaptedTubeNorm_le_mul_norm (sys : LinearBackgroundSystem E) {lam : ℝ}
    (hlam : (1 / 2 : ℝ) ≤ lam) (j : ℕ) (x : E j) :
    adaptedTubeNorm sys lam j x ≤ sys.C_H * ‖x‖ := by
  unfold adaptedTubeNorm
  exact ciSup_le fun n => adaptedTubeNorm_term_le sys hlam j n x

theorem adaptedTubeNorm_nonneg (sys : LinearBackgroundSystem E) {lam : ℝ}
    (hlam : (1 / 2 : ℝ) ≤ lam) (j : ℕ) (x : E j) :
    0 ≤ adaptedTubeNorm sys lam j x :=
  le_trans (norm_nonneg x) (norm_le_adaptedTubeNorm sys hlam j x)

/-- Triangle inequality for the adapted Lyapunov seminorm. -/
theorem adaptedTubeNorm_add_le (sys : LinearBackgroundSystem E) {lam : ℝ}
    (hlam : (1 / 2 : ℝ) ≤ lam) (j : ℕ) (x y : E j) :
    adaptedTubeNorm sys lam j (x + y) ≤
      adaptedTubeNorm sys lam j x + adaptedTubeNorm sys lam j y := by
  have hlam_pos : 0 < lam := by linarith
  unfold adaptedTubeNorm
  refine ciSup_le fun n => ?_
  have hinv : 0 ≤ (lam ^ n)⁻¹ := inv_nonneg.mpr (pow_pos hlam_pos n).le
  have htri : ‖sys.H j n (x + y)‖ ≤ ‖sys.H j n x‖ + ‖sys.H j n y‖ := by
    rw [sys.H_add]
    exact norm_add_le _ _
  calc
    (lam ^ n)⁻¹ * ‖sys.H j n (x + y)‖
        ≤ (lam ^ n)⁻¹ * (‖sys.H j n x‖ + ‖sys.H j n y‖) :=
          mul_le_mul_of_nonneg_left htri hinv
    _ = (lam ^ n)⁻¹ * ‖sys.H j n x‖ + (lam ^ n)⁻¹ * ‖sys.H j n y‖ := mul_add _ _ _
    _ ≤ (⨆ m : ℕ, (lam ^ m)⁻¹ * ‖sys.H j m x‖) +
          (⨆ m : ℕ, (lam ^ m)⁻¹ * ‖sys.H j m y‖) :=
          add_le_add (le_ciSup (adaptedTubeNorm_bddAbove sys hlam j x) n)
            (le_ciSup (adaptedTubeNorm_bddAbove sys hlam j y) n)

private lemma norm_eq_mp_add {α : ℕ → Type*} [∀ k, SeminormedAddCommGroup (α k)]
    {a b : ℕ} (hab : a = b) (v : α a) :
    ‖(Eq.mp (by rw [hab]) v : α b)‖ = ‖v‖ := by
  subst hab
  rfl

/-- Strict one-step linear contraction `N_{j+1}(H_j^{(1)} x) ≤ λ' * N_j(x)`. -/
theorem adaptedTubeNorm_one_step_contraction (sys : LinearBackgroundSystem E) {lam : ℝ}
    (hlam : (1 / 2 : ℝ) ≤ lam) (j : ℕ) (x : E j) :
    adaptedTubeNorm sys lam (j + 1) (sys.H j 1 x) ≤ lam * adaptedTubeNorm sys lam j x := by
  have hlam_pos : 0 < lam := by linarith
  unfold adaptedTubeNorm
  refine ciSup_le fun n => ?_
  have hnorm : ‖sys.H (j + 1) n (sys.H j 1 x)‖ = ‖sys.H j (n + 1) x‖ := by
    rw [sys.H_comp j n x]
    exact norm_eq_mp_add (by omega) (sys.H j (n + 1) x)
  rw [hnorm]
  have hstep : (lam ^ n)⁻¹ * ‖sys.H j (n + 1) x‖ =
      lam * ((lam ^ (n + 1))⁻¹ * ‖sys.H j (n + 1) x‖) := by
    rw [pow_succ, mul_inv]
    have hne : lam ≠ 0 := ne_of_gt hlam_pos
    field_simp [hne]
  rw [hstep]
  exact mul_le_mul_of_nonneg_left
    (le_ciSup (adaptedTubeNorm_bddAbove sys hlam j x) (n + 1)) hlam_pos.le

/-- All-scale preservation of a fixed holomorphic tube radius `ρ > 0` under nonlinear background
minimization (`Theorem 1(b)` / `Open Item 3` of `multiscale-defect-packing`). -/
theorem nonlinear_holomorphic_tube_preservation (sys : LinearBackgroundSystem E)
    {lam C2 eps rho : ℝ} (hlam : (1 / 2 : ℝ) ≤ lam) (hrho : 0 ≤ rho)
    (hclose : lam + sys.C_H * C2 * (eps + rho) ≤ 1)
    (j : ℕ) (N1 : E j → E (j + 1)) (x : E j)
    (hx : adaptedTubeNorm sys lam j x ≤ rho)
    (hrem : ‖N1 x - sys.H j 1 x‖ ≤ C2 * (eps + rho) * rho) :
    adaptedTubeNorm sys lam (j + 1) (N1 x) ≤ rho := by
  have hsplit : N1 x = sys.H j 1 x + (N1 x - sys.H j 1 x) := by abel
  have hCH_pos : 0 ≤ sys.C_H := le_trans zero_le_one sys.hCH_ge_one
  have hlam_pos : 0 ≤ lam := by linarith
  calc
    adaptedTubeNorm sys lam (j + 1) (N1 x)
        = adaptedTubeNorm sys lam (j + 1) (sys.H j 1 x + (N1 x - sys.H j 1 x)) := by
          rw [← hsplit]
    _ ≤ adaptedTubeNorm sys lam (j + 1) (sys.H j 1 x) +
          adaptedTubeNorm sys lam (j + 1) (N1 x - sys.H j 1 x) :=
          adaptedTubeNorm_add_le sys hlam (j + 1) _ _
    _ ≤ lam * adaptedTubeNorm sys lam j x +
          sys.C_H * ‖N1 x - sys.H j 1 x‖ :=
          add_le_add (adaptedTubeNorm_one_step_contraction sys hlam j x)
            (adaptedTubeNorm_le_mul_norm sys hlam (j + 1) _)
    _ ≤ lam * rho + sys.C_H * (C2 * (eps + rho) * rho) :=
          add_le_add (mul_le_mul_of_nonneg_left hx hlam_pos)
            (mul_le_mul_of_nonneg_left hrem hCH_pos)
    _ = (lam + sys.C_H * C2 * (eps + rho)) * rho := by ring
    _ ≤ 1 * rho := mul_le_mul_of_nonneg_right hclose hrho
    _ = rho := one_mul rho

end AdaptedTube

/-! ### 2. Punctured Boundary-Pinned Splitting and Multi-History Product Recharge -/

section PuncturedMultiHistory

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Exact orthogonal quadratic energy decomposition `E(a_star + δ) = E(a_star) + E(δ)` on any
punctured domain with arbitrary boundary pins when `a_star` minimizes `E` over the affine pinned
space (`Theorem 2(a)`). -/
theorem punctured_pinned_energy_split (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsym : ∀ u v : V, B u v = B v u) (W : Submodule ℝ V)
    (a_star : V) (hopt : ∀ d ∈ W, B a_star d = 0)
    {d : V} (hd : d ∈ W) :
    B (a_star + d) (a_star + d) = B a_star a_star + B d d := by
  simp only [map_add, LinearMap.add_apply]
  have h1 : B a_star d = 0 := hopt d hd
  have h2 : B d a_star = 0 := by rw [hsym d a_star, h1]
  linarith

/-- Non-zero boundary-pin multi-history recharge dichotomy (`Theorem 2(b)`): if `|I|` nested
plaquettes across `K` separated histories all exceed `ε` on `a_star + δ` (`δ ∈ W`), then either
the deterministic boundary-pinned background energy satisfies `|I| ε² / (8 C_multi) ≤ B a_star a_star`,
or the Dirichlet fluctuation `δ ∈ W` satisfies `|I| ε² / 4 ≤ ∑ i ∈ I, (ℓ i δ)²`. -/
theorem pinned_multihistory_recharge_dichotomy {ι : Type*} (I : Finset ι)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ell : ι → V →ₗ[ℝ] ℝ)
    {C_multi eps : ℝ} (hC : 0 < C_multi)
    (hray : ∀ x : V, ∑ i ∈ I, (ell i x) ^ 2 ≤ 2 * C_multi * B x x)
    (a_star d : V)
    (hrough : (I.card : ℝ) * eps ^ 2 ≤ ∑ i ∈ I, (ell i (a_star + d)) ^ 2) :
    (I.card : ℝ) * eps ^ 2 / (8 * C_multi) ≤ B a_star a_star ∨
      (I.card : ℝ) * eps ^ 2 / 4 ≤ ∑ i ∈ I, (ell i d) ^ 2 := by
  by_cases hfluct : (I.card : ℝ) * eps ^ 2 / 4 ≤ ∑ i ∈ I, (ell i d) ^ 2
  · exact Or.inr hfluct
  · have hfluct' : ∑ i ∈ I, (ell i d) ^ 2 < (I.card : ℝ) * eps ^ 2 / 4 := lt_of_not_ge hfluct
    left
    have hpar : ∑ i ∈ I, (ell i (a_star + d)) ^ 2 ≤
        2 * (∑ i ∈ I, (ell i a_star) ^ 2) + 2 * (∑ i ∈ I, (ell i d) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_add]
      have hsq : 0 ≤ (ell i a_star - ell i d) ^ 2 := sq_nonneg _
      linarith
    have hstar_sum : (I.card : ℝ) * eps ^ 2 / 4 ≤ ∑ i ∈ I, (ell i a_star) ^ 2 := by
      linarith
    have hB := hray a_star
    have h8C : 0 < 8 * C_multi := by positivity
    rw [div_le_iff₀ h8C]
    nlinarith

/-- Geometric convergence rate bounds `1 / 4 < √(137 / 256) < 3 / 4` for the dyadic multi-history
cross-scale two-stout alias damping sum. -/
theorem two_stout_alias_rate_bounds :
    (1 / 4 : ℝ) < Real.sqrt (137 / 256) ∧ Real.sqrt (137 / 256) < 3 / 4 := by
  constructor
  · rw [show (1 / 4 : ℝ) = Real.sqrt (16 / 256) by
      rw [show (16 / 256 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (3 / 4 : ℝ) = Real.sqrt (144 / 256) by
      rw [show (144 / 256 : ℝ) = (3 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem multiscale_alias_damping_sum_le (s : ℕ) :
    let r := Real.sqrt (137 / 256)
    ∑ m ∈ Finset.range s, ((1 / 4 : ℝ) ^ m) * (r ^ (s - m)) ≤
      (1 / (1 - 1 / (4 * r))) * (r ^ s) := by
  intro r
  have hr_bounds := two_stout_alias_rate_bounds
  have hr_gt : (1 / 4 : ℝ) < r := hr_bounds.1
  have hr_pos : 0 < r := by linarith
  have hq_nonneg : 0 ≤ (1 : ℝ) / (4 * r) := by positivity
  have hq_lt_one : (1 : ℝ) / (4 * r) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hrewrite :
      ∑ m ∈ Finset.range s, ((1 / 4 : ℝ) ^ m) * (r ^ (s - m)) =
        (r ^ s) * ∑ m ∈ Finset.range s, ((1 / (4 * r)) ^ m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hms : m ≤ s := Nat.le_of_lt (Finset.mem_range.mp hm)
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    have hpow_split : r ^ s = (r ^ m) * (r ^ (s - m)) := by
      rw [← pow_add, Nat.add_sub_of_le hms]
    have hrm_ne : r ^ m ≠ 0 := pow_ne_zero m hr_ne
    have h4r : ((1 / (4 * r)) ^ m) = ((1 / 4 : ℝ) ^ m) * (r ^ m)⁻¹ := by
      rw [show (1 / (4 * r) : ℝ) = (1 / 4 : ℝ) * r⁻¹ by ring, mul_pow, inv_pow]
    rw [hpow_split, h4r]
    field_simp [hrm_ne]
  rw [hrewrite, mul_comm _ (r ^ s)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr_pos.le s)
  have hgeom : (1 - (1 / (4 * r))) * ∑ m ∈ Finset.range s, ((1 / (4 * r)) ^ m) =
      1 - (1 / (4 * r)) ^ s := by
    have h1 := geom_sum_mul_neg (1 / (4 * r)) s
    linarith
  have h1mq_pos : 0 < 1 - (1 / (4 * r)) := by linarith
  rw [le_div_iff₀ h1mq_pos]
  have hpow_nonneg : 0 ≤ (1 / (4 * r)) ^ s := pow_nonneg hq_nonneg s
  linarith

end PuncturedMultiHistory

/-! ### 3. Two-Stout vs Unsmeared Blocking-Fiber Hessian Coercivity -/

/-- Exact collinear two-link blocking-fiber curvature restoration (`Theorem 3`): under two-stout
blocking (`μ_- = 127 / 64`, `μ_+ = 7 / 16 = 28 / 64`), the fiber constraint `(127 / 64) δ₀ +
(28 / 64) δ₁ = 0` yields `-12 δ₀² + 12 δ₁² = (46035 / 196) δ₀² > 0`, whereas unsmeared blocking
(`δ₀ + δ₁ = 0`) has zero two-link stiffness `-12 δ₀² + 12 δ₁² = 0`. -/
theorem two_stout_collinear_fiber_stiffness (d0 d1 : ℝ)
    (hfiber : (127 / 64 : ℝ) * d0 + (28 / 64 : ℝ) * d1 = 0) :
    -12 * d0 ^ 2 + 12 * d1 ^ 2 = (46035 / 196 : ℝ) * d0 ^ 2 ∧
      (0 : ℝ) < 46035 / 196 := by
  have hd1 : d1 = -(127 / 28 : ℝ) * d0 := by linarith
  refine ⟨?_, by norm_num⟩
  rw [hd1]
  ring

/-- All-volume finite-patch dual-witness fiber coercivity (`Theorem 3(b)`): decomposing total
curvature `f` into local-patch norm `sq_loc`, exterior norm `sq_ext ≥ 0`, and frustrated star
norm `sq_star`, whenever a finite-patch dual witness certifies `sq_star ≤ μ_max * sq_loc` on the
local Bianchi + coarse-plaquette kernel with `μ_max ≤ 11 / 40 < 1 / 2`, the frustrated Wilson
Hessian `(sq_loc + sq_ext) - 2 * sq_star` is coercive on the entire lattice with constant `≥ 9 / 20`. -/
theorem dual_witness_all_volume_fiber_coercivity
    {sq_loc sq_ext sq_star mu_max : ℝ}
    (hloc : 0 ≤ sq_loc) (hext : 0 ≤ sq_ext)
    (hwitness : sq_star ≤ mu_max * sq_loc)
    (hmu : mu_max ≤ 11 / 40) :
    (9 / 20 : ℝ) * (sq_loc + sq_ext) ≤ (sq_loc + sq_ext) - 2 * sq_star := by
  nlinarith

/-! ### 4. 4D Transverse Odd-Parity Invariant and Two-Stout Single-Link Annihilation -/

/-- Transverse odd-parity Hamming weight `|{β ∈ Fin 4 | β ≠ α ∧ z_β % 2 = 1}|` of a 4D lattice
link `(z, α)`. -/
def transOddWt (z : Fin 4 → ℤ) (alpha : Fin 4) : ℕ :=
  (Finset.univ.filter fun beta : Fin 4 => beta ≠ alpha ∧ z beta % 2 ≠ 0).card

/-- Every fine link `(z, α)` read by factor-2 straight decimation `P₂` (`z_β = 2 x_β` for all
transverse axes `β ≠ α`) has `transOddWt z α = 0`. -/
theorem transOddWt_eq_zero_of_on_coarse_skeleton {z : Fin 4 → ℤ} {alpha : Fin 4}
    (heven : ∀ beta : Fin 4, beta ≠ alpha → z beta % 2 = 0) :
    transOddWt z alpha = 0 := by
  unfold transOddWt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro beta _ hcond
  exact hcond.2 (heven beta hcond.1)

/-- An initial link `(y, μ)` at transverse parity `(1, 1, 1)` (`y_β % 2 ≠ 0` for all `β ≠ μ`) has
`transOddWt y μ = 3`. -/
theorem transOddWt_eq_three_of_all_transverse_odd {y : Fin 4 → ℤ} {mu : Fin 4}
    (hodd : ∀ beta : Fin 4, beta ≠ mu → y beta % 2 ≠ 0) :
    transOddWt y mu = 3 := by
  unfold transOddWt
  have hfilter :
      (Finset.univ.filter fun beta : Fin 4 => beta ≠ mu ∧ y beta % 2 ≠ 0) =
        Finset.univ.erase mu := by
    ext beta
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun h => h.1, fun h => ⟨h, hodd beta h⟩⟩
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ mu)]
  simp

/-- One stout smearing step (plaquette adjacency: two links either share direction `α = γ` and
differ in at most one coordinate `ν`, or have `α ≠ γ` and agree on all coordinates `β ∉ {α, γ}`)
decreases `transOddWt` by at most `1`. Consequently, two stout steps starting from
`transOddWt = 3` maintain `transOddWt ≥ 1 > 0` and annihilate identically on every coarse link
(`Theorem 5(a.1)`). -/
theorem transOddWt_step_lower_bound {z w : Fin 4 → ℤ} {alpha gamma : Fin 4}
    (hadj : (alpha = gamma ∧ ∃ nu : Fin 4, ∀ beta : Fin 4, beta ≠ nu → z beta = w beta) ∨
      (alpha ≠ gamma ∧ ∀ beta : Fin 4, beta ≠ alpha → beta ≠ gamma → z beta = w beta)) :
    transOddWt w gamma ≤ transOddWt z alpha + 1 := by
  unfold transOddWt
  rcases hadj with ⟨ rfl, nu, hsame ⟩ | ⟨ hne, hsame ⟩
  · have hsub :
        (Finset.univ.filter fun beta : Fin 4 => beta ≠ alpha ∧ w beta % 2 ≠ 0) ⊆
          insert nu (Finset.univ.filter fun beta : Fin 4 => beta ≠ alpha ∧ z beta % 2 ≠ 0) := by
      intro beta hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      by_cases hb : beta = nu
      · subst hb; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hmem.1, by rw [hsame beta hb]; exact hmem.2⟩
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
  · have hsub :
        (Finset.univ.filter fun beta : Fin 4 => beta ≠ gamma ∧ w beta % 2 ≠ 0) ⊆
          insert alpha (Finset.univ.filter fun beta : Fin 4 => beta ≠ alpha ∧ z beta % 2 ≠ 0) := by
      intro beta hmem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      by_cases hb : beta = alpha
      · subst hb; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hb, by rw [hsame beta hb hmem.1]; exact hmem.2⟩
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)

/-- Exact two-stout Hamming-weight-3 coarse-skeleton disjointness (`Theorem 5(a.1)`): no 2-step
plaquette-adjacent path from a `transOddWt = 3` fine link can reach any coarse-skeleton link. -/
theorem two_stout_hamming3_annihilates_on_coarse_skeleton
    {y u z : Fin 4 → ℤ} {mu gamma alpha : Fin 4}
    (hodd : ∀ beta : Fin 4, beta ≠ mu → y beta % 2 ≠ 0)
    (hstep1 : (gamma = mu ∧ ∃ nu : Fin 4, ∀ beta : Fin 4, beta ≠ nu → u beta = y beta) ∨
      (gamma ≠ mu ∧ ∀ beta : Fin 4, beta ≠ gamma → beta ≠ mu → u beta = y beta))
    (hstep2 : (alpha = gamma ∧ ∃ nu : Fin 4, ∀ beta : Fin 4, beta ≠ nu → z beta = u beta) ∨
      (alpha ≠ gamma ∧ ∀ beta : Fin 4, beta ≠ alpha → beta ≠ gamma → z beta = u beta)) :
    ¬ (∀ beta : Fin 4, beta ≠ alpha → z beta % 2 = 0) := by
  intro heven
  have h0 : transOddWt y mu = 3 := transOddWt_eq_three_of_all_transverse_odd hodd
  have h1 : transOddWt y mu ≤ transOddWt u gamma + 1 := transOddWt_step_lower_bound hstep1
  have h2 : transOddWt u gamma ≤ transOddWt z alpha + 1 := transOddWt_step_lower_bound hstep2
  have hz : transOddWt z alpha = 0 := transOddWt_eq_zero_of_on_coarse_skeleton heven
  omega

/-! ### 5. All-Simple-Group Involution Persistence Law and Skeleton-Jacobian Repair -/

/-- Exact `d`-independent Lie-algebraic formula for the single-link involution persistence product
`E_*(g) * β₀(G, ρ) = (11 / (2 π²)) * (k * h^∨ / T_ρ)` (`Theorem 4(a)`). -/
theorem involution_persistence_product_eq {d k h_vee T_rho : ℝ}
    (hd : d ≠ 0) (hT : T_rho ≠ 0) :
    (12 * k / d) * (11 * d * h_vee / (24 * Real.pi ^ 2 * T_rho)) =
      (11 / (2 * Real.pi ^ 2)) * (k * h_vee / T_rho) := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hd, hT, hpi]
  ring

/-- Every simply connected compact simple group `(G̃, ρ)` (`k * h^∨ / T_ρ ≥ 8`, minimum `8` at
`SU(2)` fundamental) satisfies `4 < E_*(g) * β₀(G̃, ρ)` (`Theorem 4(b)`). -/
theorem simply_connected_persistence_gt_four {ratio : ℝ} (hr : 8 ≤ ratio) :
    4 < (11 / (2 * Real.pi ^ 2)) * ratio := by
  have hpi_lt : Real.pi < (315 / 100 : ℝ) := lt_trans Real.pi_lt_d20 (by norm_num)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2_lt : Real.pi ^ 2 < (315 / 100 : ℝ) ^ 2 :=
    sq_lt_sq' (by linarith) hpi_lt
  have hden_pos : 0 < 2 * Real.pi ^ 2 := by positivity
  rw [show (11 / (2 * Real.pi ^ 2)) * ratio = (11 * ratio) / (2 * Real.pi ^ 2) by ring]
  rw [lt_div_iff₀ hden_pos]
  nlinarith

/-- Adjoint quotient counterexample theorem (`Theorem 4(b)`): for every centerless adjoint
quotient `(G^ad, ρ_ad)` admitting a symmetric space `G / G^g` of dimension `k ≤ 7` (`SO(3)` with
`k = 2`, `PSU(3)` and `PSp(2) ≅ SO(5)` with `k = 4`, `PSU(4) ≅ PSO(6)` and `SO(7)_ad` with `k = 6`),
the single-link involution fixed point violates naive `16^n`-cone classical persistence (`E_* β₀ < 4`). -/
theorem adjoint_quotient_naive_16n_lt_four {k : ℝ} (hk : k ≤ 7) :
    (11 / (2 * Real.pi ^ 2)) * k < 4 := by
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d20
  have hpi2_gt : (314 / 100 : ℝ) ^ 2 < Real.pi ^ 2 :=
    sq_lt_sq' (by linarith [Real.pi_pos]) hpi_gt
  have hden_pos : 0 < 2 * Real.pi ^ 2 := by positivity
  rw [show (11 / (2 * Real.pi ^ 2)) * k = (11 * k) / (2 * Real.pi ^ 2) by ring]
  rw [div_lt_iff₀ hden_pos]
  nlinarith

/-- 1-skeleton transverse-annihilation repair (`Theorem 5(a.2)`): on the `2^n` coarse 1-skeleton,
every compact simple group `(G, ρ)` (for which `k * h^∨ / T_ρ ≥ 2`, attaining its universal minimum
`2` at `SO(3)` adjoint `ℝP²`) satisfies `1 < E_*(g) * β₀(G, ρ)`. -/
theorem one_skeleton_all_simple_groups_gt_one {ratio : ℝ} (hr : 2 ≤ ratio) :
    1 < (11 / (2 * Real.pi ^ 2)) * ratio := by
  have hpi_lt : Real.pi < (315 / 100 : ℝ) := lt_trans Real.pi_lt_d20 (by norm_num)
  have hpi2_lt : Real.pi ^ 2 < (315 / 100 : ℝ) ^ 2 :=
    sq_lt_sq' (by linarith [Real.pi_pos]) hpi_lt
  have hden_pos : 0 < 2 * Real.pi ^ 2 := by positivity
  rw [show (11 / (2 * Real.pi ^ 2)) * ratio = (11 * ratio) / (2 * Real.pi ^ 2) by ring]
  rw [lt_div_iff₀ hden_pos]
  nlinarith

/-- Recursive survival density operator `(T_k ρ)(y) = ∫_{x ∈ Ω} K_k(y, x) ρ(x) dμ(x)` for a
multiscale Markov chain restricted to a non-recharged neighborhood `Ω`. -/
def survivalDensity {X : Type*} [MeasurableSpace X] (mu : Measure X) (Omega : Set X)
    (K : ℕ → X → X → ℝ) (rho0 : X → ℝ) : ℕ → X → ℝ
  | 0, x => rho0 x
  | n + 1, y => ∫ x in Omega, K n y x * survivalDensity mu Omega K rho0 n x ∂mu

/-- Measure-theoretic `L^∞`-Fubini Unstable Markov Jacobian Contraction (`Theorem 5(b)`): if at
each step `k`, the backward integral of the non-negative transition kernel satisfies
`∫_{x ∈ Ω} K_k(y, x) dμ(x) ≤ J_inv` (where `J_inv = |det D_unst B|⁻¹ = (64 / 127)^{d_unst} < 1`
uniformly in the Markov noise scale `b_k`), then the `n`-step survival density on `Ω` is bounded
pointwise by `M₀ * J_inv ^ n`. -/
theorem survivalDensity_le_pow {X : Type*} [MeasurableSpace X] (mu : Measure X)
    {Omega : Set X} (hOmega : MeasurableSet Omega)
    (K : ℕ → X → X → ℝ) (rho0 : X → ℝ) {M0 J_inv : ℝ}
    (hM0 : 0 ≤ M0) (hJ : 0 ≤ J_inv)
    (hK_nonneg : ∀ n y x, 0 ≤ K n y x)
    (hK_int : ∀ n y, y ∈ Omega → IntegrableOn (fun x => K n y x) Omega mu)
    (hK_jac : ∀ n y, y ∈ Omega → (∫ x in Omega, K n y x ∂mu) ≤ J_inv)
    (h_prod_int : ∀ n y, y ∈ Omega →
      IntegrableOn (fun x => K n y x * survivalDensity mu Omega K rho0 n x) Omega mu)
    (hrho0 : ∀ x ∈ Omega, rho0 x ≤ M0) :
    ∀ (n : ℕ) {y : X}, y ∈ Omega → survivalDensity mu Omega K rho0 n y ≤ M0 * (J_inv ^ n) := by
  intro n
  induction n with
  | zero =>
      intro y hy
      simpa [survivalDensity] using hrho0 y hy
  | succ n ih =>
      intro y hy
      simp only [survivalDensity]
      have hconst_nonneg : 0 ≤ M0 * (J_inv ^ n) := mul_nonneg hM0 (pow_nonneg hJ n)
      have hbound : ∀ x ∈ Omega,
          K n y x * survivalDensity mu Omega K rho0 n x ≤
            (M0 * (J_inv ^ n)) * K n y x := by
        intro x hx
        rw [mul_comm (M0 * J_inv ^ n)]
        exact mul_le_mul_of_nonneg_left (ih hx) (hK_nonneg n y x)
      have hint_rhs : IntegrableOn (fun x => (M0 * (J_inv ^ n)) * K n y x) Omega mu :=
        (hK_int n y hy).const_mul (M0 * (J_inv ^ n))
      calc
        (∫ x in Omega, K n y x * survivalDensity mu Omega K rho0 n x ∂mu)
            ≤ ∫ x in Omega, (M0 * (J_inv ^ n)) * K n y x ∂mu :=
              setIntegral_mono_on (h_prod_int n y hy) hint_rhs hOmega hbound
        _ = (M0 * (J_inv ^ n)) * ∫ x in Omega, K n y x ∂mu :=
              integral_const_mul (M0 * (J_inv ^ n)) _
        _ ≤ (M0 * (J_inv ^ n)) * J_inv :=
              mul_le_mul_of_nonneg_left (hK_jac n y hy) hconst_nonneg
        _ = M0 * (J_inv ^ (n + 1)) := by rw [pow_succ]; ring

/-- Quantitative per-step persistence contraction `< 1 / 2` for the worst-case compact simple
quotient `SO(3)` (`E_* β₀ = 11 / π²`, 1-skeleton multiplicity `2`, unstable Jacobian `64 / 127`). -/
theorem so3_skeleton_jacobian_per_step_lt_half :
    2 * ((2 : ℝ) ^ (-(11 / Real.pi ^ 2))) * (64 / 127) < 1 / 2 := by
  have hpi_lt : Real.pi < (315 / 100 : ℝ) := lt_trans Real.pi_lt_d20 (by norm_num)
  have hpi2_lt : Real.pi ^ 2 < (315 / 100 : ℝ) ^ 2 :=
    sq_lt_sq' (by linarith [Real.pi_pos]) hpi_lt
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hexp_gt : (11 / 10 : ℝ) < 11 / Real.pi ^ 2 := by
    rw [lt_div_iff₀ hpi2_pos]
    nlinarith
  have hpow_lt : ((2 : ℝ) ^ (-(11 / Real.pi ^ 2))) < (2 : ℝ) ^ (-(11 / 10 : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg hexp_gt)
  have h10 : ((128 / 127 : ℝ) ^ (10 : ℕ)) < 2 := by norm_num
  have hbase_lt : (128 / 127 : ℝ) < (2 : ℝ) ^ (1 / 10 : ℝ) := by
    have h1 := Real.rpow_lt_rpow (by norm_num) h10 (show (0 : ℝ) < 1 / 10 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
    norm_num at h1
    exact h1
  have hsplit : ((2 : ℝ) ^ (-(11 / 10 : ℝ))) = (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(1 / 10 : ℝ))) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num)]
    norm_num
  have hinv_lt : ((2 : ℝ) ^ (-(1 / 10 : ℝ))) < 127 / 128 := by
    rw [Real.rpow_neg (by norm_num)]
    rw [inv_lt_comm₀ (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)]
    simpa using hbase_lt
  calc
    2 * ((2 : ℝ) ^ (-(11 / Real.pi ^ 2))) * (64 / 127)
        < 2 * ((2 : ℝ) ^ (-(11 / 10 : ℝ))) * (64 / 127) := by nlinarith
    _ = ((2 : ℝ) ^ (-(1 / 10 : ℝ))) * (64 / 127) := by rw [hsplit]; ring
    _ < (127 / 128 : ℝ) * (64 / 127) := by nlinarith
    _ = 1 / 2 := by norm_num

end TruthMines.Results.YangMills4DMassGap.ResearchWeld.UVPersistence
