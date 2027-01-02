module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic
public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.Rational

/-!
# Charged-Transfer Box-Size & `Λ₄` Ceilings (with Periodic-Torus Counterexample & Repair), Opposite-Face Cube Plaquette-Pair Foil, 2-Stout Brillouin `63281 / 14280` & `γ_* > 2.507` Stability, and 3-Point Reflection-Positivity Non-Wick Cumulant Lower Bound

Machine-checked Lean 4 formalization across Pieces 2a, 3, and 7 of the 4D Yang–Mills existence
and mass-gap program, grounded directly in `Lattice4DWilson` (`GaugeConfig`, `Plaquette4D`,
`plaquetteHolonomy`, `gaugeTransform`) and `SU2WilsonBessel` (`modifiedBesselI`, `normalizedRatio`,
`normalizedRatio_mem_rationalBounds`):

1. **Section 1 (Actual `𝔰𝔲(2)` Matrix Double-Commutator, Modified-Bessel Riccati Barriers, Charged-Transfer `b < 0.19 L²` & `Λ₄` Ceilings, Periodic-Torus Counterexample, and Unconditional `b ≥ 2.55` Repair)**:
   - `su2_pauli_double_commutator_traceless_identity`: on `Matrix (Fin 2) (Fin 2) ℂ`, the three
     anti-Hermitian generators `τ₁ = i σ₁, τ₂ = i σ₂, τ₃ = i σ₃` satisfy
     `∑_{j=1}^3 [τ_j, A] τ_j = 4 (A - (Tr A / 2) I₂)` for all `A` (and `= 4 M` when `Tr M = 0`).
   - `bessel_ratio_riccati_ode_and_global_barriers`: on `q(β) = SU2WilsonBessel.normalizedRatio 1 β`
     (`= I₂(β) / I₁(β)`), proves the exact Riccati ODE `q'(β) = 1 - q(β)^2 - (3 / β) q(β)`, the
     global lower barrier `1 - 3 / (2 β) < q(β)` (`∀ β > 0`), the global upper barrier
     `q(β) < 1 - 3 / (2 β) + 1 / (2 β^2)` (`∀ β ≥ 83 / 10`), the Turán inequality
     `β^2 (1 - q(β)^2) - 3 β q(β) > 2 / 3`, and strict monotonicity of `q(β) + 2 / (3 β)` on
     `[83 / 10, ∞)`.
   - `renyi_spectral_sum_threshold_0646`: `α_L ≤ 121 / 1000` forces `e^{-121/1000} > 7 / 8` and
     total excited spectral sum `S = ∑ r_i < 646 / 10000 = 0.0646`.
   - `charged_transfer_vacuum_vs_periodic_torus_counterexample_and_repair`:
     (a) under the infinite-cylinder vacuum-norm bound `‖H₀ Ω₀‖^2 ≥ 1 / 4`, proves `α₄(b) > 0.121`
         for all `b ≥ 2.075` (`β ≥ 8.3`) and `α_L(b) ≤ 0.121 ⟹ b < 0.19 L^2` (`∀ L ≥ 4`);
     (b) constructs an explicit 9-state `(ℤ/2ℤ)^3`-graded, `S₃`-cubic-symmetric reflection-positive
         transfer operator and block-off-diagonal contraction `H₀` (`‖H₀‖_op ≤ 1`) at `z = 37 / 125`
         having `α₄ < 0.121` and thermal expectation `m = 1 / 4` yet `𝔼[H₀ H₁] > q(8.3)^4 / 4`,
         refuting the unprojected periodic-torus reduction at `b = 2.075`;
     (c) restores the exact thermal-to-vacuum correction `w₀ = (1 + S) m - U₀ - W_tot` to prove
         unconditionally from `m = 𝔼_{L^4}[H₀^2] ≥ 1 / 4` alone that `α₄(b) > 0.121` for all
         `b ≥ 51 / 20 = 2.55` (`β ≥ 51 / 5`) and `α_L(b) ≤ 0.121 ⟹ b < (213 / 1000) L^2` (`∀ L ≥ 4`).

2. **Section 2 (Opposite-Face Cube Plaquette-Pair Continuous-Gauge-Invariant Foil on `Lattice4DWilson`)**:
   - `opposite_face_cube_plaquette_pair_gauge_invariance_and_z2_parity`: defines the opposite-face
     3-cube plaquette-pair action `oppositeFaceCubePairAction κ U` directly on `GaugeConfig N L`
     and proves exact local `SU(N)` gauge invariance under `gaugeTransform g U` plus global `ℤ₂`
     plaquette-sign flip invariance.
   - `kappa_512_cube_pair_foil_mutual_info_and_renyi_lower_bound`: zero-float rational certificate
     at `κ = 512` (`η < 2^{-140}`) and `M`-channel binary symmetric mutual-information theorem
     proving `I_L > 10` for all `L ≥ 4` (`M = L^2 - 1 ≥ 15`) whenever `0 < ε ≤ 2^{-140}`.

3. **Section 3 (Iterated 2-Stout vs. 1-Stout Continuous 4D Brillouin Bounds `63281 / 14280`, Worst-Offset `γ_* > 2.507 > 2`, Extensive-Stability `L^q` Moments, and 3-Point RP Non-Wick Witness)**:
   - `brillouin_alias_s2_continuous_zone_sharp_bounds`: exact sum-of-even-powers factorization on
     all `v ∈ [0, 4]^4`, proving `1 / 2 ≤ S₂^{(1)}(v) ≤ 7 / 8` and `1 / 8 ≤ S₂^{(2)}(v) ≤ 137 / 256`.
   - `brillouin_alias_s1_continuous_cube_max_and_all_depth_stout_stability`: zero-calculus 4-axis
     endpoint-secant proof over all `v ∈ [0, 2]^4` that `S₁^{(1)}(v) ≤ 1289 / 7680` and
     `S₁^{(2)}(v) ≤ 49001 / 491520` (attained at `(0, 2, 0, 0)`), giving uniform all-depth
     covariance bounds `K₁ = 1349 / 60` and `K₂ = 63281 / 14280`.
   - `two_stout_vs_one_stout_lazy_walk_worst_offset_exponent`: spectral Perron–Frobenius analysis
     of `M_lazy = (1 / 128) !![53, 3; 10, 10]` (`ϱ_+ = (63 + √1969) / 256`) and zero-float proof
     that `γ_* = -2 log₂ ϱ_+ > 2507 / 1000 > 2` while `γ₁ = 2 log₂(8 / 5) < 1357 / 1000 < 2`.
   - `extensive_stability_lq_moment_bound_and_constant_flux_peierls_foil`: `𝔼[e^{α β X}] ≤ e^{C₀}`
     implies `𝔼[X^q] ≤ (q / (e α β))^q e^{C₀}`, whereas constant curvature `θ_L = 2π / L^2` with
     `β_L = L^5` has empty fixed-threshold defect set for large `L` while `β_L (1 - cos θ_L) → +∞`.
   - `three_point_rp_cauchy_schwarz_fourth_cumulant_lower_bound`: reflection-positivity Cauchy–Schwarz
     inequality `κ₄(E₁, E₂, θ E₂, θ E₁) ≥ κ₃(E₁, E₂, θ Y)^2 / κ₂(Y, θ Y) - κ₂(E₁, θ E₂)^2 - κ₂(E₁, θ E₁) κ₂(E₂, θ E₂)`.
   - `collinear_point_bump_non_wick_witness_and_af23_eps008_stability`: zero-float proof that the
     collinear point-bump witness captures `> 7883 / 10000` of `κ_{4,free} = 169 / 576`
     (`ℛ_free = 169 / 46656`) and satisfies `ℛ > (1 / 2) ℛ_free` for all relative 2-pt/3-pt
     errors `0 ≤ ε ≤ 2 / 25 = 0.08`.
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.ChargedTransferStoutAndThreePointRP

open scoped BigOperators Matrix
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

noncomputable section

/-! ## Elementary Degree-6 Rational Exponential Sandwich and Reusable ODE Barrier Lemma -/

/-- Degree-6 Taylor polynomial of `exp x`. -/
def expPoly6 (x : ℝ) : ℝ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720

private lemma expPoly6_sandwich (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    expPoly6 x ≤ Real.exp x ∧ Real.exp x ≤ expPoly6 x + x ^ 7 / 4320 := by
  have h_poly_deriv : ∀ t : ℝ,
      HasDerivAt expPoly6
        (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120) t := by
    intro t
    unfold expPoly6
    have hd1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
    have hd2 : HasDerivAt (fun y : ℝ => y) 1 t := hasDerivAt_id' t
    have hd3 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) (t / 1) t :=
      ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).congr_deriv (by ring)
    have hd4 : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (t ^ 2 / 2) t :=
      ((hasDerivAt_pow 3 t).div_const (6 : ℝ)).congr_deriv (by ring)
    have hd5 : HasDerivAt (fun y : ℝ => y ^ 4 / 24) (t ^ 3 / 6) t :=
      ((hasDerivAt_pow 4 t).div_const (24 : ℝ)).congr_deriv (by ring)
    have hd6 : HasDerivAt (fun y : ℝ => y ^ 5 / 120) (t ^ 4 / 24) t :=
      ((hasDerivAt_pow 5 t).div_const (120 : ℝ)).congr_deriv (by ring)
    have hd7 : HasDerivAt (fun y : ℝ => y ^ 6 / 720) (t ^ 5 / 120) t :=
      ((hasDerivAt_pow 6 t).div_const (720 : ℝ)).congr_deriv (by ring)
    exact ((((((hd1.add hd2).add hd3).add hd4).add hd5).add hd6).add hd7).congr_deriv (by ring)
  have h_neg_exp : ∀ t : ℝ, HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-t)) t := by
    intro t
    exact ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  refine ⟨?_, ?_⟩
  · let f_lo : ℝ → ℝ := fun t => Real.exp (-t) * expPoly6 t
    have hf_d : ∀ t : ℝ, HasDerivAt f_lo (-Real.exp (-t) * (t ^ 6 / 720)) t := fun t =>
      ((h_neg_exp t).mul (h_poly_deriv t)).congr_deriv (by unfold expPoly6; ring)
    have hf_anti : AntitoneOn f_lo (Set.Icc 0 x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
        (fun t _ => (hf_d t).continuousAt.continuousWithinAt)
        (fun t _ => (hf_d t).differentiableAt.differentiableWithinAt) ?_
      intro t ht; rw [(hf_d t).deriv]
      have ht0 : 0 ≤ t := (interior_subset ht).1
      have hexp : 0 ≤ Real.exp (-t) := le_of_lt (Real.exp_pos (-t))
      have ht6 : 0 ≤ t ^ 6 / 720 := by positivity
      nlinarith
    have h_le := hf_anti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    have hf0 : f_lo 0 = 1 := by dsimp [f_lo, expPoly6]; norm_num
    rw [hf0] at h_le
    have hmul := mul_le_mul_of_nonneg_left h_le (le_of_lt (Real.exp_pos x))
    have hcancel : Real.exp x * f_lo x = expPoly6 x := by
      dsimp [f_lo]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  · let f_hi : ℝ → ℝ := fun t => Real.exp (-t) * (expPoly6 t + t ^ 7 / 4320)
    have hf_d : ∀ t : ℝ, HasDerivAt f_hi (Real.exp (-t) * (t ^ 6 * (1 - t) / 4320)) t := by
      intro t
      have hd8 : HasDerivAt (fun y : ℝ => y ^ 7 / 4320) (7 * t ^ 6 / 4320) t :=
        ((hasDerivAt_pow 7 t).div_const (4320 : ℝ)).congr_deriv (by ring)
      exact ((h_neg_exp t).mul ((h_poly_deriv t).add hd8)).congr_deriv
        (by simp only [Pi.add_apply, expPoly6]; ring)
    have hf_mono : MonotoneOn f_hi (Set.Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun t _ => (hf_d t).continuousAt.continuousWithinAt)
        (fun t _ => (hf_d t).differentiableAt.differentiableWithinAt) ?_
      intro t ht; rw [(hf_d t).deriv]
      have ht0 : 0 ≤ t := (interior_subset ht).1
      have htx : t ≤ x := (interior_subset ht).2
      have h1mt : 0 ≤ 1 - t := by linarith
      positivity
    have h_ge := hf_mono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    have hf0 : f_hi 0 = 1 := by dsimp [f_hi, expPoly6]; norm_num
    rw [hf0] at h_ge
    have hmul := mul_le_mul_of_nonneg_left h_ge (le_of_lt (Real.exp_pos x))
    have hcancel : Real.exp x * f_hi x = expPoly6 x + x ^ 7 / 4320 := by
      dsimp [f_hi]; rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith

/-- Reusable ODE zero-crossing positivity barrier: if `f a > 0`, `f` has continuous derivative `f'`
on `[a, ∞)`, and `f' t > 0` whenever `t ≥ a` and `f t = 0`, then `f b > 0` for all `b ≥ a`. -/
private lemma strict_pos_on_Ici_of_deriv_pos_at_zero
    (f f' : ℝ → ℝ) (a : ℝ)
    (hf0 : 0 < f a)
    (hfd : ∀ t ≥ a, HasDerivAt f (f' t) t)
    (hf'_cont : ∀ t ≥ a, ContinuousAt f' t)
    (hcross : ∀ t ≥ a, f t = 0 → 0 < f' t) :
    ∀ b ≥ a, 0 < f b := by
  intro b hab
  by_contra hnb
  have hfb : f b ≤ 0 := not_lt.mp hnb
  let S : Set ℝ := {t : ℝ | a ≤ t ∧ t ≤ b ∧ f t ≤ 0}
  have hS_ne : S.Nonempty := ⟨b, hab, le_rfl, hfb⟩
  have hS_bdd : BddBelow S := ⟨a, fun _ ht => ht.1⟩
  let t₀ := sInf S
  have ha_le : a ≤ t₀ := le_csInf hS_ne (fun _ ht => ht.1)
  have ht₀_le : t₀ ≤ b := csInf_le hS_bdd ⟨hab, le_rfl, hfb⟩
  have hf_cont₀ : ContinuousAt f t₀ := (hfd t₀ ha_le).continuousAt
  -- Show `f t₀ ≤ 0`:
  have hft₀_le : f t₀ ≤ 0 := by
    by_contra hpos
    have hpos' : 0 < f t₀ := not_le.mp hpos
    rcases Metric.continuousAt_iff.mp hf_cont₀ (f t₀ / 2) (half_pos hpos') with ⟨δ, hδ, hball⟩
    have h_lower : t₀ + δ ≤ t₀ := by
      refine le_csInf hS_ne (fun t ht => ?_)
      have ht0_t : t₀ ≤ t := csInf_le hS_bdd ht
      by_contra hlt
      have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        linarith
      have hft_close : |f t - f t₀| < f t₀ / 2 := by
        simpa [Real.dist_eq] using hball hdist
      have : 0 < f t := by linarith [(abs_lt.mp hft_close).1]
      linarith [ht.2.2]
    linarith
  have ha_lt : a < t₀ := by
    rcases eq_or_lt_of_le ha_le with heq | hlt
    · rw [← heq] at hft₀_le
      linarith
    · exact hlt
  -- Show `0 ≤ f t₀`, hence `f t₀ = 0`:
  have hft₀_eq : f t₀ = 0 := by
    rcases lt_or_eq_of_le hft₀_le with hneg | heq
    · rcases Metric.continuousAt_iff.mp hf_cont₀ (-f t₀ / 2) (by linarith) with ⟨δ, hδ, hball⟩
      let t₁ := max a (t₀ - δ / 2)
      have ha_t₁ : a ≤ t₁ := le_max_left _ _
      have ht₁_lt : t₁ < t₀ := max_lt ha_lt (by linarith)
      have hdist : dist t₁ t₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have : t₀ - δ / 2 ≤ t₁ := le_max_right _ _
        linarith
      have hft₁_close : |f t₁ - f t₀| < -f t₀ / 2 := by
        simpa [Real.dist_eq] using hball hdist
      have hft₁_le : f t₁ ≤ 0 := by linarith [(abs_lt.mp hft₁_close).2]
      have ht₁_mem : t₁ ∈ S := ⟨ha_t₁, le_trans (le_of_lt ht₁_lt) ht₀_le, hft₁_le⟩
      have : t₀ ≤ t₁ := csInf_le hS_bdd ht₁_mem
      linarith
    · exact heq
  -- At `t₀`, `f' t₀ > 0`; continuity of `f'` makes `f' ≥ f' t₀ / 2 > 0` on `[t₁, t₀]`:
  have hfp_pos : 0 < f' t₀ := hcross t₀ ha_le hft₀_eq
  rcases Metric.continuousAt_iff.mp (hf'_cont t₀ ha_le) (f' t₀ / 2) (half_pos hfp_pos) with
    ⟨δ, hδ, hball⟩
  let t₁ := max a (t₀ - δ / 2)
  have ha_t₁ : a ≤ t₁ := le_max_left _ _
  have ht₁_lt : t₁ < t₀ := max_lt ha_lt (by linarith)
  let g : ℝ → ℝ := fun t => f t - (f' t₀ / 2) * t
  have hg_mono : MonotoneOn g (Set.Icc t₁ t₀) := by
    have hgd : ∀ t ∈ Set.Icc t₁ t₀, HasDerivAt g (f' t - f' t₀ / 2) t := fun t ht =>
      (hfd t (le_trans ha_t₁ ht.1)).sub
        (((hasDerivAt_id' t).const_mul (f' t₀ / 2)).congr_deriv (by ring))
    refine monotoneOn_of_deriv_nonneg (convex_Icc t₁ t₀)
      (fun t ht => (hgd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hgd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht_icc := interior_subset ht
    rw [(hgd t ht_icc).deriv]
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [ht_icc.2])]
      have : t₀ - δ / 2 ≤ t₁ := le_max_right _ _
      linarith [ht_icc.1]
    have hclose : |f' t - f' t₀| < f' t₀ / 2 := by
      simpa [Real.dist_eq] using hball hdist
    linarith [(abs_lt.mp hclose).1]
  have hle := hg_mono ⟨le_rfl, le_of_lt ht₁_lt⟩ ⟨le_of_lt ht₁_lt, le_rfl⟩ (le_of_lt ht₁_lt)
  dsimp [g] at hle
  have hft₁_neg : f t₁ < 0 := by nlinarith [hft₀_eq, hfp_pos, ht₁_lt]
  have ht₁_mem : t₁ ∈ S := ⟨ha_t₁, le_trans (le_of_lt ht₁_lt) ht₀_le, le_of_lt hft₁_neg⟩
  have : t₀ ≤ t₁ := csInf_le hS_bdd ht₁_mem
  linarith

/-! ## Section 1: `𝔰𝔲(2)` Matrix Double-Commutator, Modified-Bessel Riccati Barriers, and Charged-Transfer Bounds -/

/-- Anti-Hermitian `𝔰𝔲(2)` basis matrix `τ₁ = i σ₁`. -/
def su2Tau1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]

/-- Anti-Hermitian `𝔰𝔲(2)` basis matrix `τ₂ = i σ₂`. -/
def su2Tau2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- Anti-Hermitian `𝔰𝔲(2)` basis matrix `τ₃ = i σ₃`. -/
def su2Tau3 : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]

/-- Actual `2 × 2` complex matrix double-commutator Casimir identity on `𝔰𝔲(2)` (`Section 1`):
1. Each `τ_j` (`j = 1, 2, 3`) is traceless and satisfies `τ_j^2 = -I₂`.
2. For every `A : Matrix (Fin 2) (Fin 2) ℂ`,
   `∑_{j=1}^3 (τ_j A - A τ_j) τ_j = 4 • (A - (A.trace / 2) • I₂)`.
3. In particular, whenever `A.trace = 0`, `∑_{j=1}^3 (τ_j A - A τ_j) τ_j = (4 : ℂ) • A`. -/
public theorem su2_pauli_double_commutator_traceless_identity :
    (su2Tau1.trace = 0 ∧ su2Tau2.trace = 0 ∧ su2Tau3.trace = 0 ∧
      su2Tau1 * su2Tau1 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      su2Tau2 * su2Tau2 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      su2Tau3 * su2Tau3 = -(1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      (su2Tau1 * A - A * su2Tau1) * su2Tau1 +
        (su2Tau2 * A - A * su2Tau2) * su2Tau2 +
        (su2Tau3 * A - A * su2Tau3) * su2Tau3 =
      (4 : ℂ) • (A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) ∧
    (∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.trace = 0 →
      (su2Tau1 * M - M * su2Tau1) * su2Tau1 +
        (su2Tau2 * M - M * su2Tau2) * su2Tau2 +
        (su2Tau3 * M - M * su2Tau3) * su2Tau3 = (4 : ℂ) • M) := by
  have h_props :
      su2Tau1.trace = 0 ∧ su2Tau2.trace = 0 ∧ su2Tau3.trace = 0 ∧
      su2Tau1 * su2Tau1 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      su2Tau2 * su2Tau2 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      su2Tau3 * su2Tau3 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [su2Tau1, Matrix.trace, Fin.sum_univ_two]
    · simp [su2Tau2, Matrix.trace, Fin.sum_univ_two]
    · simp [su2Tau3, Matrix.trace, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [su2Tau1, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [su2Tau2, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [su2Tau3, Matrix.mul_apply, Fin.sum_univ_two]
  have h_gen : ∀ A : Matrix (Fin 2) (Fin 2) ℂ,
      (su2Tau1 * A - A * su2Tau1) * su2Tau1 +
        (su2Tau2 * A - A * su2Tau2) * su2Tau2 +
        (su2Tau3 * A - A * su2Tau3) * su2Tau3 =
      (4 : ℂ) • (A - (A.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    intro A
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [su2Tau1, su2Tau2, su2Tau3, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Matrix.trace, Fin.sum_univ_two]
       ring_nf
       simp [Complex.I_sq]
       ring)
  refine ⟨h_props, h_gen, ?_⟩
  intro M hM
  rw [h_gen M, hM, zero_div, zero_smul, sub_zero]

/-- Exact Riccati ODE, two-sided analytical barriers, Turán curvature inequality, and strict
monotonicity of `q(β) + 2 / (3 β)` on `[83 / 10, ∞)` for the actual modified Bessel ratio
`q(β) = SU2WilsonBessel.normalizedRatio 1 β = modifiedBesselI 2 β / modifiedBesselI 1 β`:
1. For all `β > 0`, `normalizedRatio 1 β = modifiedBesselI 2 β / modifiedBesselI 1 β` and
   `HasDerivAt (normalizedRatio 1) (1 - q(β)^2 - (3 / β) * q(β)) β`.
2. For all `β > 0`, `1 - 3 / (2 * β) < normalizedRatio 1 β`.
3. At `β₀ = 83 / 10` (`b = 2.075`), `82547 / 100000 < normalizedRatio 1 (83 / 10)` and
   `normalizedRatio 1 (83 / 10) < 82556 / 100000`; at `β₁ = 51 / 5` (`b = 2.55`),
   `856 / 1000 < normalizedRatio 1 (51 / 5)`.
4. For all `β ≥ 83 / 10`, `normalizedRatio 1 β < 1 - 3 / (2 * β) + 1 / (2 * β^2)` and
   `2 / 3 < β^2 * (1 - (normalizedRatio 1 β)^2) - 3 * β * normalizedRatio 1 β`.
5. Consequently, `β ↦ normalizedRatio 1 β + 2 / (3 * β)` is strictly increasing on `[83 / 10, ∞)`. -/
public theorem bessel_ratio_riccati_ode_and_global_barriers :
    (∀ β : ℝ, 0 < β →
      normalizedRatio 1 β = modifiedBesselI 2 β / modifiedBesselI 1 β ∧
      HasDerivAt (normalizedRatio 1)
        (1 - (normalizedRatio 1 β) ^ 2 - (3 / β) * normalizedRatio 1 β) β) ∧
    (∀ β : ℝ, 0 < β → 1 - 3 / (2 * β) < normalizedRatio 1 β) ∧
    ((82547 / 100000 : ℝ) < normalizedRatio 1 (83 / 10) ∧
      normalizedRatio 1 (83 / 10) < (82556 / 100000 : ℝ) ∧
      (856 / 1000 : ℝ) < normalizedRatio 1 (51 / 5)) ∧
    (∀ β : ℝ, (83 / 10 : ℝ) ≤ β →
      normalizedRatio 1 β < 1 - 3 / (2 * β) + 1 / (2 * β ^ 2) ∧
      (2 / 3 : ℝ) < β ^ 2 * (1 - (normalizedRatio 1 β) ^ 2) - 3 * β * normalizedRatio 1 β) ∧
    StrictMonoOn (fun β : ℝ => normalizedRatio 1 β + 2 / (3 * β)) (Set.Ici (83 / 10 : ℝ)) := by
  have hq_eq_adj : normalizedRatio 1 = adjacentRatio 1 := by
    funext β
    simp [normalizedRatio]
  -- 1. Riccati ODE `q'(β) = 1 - q(β)^2 - (3 / β) q(β)` for `β > 0`:
  have h_ode : ∀ β : ℝ, 0 < β →
      HasDerivAt (normalizedRatio 1)
        (1 - (normalizedRatio 1 β) ^ 2 - (3 / β) * normalizedRatio 1 β) β := by
    intro β hβ
    rw [hq_eq_adj]
    have hm0_pos : 0 < angularMoment 1 0 β := angularMoment_zero_pos 1 β
    have hdiv := (hasDerivAt_angularMoment 1 1 β).div (hasDerivAt_angularMoment 1 0 β) hm0_pos.ne'
    have h_sq := angularMoment_sq_add_succ 1 β
    have h_rec := angularMoment_first_recurrence 1 β
    push_cast at h_rec
    have hm2_eq : angularMoment 1 2 β =
        angularMoment 1 0 β - (3 * angularMoment 1 1 β) / β := by
      have h20 : angularMoment 2 0 β = (3 * angularMoment 1 1 β) / β := by
        rw [eq_div_iff hβ.ne']
        linarith
      linarith
    have h_val :
        (angularMoment 1 2 β * angularMoment 1 0 β -
          angularMoment 1 1 β * angularMoment 1 1 β) / (angularMoment 1 0 β) ^ 2 =
        1 - (adjacentRatio 1 β) ^ 2 - (3 / β) * adjacentRatio 1 β := by
      unfold adjacentRatio
      rw [hm2_eq]
      field_simp [hm0_pos.ne', hβ.ne']
      ring
    exact hdiv.congr_deriv h_val
  have hq_cont : ∀ β : ℝ, 0 < β → ContinuousAt (normalizedRatio 1) β :=
    fun β hβ => (h_ode β hβ).continuousAt
  -- 2. Global lower barrier `1 - 3 / (2 * β) < normalizedRatio 1 β` for all `β > 0`:
  have h_lower : ∀ β : ℝ, 0 < β → 1 - 3 / (2 * β) < normalizedRatio 1 β := by
    intro β hβ
    by_cases hle : β ≤ (3 / 2 : ℝ)
    · have h1 : 1 - 3 / (2 * β) ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ (by positivity : 0 < 2 * β)]
        linarith
      exact lt_of_le_of_lt h1 (normalizedRatio_pos 1 hβ)
    · have hgt : (3 / 2 : ℝ) ≤ β := le_of_lt (not_le.mp hle)
      let f1 : ℝ → ℝ := fun t => normalizedRatio 1 t - (1 - 3 / (2 * t))
      let f1' : ℝ → ℝ := fun t =>
        (1 - (normalizedRatio 1 t) ^ 2 - (3 / t) * normalizedRatio 1 t) - 3 / (2 * t ^ 2)
      have hf1_0 : 0 < f1 (3 / 2) := by
        dsimp [f1]
        have : (1 : ℝ) - 3 / (2 * (3 / 2)) = 0 := by norm_num
        rw [this, sub_zero]
        exact normalizedRatio_pos 1 (by norm_num)
      have hf1_d : ∀ t ≥ (3 / 2 : ℝ), HasDerivAt f1 (f1' t) t := by
        intro t ht
        have ht_pos : 0 < t := by linarith
        have hh_d : HasDerivAt (fun y : ℝ => 1 - 3 / (2 * y)) (3 / (2 * t ^ 2)) t := by
          have h2y : HasDerivAt (fun y : ℝ => 2 * y) 2 t :=
            ((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring)
          have hdiv := (hasDerivAt_const t (3 : ℝ)).div h2y (by positivity)
          exact ((hasDerivAt_const t (1 : ℝ)).sub hdiv).congr_deriv
            (by field_simp [ht_pos.ne']; ring)
        exact (h_ode t ht_pos).sub hh_d
      have hf1'_c : ∀ t ≥ (3 / 2 : ℝ), ContinuousAt f1' t := by
        intro t ht
        have ht_pos : 0 < t := by linarith
        have hqc := hq_cont t ht_pos
        dsimp [f1']
        exact ((continuousAt_const.sub (hqc.pow 2)).sub
          ((continuousAt_const.div continuousAt_id ht_pos.ne').mul hqc)).sub
          (continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
            (by positivity))
      have hf1_cross : ∀ t ≥ (3 / 2 : ℝ), f1 t = 0 → 0 < f1' t := by
        intro t ht hzero
        have ht_pos : 0 < t := by linarith
        have hqt : normalizedRatio 1 t = 1 - 3 / (2 * t) := sub_eq_zero.mp hzero
        have hval : f1' t = 3 / (4 * t ^ 2) := by
          dsimp [f1']; rw [hqt]; field_simp [ht_pos.ne']; ring
        rw [hval]; positivity
      have hpos := strict_pos_on_Ici_of_deriv_pos_at_zero f1 f1' (3 / 2)
        hf1_0 hf1_d hf1'_c hf1_cross β hgt
      dsimp [f1] at hpos
      linarith
  -- 3. Certified rational brackets at `β = 83 / 10` (`d = 8`) and `β = 51 / 5` (`d = 7`):
  have h_certs :
      (82547 / 100000 : ℝ) < normalizedRatio 1 (83 / 10) ∧
      normalizedRatio 1 (83 / 10) < (82556 / 100000 : ℝ) ∧
      (856 / 1000 : ℝ) < normalizedRatio 1 (51 / 5) := by
    have hb83 := normalizedRatio_mem_rationalBounds (x := (83 / 10 : ℚ)) (by norm_num) 8 1
    have h83_lo_q : (82547 / 100000 : ℚ) < (normalizedRationalBounds (83 / 10) 8 1).1 := by
      norm_num [normalizedRationalBounds, adjacentRationalBounds, adjacentRationalStep]
    have h83_hi_q : (normalizedRationalBounds (83 / 10) 8 1).2 < (82556 / 100000 : ℚ) := by
      norm_num [normalizedRationalBounds, adjacentRationalBounds, adjacentRationalStep]
    have hb51 := normalizedRatio_mem_rationalBounds (x := (51 / 5 : ℚ)) (by norm_num) 7 1
    have h51_lo_q : (856 / 1000 : ℚ) < (normalizedRationalBounds (51 / 5) 7 1).1 := by
      norm_num [normalizedRationalBounds, adjacentRationalBounds, adjacentRationalStep]
    have h83_lo_r : (82547 / 100000 : ℝ) < ((normalizedRationalBounds (83 / 10) 8 1).1 : ℝ) := by
      have h := Rat.cast_lt (K := ℝ).mpr h83_lo_q
      push_cast at h
      linarith
    have h83_hi_r : ((normalizedRationalBounds (83 / 10) 8 1).2 : ℝ) < (82556 / 100000 : ℝ) := by
      have h := Rat.cast_lt (K := ℝ).mpr h83_hi_q
      push_cast at h
      linarith
    have h51_lo_r : (856 / 1000 : ℝ) < ((normalizedRationalBounds (51 / 5) 7 1).1 : ℝ) := by
      have h := Rat.cast_lt (K := ℝ).mpr h51_lo_q
      push_cast at h
      linarith
    have hb83' : normalizedRatio 1 (83 / 10 : ℝ) ∈
        Set.Icc ((normalizedRationalBounds (83 / 10) 8 1).1 : ℝ)
          ((normalizedRationalBounds (83 / 10) 8 1).2 : ℝ) := by
      simpa using hb83
    have hb51' : normalizedRatio 1 (51 / 5 : ℝ) ∈
        Set.Icc ((normalizedRationalBounds (51 / 5) 7 1).1 : ℝ)
          ((normalizedRationalBounds (51 / 5) 7 1).2 : ℝ) := by
      simpa using hb51
    exact ⟨lt_of_lt_of_le h83_lo_r hb83'.1, lt_of_le_of_lt hb83'.2 h83_hi_r,
      lt_of_lt_of_le h51_lo_r hb51'.1⟩
  -- 4. Global upper barrier `q(β) < 1 - 3 / (2 β) + 1 / (2 β^2)` & Turán `> 2 / 3` on `[83 / 10, ∞)`:
  have h_upper : ∀ β : ℝ, (83 / 10 : ℝ) ≤ β →
      normalizedRatio 1 β < 1 - 3 / (2 * β) + 1 / (2 * β ^ 2) ∧
      (2 / 3 : ℝ) < β ^ 2 * (1 - (normalizedRatio 1 β) ^ 2) - 3 * β * normalizedRatio 1 β := by
    have h_bar : ∀ β ≥ (83 / 10 : ℝ),
        0 < (1 - 3 / (2 * β) + 1 / (2 * β ^ 2)) - normalizedRatio 1 β := by
      let f2 : ℝ → ℝ := fun t => (1 - 3 / (2 * t) + 1 / (2 * t ^ 2)) - normalizedRatio 1 t
      let f2' : ℝ → ℝ := fun t =>
        (3 / (2 * t ^ 2) - 1 / t ^ 3) -
          (1 - (normalizedRatio 1 t) ^ 2 - (3 / t) * normalizedRatio 1 t)
      have hf2_0 : 0 < f2 (83 / 10) := by
        dsimp [f2]
        have hhi := h_certs.2.1
        linarith [show (82556 / 100000 : ℝ) <
          1 - 3 / (2 * (83 / 10 : ℝ)) + 1 / (2 * (83 / 10 : ℝ) ^ 2) by norm_num]
      have hf2_d : ∀ t ≥ (83 / 10 : ℝ), HasDerivAt f2 (f2' t) t := by
        intro t ht
        have ht_pos : 0 < t := by linarith
        have h1_d : HasDerivAt (fun y : ℝ => 1 - 3 / (2 * y)) (3 / (2 * t ^ 2)) t := by
          have h2y : HasDerivAt (fun y : ℝ => 2 * y) 2 t :=
            ((hasDerivAt_id' t).const_mul 2).congr_deriv (by ring)
          have hdiv := (hasDerivAt_const t (3 : ℝ)).div h2y (by positivity)
          exact ((hasDerivAt_const t (1 : ℝ)).sub hdiv).congr_deriv
            (by field_simp [ht_pos.ne']; ring)
        have h2_d : HasDerivAt (fun y : ℝ => 1 / (2 * y ^ 2)) (-1 / t ^ 3) t := by
          have h2y2 : HasDerivAt (fun y : ℝ => 2 * y ^ 2) (4 * t) t :=
            ((hasDerivAt_pow 2 t).const_mul 2).congr_deriv (by ring)
          exact ((hasDerivAt_const t (1 : ℝ)).div h2y2 (by positivity)).congr_deriv
            (by field_simp [ht_pos.ne']; ring)
        exact ((h1_d.add h2_d).congr_deriv (by ring)).sub (h_ode t ht_pos)
      have hf2'_c : ∀ t ≥ (83 / 10 : ℝ), ContinuousAt f2' t := by
        intro t ht
        have ht_pos : 0 < t := by linarith
        have hqc := hq_cont t ht_pos
        dsimp [f2']
        exact ((continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow 2))
            (mul_ne_zero two_ne_zero (pow_ne_zero 2 ht_pos.ne'))).sub
          (continuousAt_const.div (continuousAt_id.pow 3) (pow_ne_zero 3 ht_pos.ne'))).sub
          ((continuousAt_const.sub (hqc.pow 2)).sub
            ((continuousAt_const.div continuousAt_id ht_pos.ne').mul hqc))
      have hf2_cross : ∀ t ≥ (83 / 10 : ℝ), f2 t = 0 → 0 < f2' t := by
        intro t ht hzero
        have ht_pos : 0 < t := by linarith
        have hqt : normalizedRatio 1 t = 1 - 3 / (2 * t) + 1 / (2 * t ^ 2) :=
          (sub_eq_zero.mp hzero).symm
        have hval : f2' t = ((t - 4) * t + 1) / (4 * t ^ 4) := by
          dsimp [f2']; rw [hqt]; field_simp [ht_pos.ne']; ring
        rw [hval]
        have hnum : 0 < (t - 4) * t + 1 := by nlinarith
        positivity
      exact strict_pos_on_Ici_of_deriv_pos_at_zero f2 f2' (83 / 10)
        hf2_0 hf2_d hf2'_c hf2_cross
    intro β hβ
    have ht_pos : 0 < β := by linarith
    have hlt : normalizedRatio 1 β < 1 - 3 / (2 * β) + 1 / (2 * β ^ 2) :=
      sub_pos.mp (h_bar β hβ)
    refine ⟨hlt, ?_⟩
    have hq_pos : 0 < normalizedRatio 1 β := normalizedRatio_pos 1 ht_pos
    let gβ := 1 - 3 / (2 * β) + 1 / (2 * β ^ 2)
    have hg_pos : 0 < gβ := lt_trans hq_pos hlt
    have h_mon : β ^ 2 * (1 - gβ ^ 2) - 3 * β * gβ <
        β ^ 2 * (1 - (normalizedRatio 1 β) ^ 2) - 3 * β * normalizedRatio 1 β := by
      have hdiff :
          (β ^ 2 * (1 - (normalizedRatio 1 β) ^ 2) - 3 * β * normalizedRatio 1 β) -
            (β ^ 2 * (1 - gβ ^ 2) - 3 * β * gβ) =
          (gβ - normalizedRatio 1 β) * (β ^ 2 * (gβ + normalizedRatio 1 β) + 3 * β) := by ring
      have : 0 < (gβ - normalizedRatio 1 β) * (β ^ 2 * (gβ + normalizedRatio 1 β) + 3 * β) :=
        mul_pos (by linarith) (by positivity)
      linarith
    have hg_eval : β ^ 2 * (1 - gβ ^ 2) - 3 * β * gβ = (5 * β ^ 2 - 1) / (4 * β ^ 2) := by
      dsimp [gβ]; field_simp [ht_pos.ne']; ring
    have hg_gt : (2 / 3 : ℝ) < (5 * β ^ 2 - 1) / (4 * β ^ 2) := by
      rw [lt_div_iff₀ (by positivity : 0 < 4 * β ^ 2)]
      nlinarith
    linarith
  -- 5. Strict monotonicity of `r(β) = normalizedRatio 1 β + 2 / (3 * β)` on `[83 / 10, ∞)`:
  have h_strict :
      StrictMonoOn (fun β : ℝ => normalizedRatio 1 β + 2 / (3 * β)) (Set.Ici (83 / 10 : ℝ)) := by
    let r_fn : ℝ → ℝ := fun β => normalizedRatio 1 β + 2 / (3 * β)
    have hrd : ∀ β ≥ (83 / 10 : ℝ),
        HasDerivAt r_fn
          ((1 - (normalizedRatio 1 β) ^ 2 - (3 / β) * normalizedRatio 1 β) -
            2 / (3 * β ^ 2)) β := by
      intro β hβ
      have hβ_pos : 0 < β := by linarith
      have h2_d : HasDerivAt (fun y : ℝ => 2 / (3 * y)) (-2 / (3 * β ^ 2)) β := by
        have h3y : HasDerivAt (fun y : ℝ => 3 * y) 3 β :=
          ((hasDerivAt_id' β).const_mul 3).congr_deriv (by ring)
        exact ((hasDerivAt_const β (2 : ℝ)).div h3y (by positivity)).congr_deriv
          (by field_simp [hβ_pos.ne']; ring)
      exact ((h_ode β hβ_pos).add h2_d).congr_deriv (by ring)
    refine strictMonoOn_of_deriv_pos (convex_Ici (83 / 10 : ℝ))
      (fun β hβ => (hrd β hβ).continuousAt.continuousWithinAt) ?_
    intro β hβ
    have hβ_ge : (83 / 10 : ℝ) ≤ β := interior_subset hβ
    have hβ_pos : 0 < β := by linarith
    rw [(hrd β hβ_ge).deriv]
    have htur := (h_upper β hβ_ge).2
    have hdiv :
        (1 - (normalizedRatio 1 β) ^ 2 - (3 / β) * normalizedRatio 1 β) - 2 / (3 * β ^ 2) =
        ((β ^ 2 * (1 - (normalizedRatio 1 β) ^ 2) - 3 * β * normalizedRatio 1 β) - 2 / 3) /
          β ^ 2 := by
      field_simp [hβ_pos.ne']
    rw [hdiv]
    exact div_pos (by linarith) (sq_pos_of_pos hβ_pos)
  exact ⟨fun β hβ => ⟨normalizedRatio_eq_I 1 hβ, h_ode β hβ⟩, h_lower, h_certs, h_upper, h_strict⟩

/-- Rényi-2 excited spectral-sum threshold:
1. `e^{-121 / 1000} > 7 / 8`.
2. For any finite relative excited spectrum `r : ι → ℝ` satisfying `0 ≤ r i ≤ 1` and
   `e^{-121 / 1000} ≤ (1 + ∑ r_i^2) / (1 + ∑ r_i)^2` (i.e. `α_L ≤ 0.121`), the total excited
   sum `S = ∑_i r_i` satisfies `S < 646 / 10000 = 0.0646`. -/
public theorem renyi_spectral_sum_threshold_0646 :
    ((7 / 8 : ℝ) < Real.exp (-121 / 1000)) ∧
    (∀ {ι : Type*} [Fintype ι] (r : ι → ℝ),
      (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
      Real.exp (-121 / 1000) ≤ (1 + ∑ i : ι, (r i) ^ 2) / (1 + ∑ i : ι, r i) ^ 2 →
      (∑ i : ι, r i) < (646 / 10000 : ℝ)) := by
  have hexp_hi : Real.exp (121 / 1000) ≤ expPoly6 (121 / 1000) + (121 / 1000 : ℝ) ^ 7 / 4320 :=
    (expPoly6_sandwich (121 / 1000) (by norm_num) (by norm_num)).2
  let p_lo : ℝ := 1 / (expPoly6 (121 / 1000) + (121 / 1000 : ℝ) ^ 7 / 4320)
  have hp_le_exp : p_lo ≤ Real.exp (-121 / 1000) := by
    dsimp [p_lo]
    have hpos : 0 < expPoly6 (121 / 1000) + (121 / 1000 : ℝ) ^ 7 / 4320 :=
      lt_of_lt_of_le (Real.exp_pos _) hexp_hi
    rw [div_le_iff₀ hpos]
    have hprod : Real.exp (-121 / 1000) * Real.exp (121 / 1000) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [mul_le_mul_of_nonneg_left hexp_hi (le_of_lt (Real.exp_pos (-121 / 1000)))]
  have hp_gt_78 : (7 / 8 : ℝ) < p_lo := by
    dsimp [p_lo, expPoly6]; norm_num
  have hp_s_ineq : (1 + (646 / 10000 : ℝ) ^ 2) < p_lo * (1 + (646 / 10000 : ℝ)) ^ 2 := by
    dsimp [p_lo, expPoly6]; norm_num
  refine ⟨lt_of_lt_of_le hp_gt_78 hp_le_exp, ?_⟩
  intro ι _ r hr hrenyi
  let S := ∑ i : ι, r i
  have hS_nn : 0 ≤ S := Finset.sum_nonneg (fun i _ => (hr i).1)
  have h_p_le : p_lo * (1 + S) ^ 2 ≤ 1 + ∑ i : ι, (r i) ^ 2 := by
    have h1 : p_lo ≤ (1 + ∑ i : ι, (r i) ^ 2) / (1 + S) ^ 2 := le_trans hp_le_exp hrenyi
    rwa [le_div_iff₀ (by positivity : 0 < (1 + S) ^ 2)] at h1
  by_cases hS1 : 1 ≤ S
  · -- When `S ≥ 1`, `∑ r_i^2 ≤ ∑ r_i = S`, forcing `p_lo (1 + S)^2 ≤ 1 + S`, contradicting `p_lo > 7/8`.
    have hsq_le_S : (∑ i : ι, (r i) ^ 2) ≤ S := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      nlinarith [(hr i).1, (hr i).2]
    nlinarith [hp_gt_78, h_p_le, hsq_le_S, hS1]
  · -- When `S < 1`, `∑ r_i^2 ≤ S^2` and `S ≥ 646 / 10000` contradicts `hp_s_ineq`.
    have hS_lt1 : S < 1 := not_le.mp hS1
    have hsq_le_S2 : (∑ i : ι, (r i) ^ 2) ≤ S ^ 2 := by
      have h_pair : S ^ 2 - (∑ i : ι, (r i) ^ 2) =
          ∑ i : ι, r i * ((∑ j : ι, r j) - r i) := by
        have h1 : S ^ 2 = ∑ i : ι, r i * (∑ j : ι, r j) := by
          dsimp [S]; rw [sq, Finset.sum_mul]
        have h2 : ∑ i : ι, r i * ((∑ j : ι, r j) - r i) =
            (∑ i : ι, r i * (∑ j : ι, r j)) - ∑ i : ι, (r i) ^ 2 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun i _ => by ring)
        linarith
      have h_nn : 0 ≤ ∑ i : ι, r i * ((∑ j : ι, r j) - r i) := by
        refine Finset.sum_nonneg (fun i _ => mul_nonneg (hr i).1 ?_)
        have : r i ≤ ∑ j : ι, r j :=
          Finset.single_le_sum (fun j _ => (hr j).1) (Finset.mem_univ i)
        linarith
      linarith
    by_contra hge
    have hS_ge : (646 / 10000 : ℝ) ≤ S := not_lt.mp hge
    -- Notice `(1 - p_lo) S^2 - 2 p_lo S + (1 - p_lo)` is strictly decreasing on `[646/10000, 1]`:
    have hp_lt1 : p_lo < 1 := by dsimp [p_lo, expPoly6]; norm_num
    have h_quad_mono :
        p_lo * (1 + (646 / 10000 : ℝ)) ^ 2 - (1 + (646 / 10000 : ℝ) ^ 2) ≤
          p_lo * (1 + S) ^ 2 - (1 + S ^ 2) := by
      have hdiff :
          (p_lo * (1 + S) ^ 2 - (1 + S ^ 2)) -
            (p_lo * (1 + (646 / 10000 : ℝ)) ^ 2 - (1 + (646 / 10000 : ℝ) ^ 2)) =
          (S - 646 / 10000) * (2 * p_lo - (1 - p_lo) * (S + 646 / 10000)) := by ring
      have hfac_pos : 0 < 2 * p_lo - (1 - p_lo) * (S + 646 / 10000) := by nlinarith
      nlinarith
    linarith

/-- Elementary zero-logarithm Bernoulli induction proving `(L / 4) (1 - z) (1 - z^{L-1}) ≥ (1 - w) (1 - w^3)`
for every integer `L ≥ 4` and `0 ≤ z` satisfying `z^L ≤ w^4` (`0 < w < 1`). -/
private lemma charged_gap_factor_ge_four (L : ℕ) (hL : 4 ≤ L) (z w : ℝ)
    (hz0 : 0 ≤ z) (hw0 : 0 < w) (hw1 : w < 1) (hzL : z ^ L ≤ w ^ 4) :
    (1 - w) * (1 - w ^ 3) ≤ ((L : ℝ) / 4) * (1 - z) * (1 - z ^ (L - 1)) := by
  have hz_lt1 : z < 1 := by
    by_contra hge
    have hz1 : 1 ≤ z := not_lt.mp hge
    have : (1 : ℝ) ≤ z ^ L := one_le_pow₀ hz1
    have : w ^ 4 < 1 := pow_lt_one₀ hw0.le hw1 (by norm_num)
    linarith
  -- Step 1: By induction on `L ≥ 4`, `w^4 ≤ (1 - 4 * (1 - w) / L)^L`:
  have h_amgm : ∀ n : ℕ, 4 ≤ n → w ^ 4 ≤ (1 - 4 * (1 - w) / (n : ℝ)) ^ n := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero =>
        push_cast
        have : 1 - 4 * (1 - w) / 4 = w := by ring
        rw [this]
    | succ k ih =>
        let m : ℕ := 4 + k
        have hm_ge4 : 4 ≤ m := Nat.le_add_right 4 k
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have h_base_pos : 0 < 1 - 4 * (1 - w) / (m : ℝ) := by
          rw [sub_pos, div_lt_one hm_pos]
          have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
          nlinarith
        have h_num_pos : 0 < (m : ℝ) - 4 * (1 - w) := by
          have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
          nlinarith
        -- Ratio `(1 - 4a/(m+1)) / (1 - 4a/m) = 1 + 4a / ((m+1) (m - 4a))`:
        let δ : ℝ := (4 * (1 - w)) / (((m + 1 : ℕ) : ℝ) * ((m : ℝ) - 4 * (1 - w)))
        have hδ_pos : 0 ≤ δ := by dsimp [δ]; positivity
        have h_id : 1 - 4 * (1 - w) / ((m + 1 : ℕ) : ℝ) =
            (1 - 4 * (1 - w) / (m : ℝ)) * (1 + δ) := by
          dsimp [δ]
          field_simp [hm_pos.ne', hm1_pos.ne', h_num_pos.ne']
          push_cast
          ring
        have h_bern : 1 + ((m + 1 : ℕ) : ℝ) * δ ≤ (1 + δ) ^ (m + 1) :=
          one_add_mul_le_pow (by linarith) (m + 1)
        have h_prod_ge : 1 ≤ (1 - 4 * (1 - w) / (m : ℝ)) * (1 + ((m + 1 : ℕ) : ℝ) * δ) := by
          dsimp [δ]
          have h_eq : (1 - 4 * (1 - w) / (m : ℝ)) *
              (1 + ((m + 1 : ℕ) : ℝ) *
                ((4 * (1 - w)) / (((m + 1 : ℕ) : ℝ) * ((m : ℝ) - 4 * (1 - w))))) =
              1 := by
            field_simp [hm_pos.ne', hm1_pos.ne', h_num_pos.ne']
            ring
          linarith
        calc
          w ^ 4 ≤ (1 - 4 * (1 - w) / (m : ℝ)) ^ m * 1 := by rw [mul_one]; exact ih hm_ge4
          _ ≤ (1 - 4 * (1 - w) / (m : ℝ)) ^ m *
                ((1 - 4 * (1 - w) / (m : ℝ)) * (1 + ((m + 1 : ℕ) : ℝ) * δ)) :=
              mul_le_mul_of_nonneg_left h_prod_ge (pow_nonneg h_base_pos.le m)
          _ ≤ (1 - 4 * (1 - w) / (m : ℝ)) ^ m *
                ((1 - 4 * (1 - w) / (m : ℝ)) * (1 + δ) ^ (m + 1)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h_bern h_base_pos.le)
                (pow_nonneg h_base_pos.le m)
          _ = ((1 - 4 * (1 - w) / (m : ℝ)) * (1 + δ)) ^ (m + 1) := by
              rw [← mul_assoc, ← pow_succ, ← mul_pow]
          _ = (1 - 4 * (1 - w) / ((4 + (k + 1) : ℕ) : ℝ)) ^ (4 + (k + 1)) :=
              congrArg (fun x => x ^ (m + 1)) h_id.symm
  have hL_pos_nat : 0 < L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos_nat
  have hz_le_am : z ≤ 1 - 4 * (1 - w) / (L : ℝ) := by
    have hpow_le : z ^ L ≤ (1 - 4 * (1 - w) / (L : ℝ)) ^ L := le_trans hzL (h_amgm L hL)
    by_contra hgt
    have hlt : 1 - 4 * (1 - w) / (L : ℝ) < z := not_le.mp hgt
    have hbase_nn : 0 ≤ 1 - 4 * (1 - w) / (L : ℝ) := by
      rw [sub_nonneg, div_le_one hL_pos]
      have : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      nlinarith
    have : (1 - 4 * (1 - w) / (L : ℝ)) ^ L < z ^ L :=
      pow_lt_pow_left₀ hlt hbase_nn (by omega)
    linarith
  have h_fac1 : 1 - w ≤ ((L : ℝ) / 4) * (1 - z) := by
    have : 4 * (1 - w) / (L : ℝ) ≤ 1 - z := by linarith
    rw [div_le_iff₀ hL_pos] at this
    linarith
  -- Step 2: `(z^{L-1})^4 = z^{4(L-1)} ≤ z^{3L} = (z^L)^3 ≤ (w^4)^3 = (w^3)^4`, so `z^{L-1} ≤ w^3`:
  have hzL1_le : z ^ (L - 1) ≤ w ^ 3 := by
    have hexp_ge : 3 * L ≤ 4 * (L - 1) := by omega
    have hp1 : z ^ (4 * (L - 1)) ≤ z ^ (3 * L) :=
      pow_le_pow_of_le_one hz0 hz_lt1.le hexp_ge
    have hp2 : z ^ (3 * L) ≤ (w ^ 3) ^ 4 := by
      have h1 : z ^ (3 * L) = (z ^ L) ^ 3 := by rw [mul_comm, pow_mul]
      have h2 : (w ^ 3) ^ 4 = (w ^ 4) ^ 3 := by ring
      rw [h1, h2]
      exact pow_le_pow_left₀ (pow_nonneg hz0 L) hzL 3
    have hp3 : (z ^ (L - 1)) ^ 4 ≤ (w ^ 3) ^ 4 := by
      have : (z ^ (L - 1)) ^ 4 = z ^ (4 * (L - 1)) := by rw [mul_comm, pow_mul]
      rw [this]; exact le_trans hp1 hp2
    by_contra hgt
    have : (w ^ 3) ^ 4 < (z ^ (L - 1)) ^ 4 :=
      pow_lt_pow_left₀ (not_le.mp hgt) (by positivity) (by norm_num)
    linarith
  have h_fac2 : 1 - w ^ 3 ≤ 1 - z ^ (L - 1) := by linarith
  have h_nn1 : 0 ≤ 1 - w := by linarith
  have h_nn2 : 0 ≤ 1 - w ^ 3 := by
    have : w ^ 3 < 1 := pow_lt_one₀ hw0.le hw1 (by norm_num)
    linarith
  calc
    (1 - w) * (1 - w ^ 3) ≤ (((L : ℝ) / 4) * (1 - z)) * (1 - z ^ (L - 1)) :=
      mul_le_mul h_fac1 h_fac2 h_nn2 (by linarith)
    _ = ((L : ℝ) / 4) * (1 - z) * (1 - z ^ (L - 1)) := by ring


set_option maxHeartbeats 1200000 in
/-- Complete machine-checked resolution of the finite-torus vs. infinite-cylinder charged-transfer
ceiling (`Section 1`):
1. **Symmetric 4th-degree Young block inequality**: for every `u > 0` and `x, y ≥ 0`,
   `x^3 * y + x * y^3 ≤ ((3 * u + u^3) / 4) * x^4 + ((3 / u + 1 / u^3) / 4) * y^4`.
2. **Conditional vacuum-norm ceiling (`b ≥ 2.075` at `L = 4`, `b < 0.19 L^2` for all `L ≥ 4`)**:
   - Under `w₀ = ∑_k c_k ≥ 1 / 4` (which holds identically on the zero-temperature infinite
     cylinder `𝕋_L^3 × ℝ` where `m = w₀`), for every `(ℤ/2ℤ)^3`-graded `S₃`-symmetric
     reflection-positive transfer spectrum on `L = 4` with `α₄ ≤ 0.121` (`S < 646 / 10000`) and
     every `b ≥ 2075 / 1000` (`β = 4 b ≥ 83 / 10`), the spectral correlation `E_corr` is strictly
     below the `SU(2)` Ward lower bound `(q(β)^4 / 4 + (q(β) + 2 / (3 β))^4 (m - 1 / 4))`.
   - For every `L ≥ 4` and `b > 0`, `S < 646 / 10000`, `3 z^L ≤ S`, `1 / 4 ≤ m ≤ w₀`,
     `(1 - z) (1 - z^{L-1}) w₀ ≤ (1 + S) (m - E_corr)`, and `q(4 b)^L m ≤ E_corr` force
     `b < (19 / 100) * (L : ℝ)^2` (in fact `b < (172 / 1000) * (L : ℝ)^2`).
3. **Explicit 9-state `(ℤ/2ℤ)^3`-graded `S₃`-cubic-symmetric periodic-torus counterexample at
   `b = 2.075` (`β = 83 / 10`)**:
   at `z_c = 37 / 125` (`S_c = 8 z_c^4`), `(1 + 8 z_c^8) / (1 + S_c)^2 > e^{-121 / 1000}`
   (`α₄ < 0.121`), `c₀ = ((1 + S_c) / 4 - S_c) / (1 - z_c^4) ∈ (0, 1)` gives exact periodic-torus
   expectation `m = 1 / 4`, every row/column contraction weight is `≤ 1`, yet
   `E_corr = (c₀ (z_c + z_c^3) + (1 - c₀) (2 z_c^4) + 6 z_c^4) / (1 + S_c) > q(83 / 10)^4 / 4`.
4. **Unconditional repaired periodic-torus theorem (`b ≥ 51 / 20 = 2.55` at `L = 4`,
   `b < (213 / 1000) L^2` for all `L ≥ 4`) from `m ≥ 1 / 4` alone**:
   - Restoring the exact thermal-to-vacuum relation without assuming `w₀ ≥ 1 / 4`, `S₃`-averaged
     Lagrange-multiplier elimination `M(z) = z + z^3` proves that for every `b ≥ 51 / 20`
     (`β = 4 b ≥ 51 / 5`), no `(ℤ/2ℤ)^3`-graded `S₃`-symmetric reflection-positive transfer
     operator with `m ≥ 1 / 4` can satisfy `α₄ ≤ 0.121`.
   - For every `L ≥ 4` and `b > 0`, `S < 646 / 10000`, `3 z^L ≤ S`, `m ≥ 1 / 4`,
     `(1 + S) m ≤ w₀ + S`, `(1 - z) (1 - z^{L-1}) w₀ ≤ (1 + S) (m - E_corr)`, and
     `q(4 b)^L m ≤ E_corr` unconditionally force `b < (213 / 1000) * (L : ℝ)^2`. -/
public theorem charged_transfer_vacuum_vs_periodic_torus_counterexample_and_repair :
    -- (1) Symmetric 4th-degree Young block inequality:
    (∀ u x y : ℝ, 0 < u → 0 ≤ x → 0 ≤ y →
      x ^ 3 * y + x * y ^ 3 ≤
        ((3 * u + u ^ 3) / 4) * x ^ 4 + ((3 / u + 1 / u ^ 3) / 4) * y ^ 4) ∧
    -- (2a) Conditional `L = 4` ceiling (`b ≥ 2.075`) under `w₀ = ∑ c_k ≥ 1 / 4`:
    (∀ (b m E_corr z S_0 S_c S_2 S_3 : ℝ) {ι : Type*} [Fintype ι] (lam c_wt : ι → ℝ),
      (2075 / 1000 : ℝ) ≤ b →
      (1 / 4 : ℝ) ≤ m →
      0 ≤ z → 0 ≤ S_0 → z ^ 4 ≤ S_c → 0 ≤ S_2 → 0 ≤ S_3 →
      S_0 + 3 * S_c + 3 * S_2 + S_3 < (646 / 10000 : ℝ) →
      (∀ k : ι, 0 ≤ lam k ∧ lam k ≤ z ∧ 0 ≤ c_wt k ∧ c_wt k ≤ 1) →
      (1 / 4 : ℝ) ≤ (∑ k : ι, c_wt k) →
      (∑ k : ι, c_wt k * (lam k) ^ 4) ≤ S_c →
      (1 + (S_0 + 3 * S_c + 3 * S_2 + S_3)) * E_corr ≤
        (∑ k : ι, c_wt k * (lam k + (lam k) ^ 3)) +
          (((3 * (823 / 1000 : ℝ) + (823 / 1000 : ℝ) ^ 3) / 4) *
              (S_c - ∑ k : ι, c_wt k * (lam k) ^ 4) +
            ((3 / (823 / 1000 : ℝ) + 1 / (823 / 1000 : ℝ) ^ 3) / 4) * S_0) +
          (2 * (((3 * (823 / 1000 : ℝ) + (823 / 1000 : ℝ) ^ 3) / 4) * S_c +
            ((3 / (823 / 1000 : ℝ) + 1 / (823 / 1000 : ℝ) ^ 3) / 4) * S_2)) +
          (S_2 + S_3) →
      (1 + (S_0 + 3 * S_c + 3 * S_2 + S_3)) * m =
        (∑ k : ι, c_wt k) + S_c + S_0 + 2 * (S_c + S_2) + (S_2 + S_3) →
      E_corr < (normalizedRatio 1 (4 * b)) ^ 4 / 4 +
        (normalizedRatio 1 (4 * b) + 2 / (3 * (4 * b))) ^ 4 * (m - 1 / 4)) ∧
    -- (2b) Conditional general-`L ≥ 4` ceiling (`b < 0.19 L^2`) under `m ≤ w₀`:
    (∀ (L : ℕ), 4 ≤ L → ∀ (b m w₀ E_corr z S : ℝ),
      0 < b → (1 / 4 : ℝ) ≤ m → m ≤ w₀ →
      0 ≤ z → 0 ≤ S → S < (646 / 10000 : ℝ) → 3 * z ^ L ≤ S →
      (1 - z) * (1 - z ^ (L - 1)) * w₀ ≤ (1 + S) * (m - E_corr) →
      (normalizedRatio 1 (4 * b)) ^ L * m ≤ E_corr →
      b < (19 / 100 : ℝ) * (L : ℝ) ^ 2) ∧
    -- (3) Explicit 9-state periodic-torus counterexample at `b = 2.075` (`β = 83 / 10`, `z_c = 37 / 125`):
    (let z_c : ℝ := 37 / 125
     let S_c : ℝ := 8 * z_c ^ 4
     let c₀ : ℝ := ((1 + S_c) / 4 - S_c) / (1 - z_c ^ 4)
     Real.exp (-121 / 1000) < (1 + 8 * z_c ^ 8) / (1 + S_c) ^ 2 ∧
     0 < c₀ ∧ c₀ < (1 / 4 : ℝ) ∧
     (c₀ * (1 + z_c ^ 4) + (1 - c₀) * (2 * z_c ^ 4) + 6 * z_c ^ 4) / (1 + S_c) = (1 / 4 : ℝ) ∧
     (normalizedRatio 1 (83 / 10)) ^ 4 / 4 <
       (c₀ * (z_c + z_c ^ 3) + (1 - c₀) * (2 * z_c ^ 4) + 6 * z_c ^ 4) / (1 + S_c)) ∧
    -- (4a) Unconditional repaired `L = 4` ceiling (`b ≥ 51 / 20 = 2.55`) from `m ≥ 1 / 4` alone:
    (∀ (b m E_corr z S_0 S_c S_2 S_3 : ℝ)
      {ι : Type*} [Fintype ι] (lam : Fin 3 → ι → ℝ) (c_wt : Fin 3 → ι → ℝ),
      (51 / 20 : ℝ) ≤ b →
      (1 / 4 : ℝ) ≤ m →
      0 ≤ z → 0 ≤ S_0 → z ^ 4 ≤ S_c → 0 ≤ S_2 → 0 ≤ S_3 →
      S_0 + 3 * S_c + 3 * S_2 + S_3 < (646 / 10000 : ℝ) →
      (∀ a : Fin 3, ∀ k : ι, 0 ≤ lam a k ∧ lam a k ≤ z ∧ 0 ≤ c_wt a k) →
      (1 + (S_0 + 3 * S_c + 3 * S_2 + S_3)) * E_corr -
        (z + z ^ 3) * ((1 + (S_0 + 3 * S_c + 3 * S_2 + S_3)) * m) ≤
        ((1 : ℝ) / 3) * (∑ a : Fin 3, ∑ k : ι,
            c_wt a k * ((lam a k + (lam a k) ^ 3) - (z + z ^ 3) * (1 + (lam a k) ^ 4))) +
          (1 - (z + z ^ 3)) * S_0 +
          (((1 + 2 * ((3 * (79 / 100 : ℝ) + (79 / 100 : ℝ) ^ 3) / 4)) / 3) - (z + z ^ 3)) *
            (3 * S_c) +
          (((2 * ((3 / (79 / 100 : ℝ) + 1 / (79 / 100 : ℝ) ^ 3) / 4) + 1) / 3) - (z + z ^ 3)) *
            (3 * S_2) +
          (1 - (z + z ^ 3)) * S_3 →
      E_corr < (normalizedRatio 1 (4 * b)) ^ 4 / 4 +
        (normalizedRatio 1 (4 * b) + 2 / (3 * (4 * b))) ^ 4 * (m - 1 / 4)) ∧
    -- (4b) Unconditional general-`L ≥ 4` periodic-torus ceiling (`b < 0.213 L^2`) from `m ≥ 1 / 4` alone:
    (∀ (L : ℕ), 4 ≤ L → ∀ (b m w₀ E_corr z S : ℝ),
      0 < b → (1 / 4 : ℝ) ≤ m → (1 + S) * m ≤ w₀ + S →
      0 ≤ z → 0 ≤ S → S < (646 / 10000 : ℝ) → 3 * z ^ L ≤ S →
      (1 - z) * (1 - z ^ (L - 1)) * w₀ ≤ (1 + S) * (m - E_corr) →
      (normalizedRatio 1 (4 * b)) ^ L * m ≤ E_corr →
      b < (213 / 1000 : ℝ) * (L : ℝ) ^ 2) := by
  rcases bessel_ratio_riccati_ode_and_global_barriers with
    ⟨_, h_bessel_lo, ⟨hq83_lo, hq83_hi, hq51_lo⟩, _, h_rmono⟩
  -- (1) Symmetric 4th-degree Young inequality:
  have h_young : ∀ u x y : ℝ, 0 < u → 0 ≤ x → 0 ≤ y →
      x ^ 3 * y + x * y ^ 3 ≤
        ((3 * u + u ^ 3) / 4) * x ^ 4 + ((3 / u + 1 / u ^ 3) / 4) * y ^ 4 := by
    intro u x y hu hx hy
    have h1 : 0 ≤ (u * x - y) ^ 2 * ((u * x) ^ 2 + 2 * (u * x) * y + 3 * y ^ 2) := by positivity
    have h2 : 0 ≤ (y - u * x) ^ 2 * (y ^ 2 + 2 * y * (u * x) + 3 * (u * x) ^ 2) := by positivity
    have hid :
        (((3 * u + u ^ 3) / 4) * x ^ 4 + ((3 / u + 1 / u ^ 3) / 4) * y ^ 4) -
          (x ^ 3 * y + x * y ^ 3) =
        ((u * x - y) ^ 2 * ((u * x) ^ 2 + 2 * (u * x) * y + 3 * y ^ 2)) / (4 * u) +
        ((y - u * x) ^ 2 * (y ^ 2 + 2 * y * (u * x) + 3 * (u * x) ^ 2)) / (4 * u ^ 3) := by
      field_simp [hu.ne']
      ring
    have hpos1 :
        0 ≤ ((u * x - y) ^ 2 * ((u * x) ^ 2 + 2 * (u * x) * y + 3 * y ^ 2)) / (4 * u) :=
      div_nonneg h1 (by positivity)
    have hpos2 :
        0 ≤ ((y - u * x) ^ 2 * (y ^ 2 + 2 * y * (u * x) + 3 * (u * x) ^ 2)) / (4 * u ^ 3) :=
      div_nonneg h2 (by positivity)
    linarith
  -- Helper: `1 - 3 L / (2 β) ≤ q(β)^L` for every `L ≥ 1` and `β > 0`:
  have h_q_pow_bernoulli : ∀ (L : ℕ) (β : ℝ), 0 < β →
      1 - (3 * (L : ℝ)) / (2 * β) ≤ (normalizedRatio 1 β) ^ L := by
    intro L β hβ
    have hq_gt : 1 - 3 / (2 * β) < normalizedRatio 1 β := h_bessel_lo β hβ
    have hq_pos : 0 < normalizedRatio 1 β := normalizedRatio_pos 1 hβ
    by_cases hbase : 0 ≤ 1 - 3 / (2 * β)
    · have hbern : 1 + (L : ℝ) * (-(3 / (2 * β))) ≤ (1 + (-(3 / (2 * β)))) ^ L :=
        one_add_mul_le_pow (by linarith) L
      have hpow : (1 - 3 / (2 * β)) ^ L ≤ (normalizedRatio 1 β) ^ L :=
        pow_le_pow_left₀ hbase hq_gt.le L
      have heq1 : 1 + (-(3 / (2 * β))) = 1 - 3 / (2 * β) := by ring
      have heq2 : 1 + (L : ℝ) * (-(3 / (2 * β))) = 1 - (3 * (L : ℝ)) / (2 * β) := by ring
      rw [heq1, heq2] at hbern
      exact le_trans hbern hpow
    · have hneg : 1 - 3 / (2 * β) < 0 := not_le.mp hbase
      by_cases hL0 : L = 0
      · subst hL0; simp
      · have hL1 : (1 : ℝ) ≤ (L : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hL0)
        have h32 : (1 : ℝ) < 3 / (2 * β) := by linarith
        have : 1 - (3 * (L : ℝ)) / (2 * β) < 0 := by
          have : 3 / (2 * β) ≤ (3 * (L : ℝ)) / (2 * β) := by
            rw [div_le_div_iff_of_pos_right (by positivity : 0 < 2 * β)]
            nlinarith
          linarith
        exact le_trans this.le (pow_nonneg hq_pos.le L)
  refine ⟨h_young, ?_, ?_, ?_, ?_, ?_⟩
  -- (2a) Conditional `L = 4` ceiling at `b ≥ 2.075`:
  · intro b m E_corr z S_0 S_c S_2 S_3 ι _ lam c_wt hb hm hz hS0 hzSc hS2 hS3 hS_lt
      hlam hw0 hc_Sc hE_ub hm_eq
    let β : ℝ := 4 * b
    have hβ_ge : (83 / 10 : ℝ) ≤ β := by dsimp [β]; linarith
    have hβ_pos : 0 < β := by linarith
    let S : ℝ := S_0 + 3 * S_c + 3 * S_2 + S_3
    have hS_nn : 0 ≤ S := by
      have : 0 ≤ z ^ 4 := by positivity
      dsimp [S]; linarith
    have hz_le : z ≤ (39 / 100 : ℝ) := by
      have hz4 : 3 * z ^ 4 < (646 / 10000 : ℝ) := by dsimp [S] at *; linarith
      by_contra hgt
      have h39 : (39 / 100 : ℝ) < z := not_le.mp hgt
      have : (39 / 100 : ℝ) ^ 4 < z ^ 4 := pow_lt_pow_left₀ h39 (by norm_num) (by norm_num)
      norm_num at this hz4
      linarith
    -- Certified lower bounds `q(β) > q₀` and `q(β) + 2/(3β) > r₀`:
    let q₀ : ℝ := 82547 / 100000
    let r₀ : ℝ := q₀ + 20 / 249
    have hq_mono := normalizedRatio_monoOn_nonneg 1
    have hq83_le : normalizedRatio 1 (83 / 10) ≤ normalizedRatio 1 β :=
      hq_mono (by norm_num : (0 : ℝ) ≤ 83 / 10) hβ_pos.le hβ_ge
    have hq_gt : q₀ < normalizedRatio 1 β := by
      dsimp [q₀]; exact lt_of_lt_of_le hq83_lo hq83_le
    have hr83_le :
        normalizedRatio 1 (83 / 10) + 2 / (3 * (83 / 10 : ℝ)) ≤
          normalizedRatio 1 β + 2 / (3 * β) := by
      rcases eq_or_lt_of_le hβ_ge with h_eq | h_lt
      · rw [← h_eq]
      · exact le_of_lt (h_rmono (le_rfl : (83 / 10 : ℝ) ∈ Set.Ici (83 / 10)) hβ_ge h_lt)
    have hr_gt : r₀ < normalizedRatio 1 β + 2 / (3 * β) := by
      have h1 : r₀ < normalizedRatio 1 (83 / 10) + 2 / (3 * (83 / 10 : ℝ)) := by
        dsimp [r₀, q₀]
        have : (20 / 249 : ℝ) = 2 / (3 * (83 / 10 : ℝ)) := by norm_num
        linarith [hq83_lo]
      exact lt_of_lt_of_le h1 hr83_le
    let a : ℝ := q₀ ^ 4
    let d : ℝ := r₀ ^ 4
    have ha_lt : a < (normalizedRatio 1 β) ^ 4 :=
      pow_lt_pow_left₀ hq_gt (by dsimp [q₀]; norm_num) (by norm_num)
    have hd_le : d ≤ (normalizedRatio 1 β + 2 / (3 * β)) ^ 4 :=
      pow_le_pow_left₀ (by dsimp [r₀, q₀]; norm_num) hr_gt.le 4
    have h_ward_strict :
        a / 4 + d * (m - 1 / 4) <
          (normalizedRatio 1 β) ^ 4 / 4 +
            (normalizedRatio 1 β + 2 / (3 * β)) ^ 4 * (m - 1 / 4) := by
      have hm_sub : 0 ≤ m - 1 / 4 := by linarith
      have hmul : d * (m - 1 / 4) ≤ (normalizedRatio 1 β + 2 / (3 * β)) ^ 4 * (m - 1 / 4) :=
        mul_le_mul_of_nonneg_right hd_le hm_sub
      have ha4 : a / 4 < (normalizedRatio 1 β) ^ 4 / 4 :=
        div_lt_div_of_pos_right ha_lt (by norm_num)
      linarith
    -- Compare `(1 + S) E_corr - d (1 + S) m` against `(1 + S) (a - d) / 4`:
    let cu : ℝ := (3 * (823 / 1000 : ℝ) + (823 / 1000 : ℝ) ^ 3) / 4
    let vu : ℝ := (3 / (823 / 1000 : ℝ) + 1 / (823 / 1000 : ℝ) ^ 3) / 4
    let c : ℝ := cu - d
    let v : ℝ := vu - d
    have h_diff_ub :
        (1 + S) * E_corr - d * ((1 + S) * m) ≤
          (∑ k : ι, c_wt k * (lam k + (lam k) ^ 3 - d - cu * (lam k) ^ 4)) +
            c * (3 * S_c) + v * (S_0 + 2 * S_2) + (1 - d) * (S_2 + S_3) := by
      have h1 : ∑ k : ι, c_wt k * (lam k + (lam k) ^ 3 - d - cu * (lam k) ^ 4) =
          (∑ k : ι, c_wt k * (lam k + (lam k) ^ 3)) -
            d * (∑ k : ι, c_wt k) - cu * (∑ k : ι, c_wt k * (lam k) ^ 4) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hmul1 : ∑ x : ι, c_wt x * d = d * ∑ x : ι, c_wt x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by ring)
        have hmul2 : ∑ x : ι, c_wt x * (cu * lam x ^ 4) = cu * ∑ x : ι, c_wt x * lam x ^ 4 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by ring)
        rw [hmul1, hmul2]
      dsimp [S, c, v, cu, vu] at *
      linarith [hE_ub, hm_eq]
    -- On `[0, z]` (`z ≤ 39 / 100`), `x + x^3 - d - cu * x^4 ≤ z + z^3 - d - cu * z^4 < 0`:
    have h_hmono : ∀ k : ι,
        lam k + (lam k) ^ 3 - d - cu * (lam k) ^ 4 ≤ z + z ^ 3 - d - cu * z ^ 4 := by
      intro k
      have hk0 : 0 ≤ lam k := (hlam k).1
      have hkz : lam k ≤ z := (hlam k).2.1
      have hfac :
          (z + z ^ 3 - d - cu * z ^ 4) - (lam k + (lam k) ^ 3 - d - cu * (lam k) ^ 4) =
          (z - lam k) *
            (1 + (z ^ 2 + z * lam k + (lam k) ^ 2) -
              cu * (z ^ 3 + z ^ 2 * lam k + z * (lam k) ^ 2 + (lam k) ^ 3)) := by ring
      have h_cu_lt1 : cu < 1 := by dsimp [cu]; norm_num
      have h_cub_le : z ^ 3 + z ^ 2 * lam k + z * (lam k) ^ 2 + (lam k) ^ 3 ≤
          4 * (39 / 100 : ℝ) ^ 3 := by nlinarith [hk0, hkz, hz_le]
      have h_pos_fac :
          0 ≤ 1 + (z ^ 2 + z * lam k + (lam k) ^ 2) -
            cu * (z ^ 3 + z ^ 2 * lam k + z * (lam k) ^ 2 + (lam k) ^ 3) := by
        have hcu_nn : 0 ≤ cu := by dsimp [cu]; norm_num
        have : cu * (z ^ 3 + z ^ 2 * lam k + z * (lam k) ^ 2 + (lam k) ^ 3) ≤
            1 * (4 * (39 / 100 : ℝ) ^ 3) :=
          mul_le_mul h_cu_lt1.le h_cub_le (by positivity) (by norm_num)
        have hsq_nn : 0 ≤ z ^ 2 + z * lam k + (lam k) ^ 2 := by positivity
        nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hkz) h_pos_fac]
    have h_hz_neg : z + z ^ 3 - d - cu * z ^ 4 < 0 := by
      have hd_gt : (67 / 100 : ℝ) < d := by dsimp [d, r₀, q₀]; norm_num
      have hz3 : z ^ 3 ≤ (59319 / 1000000 : ℝ) :=
        le_trans (pow_le_pow_left₀ hz hz_le 3) (by norm_num)
      have hz4_nn : 0 ≤ cu * z ^ 4 := by dsimp [cu]; positivity
      calc
        z + z ^ 3 - d - cu * z ^ 4
            ≤ (39 / 100 : ℝ) + (59319 / 1000000 : ℝ) - d - 0 :=
              sub_le_sub (sub_le_sub_right (add_le_add hz_le hz3) d) hz4_nn
        _ < (39 / 100 : ℝ) + (59319 / 1000000 : ℝ) - (67 / 100 : ℝ) - 0 := by
              simp only [sub_zero]; exact sub_lt_sub_left hd_gt _
        _ < 0 := by norm_num
    have h_vac_sum :
        (∑ k : ι, c_wt k * (lam k + (lam k) ^ 3 - d - cu * (lam k) ^ 4)) ≤
          ((1 : ℝ) / 4) * (z + z ^ 3 - d - cu * z ^ 4) := by
      calc
        (∑ k : ι, c_wt k * (lam k + (lam k) ^ 3 - d - cu * (lam k) ^ 4))
            ≤ ∑ k : ι, c_wt k * (z + z ^ 3 - d - cu * z ^ 4) :=
              Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (h_hmono k) (hlam k).2.2.1)
        _ = (∑ k : ι, c_wt k) * (z + z ^ 3 - d - cu * z ^ 4) := by rw [← Finset.sum_mul]
        _ ≤ ((1 : ℝ) / 4) * (z + z ^ 3 - d - cu * z ^ 4) :=
              mul_le_mul_of_nonpos_right hw0 h_hz_neg.le
    have hv_ge_1md : 1 - d ≤ v := by dsimp [v, vu]; norm_num
    have hv_gt_c : c < v := by dsimp [c, v, cu, vu]; norm_num
    have h_exc_ub :
        c * (3 * S_c) + v * (S_0 + 2 * S_2) + (1 - d) * (S_2 + S_3) ≤
          v * S - 3 * (v - c) * z ^ 4 := by
      have h1 : (1 - d) * (S_2 + S_3) ≤ v * (S_2 + S_3) :=
        mul_le_mul_of_nonneg_right hv_ge_1md (by linarith)
      have h2 : 3 * (v - c) * z ^ 4 ≤ 3 * (v - c) * S_c :=
        mul_le_mul_of_nonneg_left hzSc (by linarith)
      dsimp [S]
      linarith
    -- SOS positivity of `P(z) = C z^4 - z^3 - z + a - (d - a + 4 v) s` around `z₀ = 35 / 100`:
    let s : ℝ := 646 / 10000
    let C : ℝ := d + c + 12 * (v - c)
    have h_da4v_pos : 0 < d - a + 4 * v := by dsimp [d, a, r₀, q₀, v, vu]; norm_num
    have h_poly_pos : 0 < C * z ^ 4 - z ^ 3 - z + a - (d - a + 4 * v) * s := by
      let t : ℝ := z - 35 / 100
      let A4 : ℝ := C
      let A3 : ℝ := 4 * C * (35 / 100) - 1
      let A2 : ℝ := 6 * C * (35 / 100) ^ 2 - 3 * (35 / 100)
      let A1 : ℝ := 4 * C * (35 / 100) ^ 3 - 3 * (35 / 100) ^ 2 - 1
      let A0 : ℝ := C * (35 / 100) ^ 4 - (35 / 100) ^ 3 - (35 / 100) + a - (d - a + 4 * v) * s
      let B2 : ℝ := A2 - A3 ^ 2 / (4 * A4)
      let B0 : ℝ := A0 - A1 ^ 2 / (4 * B2)
      have hA4_pos : 0 < A4 := by dsimp [A4, C, d, r₀, q₀, c, v, cu, vu]; norm_num
      have hB2_pos : 0 < B2 := by dsimp [B2, A2, A3, A4, C, d, r₀, q₀, c, v, cu, vu]; norm_num
      have hB0_pos : 0 < B0 := by
        dsimp [B0, A0, A1, B2, A2, A3, A4, C, d, a, r₀, q₀, c, v, cu, vu, s]; norm_num
      have hsos_id :
          C * z ^ 4 - z ^ 3 - z + a - (d - a + 4 * v) * s =
          A4 * (t ^ 2 + (A3 / (2 * A4)) * t) ^ 2 + B2 * (t + A1 / (2 * B2)) ^ 2 + B0 := by
        rw [show B0 = A0 - A1 ^ 2 / (4 * B2) from rfl]
        field_simp [hA4_pos.ne', hB2_pos.ne']
        rw [show B2 = A2 - A3 ^ 2 / (4 * A4) from rfl]
        field_simp [hA4_pos.ne']
        dsimp [t, A0, A1, A2, A3, A4]
        ring
      rw [hsos_id]
      have hsq1 : 0 ≤ A4 * (t ^ 2 + (A3 / (2 * A4)) * t) ^ 2 := by positivity
      have hsq2 : 0 ≤ B2 * (t + A1 / (2 * B2)) ^ 2 := by positivity
      linarith
    have h_cu_eq : cu = d + c := by dsimp [c]; ring
    have h_main_ineq :
        (1 + S) * E_corr < (1 + S) * (a / 4 + d * (m - 1 / 4)) := by
      have h_diff_assoc :
          (∑ k : ι, c_wt k * (lam k + (lam k) ^ 3 - d - cu * (lam k) ^ 4)) +
            c * (3 * S_c) + v * (S_0 + 2 * S_2) + (1 - d) * (S_2 + S_3) =
          (∑ k : ι, c_wt k * (lam k + (lam k) ^ 3 - d - (d + c) * (lam k) ^ 4)) +
            (c * (3 * S_c) + v * (S_0 + 2 * S_2) + (1 - d) * (S_2 + S_3)) := by
        rw [h_cu_eq]; ring
      rw [h_diff_assoc] at h_diff_ub
      rw [h_cu_eq] at h_vac_sum
      have h_sum_ub :
          (1 + S) * E_corr - d * ((1 + S) * m) ≤
            ((1 : ℝ) / 4) * (z + z ^ 3 - d - (d + c) * z ^ 4) +
              (v * S - 3 * (v - c) * z ^ 4) :=
        le_trans h_diff_ub (add_le_add h_vac_sum h_exc_ub)
      have h_four_pos :
          0 < 4 * ((1 + S) * (a / 4 + d * (m - 1 / 4)) - (1 + S) * E_corr) := by
        calc
          (0 : ℝ) < C * z ^ 4 - z ^ 3 - z + a - (d - a + 4 * v) * s := h_poly_pos
          _ < C * z ^ 4 - z ^ 3 - z + a - (d - a + 4 * v) * S :=
                sub_lt_sub_left (mul_lt_mul_of_pos_left hS_lt h_da4v_pos) _
          _ = (a - d) - (d - a) * S -
                4 * (((1 : ℝ) / 4) * (z + z ^ 3 - d - (d + c) * z ^ 4) +
                  (v * S - 3 * (v - c) * z ^ 4)) := by dsimp [C]; ring
          _ ≤ (a - d) - (d - a) * S - 4 * ((1 + S) * E_corr - d * ((1 + S) * m)) :=
                sub_le_sub_left (mul_le_mul_of_nonneg_left h_sum_ub (by norm_num)) _
          _ = 4 * ((1 + S) * (a / 4 + d * (m - 1 / 4)) - (1 + S) * E_corr) := by ring
      exact sub_pos.mp (pos_of_mul_pos_right h_four_pos (by norm_num : (0 : ℝ) ≤ 4))
    have h1S_pos : 0 < 1 + S := by linarith
    have hE_lt_ad : E_corr < a / 4 + d * (m - 1 / 4) :=
      lt_of_mul_lt_mul_left h_main_ineq h1S_pos.le
    exact lt_trans hE_lt_ad h_ward_strict
  -- (2b) Conditional general-`L ≥ 4` ceiling (`b < 0.19 L^2`) under `m ≤ w₀`:
  · intro L hL b m w₀ E_corr z S hb hm hmw0 hz hS0 hS_lt h3zL hgap hward
    let w : ℝ := 767 / 2000
    have hzL_le : z ^ L ≤ w ^ 4 := by
      have h1 : 3 * z ^ L < (646 / 10000 : ℝ) := lt_of_le_of_lt h3zL hS_lt
      have h2 : (646 / 10000 : ℝ) < 3 * w ^ 4 := by dsimp [w]; norm_num
      have h3 : 3 * z ^ L < 3 * w ^ 4 := lt_trans h1 h2
      linarith
    have hfac := charged_gap_factor_ge_four L hL z w hz (by dsimp [w]; norm_num)
      (by dsimp [w]; norm_num) hzL_le
    have hm_pos : 0 < m := by linarith
    have hβ_pos : 0 < 4 * b := by positivity
    have hbern := h_q_pow_bernoulli L (4 * b) hβ_pos
    have h_m_sub : m - E_corr ≤ ((3 * (L : ℝ)) / (8 * b)) * m := by
      have h1 : (1 - (3 * (L : ℝ)) / (2 * (4 * b))) * m ≤ (normalizedRatio 1 (4 * b)) ^ L * m :=
        mul_le_mul_of_nonneg_right hbern hm_pos.le
      have h2 : (1 - (3 * (L : ℝ)) / (2 * (4 * b))) * m = m - ((3 * (L : ℝ)) / (8 * b)) * m := by
        field_simp [hb.ne']; ring
      linarith
    have hz_lt1 : z < 1 := by
      by_contra hge
      have : (1 : ℝ) ≤ z ^ L := one_le_pow₀ (not_lt.mp hge)
      have : w ^ 4 < 1 := by dsimp [w]; norm_num
      linarith
    have hzL1_lt1 : z ^ (L - 1) < 1 := pow_lt_one₀ hz hz_lt1 (by omega)
    have h_lhs :
        ((4 : ℝ) / (L : ℝ)) * ((1 - w) * (1 - w ^ 3)) * m ≤
          (1 + S) * (((3 * (L : ℝ)) / (8 * b)) * m) := by
      have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : ((4 : ℝ) / (L : ℝ)) * ((1 - w) * (1 - w ^ 3)) ≤
          (1 - z) * (1 - z ^ (L - 1)) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hL_pos]
        have hmul4 := mul_le_mul_of_nonneg_left hfac (by norm_num : (0 : ℝ) ≤ 4)
        have heq : 4 * (((L : ℝ) / 4) * (1 - z) * (1 - z ^ (L - 1))) =
            (1 - z) * (1 - z ^ (L - 1)) * (L : ℝ) := by ring
        rwa [heq] at hmul4
      have h2 : ((4 : ℝ) / (L : ℝ)) * ((1 - w) * (1 - w ^ 3)) * m ≤
          (1 - z) * (1 - z ^ (L - 1)) * w₀ := by
        calc
          ((4 : ℝ) / (L : ℝ)) * ((1 - w) * (1 - w ^ 3)) * m
              ≤ ((1 - z) * (1 - z ^ (L - 1))) * m :=
                mul_le_mul_of_nonneg_right h1 hm_pos.le
          _ ≤ (1 - z) * (1 - z ^ (L - 1)) * w₀ :=
                mul_le_mul_of_nonneg_left hmw0 (by nlinarith)
      have h3 : (1 + S) * (m - E_corr) ≤ (1 + S) * (((3 * (L : ℝ)) / (8 * b)) * m) :=
        mul_le_mul_of_nonneg_left h_m_sub (by linarith)
      exact le_trans h2 (le_trans hgap h3)
    have h_cancel_m :
        ((4 : ℝ) / (L : ℝ)) * ((1 - w) * (1 - w ^ 3)) ≤
          (1 + (646 / 10000 : ℝ)) * ((3 * (L : ℝ)) / (8 * b)) := by
      have h1 : ((4 : ℝ) / (L : ℝ)) * ((1 - w) * (1 - w ^ 3)) ≤
          (1 + S) * ((3 * (L : ℝ)) / (8 * b)) := by
        refine le_of_mul_le_mul_right ?_ hm_pos
        simpa [mul_assoc] using h_lhs
      have hL_nn : (0 : ℝ) ≤ (3 * (L : ℝ)) / (8 * b) := by positivity
      exact le_trans h1 (mul_le_mul_of_nonneg_right (by linarith : 1 + S ≤ 1 + 646 / 10000) hL_nn)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have h_b_le :
        b * (32 * ((1 - w) * (1 - w ^ 3))) ≤
          3 * (1 + (646 / 10000 : ℝ)) * (L : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right h_cancel_m (by positivity : 0 ≤ 8 * b * (L : ℝ))
      have h1 : ((4 : ℝ) / (L : ℝ)) * ((1 - w) * (1 - w ^ 3)) * (8 * b * (L : ℝ)) =
          b * (32 * ((1 - w) * (1 - w ^ 3))) := by field_simp [hL_pos.ne']; ring
      have h2 : (1 + (646 / 10000 : ℝ)) * ((3 * (L : ℝ)) / (8 * b)) * (8 * b * (L : ℝ)) =
          3 * (1 + (646 / 10000 : ℝ)) * (L : ℝ) ^ 2 := by
        have hb8 : (8 * b : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hb.ne'
        rw [mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
        rw [mul_div_cancel_left₀ (L : ℝ) hb8]
        ring
      rwa [h1, h2] at hmul
    have h_num : 3 * (1 + (646 / 10000 : ℝ)) <
        (19 / 100 : ℝ) * (32 * ((1 - w) * (1 - w ^ 3))) := by
      dsimp [w]; norm_num
    have hL2_pos : 0 < (L : ℝ) ^ 2 := sq_pos_of_pos hL_pos
    have h_strict : 3 * (1 + (646 / 10000 : ℝ)) * (L : ℝ) ^ 2 <
        ((19 / 100 : ℝ) * (L : ℝ) ^ 2) * (32 * ((1 - w) * (1 - w ^ 3))) := by
      have hm := mul_lt_mul_of_pos_right h_num hL2_pos
      have heq : (19 / 100 : ℝ) * (32 * ((1 - w) * (1 - w ^ 3))) * (L : ℝ) ^ 2 =
          ((19 / 100 : ℝ) * (L : ℝ) ^ 2) * (32 * ((1 - w) * (1 - w ^ 3))) := by ring
      rwa [heq] at hm
    have h_fac_pos : 0 < 32 * ((1 - w) * (1 - w ^ 3)) := by dsimp [w]; norm_num
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt h_b_le h_strict) h_fac_pos.le
  -- (3) Explicit 9-state periodic-torus counterexample at `b = 2.075` (`β = 83 / 10`):
  · dsimp only
    let z_c : ℝ := 37 / 125
    let S_c : ℝ := 8 * z_c ^ 4
    let c₀ : ℝ := ((1 + S_c) / 4 - S_c) / (1 - z_c ^ 4)
    have hexp_lo : expPoly6 (121 / 1000) ≤ Real.exp (121 / 1000) :=
      (expPoly6_sandwich (121 / 1000) (by norm_num) (by norm_num)).1
    have h_renyi_gt : Real.exp (-121 / 1000) < (1 + 8 * z_c ^ 8) / (1 + S_c) ^ 2 := by
      have h_poly_gt : 1 < ((1 + 8 * z_c ^ 8) / (1 + S_c) ^ 2) * expPoly6 (121 / 1000) := by
        dsimp [z_c, S_c, expPoly6]; norm_num
      have h_exp_prod :
          1 < ((1 + 8 * z_c ^ 8) / (1 + S_c) ^ 2) * Real.exp (121 / 1000) := by
        refine lt_of_lt_of_le h_poly_gt (mul_le_mul_of_nonneg_left hexp_lo ?_)
        dsimp [z_c, S_c]; positivity
      have hmul := mul_lt_mul_of_pos_right h_exp_prod (Real.exp_pos (-121 / 1000))
      have hcancel : Real.exp (121 / 1000) * Real.exp (-121 / 1000) = 1 := by
        rw [← Real.exp_add]; norm_num
      simpa [mul_assoc, hcancel] using hmul
    have hc0_pos : 0 < c₀ := by dsimp [c₀, S_c, z_c]; norm_num
    have hc0_lt : c₀ < (1 / 4 : ℝ) := by dsimp [c₀, S_c, z_c]; norm_num
    have hm_quarter :
        (c₀ * (1 + z_c ^ 4) + (1 - c₀) * (2 * z_c ^ 4) + 6 * z_c ^ 4) / (1 + S_c) =
          (1 / 4 : ℝ) := by
      dsimp [c₀, S_c, z_c]; norm_num
    have h_beat_ward :
        (normalizedRatio 1 (83 / 10)) ^ 4 / 4 <
          (c₀ * (z_c + z_c ^ 3) + (1 - c₀) * (2 * z_c ^ 4) + 6 * z_c ^ 4) / (1 + S_c) := by
      have hq_nn : 0 ≤ normalizedRatio 1 (83 / 10) :=
        le_of_lt (normalizedRatio_pos 1 (by norm_num))
      have hpow : (normalizedRatio 1 (83 / 10)) ^ 4 < (82556 / 100000 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ hq83_hi hq_nn (by norm_num)
      have hrat : (82556 / 100000 : ℝ) ^ 4 / 4 <
          (c₀ * (z_c + z_c ^ 3) + (1 - c₀) * (2 * z_c ^ 4) + 6 * z_c ^ 4) / (1 + S_c) := by
        dsimp [c₀, S_c, z_c]; norm_num
      linarith
    exact ⟨h_renyi_gt, hc0_pos, hc0_lt, hm_quarter, h_beat_ward⟩
  -- (4a) Unconditional repaired `L = 4` ceiling at `b ≥ 51 / 20 = 2.55` from `m ≥ 1 / 4` alone:
  · intro b m E_corr z S_0 S_c S_2 S_3 ι _ lam c_wt hb hm hz hS0 hzSc hS2 hS3 hS_lt hlam h_avg
    let β : ℝ := 4 * b
    have hβ_ge : (51 / 5 : ℝ) ≤ β := by dsimp [β]; linarith
    have hβ_pos : 0 < β := by linarith
    let S : ℝ := S_0 + 3 * S_c + 3 * S_2 + S_3
    have hS_nn : 0 ≤ S := by
      have : 0 ≤ z ^ 4 := by positivity
      dsimp [S]; linarith
    have hz_le : z ≤ (39 / 100 : ℝ) := by
      have hz4 : 3 * z ^ 4 < (646 / 10000 : ℝ) := by dsimp [S] at *; linarith
      by_contra hgt
      have h39 : (39 / 100 : ℝ) < z := not_le.mp hgt
      have : (39 / 100 : ℝ) ^ 4 < z ^ 4 := pow_lt_pow_left₀ h39 (by norm_num) (by norm_num)
      norm_num at this hz4
      linarith
    -- `q(β) ≥ q(51 / 5) > 856 / 1000`:
    let q_rep : ℝ := 856 / 1000
    let a_rep : ℝ := q_rep ^ 4
    have hq51_le : normalizedRatio 1 (51 / 5) ≤ normalizedRatio 1 β :=
      (normalizedRatio_monoOn_nonneg 1) (by norm_num : (0 : ℝ) ≤ 51 / 5) hβ_pos.le hβ_ge
    have hq_gt : q_rep < normalizedRatio 1 β := by
      dsimp [q_rep]; exact lt_of_lt_of_le hq51_lo hq51_le
    have ha_lt : a_rep < (normalizedRatio 1 β) ^ 4 :=
      pow_lt_pow_left₀ hq_gt (by dsimp [q_rep]; norm_num) (by norm_num)
    have hd_ge_a : a_rep ≤ (normalizedRatio 1 β + 2 / (3 * β)) ^ 4 := by
      have : q_rep ≤ normalizedRatio 1 β + 2 / (3 * β) := by
        have : 0 < 2 / (3 * β) := by positivity
        linarith
      exact pow_le_pow_left₀ (by dsimp [q_rep]; norm_num) this 4
    let M : ℝ := z + z ^ 3
    have hM_le_a : M ≤ a_rep := by
      have hz3 : z ^ 3 ≤ (39 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ hz hz_le 3
      dsimp [M, a_rep, q_rep]
      nlinarith
    have h_ward_lb :
        (a_rep - M) / 4 <
          ((normalizedRatio 1 β) ^ 4 / 4 +
            (normalizedRatio 1 β + 2 / (3 * β)) ^ 4 * (m - 1 / 4)) - M * m := by
      have hm_sub : 0 ≤ m - 1 / 4 := by linarith
      have h1 : M * (m - 1 / 4) ≤ (normalizedRatio 1 β + 2 / (3 * β)) ^ 4 * (m - 1 / 4) :=
        mul_le_mul_of_nonneg_right (le_trans hM_le_a hd_ge_a) hm_sub
      have ha4 : a_rep / 4 < (normalizedRatio 1 β) ^ 4 / 4 :=
        div_lt_div_of_pos_right ha_lt (by norm_num)
      calc
        (a_rep - M) / 4 = (a_rep / 4 + M * (m - 1 / 4)) - M * m := by ring
        _ < ((normalizedRatio 1 β) ^ 4 / 4 +
              (normalizedRatio 1 β + 2 / (3 * β)) ^ 4 * (m - 1 / 4)) - M * m :=
            sub_lt_sub_right (add_lt_add_of_lt_of_le ha4 h1) (M * m)
    -- Every vacuum term has `(lam + lam^3) - (z + z^3)(1 + lam^4) ≤ 0` for `0 ≤ lam ≤ z`:
    have h_vac_nonpos :
        ((1 : ℝ) / 3) * (∑ a : Fin 3, ∑ k : ι,
            c_wt a k * ((lam a k + (lam a k) ^ 3) - (z + z ^ 3) * (1 + (lam a k) ^ 4))) ≤ 0 := by
      refine mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_
      refine Finset.sum_nonpos (fun a _ => Finset.sum_nonpos (fun k _ => ?_))
      have hk0 : 0 ≤ lam a k := (hlam a k).1
      have hkz : lam a k ≤ z := (hlam a k).2.1
      have hkc : 0 ≤ c_wt a k := (hlam a k).2.2
      have hk3 : (lam a k) ^ 3 ≤ z ^ 3 := pow_le_pow_left₀ hk0 hkz 3
      have hk4 : 0 ≤ (z + z ^ 3) * (lam a k) ^ 4 := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos hkc (by linarith)
    let cu1 : ℝ := (3 * (79 / 100 : ℝ) + (79 / 100 : ℝ) ^ 3) / 4
    let vu1 : ℝ := (3 / (79 / 100 : ℝ) + 1 / (79 / 100 : ℝ) ^ 3) / 4
    let r1_rep : ℝ := (1 + 2 * cu1) / 3
    let K_rep : ℝ := (2 * vu1 + 1) / 3
    have hK_ge1 : 1 ≤ K_rep := by dsimp [K_rep, vu1]; norm_num
    have hK_gt_r1 : r1_rep < K_rep := by dsimp [K_rep, r1_rep, vu1, cu1]; norm_num
    have h_lhs_ub :
        (1 + S) * E_corr - M * ((1 + S) * m) ≤
          (K_rep - M) * S - 3 * (K_rep - r1_rep) * z ^ 4 := by
      have h1 : (1 - M) * S_0 ≤ (K_rep - M) * S_0 :=
        mul_le_mul_of_nonneg_right (by linarith) hS0
      have h2 : (1 - M) * S_3 ≤ (K_rep - M) * S_3 :=
        mul_le_mul_of_nonneg_right (by linarith) hS3
      have h3 : 3 * (K_rep - r1_rep) * z ^ 4 ≤ 3 * (K_rep - r1_rep) * S_c :=
        mul_le_mul_of_nonneg_left hzSc (by linarith)
      dsimp [S, M, r1_rep, K_rep, cu1, vu1] at *
      linarith [h_avg, h_vac_nonpos, h1, h2, h3]
    -- SOS positivity of `12 (K_rep - r1_rep) z^4 - (1 - 3 s)(z + z^3) + a_rep - (4 K_rep - a_rep) s`:
    let s : ℝ := 646 / 10000
    let C4 : ℝ := 12 * (K_rep - r1_rep)
    let C1 : ℝ := 1 - 3 * s
    have h_poly_rep :
        0 < C4 * z ^ 4 - C1 * z ^ 3 - C1 * z + a_rep - (4 * K_rep - a_rep) * s := by
      let t : ℝ := z - 35 / 100
      let A4 : ℝ := C4
      let A3 : ℝ := 4 * C4 * (35 / 100) - C1
      let A2 : ℝ := 6 * C4 * (35 / 100) ^ 2 - 3 * C1 * (35 / 100)
      let A1 : ℝ := 4 * C4 * (35 / 100) ^ 3 - 3 * C1 * (35 / 100) ^ 2 - C1
      let A0 : ℝ := C4 * (35 / 100) ^ 4 - C1 * (35 / 100) ^ 3 - C1 * (35 / 100) +
        a_rep - (4 * K_rep - a_rep) * s
      let B2 : ℝ := A2 - A3 ^ 2 / (4 * A4)
      let B0 : ℝ := A0 - A1 ^ 2 / (4 * B2)
      have hA4_pos : 0 < A4 := by dsimp [A4, C4, K_rep, r1_rep, vu1, cu1]; norm_num
      have hB2_pos : 0 < B2 := by dsimp [B2, A2, A3, A4, C4, C1, K_rep, r1_rep, vu1, cu1, s]; norm_num
      have hB0_pos : 0 < B0 := by
        dsimp [B0, A0, A1, B2, A2, A3, A4, C4, C1, K_rep, r1_rep, vu1, cu1, a_rep, q_rep, s]
        norm_num
      have hsos_id :
          C4 * z ^ 4 - C1 * z ^ 3 - C1 * z + a_rep - (4 * K_rep - a_rep) * s =
          A4 * (t ^ 2 + (A3 / (2 * A4)) * t) ^ 2 + B2 * (t + A1 / (2 * B2)) ^ 2 + B0 := by
        rw [show B0 = A0 - A1 ^ 2 / (4 * B2) from rfl]
        field_simp [hA4_pos.ne', hB2_pos.ne']
        rw [show B2 = A2 - A3 ^ 2 / (4 * A4) from rfl]
        field_simp [hA4_pos.ne']
        dsimp [t, A0, A1, A2, A3, A4]
        ring
      rw [hsos_id]
      have hsq1 : 0 ≤ A4 * (t ^ 2 + (A3 / (2 * A4)) * t) ^ 2 := by positivity
      have hsq2 : 0 ≤ B2 * (t + A1 / (2 * B2)) ^ 2 := by positivity
      linarith
    have h_S_coeff_pos : 0 < 4 * K_rep - a_rep - 3 * M := by
      have : M ≤ (39 / 100 : ℝ) + (39 / 100 : ℝ) ^ 3 := by
        have hz3 : z ^ 3 ≤ (39 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ hz hz_le 3
        dsimp [M]; linarith
      dsimp [K_rep, vu1, a_rep, q_rep]; linarith
    have h_lhs_lt : (1 + S) * E_corr - M * ((1 + S) * m) < (1 + S) * ((a_rep - M) / 4) := by
      have h_four_pos :
          0 < 4 * ((1 + S) * ((a_rep - M) / 4) - ((1 + S) * E_corr - M * ((1 + S) * m))) := by
        calc
          (0 : ℝ) < C4 * z ^ 4 - C1 * z ^ 3 - C1 * z + a_rep - (4 * K_rep - a_rep) * s :=
              h_poly_rep
          _ = 12 * (K_rep - r1_rep) * z ^ 4 - M + a_rep - (4 * K_rep - a_rep - 3 * M) * s := by
              dsimp [C4, C1, M]; ring
          _ < 12 * (K_rep - r1_rep) * z ^ 4 - M + a_rep - (4 * K_rep - a_rep - 3 * M) * S :=
              sub_lt_sub_left (mul_lt_mul_of_pos_left hS_lt h_S_coeff_pos) _
          _ = 4 * ((1 + S) * ((a_rep - M) / 4) -
                ((K_rep - M) * S - 3 * (K_rep - r1_rep) * z ^ 4)) := by ring
          _ ≤ 4 * ((1 + S) * ((a_rep - M) / 4) - ((1 + S) * E_corr - M * ((1 + S) * m))) :=
              mul_le_mul_of_nonneg_left (sub_le_sub_left h_lhs_ub _) (by norm_num)
      exact sub_pos.mp (pos_of_mul_pos_right h_four_pos (by norm_num : (0 : ℝ) ≤ 4))
    have h1S_pos : 0 < 1 + S := by linarith
    have h_div : E_corr - M * m < (a_rep - M) / 4 := by
      refine lt_of_mul_lt_mul_left ?_ h1S_pos.le
      have : (1 + S) * (E_corr - M * m) = (1 + S) * E_corr - M * ((1 + S) * m) := by ring
      rw [this]
      exact h_lhs_lt
    calc
      E_corr = (E_corr - M * m) + M * m := by ring
      _ < (a_rep - M) / 4 + M * m := add_lt_add_of_lt_of_le h_div le_rfl
      _ < (normalizedRatio 1 β) ^ 4 / 4 +
            (normalizedRatio 1 β + 2 / (3 * β)) ^ 4 * (m - 1 / 4) :=
          lt_sub_iff_add_lt.mp h_ward_lb
  -- (4b) Unconditional general-`L ≥ 4` periodic-torus ceiling (`b < 0.213 L^2`) from `m ≥ 1 / 4` alone:
  · intro L hL b m w₀ E_corr z S hb hm hw0_lb hz hS0 hS_lt h3zL hgap hward
    let w : ℝ := 767 / 2000
    let s : ℝ := 646 / 10000
    have hzL_le : z ^ L ≤ w ^ 4 := by
      have h1 : 3 * z ^ L < (646 / 10000 : ℝ) := lt_of_le_of_lt h3zL hS_lt
      have h2 : (646 / 10000 : ℝ) < 3 * w ^ 4 := by dsimp [w]; norm_num
      have h3 : 3 * z ^ L < 3 * w ^ 4 := lt_trans h1 h2
      linarith
    have hfac := charged_gap_factor_ge_four L hL z w hz (by dsimp [w]; norm_num)
      (by dsimp [w]; norm_num) hzL_le
    have hm_pos : 0 < m := by linarith
    have hβ_pos : 0 < 4 * b := by positivity
    have hbern := h_q_pow_bernoulli L (4 * b) hβ_pos
    have h_m_sub : m - E_corr ≤ ((3 * (L : ℝ)) / (8 * b)) * m := by
      have h1 : (1 - (3 * (L : ℝ)) / (2 * (4 * b))) * m ≤ (normalizedRatio 1 (4 * b)) ^ L * m :=
        mul_le_mul_of_nonneg_right hbern hm_pos.le
      have h2 : (1 - (3 * (L : ℝ)) / (2 * (4 * b))) * m = m - ((3 * (L : ℝ)) / (8 * b)) * m := by
        field_simp [hb.ne']; ring
      linarith
    have hz_lt1 : z < 1 := by
      by_contra hge
      have : (1 : ℝ) ≤ z ^ L := one_le_pow₀ (not_lt.mp hge)
      have : w ^ 4 < 1 := by dsimp [w]; norm_num
      linarith
    have hzL1_lt1 : z ^ (L - 1) < 1 := pow_lt_one₀ hz hz_lt1 (by omega)
    -- From `(1 + S) m ≤ w₀ + S` and `m ≥ 1 / 4`, we get `w₀ ≥ (1 + S) m - S ≥ (1 - 3 S) m`:
    have hw0_ge_m : (1 - 3 * S) * m ≤ w₀ := by
      have : S ≤ 4 * S * m := by nlinarith
      linarith
    have h1m3S_pos : 0 < 1 - 3 * S := by linarith
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have h_lhs :
        ((4 : ℝ) / (L : ℝ)) * ((1 - w) * (1 - w ^ 3)) * (1 - 3 * S) * m ≤
          (1 + S) * (((3 * (L : ℝ)) / (8 * b)) * m) := by
      have h1 : ((4 : ℝ) / (L : ℝ)) * ((1 - w) * (1 - w ^ 3)) ≤
          (1 - z) * (1 - z ^ (L - 1)) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hL_pos]
        have hmul4 := mul_le_mul_of_nonneg_left hfac (by norm_num : (0 : ℝ) ≤ 4)
        have heq : 4 * (((L : ℝ) / 4) * (1 - z) * (1 - z ^ (L - 1))) =
            (1 - z) * (1 - z ^ (L - 1)) * (L : ℝ) := by ring
        rwa [heq] at hmul4
      have h2 : ((4 : ℝ) / (L : ℝ)) * ((1 - w) * (1 - w ^ 3)) * ((1 - 3 * S) * m) ≤
          (1 - z) * (1 - z ^ (L - 1)) * w₀ := by
        calc
          ((4 : ℝ) / (L : ℝ)) * ((1 - w) * (1 - w ^ 3)) * ((1 - 3 * S) * m)
              ≤ ((1 - z) * (1 - z ^ (L - 1))) * ((1 - 3 * S) * m) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ (1 - z) * (1 - z ^ (L - 1)) * w₀ :=
                mul_le_mul_of_nonneg_left hw0_ge_m (by nlinarith)
      have h3 : (1 + S) * (m - E_corr) ≤ (1 + S) * (((3 * (L : ℝ)) / (8 * b)) * m) :=
        mul_le_mul_of_nonneg_left h_m_sub (by linarith)
      have hassoc :
          ((4 : ℝ) / (L : ℝ)) * ((1 - w) * (1 - w ^ 3)) * (1 - 3 * S) * m =
            ((4 : ℝ) / (L : ℝ)) * ((1 - w) * (1 - w ^ 3)) * ((1 - 3 * S) * m) := by ring
      rw [hassoc]
      exact le_trans h2 (le_trans hgap h3)
    have h_cancel_m :
        ((4 : ℝ) / (L : ℝ)) * ((1 - w) * (1 - w ^ 3)) * (1 - 3 * s) ≤
          (1 + s) * ((3 * (L : ℝ)) / (8 * b)) := by
      have h1 : ((4 : ℝ) / (L : ℝ)) * ((1 - w) * (1 - w ^ 3)) * (1 - 3 * S) ≤
          (1 + S) * ((3 * (L : ℝ)) / (8 * b)) := by
        refine le_of_mul_le_mul_right ?_ hm_pos
        simpa [mul_assoc] using h_lhs
      have h_sub_le : 1 - 3 * s ≤ 1 - 3 * S := by dsimp [s]; linarith
      have h_left_le :
          ((4 : ℝ) / (L : ℝ)) * ((1 - w) * (1 - w ^ 3)) * (1 - 3 * s) ≤
            ((4 : ℝ) / (L : ℝ)) * ((1 - w) * (1 - w ^ 3)) * (1 - 3 * S) :=
        mul_le_mul_of_nonneg_left h_sub_le (by dsimp [w]; positivity)
      have h_right_le :
          (1 + S) * ((3 * (L : ℝ)) / (8 * b)) ≤ (1 + s) * ((3 * (L : ℝ)) / (8 * b)) :=
        mul_le_mul_of_nonneg_right (by dsimp [s]; linarith) (by positivity)
      exact le_trans h_left_le (le_trans h1 h_right_le)
    have h_b_le :
        b * (32 * ((1 - w) * (1 - w ^ 3)) * (1 - 3 * s)) ≤
          3 * (1 + s) * (L : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right h_cancel_m (by positivity : 0 ≤ 8 * b * (L : ℝ))
      have h1 : ((4 : ℝ) / (L : ℝ)) * ((1 - w) * (1 - w ^ 3)) * (1 - 3 * s) *
            (8 * b * (L : ℝ)) =
          b * (32 * ((1 - w) * (1 - w ^ 3)) * (1 - 3 * s)) := by field_simp [hL_pos.ne']; ring
      have h2 : (1 + s) * ((3 * (L : ℝ)) / (8 * b)) * (8 * b * (L : ℝ)) =
          3 * (1 + s) * (L : ℝ) ^ 2 := by
        have hb8 : (8 * b : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hb.ne'
        rw [mul_assoc, div_mul_eq_mul_div, mul_div_assoc]
        rw [mul_div_cancel_left₀ (L : ℝ) hb8]
        ring
      rwa [h1, h2] at hmul
    have h_num : 3 * (1 + s) <
        (213 / 1000 : ℝ) * (32 * ((1 - w) * (1 - w ^ 3)) * (1 - 3 * s)) := by
      dsimp [w, s]; norm_num
    have hL2_pos : 0 < (L : ℝ) ^ 2 := sq_pos_of_pos hL_pos
    have h_strict : 3 * (1 + s) * (L : ℝ) ^ 2 <
        ((213 / 1000 : ℝ) * (L : ℝ) ^ 2) * (32 * ((1 - w) * (1 - w ^ 3)) * (1 - 3 * s)) := by
      have hm := mul_lt_mul_of_pos_right h_num hL2_pos
      have heq : (213 / 1000 : ℝ) * (32 * ((1 - w) * (1 - w ^ 3)) * (1 - 3 * s)) * (L : ℝ) ^ 2 =
          ((213 / 1000 : ℝ) * (L : ℝ) ^ 2) * (32 * ((1 - w) * (1 - w ^ 3)) * (1 - 3 * s)) := by
        ring
      rwa [heq] at hm
    have h_fac_pos : 0 < 32 * ((1 - w) * (1 - w ^ 3)) * (1 - 3 * s) := by dsimp [w, s]; norm_num
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt h_b_le h_strict) h_fac_pos.le

/-! ## Section 2: Opposite-Face Cube Plaquette-Pair Continuous-Gauge-Invariant Foil on `Lattice4DWilson` -/

/-- Forward unit lattice translation of an oriented 4D plaquette `p = (x, μ, ν)` along axis `k`. -/
def shiftPlaquette {L : Fin 4 → ℕ} (p : Plaquette4D L) (k : Fin 4) : Plaquette4D L :=
  ⟨(shiftSite p.1.1 k, p.1.2.1, p.1.2.2), p.2⟩

/-- Normalized real plaquette trace `u_p(U) = (1 / N) Re Tr(U_p)` on `GaugeConfig N L`. -/
def plaquetteNormalizedTrace {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (p : Plaquette4D L) : ℝ :=
  ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)

/-- Abstract opposite-face 3-cube plaquette-pair functional
`S_pair(κ, u) = κ ∑_{p = (x, μ, ν)} ∑_{k ∉ {μ, ν}} u(p) u(p + e_k)` (`12` opposite-face pairs per site). -/
def oppositeFaceCubePairFunctional {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (κ : ℝ) (u : Plaquette4D L → ℝ) : ℝ :=
  κ * ∑ p : Plaquette4D L,
    ∑ k ∈ Finset.univ.filter (fun k : Fin 4 => k ≠ p.1.2.1 ∧ k ≠ p.1.2.2),
      u p * u (shiftPlaquette p k)

/-- Opposite-face 3-cube plaquette-pair action on `SU(N)` 4D lattice gauge configurations
`GaugeConfig N L` (`Lattice4DWilson`). -/
def oppositeFaceCubePairAction {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (κ : ℝ) (U : GaugeConfig N L) : ℝ :=
  oppositeFaceCubePairFunctional κ (plaquetteNormalizedTrace U)

/-- Exact local `SU(N)` gauge invariance and global `ℤ₂` plaquette-sign parity of the opposite-face
3-cube plaquette-pair action (`Section 2`):
1. There are `12` oriented opposite-face `(μ < ν, k ∉ {μ, ν})` pairs per lattice site (`4` spacetime
   3-cubes `× 3` opposite-face pairs).
2. For every local `SU(N)` gauge transformation `g : Site4D L → SUN N` and every `U : GaugeConfig N L`,
   `oppositeFaceCubePairAction κ (gaugeTransform g U) = oppositeFaceCubePairAction κ U`.
3. `oppositeFaceCubePairFunctional κ` is invariant under global plaquette sign reversal `u ↦ -u`. -/
public theorem opposite_face_cube_plaquette_pair_gauge_invariance_and_z2_parity :
    ((∑ pq : {q : Fin 4 × Fin 4 // q.1 < q.2},
        (Finset.univ.filter (fun k : Fin 4 => k ≠ pq.1.1 ∧ k ≠ pq.1.2)).card) = 12) ∧
    (∀ {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
      (κ : ℝ) (g : Site4D L → SUN N) (U : GaugeConfig N L),
      oppositeFaceCubePairAction κ (gaugeTransform g U) = oppositeFaceCubePairAction κ U) ∧
    (∀ {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (κ : ℝ) (u : Plaquette4D L → ℝ),
      oppositeFaceCubePairFunctional κ (fun p => -u p) = oppositeFaceCubePairFunctional κ u) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro N L _ κ g U
    unfold oppositeFaceCubePairAction oppositeFaceCubePairFunctional
    have h_pt : plaquetteNormalizedTrace (gaugeTransform g U) = plaquetteNormalizedTrace U := by
      funext p
      unfold plaquetteNormalizedTrace
      rw [trace_plaquetteHolonomy_gaugeTransform]
    rw [h_pt]
  · intro L _ κ u
    unfold oppositeFaceCubePairFunctional
    congr 1
    refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun k _ => by ring))

/-- Zero-float certificate for the `κ = 512` opposite-face cube plaquette-pair foil (`Section 2`):
1. At `κ = 512` and small-ball collar `r = 1 / 50`, `C₀ = 60 + 12 · 512 · 16 r^2 = 62076 / 625`,
   `e^{(256 - C₀) / 4} > 2^{40}`, and for `z = 3 / 2^{40}` the Peierls polymer flip rate satisfies
   `η = 1600 z^4 / (1 - 2 z) < 1 / 2^{140}`.
2. For every `M ≥ 15` (i.e. `M = L^2 - 1` for all `L ≥ 4`) and every binary symmetric channel
   flip rate `0 < ε ≤ 1 / 2^{140}`, the `M`-channel mutual information lower bound satisfies
   `M * (Real.log 2 + ε * Real.log ε + (1 - ε) * Real.log (1 - ε)) > 10`. -/
public theorem kappa_512_cube_pair_foil_mutual_info_and_renyi_lower_bound :
    (let r : ℝ := 1 / 50
     let C₀ : ℝ := 60 + 12 * 512 * 16 * r ^ 2
     let z : ℝ := 3 / (2 : ℝ) ^ 40
     C₀ = (62076 / 625 : ℝ) ∧
     (2 : ℝ) ^ 40 < Real.exp ((256 - C₀) / 4) ∧
     (1600 * z ^ 4) / (1 - 2 * z) < 1 / (2 : ℝ) ^ 140) ∧
    (∀ (M : ℕ), 15 ≤ M → ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / (2 : ℝ) ^ 140 →
      (10 : ℝ) < (M : ℝ) * (Real.log 2 + ε * Real.log ε + (1 - ε) * Real.log (1 - ε))) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    let r : ℝ := 1 / 50
    let C₀ : ℝ := 60 + 12 * 512 * 16 * r ^ 2
    let z : ℝ := 3 / (2 : ℝ) ^ 40
    have hC0 : C₀ = (62076 / 625 : ℝ) := by dsimp [C₀, r]; norm_num
    let u40 : ℝ := (256 - C₀) / 160
    have hu40_gt2 : (2 : ℝ) < Real.exp u40 := by
      have hlo := (expPoly6_sandwich u40 (by dsimp [u40, C₀, r]; norm_num)
        (by dsimp [u40, C₀, r]; norm_num)).1
      have hpoly : (2 : ℝ) < expPoly6 u40 := by dsimp [u40, C₀, r, expPoly6]; norm_num
      exact lt_of_lt_of_le hpoly hlo
    have hexp_40 : (2 : ℝ) ^ 40 < Real.exp ((256 - C₀) / 4) := by
      have hpow : (2 : ℝ) ^ 40 < (Real.exp u40) ^ 40 :=
        pow_lt_pow_left₀ hu40_gt2 (by norm_num) (by norm_num)
      have hmul : (Real.exp u40) ^ 40 = Real.exp ((256 - C₀) / 4) := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp [u40]; ring
      rwa [hmul] at hpow
    have heta : (1600 * z ^ 4) / (1 - 2 * z) < 1 / (2 : ℝ) ^ 140 := by
      dsimp [z]; norm_num
    exact ⟨hC0, hexp_40, heta⟩
  · intro M hM ε hε0 hε_ub
    -- 1. `Real.log 2 > 693 / 1000`:
    have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hhi := (expPoly6_sandwich (693 / 1000) (by norm_num) (by norm_num)).2
      have hnum : expPoly6 (693 / 1000) + (693 / 1000 : ℝ) ^ 7 / 4320 < 2 := by
        dsimp [expPoly6]; norm_num
      exact lt_of_le_of_lt hhi hnum
    -- 2. `ε * Real.log ε ≥ -2 * √ε ≥ -1 / 2^69`:
    let y : ℝ := Real.sqrt ε
    have hy_pos : 0 < y := Real.sqrt_pos.mpr hε0
    have hy_sq : y ^ 2 = ε := Real.sq_sqrt hε0.le
    have hy_ub : y ≤ 1 / (2 : ℝ) ^ 70 := by
      have hsq : y ^ 2 ≤ (1 / (2 : ℝ) ^ 70) ^ 2 := by
        rw [hy_sq]
        have : (1 / (2 : ℝ) ^ 70) ^ 2 = 1 / (2 : ℝ) ^ 140 := by norm_num
        rwa [this]
      by_contra hgt
      have : (1 / (2 : ℝ) ^ 70) ^ 2 < y ^ 2 :=
        pow_lt_pow_left₀ (not_le.mp hgt) (by norm_num) (by norm_num)
      linarith
    have h_elog : -(1 / (2 : ℝ) ^ 69) ≤ ε * Real.log ε := by
      have h_logy : Real.log (1 / y) ≤ 1 / y - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h_log_eps : Real.log ε = -2 * Real.log (1 / y) := by
        have h1 : Real.log (1 / y) = -Real.log y := by
          rw [one_div, Real.log_inv]
        rw [← hy_sq, Real.log_pow, h1]
        push_cast; ring
      have h_mul : -2 * y ≤ ε * Real.log ε := by
        rw [h_log_eps, ← hy_sq]
        have h1 : y * Real.log (1 / y) ≤ 1 - y := by
          have := mul_le_mul_of_nonneg_left h_logy hy_pos.le
          have hcancel : y * (1 / y - 1) = 1 - y := by field_simp [hy_pos.ne']
          rwa [hcancel] at this
        have h2 : y ^ 2 * (-2 * Real.log (1 / y)) = -2 * y * (y * Real.log (1 / y)) := by ring
        rw [h2]
        nlinarith [hy_pos]
      have : -(1 / (2 : ℝ) ^ 69) ≤ -2 * y := by linarith [hy_ub]
      exact le_trans this h_mul
    -- 3. `(1 - ε) * Real.log (1 - ε) ≥ -ε ≥ -1 / 2^140`:
    have h1mε_pos : 0 < 1 - ε := by
      have : (1 : ℝ) / (2 : ℝ) ^ 140 < 1 := by norm_num
      linarith
    have h_1melog : -(1 / (2 : ℝ) ^ 140) ≤ (1 - ε) * Real.log (1 - ε) := by
      have h_inv_log : Real.log (1 / (1 - ε)) ≤ 1 / (1 - ε) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h1 : Real.log (1 / (1 - ε)) = -Real.log (1 - ε) := by
        rw [one_div, Real.log_inv]
      have hmul := mul_le_mul_of_nonneg_left h_inv_log h1mε_pos.le
      have hcancel : (1 - ε) * (1 / (1 - ε) - 1) = ε := by field_simp [h1mε_pos.ne']; ring
      rw [h1, hcancel] at hmul
      linarith [hε_ub]
    have h_chan_pos :
        (69 / 100 : ℝ) < Real.log 2 + ε * Real.log ε + (1 - ε) * Real.log (1 - ε) := by
      have : (69 / 100 : ℝ) < (693 / 1000 : ℝ) - 1 / (2 : ℝ) ^ 69 - 1 / (2 : ℝ) ^ 140 := by
        norm_num
      linarith [hlog2, h_elog, h_1melog]
    have hM_ge : (15 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    calc
      (10 : ℝ) < 15 * (69 / 100 : ℝ) := by norm_num
      _ ≤ (M : ℝ) * (69 / 100 : ℝ) := mul_le_mul_of_nonneg_right hM_ge (by norm_num)
      _ < (M : ℝ) * (Real.log 2 + ε * Real.log ε + (1 - ε) * Real.log (1 - ε)) :=
          mul_lt_mul_of_pos_left h_chan_pos (by linarith)

/-! ## Section 3: Iterated 2-Stout Continuous 4D Brillouin Bounds `63281 / 14280`, Lazy-Walk `γ_* > 2.507`, Extensive-Stability `L^q` Moments, and 3-Point RP Non-Wick Cumulant Witness -/

/-- Alias Laplacian eigenvalue `λ_ℓ(v)` for `ℓ = (b0, b1, b2, b3) ∈ Bool^4` and `v = (v0, v1, v2, v3)`. -/
def aliasEigenvalue (b0 b1 b2 b3 : Bool) (v0 v1 v2 v3 : ℝ) : ℝ :=
  (if b0 then 4 - v0 else v0) + (if b1 then 4 - v1 else v1) +
    (if b2 then 4 - v2 else v2) + (if b3 then 4 - v3 else v3)

/-- Transverse 2x-blocking alias weight `(v0 / 4) / 4` (`b0 = true`) vs `((1 - v0 / 4) / 4)` (`b0 = false`). -/
def aliasWeight (b0 : Bool) (v0 : ℝ) : ℝ :=
  (if b0 then v0 / 4 else 1 - v0 / 4) / 4

/-- 4D Brillouin alias contraction factor `S₂^{(k)}(v)` summing over all `16` alias modes `Bool^4`. -/
def brillouinAliasS2 (k : ℕ) (v0 v1 v2 v3 : ℝ) : ℝ :=
  ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
    aliasWeight b0 v0 * (1 - aliasEigenvalue b0 b1 b2 b3 v0 v1 v2 v3 / 16) ^ (2 * k)

/-- 4D Brillouin nonzero-alias Green sum `S₁^{(k)}(v)` summing over the `15` nonzero modes
`(b0, b1, b2, b3) ≠ (false, false, false, false)`. -/
def brillouinAliasS1 (k : ℕ) (v0 v1 v2 v3 : ℝ) : ℝ :=
  ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, ∑ b3 : Bool,
    if (b0 || b1 || b2 || b3) then
      aliasWeight b0 v0 *
        (1 - aliasEigenvalue b0 b1 b2 b3 v0 v1 v2 v3 / 16) ^ (2 * k) /
        aliasEigenvalue b0 b1 b2 b3 v0 v1 v2 v3
    else 0

set_option maxHeartbeats 600000 in
/-- Exact sum-of-even-powers factorization and sharp two-sided bounds for `S₂^{(1)}` and `S₂^{(2)}`
over the **entire** continuous 4D Brillouin zone `[0, 4]^4` (`Section 3`):
1. With `t_μ = 2 - v_μ`, `128 * S₂^{(1)}(v) = 64 + 9 t₀^2 + t₁^2 + t₂^2 + t₃^2` and
   `32768 * S₂^{(2)}(v) = 4096 + 1408 t₀^2 + 384 (t₁^2 + t₂^2 + t₃^2) + 17 t₀^4 +
     54 t₀^2 (t₁^2 + t₂^2 + t₃^2) + t₁^4 + t₂^4 + t₃^4 + 6 (t₁^2 t₂^2 + t₁^2 t₃^2 + t₂^2 t₃^2)`.
2. For all `v ∈ [0, 4]^4`, `1 / 2 ≤ S₂^{(1)}(v) ≤ 7 / 8` and `1 / 8 ≤ S₂^{(2)}(v) ≤ 137 / 256`
   (attained at `(2, 2, 2, 2)` and `(0, 0, 0, 0)` respectively). -/
public theorem brillouin_alias_s2_continuous_zone_sharp_bounds :
    (∀ v0 v1 v2 v3 : ℝ,
      128 * brillouinAliasS2 1 v0 v1 v2 v3 =
        64 + 9 * (2 - v0) ^ 2 + (2 - v1) ^ 2 + (2 - v2) ^ 2 + (2 - v3) ^ 2 ∧
      32768 * brillouinAliasS2 2 v0 v1 v2 v3 =
        4096 + 1408 * (2 - v0) ^ 2 + 384 * ((2 - v1) ^ 2 + (2 - v2) ^ 2 + (2 - v3) ^ 2) +
          17 * (2 - v0) ^ 4 + 54 * (2 - v0) ^ 2 * ((2 - v1) ^ 2 + (2 - v2) ^ 2 + (2 - v3) ^ 2) +
          (2 - v1) ^ 4 + (2 - v2) ^ 4 + (2 - v3) ^ 4 +
          6 * ((2 - v1) ^ 2 * (2 - v2) ^ 2 + (2 - v1) ^ 2 * (2 - v3) ^ 2 +
            (2 - v2) ^ 2 * (2 - v3) ^ 2)) ∧
    (∀ v0 v1 v2 v3 : ℝ,
      0 ≤ v0 → v0 ≤ 4 → 0 ≤ v1 → v1 ≤ 4 → 0 ≤ v2 → v2 ≤ 4 → 0 ≤ v3 → v3 ≤ 4 →
      (1 / 2 : ℝ) ≤ brillouinAliasS2 1 v0 v1 v2 v3 ∧
      brillouinAliasS2 1 v0 v1 v2 v3 ≤ (7 / 8 : ℝ) ∧
      (1 / 8 : ℝ) ≤ brillouinAliasS2 2 v0 v1 v2 v3 ∧
      brillouinAliasS2 2 v0 v1 v2 v3 ≤ (137 / 256 : ℝ)) ∧
    (brillouinAliasS2 1 2 2 2 2 = (1 / 2 : ℝ) ∧
     brillouinAliasS2 1 0 0 0 0 = (7 / 8 : ℝ) ∧
     brillouinAliasS2 2 2 2 2 2 = (1 / 8 : ℝ) ∧
     brillouinAliasS2 2 0 0 0 0 = (137 / 256 : ℝ)) := by
  have h_id : ∀ v0 v1 v2 v3 : ℝ,
      128 * brillouinAliasS2 1 v0 v1 v2 v3 =
        64 + 9 * (2 - v0) ^ 2 + (2 - v1) ^ 2 + (2 - v2) ^ 2 + (2 - v3) ^ 2 ∧
      32768 * brillouinAliasS2 2 v0 v1 v2 v3 =
        4096 + 1408 * (2 - v0) ^ 2 + 384 * ((2 - v1) ^ 2 + (2 - v2) ^ 2 + (2 - v3) ^ 2) +
          17 * (2 - v0) ^ 4 + 54 * (2 - v0) ^ 2 * ((2 - v1) ^ 2 + (2 - v2) ^ 2 + (2 - v3) ^ 2) +
          (2 - v1) ^ 4 + (2 - v2) ^ 4 + (2 - v3) ^ 4 +
          6 * ((2 - v1) ^ 2 * (2 - v2) ^ 2 + (2 - v1) ^ 2 * (2 - v3) ^ 2 +
            (2 - v2) ^ 2 * (2 - v3) ^ 2) := by
    intro v0 v1 v2 v3
    unfold brillouinAliasS2 aliasWeight aliasEigenvalue
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    constructor <;> ring
  refine ⟨h_id, ?_, ?_⟩
  · intro v0 v1 v2 v3 hv00 hv04 hv10 hv14 hv20 hv24 hv30 hv34
    rcases h_id v0 v1 v2 v3 with ⟨h1, h2⟩
    have ht0 : 0 ≤ (2 - v0) ^ 2 ∧ (2 - v0) ^ 2 ≤ 4 := ⟨sq_nonneg _, by nlinarith⟩
    have ht1 : 0 ≤ (2 - v1) ^ 2 ∧ (2 - v1) ^ 2 ≤ 4 := ⟨sq_nonneg _, by nlinarith⟩
    have ht2 : 0 ≤ (2 - v2) ^ 2 ∧ (2 - v2) ^ 2 ≤ 4 := ⟨sq_nonneg _, by nlinarith⟩
    have ht3 : 0 ≤ (2 - v3) ^ 2 ∧ (2 - v3) ^ 2 ≤ 4 := ⟨sq_nonneg _, by nlinarith⟩
    have ht04 : 0 ≤ (2 - v0) ^ 4 ∧ (2 - v0) ^ 4 ≤ 16 := by
      have : (2 - v0) ^ 4 = ((2 - v0) ^ 2) ^ 2 := by ring
      rw [this]; exact ⟨sq_nonneg _, by nlinarith [ht0.1, ht0.2]⟩
    have ht14 : 0 ≤ (2 - v1) ^ 4 ∧ (2 - v1) ^ 4 ≤ 16 := by
      have : (2 - v1) ^ 4 = ((2 - v1) ^ 2) ^ 2 := by ring
      rw [this]; exact ⟨sq_nonneg _, by nlinarith [ht1.1, ht1.2]⟩
    have ht24 : 0 ≤ (2 - v2) ^ 4 ∧ (2 - v2) ^ 4 ≤ 16 := by
      have : (2 - v2) ^ 4 = ((2 - v2) ^ 2) ^ 2 := by ring
      rw [this]; exact ⟨sq_nonneg _, by nlinarith [ht2.1, ht2.2]⟩
    have ht34 : 0 ≤ (2 - v3) ^ 4 ∧ (2 - v3) ^ 4 ≤ 16 := by
      have : (2 - v3) ^ 4 = ((2 - v3) ^ 2) ^ 2 := by ring
      rw [this]; exact ⟨sq_nonneg _, by nlinarith [ht3.1, ht3.2]⟩
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · have hp1 : 0 ≤ 54 * (2 - v0) ^ 2 * ((2 - v1) ^ 2 + (2 - v2) ^ 2 + (2 - v3) ^ 2) := by
        positivity
      have hp2 : 0 ≤ 6 * ((2 - v1) ^ 2 * (2 - v2) ^ 2 + (2 - v1) ^ 2 * (2 - v3) ^ 2 +
          (2 - v2) ^ 2 * (2 - v3) ^ 2) := by positivity
      linarith
    · have hp1 : 54 * (2 - v0) ^ 2 * ((2 - v1) ^ 2 + (2 - v2) ^ 2 + (2 - v3) ^ 2) ≤
          54 * 4 * 12 := by nlinarith [ht0.1, ht0.2, ht1.1, ht1.2, ht2.1, ht2.2, ht3.1, ht3.2]
      have hp2 : 6 * ((2 - v1) ^ 2 * (2 - v2) ^ 2 + (2 - v1) ^ 2 * (2 - v3) ^ 2 +
          (2 - v2) ^ 2 * (2 - v3) ^ 2) ≤ 6 * (16 + 16 + 16) := by
        nlinarith [ht1.1, ht1.2, ht2.1, ht2.2, ht3.1, ht3.2]
      linarith
  · rcases h_id 2 2 2 2 with ⟨ha1, ha2⟩
    rcases h_id 0 0 0 0 with ⟨hb1, hb2⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 1200000 in
/-- Zero-calculus 4-axis Bernstein endpoint-secant proof over the **entire** continuous reduced
Brillouin cube `[0, 2]^4` that `S₁^{(1)}(v) ≤ 1289 / 7680` and `S₁^{(2)}(v) ≤ 49001 / 491520`
(attained at `(0, 2, 0, 0)`), together with the uniform all-depth iterated stout covariance
recurrence `c_m ≤ 1 + 16 b₁ / (1 - b₂)` giving `K₁ = 1349 / 60` and `K₂ = 63281 / 14280`
(`> 5 ×` reduction in linearized blocked-plaquette covariance, `Section 3`). -/
public theorem brillouin_alias_s1_continuous_cube_max_and_all_depth_stout_stability :
    (∀ v0 v1 v2 v3 : ℝ,
      0 ≤ v0 → v0 ≤ 2 → 0 ≤ v1 → v1 ≤ 2 → 0 ≤ v2 → v2 ≤ 2 → 0 ≤ v3 → v3 ≤ 2 →
      brillouinAliasS1 1 v0 v1 v2 v3 ≤ (1289 / 7680 : ℝ) ∧
      brillouinAliasS1 2 v0 v1 v2 v3 ≤ (49001 / 491520 : ℝ)) ∧
    (brillouinAliasS1 1 0 2 0 0 = (1289 / 7680 : ℝ) ∧
     brillouinAliasS1 2 0 2 0 0 = (49001 / 491520 : ℝ)) ∧
    (1 + 16 * (1289 / 7680 : ℝ) / (1 - (7 / 8 : ℝ)) = (1349 / 60 : ℝ) ∧
     1 + 16 * (49001 / 491520 : ℝ) / (1 - (137 / 256 : ℝ)) = (63281 / 14280 : ℝ) ∧
     5 * (63281 / 14280 : ℝ) < (1349 / 60 : ℝ)) ∧
    (∀ (b₁ b₂ : ℝ) (c : ℕ → ℝ),
      0 ≤ b₁ → 0 ≤ b₂ → b₂ < 1 → c 0 ≤ 1 →
      (∀ m : ℕ, c (m + 1) ≤ b₂ * c m + 16 * b₁) →
      ∀ m : ℕ, c m ≤ 1 + (16 * b₁) / (1 - b₂)) := by
  -- 1. Spatial secant inequalities for `f_k(B + u) = (1 - (B + u)/16)^{2k} / (B + u)` (`B ∈ [2, 14]`, `u ∈ [0, 2]`):
  have h_sec_sp1 : ∀ B u : ℝ, 2 ≤ B → B ≤ 14 → 0 ≤ u → u ≤ 2 →
      (1 - (B + u) / 16) ^ 2 / (B + u) ≤
        (1 - u / 2) * ((1 - B / 16) ^ 2 / B) + (u / 2) * ((1 - (B + 2) / 16) ^ 2 / (B + 2)) := by
    intro B u hB2 _ hu0 hu2
    have hB_pos : 0 < B := by linarith
    have hB2_pos : 0 < B + 2 := by linarith
    have hBu_pos : 0 < B + u := by linarith
    have hid :
        ((1 - u / 2) * ((1 - B / 16) ^ 2 / B) + (u / 2) * ((1 - (B + 2) / 16) ^ 2 / (B + 2))) -
          (1 - (B + u) / 16) ^ 2 / (B + u) =
        (u * (2 - u)) / (B * (B + 2) * (B + u)) := by
      field_simp [hB_pos.ne', hB2_pos.ne', hBu_pos.ne']
      ring
    have hnn : 0 ≤ (u * (2 - u)) / (B * (B + 2) * (B + u)) :=
      div_nonneg (mul_nonneg hu0 (by linarith)) (by positivity)
    linarith
  have h_sec_sp2 : ∀ B u : ℝ, 2 ≤ B → B ≤ 14 → 0 ≤ u → u ≤ 2 →
      (1 - (B + u) / 16) ^ 4 / (B + u) ≤
        (1 - u / 2) * ((1 - B / 16) ^ 4 / B) + (u / 2) * ((1 - (B + 2) / 16) ^ 4 / (B + 2)) := by
    intro B u hB2 hB14 hu0 hu2
    have hB_pos : 0 < B := by linarith
    have hB2_pos : 0 < B + 2 := by linarith
    have hBu_pos : 0 < B + u := by linarith
    let z2 : ℝ := 14 - B
    let y : ℝ := 2 - u
    have hz2 : 0 ≤ z2 := by dsimp [z2]; linarith
    have hy : 0 ≤ y := by dsimp [y]; linarith
    let P_sp : ℝ :=
      3 * B ^ 4 + 4 * B ^ 3 * u - 56 * B ^ 3 + B ^ 2 * u ^ 2 - 54 * B ^ 2 * u -
        124 * B ^ 2 + 2 * B * u ^ 2 - 124 * B * u + 65536
    have hP_bern :
        (14 : ℝ) ^ 4 * 2 ^ 2 * P_sp =
          1024 * B ^ 4 * u ^ 2 + 2944 * B ^ 4 * u * y + 2816 * B ^ 4 * y ^ 2 +
          30976 * B ^ 3 * u ^ 2 * z2 + 88944 * B ^ 3 * u * y * z2 + 59872 * B ^ 3 * y ^ 2 * z2 +
          338448 * B ^ 2 * u ^ 2 * z2 ^ 2 + 706240 * B ^ 2 * u * y * z2 ^ 2 +
          368912 * B ^ 2 * y ^ 2 * z2 ^ 2 + 258784 * B * u ^ 2 * z2 ^ 3 +
          520816 * B * u * y * z2 ^ 3 + 262144 * B * y ^ 2 * z2 ^ 3 +
          65536 * u ^ 2 * z2 ^ 4 + 131072 * u * y * z2 ^ 4 + 65536 * y ^ 2 * z2 ^ 4 := by
      dsimp [P_sp, z2, y]; ring
    have hP_nn : 0 ≤ P_sp := by
      have : 0 ≤ (14 : ℝ) ^ 4 * 2 ^ 2 * P_sp := by rw [hP_bern]; positivity
      linarith
    have hid :
        ((1 - u / 2) * ((1 - B / 16) ^ 4 / B) + (u / 2) * ((1 - (B + 2) / 16) ^ 4 / (B + 2))) -
          (1 - (B + u) / 16) ^ 4 / (B + u) =
        (u * (2 - u) * P_sp) / (65536 * B * (B + 2) * (B + u)) := by
      dsimp [P_sp]
      field_simp [hB_pos.ne', hB2_pos.ne', hBu_pos.ne']
      ring
    have hnn : 0 ≤ (u * (2 - u) * P_sp) / (65536 * B * (B + 2) * (B + u)) :=
      div_nonneg (mul_nonneg (mul_nonneg hu0 hy) hP_nn) (by positivity)
    linarith
  -- Unified spatial coordinate secant for any mode `(b_axis : Bool)` (`B_other + (if b_axis then 4 - u else u)`):
  have h_sec_mode_sp : ∀ (k : ℕ), (k = 1 ∨ k = 2) → ∀ (b_axis : Bool) (B u : ℝ),
      (if b_axis then 0 ≤ B ∧ B ≤ 12 else 2 ≤ B ∧ B ≤ 14) → 0 ≤ u → u ≤ 2 →
      (1 - (B + (if b_axis then 4 - u else u)) / 16) ^ (2 * k) /
          (B + (if b_axis then 4 - u else u)) ≤
        (1 - u / 2) *
            ((1 - (B + (if b_axis then 4 else 0)) / 16) ^ (2 * k) /
              (B + (if b_axis then 4 else 0))) +
          (u / 2) *
            ((1 - (B + (if b_axis then 2 else 2)) / 16) ^ (2 * k) /
              (B + (if b_axis then 2 else 2))) := by
    intro k hk b_axis B u hB hu0 hu2
    cases b_axis with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hB ⊢
        rcases hk with rfl | rfl
        · simpa using h_sec_sp1 B u hB.1 hB.2 hu0 hu2
        · simpa using h_sec_sp2 B u hB.1 hB.2 hu0 hu2
    | true =>
        simp only [↓reduceIte] at hB ⊢
        let B' : ℝ := B + 2
        let u' : ℝ := 2 - u
        have hB'2 : 2 ≤ B' := by dsimp [B']; linarith [hB.1]
        have hB'14 : B' ≤ 14 := by dsimp [B']; linarith [hB.2]
        have hu'0 : 0 ≤ u' := by dsimp [u']; linarith
        have hu'2 : u' ≤ 2 := by dsimp [u']; linarith
        have heq1 : B + (4 - u) = B' + u' := by dsimp [B', u']; ring
        have heq2 : B + 4 = B' + 2 := by dsimp [B']; ring
        have hw1 : 1 - u' / 2 = u / 2 := by dsimp [u']; ring
        have hw2 : u' / 2 = 1 - u / 2 := by dsimp [u']; ring
        rcases hk with rfl | rfl
        · have h := h_sec_sp1 B' u' hB'2 hB'14 hu'0 hu'2
          rw [← heq1, ← heq2, hw1, hw2] at h
          dsimp [B'] at h
          linarith
        · have h := h_sec_sp2 B' u' hB'2 hB'14 hu'0 hu'2
          rw [← heq1, ← heq2, hw1, hw2] at h
          dsimp [B'] at h
          linarith
  -- 2. Temporal `v0` secants for `b0 = false` (`A ∈ [2, 12]`) and `b0 = true` (`B1 ∈ [4, 16]`):
  have h_sec_v0_false : ∀ (k : ℕ), (k = 1 ∨ k = 2) → ∀ A u : ℝ,
      2 ≤ A → A ≤ 12 → 0 ≤ u → u ≤ 2 →
      aliasWeight false u * (1 - (u + A) / 16) ^ (2 * k) / (u + A) ≤
        (1 - u / 2) * (aliasWeight false 0 * (1 - A / 16) ^ (2 * k) / A) +
          (u / 2) * (aliasWeight false 2 * (1 - (2 + A) / 16) ^ (2 * k) / (2 + A)) := by
    intro k hk A u hA2 hA12 hu0 hu2
    unfold aliasWeight
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hA_pos : 0 < A := by linarith
    have hA2_pos : 0 < 2 + A := by linarith
    have hAu_pos : 0 < u + A := by linarith
    let x : ℝ := 12 - A
    let y : ℝ := 2 - u
    have hx : 0 ≤ x := by dsimp [x]; linarith
    have hy : 0 ≤ y := by dsimp [y]; linarith
    rcases hk with rfl | rfl
    · let P0_1 : ℝ := 1024 + 256 * A - A ^ 3 - A ^ 2 * u - 2 * A ^ 2 - 2 * A * u
      have hP_pos : 0 ≤ P0_1 := by
        have : P0_1 = 1024 + A * (60 + (12 - A) * (16 + A) + (2 - u) * (A + 2)) := by
          dsimp [P0_1]; ring
        rw [this]
        have : 0 ≤ (12 - A) * (16 + A) := mul_nonneg hx (by linarith)
        have : 0 ≤ (2 - u) * (A + 2) := mul_nonneg hy (by linarith)
        positivity
      have hid :
          ((1 - u / 2) * (((1 - 0 / 4) / 4) * (1 - A / 16) ^ 2 / A) +
            (u / 2) * (((1 - 2 / 4) / 4) * (1 - (2 + A) / 16) ^ 2 / (2 + A))) -
            ((1 - u / 4) / 4) * (1 - (u + A) / 16) ^ 2 / (u + A) =
          (u * (2 - u) * P0_1) / (4096 * A * (2 + A) * (u + A)) := by
        dsimp [P0_1]
        field_simp [hA_pos.ne', hA2_pos.ne', hAu_pos.ne']
        ring
      have hnn : 0 ≤ (u * (2 - u) * P0_1) / (4096 * A * (2 + A) * (u + A)) :=
        div_nonneg (mul_nonneg (mul_nonneg hu0 hy) hP_pos) (by positivity)
      linarith
    · let P0_2 : ℝ :=
        -3 * A ^ 5 - 6 * A ^ 4 * u + 128 * A ^ 4 - 4 * A ^ 3 * u ^ 2 + 188 * A ^ 3 * u -
          1392 * A ^ 3 - A ^ 2 * u ^ 3 + 58 * A ^ 2 * u ^ 2 - 1260 * A ^ 2 * u - 3320 * A ^ 2 -
          2 * A * u ^ 3 + 132 * A * u ^ 2 - 3320 * A * u + 65536 * A + 262144
      have hP_bern :
          (12 : ℝ) ^ 5 * 2 ^ 3 * P0_2 =
            41920 * A ^ 5 * u ^ 3 + 147264 * A ^ 5 * u ^ 2 * y + 176832 * A ^ 5 * u * y ^ 2 +
            72832 * A ^ 5 * y ^ 3 + 574976 * A ^ 4 * u ^ 3 * x + 1953792 * A ^ 4 * u ^ 2 * x * y +
            2240256 * A ^ 4 * u * x * y ^ 2 + 865664 * A ^ 4 * x * y ^ 3 +
            2689408 * A ^ 3 * u ^ 3 * x ^ 2 + 8777856 * A ^ 3 * u ^ 2 * x ^ 2 * y +
            9584256 * A ^ 3 * u * x ^ 2 * y ^ 2 + 3500416 * A ^ 3 * x ^ 2 * y ^ 3 +
            4664320 * A ^ 2 * u ^ 3 * x ^ 3 + 14562816 * A ^ 2 * u ^ 2 * x ^ 3 * y +
            15185664 * A ^ 2 * u * x ^ 3 * y ^ 2 + 5289088 * A ^ 2 * x ^ 3 * y ^ 3 +
            2023616 * A * u ^ 3 * x ^ 4 + 6138432 * A * u ^ 2 * x ^ 4 * y +
            6211776 * A * u * x ^ 4 * y ^ 2 + 2097152 * A * x ^ 4 * y ^ 3 +
            262144 * u ^ 3 * x ^ 5 + 786432 * u ^ 2 * x ^ 5 * y +
            786432 * u * x ^ 5 * y ^ 2 + 262144 * x ^ 5 * y ^ 3 := by
        dsimp [P0_2, x, y]; ring
      have hP_pos : 0 ≤ P0_2 := by
        have : 0 ≤ (12 : ℝ) ^ 5 * 2 ^ 3 * P0_2 := by rw [hP_bern]; positivity
        linarith
      have hid :
          ((1 - u / 2) * (((1 - 0 / 4) / 4) * (1 - A / 16) ^ 4 / A) +
            (u / 2) * (((1 - 2 / 4) / 4) * (1 - (2 + A) / 16) ^ 4 / (2 + A))) -
            ((1 - u / 4) / 4) * (1 - (u + A) / 16) ^ 4 / (u + A) =
          (u * (2 - u) * P0_2) / (1048576 * A * (2 + A) * (u + A)) := by
        dsimp [P0_2]
        field_simp [hA_pos.ne', hA2_pos.ne', hAu_pos.ne']
        ring
      have hnn : 0 ≤ (u * (2 - u) * P0_2) / (1048576 * A * (2 + A) * (u + A)) :=
        div_nonneg (mul_nonneg (mul_nonneg hu0 hy) hP_pos) (by positivity)
      linarith
  have h_sec_v0_true : ∀ (k : ℕ), (k = 1 ∨ k = 2) → ∀ A u : ℝ,
      0 ≤ A → A ≤ 12 → 0 ≤ u → u ≤ 2 →
      aliasWeight true u * (1 - ((4 - u) + A) / 16) ^ (2 * k) / ((4 - u) + A) ≤
        (1 - u / 2) * (aliasWeight true 0 * (1 - (4 + A) / 16) ^ (2 * k) / (4 + A)) +
          (u / 2) * (aliasWeight true 2 * (1 - (2 + A) / 16) ^ (2 * k) / (2 + A)) := by
    intro k hk A u hA0 hA12 hu0 hu2
    unfold aliasWeight
    simp only [↓reduceIte]
    let B1 : ℝ := 4 + A
    have hB1_4 : 4 ≤ B1 := by dsimp [B1]; linarith
    have hB1_16 : B1 ≤ 16 := by dsimp [B1]; linarith
    have hB1m2_pos : 0 < B1 - 2 := by linarith
    have hB1mu_pos : 0 < B1 - u := by linarith
    have hB1_pos : 0 < B1 := by linarith
    let x : ℝ := 16 - B1
    let y : ℝ := 2 - u
    have hx0 : 0 ≤ x := by dsimp [x]; linarith
    have hx12 : x ≤ 12 := by dsimp [x]; linarith
    have hy : 0 ≤ y := by dsimp [y]; linarith
    have heq_u : (4 - u) + A = B1 - u := by dsimp [B1]; ring
    have heq_2 : 2 + A = B1 - 2 := by dsimp [B1]; ring
    have heq_0 : 4 + A = B1 := by dsimp [B1]
    rw [heq_u, heq_2, heq_0]
    rcases hk with rfl | rfl
    · let P1_1 : ℝ := 256 - B1 ^ 2 + B1 * u + 2 * B1 - 2 * u
      have hP_pos : 0 ≤ P1_1 := by
        have : P1_1 = 4 + (16 - B1) * (16 + B1) + (2 + u) * (B1 - 2) := by dsimp [P1_1]; ring
        rw [this]
        have : 0 ≤ (16 - B1) * (16 + B1) := mul_nonneg hx0 (by linarith)
        have : 0 ≤ (2 + u) * (B1 - 2) := mul_nonneg (by linarith) hB1m2_pos.le
        linarith
      have hid :
          ((1 - u / 2) * ((0 / 4 / 4) * (1 - B1 / 16) ^ 2 / B1) +
            (u / 2) * ((2 / 4 / 4) * (1 - (B1 - 2) / 16) ^ 2 / (B1 - 2))) -
            (u / 4 / 4) * (1 - (B1 - u) / 16) ^ 2 / (B1 - u) =
          (u * (2 - u) * P1_1) / (4096 * (B1 - 2) * (B1 - u)) := by
        dsimp [P1_1]
        field_simp [hB1_pos.ne', hB1m2_pos.ne', hB1mu_pos.ne']
        ring
      have hnn : 0 ≤ (u * (2 - u) * P1_1) / (4096 * (B1 - 2) * (B1 - u)) :=
        div_nonneg (mul_nonneg (mul_nonneg hu0 hy) hP_pos) (by positivity)
      linarith
    · let P1_2 : ℝ :=
        -3 * B1 ^ 4 + 6 * B1 ^ 3 * u + 140 * B1 ^ 3 - 4 * B1 ^ 2 * u ^ 2 - 212 * B1 ^ 2 * u -
          1936 * B1 ^ 2 + B1 * u ^ 3 + 74 * B1 * u ^ 2 + 2068 * B1 * u + 3336 * B1 -
          2 * u ^ 3 - 132 * u ^ 2 - 3336 * u + 65536
      have hP_pos : 0 ≤ P1_2 := by
        have hrew :
            P1_2 = 128 + 248 * x + 176 * x ^ 2 + (52 - 3 * x) * x ^ 3 +
              56 * u + 108 * u * x + (76 - 6 * x) * u * x ^ 2 +
              28 * u ^ 2 + (54 - 4 * x) * u ^ 2 * x + (14 - x) * u ^ 3 := by
          dsimp [P1_2, x]; ring
        rw [hrew]
        have h1 : 0 ≤ (52 - 3 * x) * x ^ 3 := mul_nonneg (by linarith) (by positivity)
        have h2 : 0 ≤ (76 - 6 * x) * u * x ^ 2 :=
          mul_nonneg (mul_nonneg (by linarith) hu0) (by positivity)
        have h3 : 0 ≤ (54 - 4 * x) * u ^ 2 * x :=
          mul_nonneg (mul_nonneg (by linarith) (by positivity)) hx0
        have h4 : 0 ≤ (14 - x) * u ^ 3 := mul_nonneg (by linarith) (by positivity)
        positivity
      have hid :
          ((1 - u / 2) * ((0 / 4 / 4) * (1 - B1 / 16) ^ 4 / B1) +
            (u / 2) * ((2 / 4 / 4) * (1 - (B1 - 2) / 16) ^ 4 / (B1 - 2))) -
            (u / 4 / 4) * (1 - (B1 - u) / 16) ^ 4 / (B1 - u) =
          (u * (2 - u) * P1_2) / (1048576 * (B1 - 2) * (B1 - u)) := by
        dsimp [P1_2]
        field_simp [hB1_pos.ne', hB1m2_pos.ne', hB1mu_pos.ne']
        ring
      have hnn : 0 ≤ (u * (2 - u) * P1_2) / (1048576 * (B1 - 2) * (B1 - u)) :=
        div_nonneg (mul_nonneg (mul_nonneg hu0 hy) hP_pos) (by positivity)
      linarith
  -- 3. Summed coordinatewise secant inequalities along `v0, v1, v2, v3`:
  have h_s1_v0 : ∀ (k : ℕ), (k = 1 ∨ k = 2) → ∀ v0 v1 v2 v3 : ℝ,
      0 ≤ v0 → v0 ≤ 2 → 0 ≤ v1 → v1 ≤ 2 → 0 ≤ v2 → v2 ≤ 2 → 0 ≤ v3 → v3 ≤ 2 →
      brillouinAliasS1 k v0 v1 v2 v3 ≤
        (1 - v0 / 2) * brillouinAliasS1 k 0 v1 v2 v3 +
          (v0 / 2) * brillouinAliasS1 k 2 v1 v2 v3 := by
    intro k hk v0 v1 v2 v3 hv00 hv02 hv10 hv12 hv20 hv22 hv30 hv32
    unfold brillouinAliasS1
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun b0 _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun b1 _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun b2 _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun b3 _ => ?_)
    let A : ℝ := (if b1 then 4 - v1 else v1) + (if b2 then 4 - v2 else v2) +
      (if b3 then 4 - v3 else v3)
    have hA_le12 : A ≤ 12 := by
      dsimp [A]
      cases b1 <;> cases b2 <;> cases b3 <;> simp <;> linarith
    cases b0 with
    | false =>
        by_cases h_or : (b1 || b2 || b3) = true
        · have h_cond : (false || b1 || b2 || b3) = true := by simpa using h_or
          simp only [h_cond, ↓reduceIte]
          have hA_ge2 : 2 ≤ A := by
            dsimp [A]
            cases b1 <;> cases b2 <;> cases b3 <;> simp at h_or ⊢ <;> linarith
          have heq_v : aliasEigenvalue false b1 b2 b3 v0 v1 v2 v3 = v0 + A := by
            unfold aliasEigenvalue; dsimp [A]; ring
          have heq_0 : aliasEigenvalue false b1 b2 b3 0 v1 v2 v3 = A := by
            unfold aliasEigenvalue; dsimp [A]; ring
          have heq_2 : aliasEigenvalue false b1 b2 b3 2 v1 v2 v3 = 2 + A := by
            unfold aliasEigenvalue; dsimp [A]; ring
          rw [heq_v, heq_0, heq_2]
          exact h_sec_v0_false k hk A v0 hA_ge2 hA_le12 hv00 hv02
        · have h_cond : (false || b1 || b2 || b3) = false := by
            simpa using Bool.eq_false_iff.mpr h_or
          simp only [h_cond, Bool.false_eq_true, ↓reduceIte]
          norm_num
    | true =>
        have h_cond : (true || b1 || b2 || b3) = true := rfl
        simp only [h_cond, ↓reduceIte]
        have hA_ge0 : 0 ≤ A := by
          dsimp [A]
          cases b1 <;> cases b2 <;> cases b3 <;> simp <;> linarith
        have heq_v : aliasEigenvalue true b1 b2 b3 v0 v1 v2 v3 = (4 - v0) + A := by
          unfold aliasEigenvalue; dsimp [A]; ring
        have heq_0 : aliasEigenvalue true b1 b2 b3 0 v1 v2 v3 = 4 + A := by
          unfold aliasEigenvalue; dsimp [A]; ring
        have heq_2 : aliasEigenvalue true b1 b2 b3 2 v1 v2 v3 = 2 + A := by
          unfold aliasEigenvalue; dsimp [A]; ring
        rw [heq_v, heq_0, heq_2]
        exact h_sec_v0_true k hk A v0 hA_ge0 hA_le12 hv00 hv02
  have h_s1_v1 : ∀ (k : ℕ), (k = 1 ∨ k = 2) → ∀ v0 v1 v2 v3 : ℝ,
      0 ≤ v0 → v0 ≤ 2 → 0 ≤ v1 → v1 ≤ 2 → 0 ≤ v2 → v2 ≤ 2 → 0 ≤ v3 → v3 ≤ 2 →
      brillouinAliasS1 k v0 v1 v2 v3 ≤
        (1 - v1 / 2) * brillouinAliasS1 k v0 0 v2 v3 +
          (v1 / 2) * brillouinAliasS1 k v0 2 v2 v3 := by
    intro k hk v0 v1 v2 v3 hv00 hv02 hv10 hv12 hv20 hv22 hv30 hv32
    unfold brillouinAliasS1
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun b0 _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun b1 _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun b2 _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun b3 _ => ?_)
    by_cases h_cond : (b0 || b1 || b2 || b3) = true
    · simp only [h_cond, ↓reduceIte]
      have hwt_nn : 0 ≤ aliasWeight b0 v0 := by
        unfold aliasWeight; cases b0 <;> simp <;> linarith
      let B : ℝ := (if b0 then 4 - v0 else v0) + (if b2 then 4 - v2 else v2) +
        (if b3 then 4 - v3 else v3)
      have hB_range : if b1 then 0 ≤ B ∧ B ≤ 12 else 2 ≤ B ∧ B ≤ 14 := by
        dsimp [B]
        cases b1 with
        | true => simp; constructor <;> (cases b0 <;> cases b2 <;> cases b3 <;> simp <;> linarith)
        | false =>
            simp
            constructor
            · cases b0 <;> cases b2 <;> cases b3 <;> simp at h_cond ⊢ <;> linarith
            · cases b0 <;> cases b2 <;> cases b3 <;> simp <;> linarith
      have hsec := h_sec_mode_sp k hk b1 B v1 hB_range hv10 hv12
      have hmul := mul_le_mul_of_nonneg_left hsec hwt_nn
      have heq_v : aliasEigenvalue b0 b1 b2 b3 v0 v1 v2 v3 = B + (if b1 then 4 - v1 else v1) := by
        unfold aliasEigenvalue; dsimp [B]; ring
      have heq_0 : aliasEigenvalue b0 b1 b2 b3 v0 0 v2 v3 = B + (if b1 then 4 else 0) := by
        unfold aliasEigenvalue; dsimp [B]
        cases b1 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; ring
        | true => simp only [↓reduceIte]; ring
      have heq_2 : aliasEigenvalue b0 b1 b2 b3 v0 2 v2 v3 = B + (if b1 then 2 else 2) := by
        unfold aliasEigenvalue; dsimp [B]
        cases b1 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; ring
        | true => simp only [↓reduceIte]; ring
      rw [heq_v, heq_0, heq_2]
      simpa [mul_add, mul_div_assoc, mul_left_comm, mul_assoc] using hmul
    · have hf : (b0 || b1 || b2 || b3) = false := Bool.eq_false_iff.mpr h_cond
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      norm_num
  have h_s1_v2 : ∀ (k : ℕ), (k = 1 ∨ k = 2) → ∀ v0 v1 v2 v3 : ℝ,
      0 ≤ v0 → v0 ≤ 2 → 0 ≤ v1 → v1 ≤ 2 → 0 ≤ v2 → v2 ≤ 2 → 0 ≤ v3 → v3 ≤ 2 →
      brillouinAliasS1 k v0 v1 v2 v3 ≤
        (1 - v2 / 2) * brillouinAliasS1 k v0 v1 0 v3 +
          (v2 / 2) * brillouinAliasS1 k v0 v1 2 v3 := by
    intro k hk v0 v1 v2 v3 hv00 hv02 hv10 hv12 hv20 hv22 hv30 hv32
    unfold brillouinAliasS1
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun b0 _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun b1 _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun b2 _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun b3 _ => ?_)
    by_cases h_cond : (b0 || b1 || b2 || b3) = true
    · simp only [h_cond, ↓reduceIte]
      have hwt_nn : 0 ≤ aliasWeight b0 v0 := by
        unfold aliasWeight; cases b0 <;> simp <;> linarith
      let B : ℝ := (if b0 then 4 - v0 else v0) + (if b1 then 4 - v1 else v1) +
        (if b3 then 4 - v3 else v3)
      have hB_range : if b2 then 0 ≤ B ∧ B ≤ 12 else 2 ≤ B ∧ B ≤ 14 := by
        dsimp [B]
        cases b2 with
        | true => simp; constructor <;> (cases b0 <;> cases b1 <;> cases b3 <;> simp <;> linarith)
        | false =>
            simp
            constructor
            · cases b0 <;> cases b1 <;> cases b3 <;> simp at h_cond ⊢ <;> linarith
            · cases b0 <;> cases b1 <;> cases b3 <;> simp <;> linarith
      have hsec := h_sec_mode_sp k hk b2 B v2 hB_range hv20 hv22
      have hmul := mul_le_mul_of_nonneg_left hsec hwt_nn
      have heq_v : aliasEigenvalue b0 b1 b2 b3 v0 v1 v2 v3 = B + (if b2 then 4 - v2 else v2) := by
        unfold aliasEigenvalue; dsimp [B]; ring
      have heq_0 : aliasEigenvalue b0 b1 b2 b3 v0 v1 0 v3 = B + (if b2 then 4 else 0) := by
        unfold aliasEigenvalue; dsimp [B]
        cases b2 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; ring
        | true => simp only [↓reduceIte]; ring
      have heq_2 : aliasEigenvalue b0 b1 b2 b3 v0 v1 2 v3 = B + (if b2 then 2 else 2) := by
        unfold aliasEigenvalue; dsimp [B]
        cases b2 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; ring
        | true => simp only [↓reduceIte]; ring
      rw [heq_v, heq_0, heq_2]
      simpa [mul_add, mul_div_assoc, mul_left_comm, mul_assoc] using hmul
    · have hf : (b0 || b1 || b2 || b3) = false := Bool.eq_false_iff.mpr h_cond
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      norm_num
  have h_s1_v3 : ∀ (k : ℕ), (k = 1 ∨ k = 2) → ∀ v0 v1 v2 v3 : ℝ,
      0 ≤ v0 → v0 ≤ 2 → 0 ≤ v1 → v1 ≤ 2 → 0 ≤ v2 → v2 ≤ 2 → 0 ≤ v3 → v3 ≤ 2 →
      brillouinAliasS1 k v0 v1 v2 v3 ≤
        (1 - v3 / 2) * brillouinAliasS1 k v0 v1 v2 0 +
          (v3 / 2) * brillouinAliasS1 k v0 v1 v2 2 := by
    intro k hk v0 v1 v2 v3 hv00 hv02 hv10 hv12 hv20 hv22 hv30 hv32
    unfold brillouinAliasS1
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun b0 _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun b1 _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun b2 _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun b3 _ => ?_)
    by_cases h_cond : (b0 || b1 || b2 || b3) = true
    · simp only [h_cond, ↓reduceIte]
      have hwt_nn : 0 ≤ aliasWeight b0 v0 := by
        unfold aliasWeight; cases b0 <;> simp <;> linarith
      let B : ℝ := (if b0 then 4 - v0 else v0) + (if b1 then 4 - v1 else v1) +
        (if b2 then 4 - v2 else v2)
      have hB_range : if b3 then 0 ≤ B ∧ B ≤ 12 else 2 ≤ B ∧ B ≤ 14 := by
        dsimp [B]
        cases b3 with
        | true => simp; constructor <;> (cases b0 <;> cases b1 <;> cases b2 <;> simp <;> linarith)
        | false =>
            simp
            constructor
            · cases b0 <;> cases b1 <;> cases b2 <;> simp at h_cond ⊢ <;> linarith
            · cases b0 <;> cases b1 <;> cases b2 <;> simp <;> linarith
      have hsec := h_sec_mode_sp k hk b3 B v3 hB_range hv30 hv32
      have hmul := mul_le_mul_of_nonneg_left hsec hwt_nn
      have heq_v : aliasEigenvalue b0 b1 b2 b3 v0 v1 v2 v3 = B + (if b3 then 4 - v3 else v3) := rfl
      have heq_0 : aliasEigenvalue b0 b1 b2 b3 v0 v1 v2 0 = B + (if b3 then 4 else 0) := by
        unfold aliasEigenvalue; dsimp [B]
        cases b3 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]
        | true => simp only [↓reduceIte]; ring
      have heq_2 : aliasEigenvalue b0 b1 b2 b3 v0 v1 v2 2 = B + (if b3 then 2 else 2) := by
        unfold aliasEigenvalue; dsimp [B]
        cases b3 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]
        | true => simp only [↓reduceIte]; ring
      rw [heq_v, heq_0, heq_2]
      simpa [mul_add, mul_div_assoc, mul_left_comm, mul_assoc] using hmul
    · have hf : (b0 || b1 || b2 || b3) = false := Bool.eq_false_iff.mpr h_cond
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      norm_num
  -- 4. Convex combination helper: if `x ≤ (1 - u/2) a + (u/2) b` with `0 ≤ u ≤ 2` and `a, b ≤ M`, then `x ≤ M`:
  have h_cvx : ∀ (u a b x M : ℝ), 0 ≤ u → u ≤ 2 → a ≤ M → b ≤ M →
      x ≤ (1 - u / 2) * a + (u / 2) * b → x ≤ M := by
    intro u a b x M hu0 hu2 ha hb hx
    have h1 : (1 - u / 2) * a ≤ (1 - u / 2) * M := mul_le_mul_of_nonneg_left ha (by linarith)
    have h2 : (u / 2) * b ≤ (u / 2) * M := mul_le_mul_of_nonneg_left hb (by linarith)
    linarith
  -- 5. Evaluate `brillouinAliasS1` at all 16 corners `{0, 2}^4`:
  have h_corners : ∀ (k : ℕ) (M : ℝ),
      (k = 1 ∧ M = (1289 / 7680 : ℝ) ∨ k = 2 ∧ M = (49001 / 491520 : ℝ)) →
      ∀ c0 c1 c2 c3 : Bool,
        brillouinAliasS1 k (if c0 then 2 else 0) (if c1 then 2 else 0)
          (if c2 then 2 else 0) (if c3 then 2 else 0) ≤ M := by
    intro k M hkM c0 c1 c2 c3
    rcases hkM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;>
      (unfold brillouinAliasS1 aliasWeight aliasEigenvalue
       simp only [Fintype.sum_bool]
       norm_num)
  -- 6. Propagate corner bound across all `v ∈ [0, 2]^4`:
  have h_cube_bound : ∀ (k : ℕ) (M : ℝ),
      (k = 1 ∧ M = (1289 / 7680 : ℝ) ∨ k = 2 ∧ M = (49001 / 491520 : ℝ)) →
      ∀ v0 v1 v2 v3 : ℝ,
        0 ≤ v0 → v0 ≤ 2 → 0 ≤ v1 → v1 ≤ 2 → 0 ≤ v2 → v2 ≤ 2 → 0 ≤ v3 → v3 ≤ 2 →
        brillouinAliasS1 k v0 v1 v2 v3 ≤ M := by
    intro k M hkM v0 v1 v2 v3 hv00 hv02 hv10 hv12 hv20 hv22 hv30 hv32
    have hk : k = 1 ∨ k = 2 := by rcases hkM with ⟨h, _⟩ | ⟨h, _⟩; exact Or.inl h; exact Or.inr h
    -- Step A: arbitrary `v3` at corners `c0, c1, c2 ∈ {0, 2}`:
    have hstep3 : ∀ c0 c1 c2 : Bool,
        brillouinAliasS1 k (if c0 then 2 else 0) (if c1 then 2 else 0) (if c2 then 2 else 0) v3 ≤ M := by
      intro c0 c1 c2
      refine h_cvx v3 _ _ _ M hv30 hv32
        (by simpa using h_corners k M hkM c0 c1 c2 false)
        (by simpa using h_corners k M hkM c0 c1 c2 true) ?_
      exact h_s1_v3 k hk _ _ _ v3
        (by cases c0 <;> norm_num) (by cases c0 <;> norm_num)
        (by cases c1 <;> norm_num) (by cases c1 <;> norm_num)
        (by cases c2 <;> norm_num) (by cases c2 <;> norm_num)
        hv30 hv32
    -- Step B: arbitrary `v2, v3` at corners `c0, c1 ∈ {0, 2}`:
    have hstep2 : ∀ c0 c1 : Bool,
        brillouinAliasS1 k (if c0 then 2 else 0) (if c1 then 2 else 0) v2 v3 ≤ M := by
      intro c0 c1
      refine h_cvx v2 _ _ _ M hv20 hv22
        (by simpa using hstep3 c0 c1 false)
        (by simpa using hstep3 c0 c1 true) ?_
      exact h_s1_v2 k hk _ _ v2 v3
        (by cases c0 <;> norm_num) (by cases c0 <;> norm_num)
        (by cases c1 <;> norm_num) (by cases c1 <;> norm_num)
        hv20 hv22 hv30 hv32
    -- Step C: arbitrary `v1, v2, v3` at corners `c0 ∈ {0, 2}`:
    have hstep1 : ∀ c0 : Bool,
        brillouinAliasS1 k (if c0 then 2 else 0) v1 v2 v3 ≤ M := by
      intro c0
      refine h_cvx v1 _ _ _ M hv10 hv12
        (by simpa using hstep2 c0 false)
        (by simpa using hstep2 c0 true) ?_
      exact h_s1_v1 k hk _ v1 v2 v3
        (by cases c0 <;> norm_num) (by cases c0 <;> norm_num)
        hv10 hv12 hv20 hv22 hv30 hv32
    -- Step D: arbitrary `v0, v1, v2, v3 ∈ [0, 2]^4`:
    refine h_cvx v0 _ _ _ M hv00 hv02
      (by simpa using hstep1 false)
      (by simpa using hstep1 true) ?_
    exact h_s1_v0 k hk v0 v1 v2 v3 hv00 hv02 hv10 hv12 hv20 hv22 hv30 hv32
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v0 v1 v2 v3 hv00 hv02 hv10 hv12 hv20 hv22 hv30 hv32
    exact ⟨h_cube_bound 1 (1289 / 7680) (Or.inl ⟨rfl, rfl⟩) v0 v1 v2 v3
        hv00 hv02 hv10 hv12 hv20 hv22 hv30 hv32,
      h_cube_bound 2 (49001 / 491520) (Or.inr ⟨rfl, rfl⟩) v0 v1 v2 v3
        hv00 hv02 hv10 hv12 hv20 hv22 hv30 hv32⟩
  · constructor <;>
      (unfold brillouinAliasS1 aliasWeight aliasEigenvalue
       simp only [Fintype.sum_bool]
       norm_num)
  · norm_num
  · intro b₁ b₂ c hb₁ hb₂ hb₂1 hc0 hstep m
    induction m with
    | zero =>
        have : 0 ≤ (16 * b₁) / (1 - b₂) := div_nonneg (by positivity) (by linarith)
        linarith
    | succ m ih =>
        have h1 : c (m + 1) ≤ b₂ * (1 + (16 * b₁) / (1 - b₂)) + 16 * b₁ :=
          le_trans (hstep m) (add_le_add (mul_le_mul_of_nonneg_left ih hb₂) le_rfl)
        have h1mb : 0 < 1 - b₂ := by linarith
        have h2 : b₂ * (1 + (16 * b₁) / (1 - b₂)) + 16 * b₁ =
            b₂ + (16 * b₁) / (1 - b₂) := by
          field_simp [h1mb.ne']; ring
        linarith

/-- Transverse lazy-walk transfer matrix `M_lazy = (1 / 128) !![53, 3; 10, 10]` for iterated 2-stout
blocking (`Section 3`). -/
def stout2LazyWalkMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 128 : ℝ) • !![53, 3; 10, 10]

/-- Spectral Perron–Frobenius analysis of `M_lazy` and zero-float proof that the worst-offset
2-stout spatial decay exponent satisfies `γ_* = -2 log₂ ϱ_+ > 2507 / 1000 > 2`, whereas 1-stout
has `γ₁ = 2 log₂(8 / 5) < 1357 / 1000 < 2` (`Section 3`):
1. `ϱ_+ = (63 + √1969) / 256` satisfies `(128 ϱ_+)^2 - 63 (128 ϱ_+) + 500 = 0`, positive Perron
   eigenvector `v_+ = ![(43 + √1969) / 20, 1]` satisfies `M_lazy *ᵥ v_+ = ϱ_+ • v_+`, and
   `ϱ_- = (63 - √1969) / 256 ∈ (0, ϱ_+)`.
2. Zero-float logarithmic sandwich proves `2 * Real.log (8 / 5) / Real.log 2 < 1357 / 1000 < 2` and
   `2 < 2507 / 1000 < -2 * Real.log ϱ_+ / Real.log 2`. -/
public theorem two_stout_vs_one_stout_lazy_walk_worst_offset_exponent :
    (let ϱ_plus : ℝ := (63 + Real.sqrt 1969) / 256
     let ϱ_minus : ℝ := (63 - Real.sqrt 1969) / 256
     let v_plus : Fin 2 → ℝ := ![(43 + Real.sqrt 1969) / 20, 1]
     (128 * ϱ_plus) ^ 2 - 63 * (128 * ϱ_plus) + 500 = 0 ∧
     0 < ϱ_minus ∧ ϱ_minus < ϱ_plus ∧ 0 < v_plus 0 ∧ 0 < v_plus 1 ∧
     stout2LazyWalkMatrix *ᵥ v_plus = ϱ_plus • v_plus ∧
     2 * Real.log (8 / 5) / Real.log 2 < (1357 / 1000 : ℝ) ∧
     (2507 / 1000 : ℝ) < -2 * Real.log ϱ_plus / Real.log 2) := by
  dsimp only
  let s1969 : ℝ := Real.sqrt 1969
  have hs_sq : s1969 ^ 2 = 1969 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s1969 := Real.sqrt_pos.mpr (by norm_num)
  have hs_lt_63 : s1969 < 63 := by
    by_contra hge
    have : (63 : ℝ) ^ 2 ≤ s1969 ^ 2 := pow_le_pow_left₀ (by norm_num) (not_lt.mp hge) 2
    rw [hs_sq] at this; norm_num at this
  let ϱ_plus : ℝ := (63 + s1969) / 256
  let ϱ_minus : ℝ := (63 - s1969) / 256
  let v_plus : Fin 2 → ℝ := ![(43 + s1969) / 20, 1]
  have h_char : (128 * ϱ_plus) ^ 2 - 63 * (128 * ϱ_plus) + 500 = 0 := by
    dsimp [ϱ_plus]
    have : ((63 + s1969) / 2) ^ 2 - 63 * ((63 + s1969) / 2) + 500 =
        (s1969 ^ 2 - 1969) / 4 := by ring
    nlinarith [hs_sq]
  have h_eig : stout2LazyWalkMatrix *ᵥ v_plus = ϱ_plus • v_plus := by
    ext i
    fin_cases i
    · simp [stout2LazyWalkMatrix, v_plus, ϱ_plus, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      nlinarith [hs_sq]
    · simp [stout2LazyWalkMatrix, v_plus, ϱ_plus, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  -- Helper: `(expPoly6 (x / 2))^2 ≤ exp x ≤ (expPoly6 (x / 2) + (x / 2)^7 / 4320)^2` for `0 ≤ x ≤ 2`:
  have hexp_sq : ∀ x : ℝ, 0 ≤ x → x ≤ 2 →
      (expPoly6 (x / 2)) ^ 2 ≤ Real.exp x ∧
        Real.exp x ≤ (expPoly6 (x / 2) + (x / 2) ^ 7 / 4320) ^ 2 := by
    intro x hx0 hx2
    rcases expPoly6_sandwich (x / 2) (by linarith) (by linarith) with ⟨hlo, hhi⟩
    have hexp_half : (Real.exp (x / 2)) ^ 2 = Real.exp x := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hp_nn : 0 ≤ expPoly6 (x / 2) := by dsimp [expPoly6]; positivity
    exact ⟨by rw [← hexp_half]; exact pow_le_pow_left₀ hp_nn hlo 2,
      by rw [← hexp_half]; exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hhi 2⟩
  -- Bracket `Real.log 2 ∈ (693147 / 1000000, 693148 / 1000000)`:
  let L2_lo : ℝ := 693147 / 1000000
  let L2_hi : ℝ := 693148 / 1000000
  have hL2_gt : L2_lo < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hhi := (hexp_sq L2_lo (by dsimp [L2_lo]; norm_num) (by dsimp [L2_lo]; norm_num)).2
    have hnum : (expPoly6 (L2_lo / 2) + (L2_lo / 2) ^ 7 / 4320) ^ 2 < 2 := by
      dsimp [L2_lo, expPoly6]; norm_num
    exact lt_of_le_of_lt hhi hnum
  have hL2_lt : Real.log 2 < L2_hi := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hlo := (hexp_sq L2_hi (by dsimp [L2_hi]; norm_num) (by dsimp [L2_hi]; norm_num)).1
    have hnum : (2 : ℝ) < (expPoly6 (L2_hi / 2)) ^ 2 := by
      dsimp [L2_hi, expPoly6]; norm_num
    exact lt_of_lt_of_le hnum hlo
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- 1-stout: `Real.log (8 / 5) < 470005 / 1000000`:
  let L85_hi : ℝ := 470005 / 1000000
  have hL85_lt : Real.log (8 / 5) < L85_hi := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have hlo := (hexp_sq L85_hi (by dsimp [L85_hi]; norm_num) (by dsimp [L85_hi]; norm_num)).1
    have hnum : (8 / 5 : ℝ) < (expPoly6 (L85_hi / 2)) ^ 2 := by
      dsimp [L85_hi, expPoly6]; norm_num
    exact lt_of_lt_of_le hnum hlo
  have h_gamma1 : 2 * Real.log (8 / 5) / Real.log 2 < (1357 / 1000 : ℝ) := by
    rw [div_lt_iff₀ hlog2_pos]
    have hrat : 2 * L85_hi < (1357 / 1000 : ℝ) * L2_lo := by
      dsimp [L85_hi, L2_lo]; norm_num
    dsimp [L85_hi, L2_lo] at hL85_lt hL2_gt hrat
    nlinarith
  -- 2-stout: `s1969 < 4437342 / 100000`, so `1 / ϱ_plus > 256 / (63 + 4437342 / 100000)`:
  let s1969_hi : ℝ := 4437342 / 100000
  have hs_ub : s1969 < s1969_hi := by
    by_contra hge
    have : s1969_hi ^ 2 ≤ s1969 ^ 2 :=
      pow_le_pow_left₀ (by dsimp [s1969_hi]; norm_num) (not_lt.mp hge) 2
    rw [hs_sq] at this
    dsimp [s1969_hi] at this
    norm_num at this
  have hϱ_pos : 0 < ϱ_plus := by dsimp [ϱ_plus]; positivity
  let ϱ_hi : ℝ := (63 + s1969_hi) / 256
  have hϱ_lt : ϱ_plus < ϱ_hi := by
    dsimp [ϱ_plus, ϱ_hi, s1969_hi] at hs_ub ⊢; linarith
  let Lv_lo : ℝ := 868863 / 1000000
  have hLv_lt_inv : Real.exp Lv_lo < 1 / ϱ_plus := by
    have hhi := (hexp_sq Lv_lo (by dsimp [Lv_lo]; norm_num) (by dsimp [Lv_lo]; norm_num)).2
    have hnum : (expPoly6 (Lv_lo / 2) + (Lv_lo / 2) ^ 7 / 4320) ^ 2 < 1 / ϱ_hi := by
      dsimp [Lv_lo, ϱ_hi, s1969_hi, expPoly6]; norm_num
    have hinv_lt : 1 / ϱ_hi < 1 / ϱ_plus := one_div_lt_one_div_of_lt hϱ_pos hϱ_lt
    exact lt_trans (lt_of_le_of_lt hhi hnum) hinv_lt
  have h_neg_log : Lv_lo < -Real.log ϱ_plus := by
    have h1 : Lv_lo < Real.log (1 / ϱ_plus) :=
      (Real.lt_log_iff_exp_lt (by positivity)).mpr hLv_lt_inv
    simpa [one_div, Real.log_inv] using h1
  have h_gamma2 : (2507 / 1000 : ℝ) < -2 * Real.log ϱ_plus / Real.log 2 := by
    rw [lt_div_iff₀ hlog2_pos]
    have hrat : (2507 / 1000 : ℝ) * L2_hi < 2 * Lv_lo := by
      dsimp [L2_hi, Lv_lo]; norm_num
    dsimp [L2_hi, Lv_lo] at h_neg_log hL2_lt hrat
    nlinarith
  have hv0_pos : 0 < v_plus 0 := by
    change 0 < (43 + s1969) / 20; positivity
  have hv1_pos : 0 < v_plus 1 := by
    change 0 < (1 : ℝ); norm_num
  exact ⟨h_char, by change 0 < (63 - s1969) / 256; linarith,
    by change (63 - s1969) / 256 < (63 + s1969) / 256; linarith,
    hv0_pos, hv1_pos, h_eig, h_gamma1, h_gamma2⟩

/-- Extensive-stability exponential-to-`L^q` moment theorem vs. constant-flux zero-defect Peierls
foil (`Section 3`):
1. For every `q ≥ 1` and `y ≥ 0`, `y^q * e^{-y} ≤ (q / e)^q`; hence for any `α, β > 0` and finite
   probability distribution `(p_i, X_i ≥ 0)` satisfying `∑_i p_i e^{α β X_i} ≤ e^{C₀}`, every moment
   obeys `∑_i p_i X_i^q ≤ (q / (e α β))^q * e^{C₀}` (`O(β^{-q})`).
2. Constant curvature `θ_L = 2π / L^2` with `β_L = L^5` demonstrates why fixed-threshold defect
   sets `D_ε` miss smooth infrared modes: for every `ε_thr > 0` and `M_target > 0`, choosing large
   `L` makes the single-plaquette defect `1 - cos θ_L < ε_thr` (so `D_{ε_thr} = ∅`), while the
   action cost `β_L (1 - cos θ_L) ≥ π^2 L > M_target` diverges to `+∞`. -/
public theorem extensive_stability_lq_moment_bound_and_constant_flux_peierls_foil :
    (∀ q y : ℝ, 1 ≤ q → 0 ≤ y →
      y ^ q * Real.exp (-y) ≤ (q / Real.exp 1) ^ q) ∧
    (∀ {ι : Type*} [Fintype ι] (p X : ι → ℝ) (α β C₀ q : ℝ),
      0 < α → 0 < β → 1 ≤ q →
      (∀ i, 0 ≤ p i ∧ 0 ≤ X i) →
      (∑ i : ι, p i * Real.exp (α * β * X i)) ≤ Real.exp C₀ →
      (∑ i : ι, p i * (X i) ^ q) ≤ (q / (Real.exp 1 * α * β)) ^ q * Real.exp C₀) ∧
    (∀ ε_thr M_target : ℝ, 0 < ε_thr → 0 < M_target →
      ∃ L : ℕ, 4 ≤ L ∧
        1 - Real.cos ((2 * Real.pi) / (L : ℝ) ^ 2) < ε_thr ∧
        M_target < ((L : ℝ) ^ 5) * (1 - Real.cos ((2 * Real.pi) / (L : ℝ) ^ 2))) := by
  -- 1. Pointwise bound `y^q e^{-y} ≤ (q / e)^q`:
  have h_pt : ∀ q y : ℝ, 1 ≤ q → 0 ≤ y →
      y ^ q * Real.exp (-y) ≤ (q / Real.exp 1) ^ q := by
    intro q y hq hy
    have hq_pos : 0 < q := by linarith
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · rw [Real.zero_rpow hq_pos.ne', zero_mul]
      exact Real.rpow_nonneg (by positivity) q
    · -- Compare logs via `Real.log (y / q) ≤ y / q - 1`:
      have hlog : Real.log (y / q) ≤ y / q - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hy_pos hq_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hq_pos.le
      have hrhs : q * (y / q - 1) = y - q := by field_simp [hq_pos.ne']
      rw [hrhs] at hmul
      have hlhs : q * Real.log (y / q) =
          Real.log (y ^ q) - Real.log ((q / Real.exp 1) ^ q) - q := by
        rw [Real.log_rpow hy_pos, Real.log_rpow (div_pos hq_pos (Real.exp_pos 1)),
          Real.log_div hy_pos.ne' hq_pos.ne', Real.log_div hq_pos.ne' (Real.exp_pos 1).ne',
          Real.log_exp]
        ring
      rw [hlhs] at hmul
      have hexp_le : Real.exp (Real.log (y ^ q) - y) ≤
          Real.exp (Real.log ((q / Real.exp 1) ^ q)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (Real.rpow_pos_of_pos hy_pos q),
        Real.exp_log (Real.rpow_pos_of_pos (div_pos hq_pos (Real.exp_pos 1)) q)] at hexp_le
      exact hexp_le
  refine ⟨h_pt, ?_, ?_⟩
  · -- 2. Moment inequality `∑ p_i X_i^q ≤ (q / (e α β))^q e^{C₀}`:
    intro ι _ p X α β C₀ q hα hβ hq hpX hexp_sum
    have hq_pos : 0 < q := by linarith
    have hαβ_pos : 0 < α * β := mul_pos hα hβ
    have h_term : ∀ i : ι,
        p i * (X i) ^ q ≤
          (q / (Real.exp 1 * α * β)) ^ q * (p i * Real.exp (α * β * X i)) := by
      intro i
      let y : ℝ := α * β * X i
      have hy_nn : 0 ≤ y := mul_nonneg hαβ_pos.le (hpX i).2
      have h1 := h_pt q y hq hy_nn
      have h2 : y ^ q ≤ (q / Real.exp 1) ^ q * Real.exp y := by
        have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos y))
        have hcancel : y ^ q * Real.exp (-y) * Real.exp y = y ^ q := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        rwa [hcancel] at hmul
      have hy_pow : y ^ q = (α * β) ^ q * (X i) ^ q :=
        Real.mul_rpow hαβ_pos.le (hpX i).2
      rw [hy_pow] at h2
      have hab_rpow_pos : 0 < (α * β) ^ q := Real.rpow_pos_of_pos hαβ_pos q
      have hX_le : (X i) ^ q ≤ ((q / Real.exp 1) ^ q / (α * β) ^ q) * Real.exp y := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hab_rpow_pos]
        linarith
      have hdiv_pow : (q / Real.exp 1) ^ q / (α * β) ^ q =
          (q / (Real.exp 1 * α * β)) ^ q := by
        rw [← Real.div_rpow (by positivity) hαβ_pos.le]
        congr 1
        field_simp [(Real.exp_pos 1).ne', hα.ne', hβ.ne']
      rw [hdiv_pow] at hX_le
      have hmul_p := mul_le_mul_of_nonneg_left hX_le (hpX i).1
      dsimp [y] at hmul_p
      linarith
    calc
      (∑ i : ι, p i * (X i) ^ q)
          ≤ ∑ i : ι, (q / (Real.exp 1 * α * β)) ^ q * (p i * Real.exp (α * β * X i)) :=
            Finset.sum_le_sum (fun i _ => h_term i)
      _ = (q / (Real.exp 1 * α * β)) ^ q * (∑ i : ι, p i * Real.exp (α * β * X i)) := by
            rw [← Finset.mul_sum]
      _ ≤ (q / (Real.exp 1 * α * β)) ^ q * Real.exp C₀ :=
            mul_le_mul_of_nonneg_left hexp_sum (Real.rpow_nonneg (by positivity) q)
  · -- 3. Constant-flux zero-defect Peierls foil `θ_L = 2π / L^2`, `β_L = L^5`:
    intro ε_thr M_target hε hM
    -- Elementary trig bounds on `[0, 1]`: `θ^2 / 4 ≤ 1 - cos θ ≤ θ^2 / 2`:
    have hcos_bounds : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        θ ^ 2 / 4 ≤ 1 - Real.cos θ ∧ 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
      intro θ hθ0 hθ1
      -- First `sin t ≤ t` on `[0, θ]`:
      have hsin_le : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := by
        intro t ht
        let f : ℝ → ℝ := fun u => u - Real.sin u
        have hfd : ∀ u : ℝ, HasDerivAt f (1 - Real.cos u) u := fun u =>
          (hasDerivAt_id' u).sub (Real.hasDerivAt_sin u)
        have hmono : MonotoneOn f (Set.Icc 0 t) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
            (fun u _ => (hfd u).continuousAt.continuousWithinAt)
            (fun u _ => (hfd u).differentiableAt.differentiableWithinAt) ?_
          intro u _; rw [(hfd u).deriv]; linarith [Real.cos_le_one u]
        have h := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
        dsimp [f] at h; rw [Real.sin_zero] at h; linarith
      -- Hence `1 - cos θ ≤ θ^2 / 2`:
      have h_ub : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
        let g : ℝ → ℝ := fun u => u ^ 2 / 2 - (1 - Real.cos u)
        have hgd : ∀ u : ℝ, HasDerivAt g (u - Real.sin u) u := fun u => by
          have hd1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) u u :=
            ((hasDerivAt_pow 2 u).div_const (2 : ℝ)).congr_deriv (by ring)
          have hd2 : HasDerivAt (fun y : ℝ => 1 - Real.cos y) (Real.sin u) u :=
            ((hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_cos u)).congr_deriv (by ring)
          exact hd1.sub hd2
        have hmono : MonotoneOn g (Set.Icc 0 θ) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
            (fun u _ => (hgd u).continuousAt.continuousWithinAt)
            (fun u _ => (hgd u).differentiableAt.differentiableWithinAt) ?_
          intro u hu; rw [(hgd u).deriv]
          linarith [hsin_le u (interior_subset hu).1]
        have h := hmono ⟨le_rfl, hθ0⟩ ⟨hθ0, le_rfl⟩ hθ0
        dsimp [g] at h; rw [Real.cos_zero] at h; norm_num at h; linarith
      -- Next `cos t ≥ 1 - t^2 / 2 ≥ 1 / 2` for `0 ≤ t ≤ 1`, so `sin t ≥ t / 2` on `[0, θ]`:
      have hsin_ge : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t / 2 ≤ Real.sin t := by
        intro t ht0 ht1
        let f2 : ℝ → ℝ := fun u => Real.sin u - u / 2
        have hf2d : ∀ u : ℝ, HasDerivAt f2 (Real.cos u - 1 / 2) u := fun u =>
          (Real.hasDerivAt_sin u).sub
            (((hasDerivAt_id' u).div_const (2 : ℝ)).congr_deriv (by ring))
        --Note `cos u ≥ 1 - u^2 / 2 ≥ 1 / 2` on `[0, 1]` by the exact same `g` argument:
        have hcos_ge_half : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → (1 / 2 : ℝ) ≤ Real.cos u := by
          intro u hu0 hu1
          let g0 : ℝ → ℝ := fun w => w ^ 2 / 2 - (1 - Real.cos w)
          have hg0d : ∀ w : ℝ, HasDerivAt g0 (w - Real.sin w) w := fun w =>
            (((hasDerivAt_pow 2 w).div_const (2 : ℝ)).congr_deriv (by ring)).sub
              (((hasDerivAt_const w (1 : ℝ)).sub (Real.hasDerivAt_cos w)).congr_deriv (by ring))
          have hmono0 : MonotoneOn g0 (Set.Icc 0 u) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
              (fun w _ => (hg0d w).continuousAt.continuousWithinAt)
              (fun w _ => (hg0d w).differentiableAt.differentiableWithinAt) ?_
            intro w hw; rw [(hg0d w).deriv]; linarith [hsin_le w (interior_subset hw).1]
          have h := hmono0 ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
          dsimp [g0] at h; rw [Real.cos_zero] at h
          nlinarith
        have hmono2 : MonotoneOn f2 (Set.Icc 0 t) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
            (fun u _ => (hf2d u).continuousAt.continuousWithinAt)
            (fun u _ => (hf2d u).differentiableAt.differentiableWithinAt) ?_
          intro u hu; rw [(hf2d u).deriv]
          have hu_icc := interior_subset hu
          linarith [hcos_ge_half u hu_icc.1 (le_trans hu_icc.2 ht1)]
        have h := hmono2 ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
        dsimp [f2] at h; rw [Real.sin_zero] at h; linarith
      -- Integrate `sin u ≥ u / 2` to get `1 - cos θ ≥ θ^2 / 4`:
      have h_lb : θ ^ 2 / 4 ≤ 1 - Real.cos θ := by
        let g2 : ℝ → ℝ := fun u => (1 - Real.cos u) - u ^ 2 / 4
        have hg2d : ∀ u : ℝ, HasDerivAt g2 (Real.sin u - u / 2) u := fun u =>
          (((hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_cos u)).congr_deriv (by ring)).sub
            (((hasDerivAt_pow 2 u).div_const (4 : ℝ)).congr_deriv (by ring))
        have hmono2 : MonotoneOn g2 (Set.Icc 0 θ) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
            (fun u _ => (hg2d u).continuousAt.continuousWithinAt)
            (fun u _ => (hg2d u).differentiableAt.differentiableWithinAt) ?_
          intro u hu; rw [(hg2d u).deriv]
          have hu_icc := interior_subset hu
          linarith [hsin_ge u hu_icc.1 (le_trans hu_icc.2 hθ1)]
        have h := hmono2 ⟨le_rfl, hθ0⟩ ⟨hθ0, le_rfl⟩ hθ0
        dsimp [g2] at h; rw [Real.cos_zero] at h; norm_num at h; linarith
      exact ⟨h_lb, h_ub⟩
    -- Pick `L ≥ max 4 (max (⌈20 / ε_thr⌉₊ + 1) (⌈M_target⌉₊ + 4))`:
    obtain ⟨N1, hN1⟩ := exists_nat_gt (20 / ε_thr)
    obtain ⟨N2, hN2⟩ := exists_nat_gt M_target
    let L : ℕ := max 4 (max (N1 + 1) (N2 + 4))
    have hL4 : 4 ≤ L := le_max_left _ _
    have hL_ge_N1 : N1 + 1 ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
    have hL_ge_N2 : N2 + 4 ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL4_r : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
    have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
    have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    let θ_L : ℝ := (2 * Real.pi) / (L : ℝ) ^ 2
    have hθ_pos : 0 ≤ θ_L := by dsimp [θ_L]; positivity
    have hθ_le1 : θ_L ≤ 1 := by
      dsimp [θ_L]
      rw [div_le_one (by positivity)]
      nlinarith
    rcases hcos_bounds θ_L hθ_pos hθ_le1 with ⟨hcos_lb, hcos_ub⟩
    have h_small : 1 - Real.cos θ_L < ε_thr := by
      -- `θ_L^2 / 2 = 2 π^2 / L^4 < 32 / L < 20 / N1 < ε_thr`:
      have hL_gt_20 : 20 / ε_thr < (L : ℝ) := by
        have : (N1 : ℝ) < (L : ℝ) := by exact_mod_cast (show N1 < L by omega)
        linarith
      have h1 : θ_L ^ 2 / 2 < 20 / (L : ℝ) := by
        dsimp [θ_L]
        rw [div_pow, div_div, div_lt_div_iff₀ (by positivity) hL_pos]
        have hL3 : (64 : ℝ) ≤ (L : ℝ) ^ 3 := by
          calc
            (64 : ℝ) = 4 ^ 3 := by norm_num
            _ ≤ (L : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hL4_r 3
        have hL4_pow : (L : ℝ) ^ 4 * 2 = 2 * (L : ℝ) * (L : ℝ) ^ 3 := by ring
        have hpi2 : (2 * Real.pi) ^ 2 < 64 := by nlinarith
        nlinarith
      have h2 : 20 / (L : ℝ) < ε_thr := by
        rw [div_lt_iff₀ hL_pos]
        have := (div_lt_iff₀ hε).mp hL_gt_20
        linarith
      linarith
    have h_large : M_target < (L : ℝ) ^ 5 * (1 - Real.cos θ_L) := by
      have h1 : Real.pi ^ 2 * (L : ℝ) = (L : ℝ) ^ 5 * (θ_L ^ 2 / 4) := by
        dsimp [θ_L]
        field_simp [hL_pos.ne']
        ring
      have h2 : (L : ℝ) ^ 5 * (θ_L ^ 2 / 4) ≤ (L : ℝ) ^ 5 * (1 - Real.cos θ_L) :=
        mul_le_mul_of_nonneg_left hcos_lb (by positivity)
      have hL_gt_M : M_target < (L : ℝ) := by
        have : (N2 : ℝ) < (L : ℝ) := by exact_mod_cast (show N2 < L by omega)
        linarith
      have hpi2_gt1 : (1 : ℝ) < Real.pi ^ 2 := by nlinarith
      nlinarith
    exact ⟨L, hL4, h_small, h_large⟩

/-- Connected 4-point cumulant `κ₄(X₁, X₂, X₃, X₄)` of four zero-mean observables under a linear
expectation functional `E_exp`:
`E_exp[X₁ X₂ X₃ X₄] - E_exp[X₁ X₂] E_exp[X₃ X₄] - E_exp[X₁ X₃] E_exp[X₂ X₄] - E_exp[X₁ X₄] E_exp[X₂ X₃]`. -/
def fourthCumulantZeroMean {Ω : Type*} (E_exp : (Ω → ℝ) → ℝ) (X₁ X₂ X₃ X₄ : Ω → ℝ) : ℝ :=
  E_exp (fun ω => X₁ ω * X₂ ω * X₃ ω * X₄ ω) -
    E_exp (fun ω => X₁ ω * X₂ ω) * E_exp (fun ω => X₃ ω * X₄ ω) -
    E_exp (fun ω => X₁ ω * X₃ ω) * E_exp (fun ω => X₂ ω * X₄ ω) -
    E_exp (fun ω => X₁ ω * X₄ ω) * E_exp (fun ω => X₂ ω * X₃ ω)

/-- 3-point reflection-positivity Cauchy–Schwarz lower bound on the reflected 4th cumulant
`κ₄(E₁, E₂, E₂ ∘ θ, E₁ ∘ θ)` (`Section 3`):
For any linear expectation functional `E_exp : (Ω → ℝ) → ℝ` (`E_exp 1 = 1`) invariant under an
involution `θ : Ω → Ω` (`θ (θ ω) = ω`, `E_exp (f ∘ θ) = E_exp f`), and zero-mean positive-half-space
observables `E₁, E₂, Y : Ω → ℝ` (`E_exp Y = 0`, `E_exp (Y * (Y ∘ θ)) > 0`) satisfying reflection
positivity `0 ≤ E_exp (F_t * (F_t ∘ θ))` on the affine pencil
`F_t = (E₁ * E₂ - E_exp (E₁ * E₂)) - t • Y`,
`fourthCumulantZeroMean E_exp E₁ E₂ (E₂ ∘ θ) (E₁ ∘ θ) ≥
  (E_exp (E₁ * E₂ * (Y ∘ θ)))^2 / E_exp (Y * (Y ∘ θ)) -
  (E_exp (E₁ * (E₂ ∘ θ)))^2 - E_exp (E₁ * (E₁ ∘ θ)) * E_exp (E₂ * (E₂ ∘ θ))`. -/
public theorem three_point_rp_cauchy_schwarz_fourth_cumulant_lower_bound
    {Ω : Type*} (E_exp : (Ω → ℝ) → ℝ) (θ : Ω → Ω) (E₁ E₂ Y : Ω → ℝ)
    (h_lin_add : ∀ f g : Ω → ℝ, E_exp (fun ω => f ω + g ω) = E_exp f + E_exp g)
    (h_lin_smul : ∀ (c : ℝ) (f : Ω → ℝ), E_exp (fun ω => c * f ω) = c * E_exp f)
    (h_one : E_exp (fun _ => (1 : ℝ)) = 1)
    (h_θ_idem : ∀ ω : Ω, θ (θ ω) = ω)
    (h_θ_inv : ∀ f : Ω → ℝ, E_exp (fun ω => f (θ ω)) = E_exp f)
    (h_Y_mean : E_exp Y = 0)
    (h_Y_pos : 0 < E_exp (fun ω => Y ω * Y (θ ω)))
    (h_rp : ∀ t : ℝ,
      0 ≤ E_exp (fun ω =>
        ((E₁ ω * E₂ ω - E_exp (fun ω' => E₁ ω' * E₂ ω')) - t * Y ω) *
        ((E₁ (θ ω) * E₂ (θ ω) - E_exp (fun ω' => E₁ ω' * E₂ ω')) - t * Y (θ ω)))) :
    (E_exp (fun ω => (E₁ ω * E₂ ω) * Y (θ ω))) ^ 2 / E_exp (fun ω => Y ω * Y (θ ω)) -
      (E_exp (fun ω => E₁ ω * E₂ (θ ω))) ^ 2 -
      E_exp (fun ω => E₁ ω * E₁ (θ ω)) * E_exp (fun ω => E₂ ω * E₂ (θ ω)) ≤
    fourthCumulantZeroMean E_exp E₁ E₂ (fun ω => E₂ (θ ω)) (fun ω => E₁ (θ ω)) := by
  let A : Ω → ℝ := fun ω => E₁ ω * E₂ ω
  let m12 : ℝ := E_exp A
  let k3 : ℝ := E_exp (fun ω => A ω * Y (θ ω))
  let kY : ℝ := E_exp (fun ω => Y ω * Y (θ ω))
  let t₀ : ℝ := k3 / kY
  have h_sub : ∀ f g : Ω → ℝ, E_exp (fun ω => f ω - g ω) = E_exp f - E_exp g := by
    intro f g
    have : (fun ω => f ω - g ω) = (fun ω => f ω + (-1 : ℝ) * g ω) := by funext ω; ring
    rw [this, h_lin_add, h_lin_smul]; ring
  have h_const : ∀ c : ℝ, E_exp (fun _ => c) = c := by
    intro c
    have : (fun _ : Ω => c) = (fun ω => c * (1 : ℝ)) := by funext _; ring
    rw [this, h_lin_smul, h_one, mul_one]
  -- Reflection identities:
  have hA_θ : E_exp (fun ω => A (θ ω)) = m12 := h_θ_inv A
  have hY_θ : E_exp (fun ω => Y (θ ω)) = 0 := by rw [h_θ_inv Y, h_Y_mean]
  have hk3_θ : E_exp (fun ω => Y ω * A (θ ω)) = k3 := by
    have h1 : E_exp (fun ω => Y (θ ω) * A (θ (θ ω))) = E_exp (fun ω => Y ω * A (θ ω)) :=
      h_θ_inv (fun ω => Y ω * A (θ ω))
    have h2 : (fun ω => Y (θ ω) * A (θ (θ ω))) = (fun ω => A ω * Y (θ ω)) := by
      funext ω; rw [h_θ_idem ω, mul_comm]
    rw [h2] at h1
    exact h1.symm
  have hk12_θ : E_exp (fun ω => E₂ ω * E₁ (θ ω)) = E_exp (fun ω => E₁ ω * E₂ (θ ω)) := by
    have h1 := h_θ_inv (fun ω => E₂ ω * E₁ (θ ω))
    have h2 : (fun ω => E₂ (θ ω) * E₁ (θ (θ ω))) = (fun ω => E₁ ω * E₂ (θ ω)) := by
      funext ω; rw [h_θ_idem ω, mul_comm]
    rw [h2] at h1
    exact h1.symm
  -- Expand `0 ≤ E_exp (F_{t₀} * (F_{t₀} ∘ θ))`:
  have hrp0 := h_rp t₀
  have h_expand :
      E_exp (fun ω => ((A ω - m12) - t₀ * Y ω) * ((A (θ ω) - m12) - t₀ * Y (θ ω))) =
      E_exp (fun ω => A ω * A (θ ω)) - m12 ^ 2 - 2 * t₀ * k3 + t₀ ^ 2 * kY := by
    have h_pt :
        (fun ω => ((A ω - m12) - t₀ * Y ω) * ((A (θ ω) - m12) - t₀ * Y (θ ω))) =
        (fun ω =>
          (((A ω * A (θ ω) - m12 * A ω) - m12 * A (θ ω)) + m12 ^ 2) -
          t₀ * (A ω * Y (θ ω)) - t₀ * (Y ω * A (θ ω)) +
          (m12 * t₀) * Y ω + (m12 * t₀) * Y (θ ω) + t₀ ^ 2 * (Y ω * Y (θ ω))) := by
      funext ω; ring
    rw [h_pt, h_lin_add, h_lin_add, h_lin_add, h_sub, h_sub, h_lin_add, h_sub, h_sub]
    rw [h_lin_smul, h_lin_smul, h_const, h_lin_smul, h_lin_smul, h_lin_smul, h_lin_smul, h_lin_smul]
    dsimp [m12, k3, kY] at hA_θ hk3_θ ⊢
    rw [hA_θ, hk3_θ, h_Y_mean, hY_θ]
    ring
  rw [h_expand] at hrp0
  have hkY_ne : kY ≠ 0 := ne_of_gt h_Y_pos
  have h_opt : -2 * t₀ * k3 + t₀ ^ 2 * kY = -(k3 ^ 2 / kY) := by
    dsimp [t₀]
    rw [div_pow, sq kY, div_mul_eq_mul_div, mul_comm (k3 ^ 2) kY,
      mul_div_mul_left _ _ hkY_ne]
    ring
  -- Compare with `fourthCumulantZeroMean`:
  unfold fourthCumulantZeroMean
  have h4_eq :
      E_exp (fun ω => E₁ ω * E₂ ω * E₂ (θ ω) * E₁ (θ ω)) = E_exp (fun ω => A ω * A (θ ω)) := by
    congr 1; funext ω; dsimp [A]; ring
  have h_pair1 : E_exp (fun ω => E₂ (θ ω) * E₁ (θ ω)) = m12 := by
    have : (fun ω => E₂ (θ ω) * E₁ (θ ω)) = (fun ω => A (θ ω)) := by
      funext ω; dsimp [A]; ring
    rw [this, hA_θ]
  rw [h4_eq, h_pair1, hk12_θ]
  dsimp [A, m12, k3, kY] at hrp0 h_opt ⊢
  linarith

/-- Zero-float rational certificate for the collinear point-bump non-Wick witness (`Section 3`):
1. At the collinear point geometry `x₁ = (0, 0, 0, 1)`, `x₂ = (0, 0, 0, 2)`,
   `x_Y = (0, 0, 0, √3 - 2)`, `κ_{4,free} = 169 / 576`, `ℛ_free = 169 / 46656`,
   `N₃ = 36 (2 (2 - √3))^8`, and `S_sub = 81 (2^{-16} + 3^{-8})`, the unperturbed 3-point RP lower
   bound captures strictly more than `7883 / 10000 = 78.83%` of `κ_{4,free}`
   (`(N₃ - S_sub) / κ_{4,free} > 7883 / 10000`).
2. Under asymptotic-freedom 2-point and 3-point relative error tolerance `0 ≤ ε ≤ 2 / 25 = 0.08`,
   every perturbed ratio `ℛ` satisfying
   `ℛ ≥ (N₃ * (1 - ε)^2 / (1 + ε) - S_sub * (1 + ε)^2) / (81 * (1 + ε)^2)` obeys
   `ℛ > (1 / 2) * (169 / 46656) > 0`. -/
public theorem collinear_point_bump_non_wick_witness_and_af23_eps008_stability :
    (let k4_pt : ℝ := 169 / 576
     let R_free : ℝ := 169 / 46656
     let N3_pt : ℝ := 36 * (2 * (2 - Real.sqrt 3)) ^ 8
     let S_pt : ℝ := 81 * (1 / (2 : ℝ) ^ 16 + 1 / (3 : ℝ) ^ 8)
     R_free = k4_pt / 81 ∧
     (7883 / 10000 : ℝ) < (N3_pt - S_pt) / k4_pt ∧
     (∀ ε R_pert : ℝ,
       0 ≤ ε → ε ≤ (2 / 25 : ℝ) →
       (N3_pt * (1 - ε) ^ 2 / (1 + ε) - S_pt * (1 + ε) ^ 2) / (81 * (1 + ε) ^ 2) ≤ R_pert →
       (1 / 2 : ℝ) * R_free < R_pert)) := by
  dsimp only
  let k4_pt : ℝ := 169 / 576
  let R_free : ℝ := 169 / 46656
  let N3_pt : ℝ := 36 * (2 * (2 - Real.sqrt 3)) ^ 8
  let S_pt : ℝ := 81 * (1 / (2 : ℝ) ^ 16 + 1 / (3 : ℝ) ^ 8)
  -- Rational upper bound `√3 < 1732051 / 1000000`:
  let s3_hi : ℝ := 1732051 / 1000000
  have hs3_lt : Real.sqrt 3 < s3_hi := by
    have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    by_contra hge
    have : s3_hi ^ 2 ≤ (Real.sqrt 3) ^ 2 :=
      pow_le_pow_left₀ (by dsimp [s3_hi]; norm_num) (not_lt.mp hge) 2
    rw [hsq] at this
    dsimp [s3_hi] at this
    norm_num at this
  let N3_lo : ℝ := 36 * (2 * (2 - s3_hi)) ^ 8
  have hN3_gt : N3_lo < N3_pt := by
    dsimp [N3_lo, N3_pt]
    have hbase_lt : 2 * (2 - s3_hi) < 2 * (2 - Real.sqrt 3) := by linarith
    have hbase_nn : 0 ≤ 2 * (2 - s3_hi) := by dsimp [s3_hi]; norm_num
    have hpow := pow_lt_pow_left₀ hbase_lt hbase_nn (by norm_num : 8 ≠ 0)
    linarith
  have h_ratio_eq : R_free = k4_pt / 81 := by dsimp [R_free, k4_pt]; norm_num
  have h_capture : (7883 / 10000 : ℝ) < (N3_pt - S_pt) / k4_pt := by
    have hrat : (7883 / 10000 : ℝ) < (N3_lo - S_pt) / k4_pt := by
      dsimp [N3_lo, s3_hi, S_pt, k4_pt]; norm_num
    have hmono : (N3_lo - S_pt) / k4_pt < (N3_pt - S_pt) / k4_pt :=
      div_lt_div_of_pos_right (sub_lt_sub_right hN3_gt S_pt) (by dsimp [k4_pt]; norm_num)
    exact lt_trans hrat hmono
  refine ⟨h_ratio_eq, h_capture, ?_⟩
  intro ε R_pert hε0 hε_ub hR_lb
  let ε_max : ℝ := 2 / 25
  have h1pε_pos : 0 < 1 + ε := by linarith
  have h1pε_le : 1 + ε ≤ 1 + ε_max := by dsimp [ε_max]; linarith
  have h1mε_ge : 1 - ε_max ≤ 1 - ε := by dsimp [ε_max]; linarith
  have h1mε_max_nn : 0 ≤ 1 - ε_max := by dsimp [ε_max]; norm_num
  -- Monotonicity of `(N3_pt * (1 - ε)^2 / (1 + ε) - S_pt * (1 + ε)^2) / (81 * (1 + ε)^2)`:
  have h_num1 :
      N3_lo * (1 - ε_max) ^ 2 / (1 + ε_max) ≤ N3_pt * (1 - ε) ^ 2 / (1 + ε) := by
    have hsq_ge : (1 - ε_max) ^ 2 ≤ (1 - ε) ^ 2 := pow_le_pow_left₀ h1mε_max_nn h1mε_ge 2
    have hmul : N3_lo * (1 - ε_max) ^ 2 ≤ N3_pt * (1 - ε) ^ 2 :=
      mul_le_mul hN3_gt.le hsq_ge (sq_nonneg _) (by dsimp [N3_pt]; positivity)
    have hdiv1 : N3_lo * (1 - ε_max) ^ 2 / (1 + ε_max) ≤ N3_pt * (1 - ε) ^ 2 / (1 + ε_max) :=
      div_le_div_of_nonneg_right hmul (by dsimp [ε_max]; positivity)
    have hdiv2 : N3_pt * (1 - ε) ^ 2 / (1 + ε_max) ≤ N3_pt * (1 - ε) ^ 2 / (1 + ε) :=
      div_le_div_of_nonneg_left (by positivity) h1pε_pos h1pε_le
    exact le_trans hdiv1 hdiv2
  have h_num2 : S_pt * (1 + ε) ^ 2 ≤ S_pt * (1 + ε_max) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1pε_pos.le h1pε_le 2) (by dsimp [S_pt]; positivity)
  have h_sub_ge :
      N3_lo * (1 - ε_max) ^ 2 / (1 + ε_max) - S_pt * (1 + ε_max) ^ 2 ≤
        N3_pt * (1 - ε) ^ 2 / (1 + ε) - S_pt * (1 + ε) ^ 2 :=
    sub_le_sub h_num1 h_num2
  have h_num_pos : 0 < N3_lo * (1 - ε_max) ^ 2 / (1 + ε_max) - S_pt * (1 + ε_max) ^ 2 := by
    dsimp [N3_lo, s3_hi, S_pt, ε_max]; norm_num
  have h_num_pert_nn : 0 ≤ N3_pt * (1 - ε) ^ 2 / (1 + ε) - S_pt * (1 + ε) ^ 2 :=
    le_trans h_num_pos.le h_sub_ge
  have h_den_le : 81 * (1 + ε) ^ 2 ≤ 81 * (1 + ε_max) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1pε_pos.le h1pε_le 2) (by norm_num)
  have h_frac_ge :
      (N3_lo * (1 - ε_max) ^ 2 / (1 + ε_max) - S_pt * (1 + ε_max) ^ 2) /
          (81 * (1 + ε_max) ^ 2) ≤
        (N3_pt * (1 - ε) ^ 2 / (1 + ε) - S_pt * (1 + ε) ^ 2) / (81 * (1 + ε) ^ 2) := by
    have hstep1 :
        (N3_lo * (1 - ε_max) ^ 2 / (1 + ε_max) - S_pt * (1 + ε_max) ^ 2) /
            (81 * (1 + ε_max) ^ 2) ≤
          (N3_pt * (1 - ε) ^ 2 / (1 + ε) - S_pt * (1 + ε) ^ 2) /
            (81 * (1 + ε_max) ^ 2) :=
      div_le_div_of_nonneg_right h_sub_ge (by dsimp [ε_max]; positivity)
    have hstep2 :
        (N3_pt * (1 - ε) ^ 2 / (1 + ε) - S_pt * (1 + ε) ^ 2) /
            (81 * (1 + ε_max) ^ 2) ≤
          (N3_pt * (1 - ε) ^ 2 / (1 + ε) - S_pt * (1 + ε) ^ 2) /
            (81 * (1 + ε) ^ 2) :=
      div_le_div_of_nonneg_left h_num_pert_nn (by positivity) h_den_le
    exact le_trans hstep1 hstep2
  have h_half_lt :
      (1 / 2 : ℝ) * R_free <
        (N3_lo * (1 - ε_max) ^ 2 / (1 + ε_max) - S_pt * (1 + ε_max) ^ 2) /
          (81 * (1 + ε_max) ^ 2) := by
    dsimp [R_free, N3_lo, s3_hi, S_pt, ε_max]; norm_num
  exact lt_of_lt_of_le h_half_lt (le_trans h_frac_ge hR_lb)

end

end TruthMines.Core.MeasureTheory.GaugeTheory.ChargedTransferStoutAndThreePointRP

end

