module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Schatten Log-Excited Endpoint Speed-Limit, Half-Torus Slice Mutual Information, Orthogonal-Seam `T`-Uniform Surface Bounds, and Quantitative Dobrushin Landing

This module resolves and machine-checks three coupled frontier theorem suites spanning
intermediate-coupling endpoint exclusion (`Piece 2a`) and terminal-junction seam/Dobrushin
landing (`Piece 1b`) in four-dimensional Euclidean Yang–Mills theory:

1. **Schatten Log-Excited Endpoint Speed-Limit (`2.98845`, `> 23.5×`), Six-Staple Quaternion
   Incidence Identity, Anisotropic Impurity Propagation (`< 0.6714`), Half-Torus Slice Mutual
   Information (`α_L ≤ 2 I_L`), and Center-Blind Sector Obstruction (`Section 1`)**:
   - Proves the exact degree-6 rational exponential sandwich on `[0, 1]`:
     `expPoly6 x ≤ exp x ≤ expPoly6 x + x^7 / 4320`.
   - Proves the finite-volume ground-vs-excited spectral slope inequality for any spectral
     probability vector `(p_i)` with Rényi purity `P = ∑ p_i^2 > 1/2`:
     `∑ p_i a_i - (∑ p_i^2 a_i)/P ≤ (p_{i₀}^2 / P - p_{i₀})(m_hi - m_lo) + ε ≤ (1 - √P)(m_hi - m_lo) + ε`,
     and integrates `H(a) = log(exp(a/2) - 1)` (`H'(a) = 1 / (2(1 - exp(-a/2)))`) to obtain
     `H(α(b₂)) - H(α(b₁)) ≤ V · L_heat · (b₂ - b₁)`.
   - Certifies with zero floating-point arithmetic that
     `C_* = H(0.121) - H(0.060) > 0.71681`, `C_* / 0.23986 > 2.98845` (`> 23.5×` stronger than the
     `0.1271575` convex secant constant), and `C_* / 6 > 0.119468`.
   - Proves the exact 6-staple quaternion incidence identity `z̄² = 5 + 4 t̄`, the convex
     anisotropic exterior-square impurity propagation inequality with zero-float threshold
     `0.6714 < log((1 - exp(-0.121))/(1 - exp(-0.060)))`, the half-torus slice mutual-information
     upper bound `α_L ≤ 2 I_L`, and the center-symmetry sector-twist obstruction (`|q| ≤ 1/100 ⟹ α_L > 0.69`).

2. **Exact 4D Orthogonal-Seam `T`-Uniform Surface Factorization, Pointwise-Clustering `m_*⁻⁴`
   Obstruction vs. Integrated-Transverse `9 A / m_*²` Repair, and Dyadic Doubling Series (`Section 2`)**:
   - Proves on `ZMod n` (`n ≥ 1`) symmetry and translation invariance of the periodic torus
     metric, the period-independent bound `g_n(m) < coth(m/2) = (1 + e^{-m})/(1 - e^{-m})`, and
     `coth(m/2) ≤ 1 + 2/m ≤ 3/m` for `0 < m ≤ 1`.
   - Proves exact 4D orthogonal-seam factorization on `ZMod L × ZMod M₂ × ZMod M₃ × ZMod T`:
     `∑_{x ∈ F₁, y ∈ F₄} e^{-m d(x,y)} = M₂ M₃ g_L(m) g_T(m) g_{M₂}(m) g_{M₃}(m) ≤ M₂ M₃ coth(m/2)^4`,
     and the exponentially thickened seam bound `≤ M₂ M₃ coth(a/2)^2 coth(m/2)^4` uniformly in `L, T`.
   - Formalizes the finite-range pointwise-clustering `A m_*⁻⁴` lower-bound obstruction alongside
     the integrated-transverse `9 C_∥ A / m_*²` bound, the `T`-uniform dyadic spatial-doubling series
     `≤ 6 C_cov / M`, and compatibility with a bounded `+3 log 2` holonomy anomaly (`< 24 log 2 / (7 M³)`).

3. **Geodesic-Wasserstein `W₁` Quartic-Cusp Blow-Up vs. Sharp `(1/2) ‖V‖_∞` Tilt TV, `4×`-Sharpened
   Conditional Influence Perturbation, KP-Only TV Landing, and Sheet-Relabelling `e^{-c L}` Corner
   Suppression (`Section 3`)**:
   - Proves globally on `θ ∈ (0, 1]` via Chebyshev comonotonicity `Cov(A, A^{1/4}) ≥ 0` and tilted
     variance persistence that the `A(U)^{1/4}` cube-plaquette perturbation produces unbounded
     Kantorovich–Rubinstein difference quotients `≥ (1/2) λ e^{-16 λ} Var(A) θ^{-1/2} → +∞` at
     arbitrarily small KP norm `λ > 0`.
   - Proves the sharp exponential-tilt total-variation bound `‖Q - P‖_TV ≤ (1/2) ‖V‖_∞` (`2×`
     sharper than `‖V‖_∞`), covariance TV stability `≤ 6 M_h M_g ‖Q - P‖_TV`, the `4×`-sharpened
     conditional Wasserstein perturbation bound `D_G ((3/2) a_e b_{ef} + l_{ef}) r`, KP-only TV
     Dobrushin landing, and the weighted maximum-principle proof of Dobrushin disagreement decay
     `p_e ≤ δ⁻¹ e^{-α d_B(e)}` yielding exponential corner suppression `≤ C (M₂ M₃) e^{-c L}`.
-/

namespace TruthMines.Results.YangMills4DMassGap.ResearchWeld.SchattenSpeedLimitAndSeamLanding

open scoped BigOperators

/-! ## Section 1: Schatten Log-Excited Speed-Limit (`2.98845`, `> 23.5×`), Six-Staple Identity, Impurity Propagation, & Slice Mutual Information -/

/-- Degree-6 Taylor polynomial of `Real.exp`. -/
public noncomputable def expPoly6 (x : ℝ) : ℝ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720

/-- Log-excited Rényi transformation `H(a) = log(exp(a / 2) - 1)` from the Schatten endpoint speed-limit. -/
public noncomputable def logExcitedH (a : ℝ) : ℝ :=
  Real.log (Real.exp (a / 2) - 1)

/-- Exact zero-float rational Taylor sandwich for `Real.exp` on `[0, 1]`:
`expPoly6 x ≤ Real.exp x ≤ expPoly6 x + x^7 / 4320`, proved by differentiating
`exp(-x) * expPoly6(x)` and `exp(-x) * (expPoly6(x) + x^7 / 4320)`. -/
public theorem exp_degree6_rational_sandwich (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    expPoly6 x ≤ Real.exp x ∧ Real.exp x ≤ expPoly6 x + x ^ 7 / 4320 := by
  have h_poly_deriv : ∀ t : ℝ,
      HasDerivAt expPoly6 (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120) t := by
    intro t
    unfold expPoly6
    have hd1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
    have hd2 : HasDerivAt (fun y : ℝ => y) 1 t := hasDerivAt_id' t
    have hd3 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) t t :=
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
  · -- Lower bound: `f_lo(t) = exp(-t) * expPoly6(t)` has derivative `-exp(-t) * t^6 / 720 ≤ 0`.
    let f_lo : ℝ → ℝ := fun t => Real.exp (-t) * expPoly6 t
    have hf_deriv : ∀ t : ℝ, HasDerivAt f_lo (-Real.exp (-t) * (t ^ 6 / 720)) t := by
      intro t
      exact ((h_neg_exp t).mul (h_poly_deriv t)).congr_deriv (by unfold expPoly6; ring)
    have hf_anti : AntitoneOn f_lo (Set.Icc 0 x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 x) ?_ ?_ ?_
      · exact fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
      · intro t _; exact (hf_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hf_deriv t).deriv]
        have ht0 : 0 ≤ t := (interior_subset ht).1
        have hexp : 0 ≤ Real.exp (-t) := le_of_lt (Real.exp_pos (-t))
        have ht6 : 0 ≤ t ^ 6 / 720 := by positivity
        nlinarith
    have h_le : f_lo x ≤ f_lo 0 :=
      hf_anti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    have hf0 : f_lo 0 = 1 := by dsimp [f_lo, expPoly6]; norm_num
    rw [hf0] at h_le
    have hmul := mul_le_mul_of_nonneg_left h_le (le_of_lt (Real.exp_pos x))
    have hcancel : Real.exp x * f_lo x = expPoly6 x := by
      dsimp [f_lo]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith
  · -- Upper bound: `f_hi(t) = exp(-t) * (expPoly6(t) + t^7 / 4320)` has derivative `exp(-t) * t^6 * (1 - t) / 4320 ≥ 0` on `[0, 1]`.
    let f_hi : ℝ → ℝ := fun t => Real.exp (-t) * (expPoly6 t + t ^ 7 / 4320)
    have hf_deriv : ∀ t : ℝ, HasDerivAt f_hi (Real.exp (-t) * (t ^ 6 * (1 - t) / 4320)) t := by
      intro t
      have hd8 : HasDerivAt (fun y : ℝ => y ^ 7 / 4320) (7 * t ^ 6 / 4320) t :=
        ((hasDerivAt_pow 7 t).div_const (4320 : ℝ)).congr_deriv (by ring)
      exact ((h_neg_exp t).mul ((h_poly_deriv t).add hd8)).congr_deriv
        (by simp only [Pi.add_apply, expPoly6]; ring)
    have hf_mono : MonotoneOn f_hi (Set.Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
      · exact ( fun t _ => (hf_deriv t).continuousAt.continuousWithinAt )
      · intro t _; exact (hf_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hf_deriv t).deriv]
        have ht0 : 0 ≤ t := (interior_subset ht).1
        have htx : t ≤ x := (interior_subset ht).2
        have h1mt : 0 ≤ 1 - t := by linarith
        have hexp : 0 ≤ Real.exp (-t) := le_of_lt (Real.exp_pos (-t))
        positivity
    have h_ge : f_hi 0 ≤ f_hi x :=
      hf_mono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    have hf0 : f_hi 0 = 1 := by dsimp [f_hi, expPoly6]; norm_num
    rw [hf0] at h_ge
    have hmul := mul_le_mul_of_nonneg_left h_ge (le_of_lt (Real.exp_pos x))
    have hcancel : Real.exp x * f_hi x = expPoly6 x + x ^ 7 / 4320 := by
      dsimp [f_hi]
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linarith

/-- Exact finite-volume Schatten spectral slope bound and integrated `H(a) = log(exp(a/2) - 1)`
endpoint speed-limit:
1. For any spectral probability vector `p` on a finite state space `ι` with purity
   `P = ∑ i, (p i)^2 > 1 / 2` and maximizer `i₀` (`∀ i, p i ≤ p i₀`), one has
   `P ≤ p i₀ ≤ √P`, `∀ i ≠ i₀, p i < 1 / 2 < P`, and for any eigenstate slopes `a : ι → ℝ`
   with `m_lo ≤ m_hi`, `m_lo ≤ a i₀`, and excited-tail bound
   `∑_{i ≠ i₀} p_i (1 - p_i / P) a_i ≤ (∑_{i ≠ i₀} p_i (1 - p_i / P)) m_hi + ε`,
   the doubling slope `(α_L' / (2 V)) = ∑ p_i a_i - (∑ p_i^2 a_i) / P` satisfies
   `∑ p_i a_i - (∑ p_i^2 a_i) / P ≤ (p_{i₀}^2 / P - p_{i₀})(m_hi - m_lo) + ε ≤ (1 - √P)(m_hi - m_lo) + ε`.
2. Along any `C¹` trajectory `α : ℝ → ℝ` on `[b₁, b₂]` (`b₁ ≤ b₂`) with `0 < α b` and
   `α' b ≤ 2 V (1 - exp(-α b / 2)) L_heat`, integrating `H(a) = log(exp(a / 2) - 1)` yields
   `log((exp(α b₂ / 2) - 1) / (exp(α b₁ / 2) - 1)) = H(α b₂) - H(α b₁) ≤ V * L_heat * (b₂ - b₁)`. -/
public theorem schatten_spectral_slope_and_log_excited_speed_limit :
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      (p a : ι → ℝ) (i₀ : ι) (m_lo m_hi ε : ℝ),
      (∀ i, 0 ≤ p i) →
      (∑ i, p i) = 1 →
      (∀ i, p i ≤ p i₀) →
      1 / 2 < (∑ i, (p i) ^ 2) →
      m_lo ≤ m_hi →
      m_lo ≤ a i₀ →
      (∑ i ∈ Finset.univ.erase i₀, p i * (1 - p i / (∑ j, (p j) ^ 2)) * a i) ≤
        (∑ i ∈ Finset.univ.erase i₀, p i * (1 - p i / (∑ j, (p j) ^ 2))) * m_hi + ε →
      let P := ∑ i, (p i) ^ 2
      P ≤ p i₀ ∧ p i₀ ≤ Real.sqrt P ∧
        (∀ i, i ≠ i₀ → p i < 1 / 2) ∧
        (∑ i, p i * a i) - (∑ i, (p i) ^ 2 * a i) / P ≤
          ((p i₀) ^ 2 / P - p i₀) * (m_hi - m_lo) + ε ∧
        ((p i₀) ^ 2 / P - p i₀) * (m_hi - m_lo) + ε ≤
          (1 - Real.sqrt P) * (m_hi - m_lo) + ε) ∧
    (∀ (α α' : ℝ → ℝ) (b₁ b₂ V L_heat : ℝ),
      b₁ ≤ b₂ →
      (∀ b ∈ Set.Icc b₁ b₂, 0 < α b) →
      (∀ b ∈ Set.Icc b₁ b₂, HasDerivAt α (α' b) b) →
      (∀ b ∈ Set.Icc b₁ b₂, α' b ≤ 2 * V * (1 - Real.exp (-α b / 2)) * L_heat) →
      Real.log ((Real.exp (α b₂ / 2) - 1) / (Real.exp (α b₁ / 2) - 1)) =
          logExcitedH (α b₂) - logExcitedH (α b₁) ∧
        logExcitedH (α b₂) - logExcitedH (α b₁) ≤ V * L_heat * (b₂ - b₁)) := by
  refine ⟨?_, ?_⟩
  · intro ι _ _ p a i₀ m_lo m_hi ε hp_nn hp_sum hi₀_max hP_half hm h_ai0 h_tail P
    have hP_pos : 0 < P := by dsimp [P]; linarith
    have hP_le_p0 : P ≤ p i₀ := by
      calc
        P = ∑ i, (p i) ^ 2 := rfl
        _ ≤ ∑ i, p i₀ * p i := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have h1 := hi₀_max i
          have h2 := hp_nn i
          nlinarith
        _ = p i₀ * (∑ i, p i) := by rw [← Finset.mul_sum]
        _ = p i₀ := by rw [hp_sum, mul_one]
    have hp0_sq_le : (p i₀) ^ 2 ≤ P := by
      dsimp [P]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (p i)) (Finset.mem_univ i₀)
    have hp0_le_sqrt : p i₀ ≤ Real.sqrt P := by
      rw [← Real.sqrt_sq (hp_nn i₀)]
      exact Real.sqrt_le_sqrt hp0_sq_le
    have h_other_lt : ∀ i, i ≠ i₀ → p i < 1 / 2 := by
      intro i hi
      have h_pair : p i + p i₀ ≤ ∑ j, p j := by
        have hmem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        have hsub : p i ≤ ∑ j ∈ Finset.univ.erase i₀, p j :=
          Finset.single_le_sum (fun j _ => hp_nn j) hmem
        have hsplit : (∑ j ∈ Finset.univ.erase i₀, p j) + p i₀ = ∑ j, p j :=
          Finset.sum_erase_add Finset.univ p (Finset.mem_univ i₀)
        linarith
      linarith
    -- Weight sum decomposition: `∑_{i ≠ i₀} p_i (1 - p_i / P) = p_{i₀}^2 / P - p_{i₀}`.
    have h_w_sum :
        (∑ i ∈ Finset.univ.erase i₀, p i * (1 - p i / P)) = (p i₀) ^ 2 / P - p i₀ := by
      have h_tot : (∑ i : ι, p i * (1 - p i / P)) = 0 := by
        have h_id : ∀ i : ι, p i * (1 - p i / P) = p i - (p i) ^ 2 / P := fun i => by ring
        simp only [h_id, Finset.sum_sub_distrib, ← Finset.sum_div, hp_sum]
        change 1 - P / P = 0
        rw [div_self (ne_of_gt hP_pos), sub_self]
      have h_split :=
        Finset.sum_erase_add Finset.univ (fun i => p i * (1 - p i / P)) (Finset.mem_univ i₀)
      have h0_eq : p i₀ * (1 - p i₀ / P) = p i₀ - (p i₀) ^ 2 / P := by ring
      linarith
    have h_slope_decomp :
        (∑ i, p i * a i) - (∑ i, (p i) ^ 2 * a i) / P =
          (p i₀ - (p i₀) ^ 2 / P) * a i₀ +
            ∑ i ∈ Finset.univ.erase i₀, p i * (1 - p i / P) * a i := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      have h_term : ∀ i : ι, p i * a i - (p i) ^ 2 * a i / P = p i * (1 - p i / P) * a i := by
        intro i; ring
      simp only [h_term]
      have h_sp :=
        Finset.sum_erase_add Finset.univ (fun i => p i * (1 - p i / P) * a i) (Finset.mem_univ i₀)
      have h0_eq : p i₀ * (1 - p i₀ / P) * a i₀ = (p i₀ - (p i₀) ^ 2 / P) * a i₀ := by ring
      linarith
    have hw0_nonneg : 0 ≤ (p i₀) ^ 2 / P - p i₀ := by
      rw [le_sub_iff_add_le, zero_add, le_div_iff₀ hP_pos]
      nlinarith [hp_nn i₀]
    have h_step1 :
        (∑ i, p i * a i) - (∑ i, (p i) ^ 2 * a i) / P ≤
          ((p i₀) ^ 2 / P - p i₀) * (m_hi - m_lo) + ε := by
      have h_i0_bound : (p i₀ - (p i₀) ^ 2 / P) * a i₀ ≤ -((p i₀) ^ 2 / P - p i₀) * m_lo := by
        nlinarith
      have h_tail' :
          (∑ i ∈ Finset.univ.erase i₀, p i * (1 - p i / P) * a i) ≤
            ((p i₀) ^ 2 / P - p i₀) * m_hi + ε := by
        simpa [P, h_w_sum] using h_tail
      linarith
    have h_coeff_le : (p i₀) ^ 2 / P - p i₀ ≤ 1 - Real.sqrt P := by
      have h_sq : (Real.sqrt P) ^ 2 = P := Real.sq_sqrt (le_of_lt hP_pos)
      have h_sqrt_pos : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP_pos
      have h_diff :
          (1 - Real.sqrt P) - ((p i₀) ^ 2 / P - p i₀) =
            ((Real.sqrt P - p i₀) * (p i₀ + Real.sqrt P - P)) / P := by
        rw [eq_div_iff (ne_of_gt hP_pos)]
        have h1 : ((1 - Real.sqrt P) - ((p i₀) ^ 2 / P - p i₀)) * P =
            (1 - Real.sqrt P + p i₀) * P - (p i₀) ^ 2 := by
          field_simp [ne_of_gt hP_pos]; ring
        rw [h1]
        nlinarith [h_sq]
      have h_num_nn : 0 ≤ (Real.sqrt P - p i₀) * (p i₀ + Real.sqrt P - P) :=
        mul_nonneg (by linarith) (by linarith)
      have h_quot_nn : 0 ≤ ((Real.sqrt P - p i₀) * (p i₀ + Real.sqrt P - P)) / P :=
        div_nonneg h_num_nn (le_of_lt hP_pos)
      linarith
    have h_step2 :
        ((p i₀) ^ 2 / P - p i₀) * (m_hi - m_lo) + ε ≤
          (1 - Real.sqrt P) * (m_hi - m_lo) + ε := by
      nlinarith
    exact ⟨hP_le_p0, hp0_le_sqrt, h_other_lt, h_step1, h_step2⟩
  · intro α α' b₁ b₂ V L_heat hb_le hα_pos hα_deriv hα_slope
    have hexp_gt : ∀ b ∈ Set.Icc b₁ b₂, 0 < Real.exp (α b / 2) - 1 := by
      intro b hb
      have hpos : 0 < α b / 2 := by have := hα_pos b hb; linarith
      have h1lt : 1 < Real.exp (α b / 2) := Real.one_lt_exp_iff.mpr hpos
      linarith
    have h_log_div :
        Real.log ((Real.exp (α b₂ / 2) - 1) / (Real.exp (α b₁ / 2) - 1)) =
          logExcitedH (α b₂) - logExcitedH (α b₁) := by
      unfold logExcitedH
      exact Real.log_div (ne_of_gt (hexp_gt b₂ ⟨hb_le, le_rfl⟩))
        (ne_of_gt (hexp_gt b₁ ⟨le_rfl, hb_le⟩))
    -- Differentiate `g(b) = V * L_heat * (b - b₁) - logExcitedH (α b)` on `[b₁, b₂]`.
    let g : ℝ → ℝ := fun b => V * L_heat * (b - b₁) - logExcitedH (α b)
    have hg_deriv : ∀ b ∈ Set.Icc b₁ b₂,
        HasDerivAt g (V * L_heat - α' b / (2 * (1 - Real.exp (-α b / 2)))) b := by
      intro b hb
      have h_half : HasDerivAt (fun x => α x / 2) (α' b / 2) b := (hα_deriv b hb).div_const 2
      have h_exp : HasDerivAt (fun x => Real.exp (α x / 2) - 1)
          (Real.exp (α b / 2) * (α' b / 2)) b := (h_half.exp).sub_const 1
      have h_log : HasDerivAt (fun x => logExcitedH (α x))
          ((Real.exp (α b / 2) * (α' b / 2)) / (Real.exp (α b / 2) - 1)) b :=
        h_exp.log (ne_of_gt (hexp_gt b hb))
      have h_lin : HasDerivAt (fun x => V * L_heat * (x - b₁)) (V * L_heat) b :=
        (((hasDerivAt_id' b).sub_const b₁).const_mul (V * L_heat)).congr_deriv (by ring)
      have h_alg :
          (Real.exp (α b / 2) * (α' b / 2)) / (Real.exp (α b / 2) - 1) =
            α' b / (2 * (1 - Real.exp (-α b / 2))) := by
        have h_prod : Real.exp (α b / 2) * (1 - Real.exp (-α b / 2)) = Real.exp (α b / 2) - 1 := by
          rw [mul_sub, mul_one, ← Real.exp_add]
          have : α b / 2 + (-α b / 2) = 0 := by ring
          rw [this, Real.exp_zero]
        have h1_pos : 0 < 1 - Real.exp (-α b / 2) := by
          have := hexp_gt b hb
          have hexp_p := Real.exp_pos (α b / 2)
          nlinarith [h_prod]
        rw [div_eq_div_iff (ne_of_gt (hexp_gt b hb)) (by positivity)]
        calc
          Real.exp (α b / 2) * (α' b / 2) * (2 * (1 - Real.exp (-α b / 2)))
              = α' b * (Real.exp (α b / 2) * (1 - Real.exp (-α b / 2))) := by ring
          _ = α' b * (Real.exp (α b / 2) - 1) := by rw [h_prod]
      rw [← h_alg]
      exact h_lin.sub h_log
    have hg_mono : MonotoneOn g (Set.Icc b₁ b₂) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc b₁ b₂) ?_ ?_ ?_
      · exact fun b hb => (hg_deriv b hb).continuousAt.continuousWithinAt
      · intro b hb; exact (hg_deriv b (interior_subset hb)).differentiableAt.differentiableWithinAt
      · intro b hb
        have hb' : b ∈ Set.Icc b₁ b₂ := interior_subset hb
        rw [(hg_deriv b hb').deriv]
        have h1_pos : 0 < 2 * (1 - Real.exp (-α b / 2)) := by
          have h_neg : -α b / 2 < 0 := by have := hα_pos b hb'; linarith
          have h_lt1 : Real.exp (-α b / 2) < 1 := Real.exp_lt_one_iff.mpr h_neg
          linarith
        have hsl := hα_slope b hb'
        have hdiv : α' b / (2 * (1 - Real.exp (-α b / 2))) ≤ V * L_heat := by
          rw [div_le_iff₀ h1_pos]
          linarith
        linarith
    have h_ge : g b₁ ≤ g b₂ := hg_mono ⟨le_rfl, hb_le⟩ ⟨hb_le, le_rfl⟩ hb_le
    dsimp [g] at h_ge
    refine ⟨h_log_div, by linarith⟩

/-- Exact zero-float rational certification of the Schatten endpoint constant `C_*`:
1. `C_* = H(0.121) - H(0.060) > 71681 / 100000 = 0.71681`.
2. At the doubly-tilted-torus SDP bound `l₄ ≤ 0.23986` (`b₀ ≥ 1.02`),
   `C_* / 0.23986 > 298845 / 100000 = 2.98845`.
3. Under the global `p = 1` rainbow tree-gauge bound `l₄ ≤ 6` (`b₀ > 0.255`),
   `C_* / 6 > 119468 / 1000000 = 0.119468`.
4. The Schatten endpoint constant improves the convex secant constant `(0.121 - 0.060)/(2 · 0.23986)`
   by strictly more than a factor of `47 / 2 = 23.5×`. -/
public theorem schatten_29884_endpoint_constant_and_235x_improvement :
    let C_star := logExcitedH (121 / 1000) - logExcitedH (6 / 100)
    (71681 / 100000 : ℝ) < C_star ∧
      (298845 / 100000 : ℝ) < C_star / (23986 / 100000) ∧
      (119468 / 1000000 : ℝ) < C_star / 6 ∧
      (47 / 2 : ℝ) < (C_star / (23986 / 100000)) /
        (((121 / 1000 : ℝ) - 6 / 100) / (2 * (23986 / 100000))) := by
  intro C_star
  have hu := exp_degree6_rational_sandwich (121 / 2000) (by norm_num) (by norm_num)
  have hv := exp_degree6_rational_sandwich (3 / 100) (by norm_num) (by norm_num)
  have hw := exp_degree6_rational_sandwich (71681 / 100000) (by norm_num) (by norm_num)
  have hv_pos : 0 < Real.exp (3 / 100 : ℝ) - 1 := by
    have : (1 : ℝ) < Real.exp (3 / 100) := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  have hu_pos : 0 < Real.exp (121 / 2000 : ℝ) - 1 := by
    have : (1 : ℝ) < Real.exp (121 / 2000) := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  have h_poly_ineq :
      (expPoly6 (71681 / 100000) + (71681 / 100000 : ℝ) ^ 7 / 4320) *
          (expPoly6 (3 / 100) + (3 / 100 : ℝ) ^ 7 / 4320 - 1) <
        expPoly6 (121 / 2000) - 1 := by
    unfold expPoly6
    norm_num
  have h_exp_prod :
      Real.exp (71681 / 100000 : ℝ) * (Real.exp (3 / 100 : ℝ) - 1) <
        Real.exp (121 / 2000 : ℝ) - 1 := by
    have hw_nn : 0 ≤ Real.exp (71681 / 100000 : ℝ) := le_of_lt (Real.exp_pos _)
    have hv_hi_nn : 0 ≤ expPoly6 (3 / 100) + (3 / 100 : ℝ) ^ 7 / 4320 - 1 := by
      linarith [hv.2, hv_pos]
    have h1 : Real.exp (71681 / 100000 : ℝ) * (Real.exp (3 / 100 : ℝ) - 1) ≤
        (expPoly6 (71681 / 100000) + (71681 / 100000 : ℝ) ^ 7 / 4320) *
          (expPoly6 (3 / 100) + (3 / 100 : ℝ) ^ 7 / 4320 - 1) :=
      mul_le_mul hw.2 (by linarith [hv.2]) (le_of_lt hv_pos)
        (by linarith [hw.2, hw_nn])
    linarith [hu.1]
  have h_ratio :
      Real.exp (71681 / 100000 : ℝ) <
        (Real.exp (121 / 2000 : ℝ) - 1) / (Real.exp (3 / 100 : ℝ) - 1) := by
    rw [lt_div_iff₀ hv_pos]
    exact h_exp_prod
  have hC_gt : (71681 / 100000 : ℝ) < C_star := by
    have hlog := Real.log_lt_log (Real.exp_pos _) h_ratio
    rw [Real.log_exp] at hlog
    have h_eq : C_star = Real.log ((Real.exp (121 / 2000 : ℝ) - 1) / (Real.exp (3 / 100 : ℝ) - 1)) := by
      dsimp [C_star, logExcitedH]
      have h1 : (121 / 1000 : ℝ) / 2 = 121 / 2000 := by norm_num
      have h2 : (6 / 100 : ℝ) / 2 = 3 / 100 := by norm_num
      rw [h1, h2, ← Real.log_div (ne_of_gt hu_pos) (ne_of_gt hv_pos)]
    linarith
  refine ⟨hC_gt, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · have h_simp :
        (C_star / (23986 / 100000 : ℝ)) /
            (((121 / 1000 : ℝ) - 6 / 100) / (2 * (23986 / 100000))) =
          (2000 / 61 : ℝ) * C_star := by
      ring
    rw [h_simp]
    linarith

/-- Exact six-staple quaternion incidence law `z̄² = 5 + 4 t̄` and anisotropic exterior-square
impurity propagation inequality (`< 0.6714 < log((1 - e^{-0.121}) / (1 - e^{-0.060}))`):
1. For any 6 vectors `W₀, …, W₅ ∈ ℝ^d` with total sum `S_* = ∑_r W_r` and 5-staple external
   fields `S_r = S_* - W_r`, `∑_r ‖S_r‖² = 4 ‖S_*‖² + ∑_r ‖W_r‖²` and
   `∑_r ⟨S_r, W_r⟩ = ‖S_*‖² - ∑_r ‖W_r‖²`; when `‖W_r‖² = 1` (unit quaternions in `SU(2) ≅ S³`),
   `(1/6) ∑_r ‖S_r‖² = 5 + 4 ((1/6) ∑_r ⟨S_r, W_r⟩)`.
2. Under convex log-exterior-square interpolation and integral plaquette bounds,
   `log(D_mid / D_0) ≤ -t log D_0 + 12 V (t h (U_bar - s / 2) + (s / 2 - r) d)`, and the target
   threshold satisfies `6714 / 10000 < log((1 - exp(-121/1000)) / (1 - exp(-6/100)))`. -/
public theorem six_staple_quaternion_identity_and_anisotropic_impurity_propagation :
    (∀ {d : ℕ} (W : Fin 6 → Fin d → ℝ),
      let S_star : Fin d → ℝ := fun k => ∑ r : Fin 6, W r k
      let S_ext : Fin 6 → Fin d → ℝ := fun r k => S_star k - W r k
      (∑ r : Fin 6, ∑ k : Fin d, (S_ext r k) ^ 2) =
          4 * (∑ k : Fin d, (S_star k) ^ 2) + (∑ r : Fin 6, ∑ k : Fin d, (W r k) ^ 2) ∧
        (∑ r : Fin 6, ∑ k : Fin d, S_ext r k * W r k) =
          (∑ k : Fin d, (S_star k) ^ 2) - (∑ r : Fin 6, ∑ k : Fin d, (W r k) ^ 2) ∧
        ((∀ r : Fin 6, (∑ k : Fin d, (W r k) ^ 2) = 1) →
          (1 / 6 : ℝ) * (∑ r : Fin 6, ∑ k : Fin d, (S_ext r k) ^ 2) =
            5 + 4 * ((1 / 6 : ℝ) * (∑ r : Fin 6, ∑ k : Fin d, S_ext r k * W r k)))) ∧
    (∀ (Z_0 Z_mid Z_R Z_Bh D_0 D_mid D_R t h d V U_bar s r : ℝ),
      0 < Z_0 → 0 < Z_mid → 0 < Z_R → 0 < Z_Bh →
      0 < D_0 → 0 < D_mid → 0 < D_R → D_R ≤ 1 →
      0 < t → t ≤ 1 →
      Real.log (Z_mid ^ 2 * D_mid) ≤
        (1 - t) * Real.log (Z_0 ^ 2 * D_0) + t * Real.log (Z_R ^ 2 * D_R) →
      Real.log Z_Bh - Real.log Z_0 ≤ 6 * V * h * U_bar →
      3 * V * (h - d / t) * s ≤ Real.log Z_Bh - Real.log Z_R →
      6 * V * d * r ≤ Real.log Z_mid - Real.log Z_0 →
      Real.log (D_mid / D_0) ≤
        -t * Real.log D_0 + 12 * V * (t * h * (U_bar - s / 2) + (s / 2 - r) * d)) ∧
    (6714 / 10000 : ℝ) <
      Real.log ((1 - Real.exp (-121 / 1000)) / (1 - Real.exp (-6 / 100))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d W S_star S_ext
    have h_id1 :
        (∑ r : Fin 6, ∑ k : Fin d, (S_ext r k) ^ 2) =
          4 * (∑ k : Fin d, (S_star k) ^ 2) + (∑ r : Fin 6, ∑ k : Fin d, (W r k) ^ 2) := by
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun r k => (W r k) ^ 2), Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      dsimp [S_ext, S_star]
      simp only [Fin.sum_univ_six]
      ring
    have h_id2 :
        (∑ r : Fin 6, ∑ k : Fin d, S_ext r k * W r k) =
          (∑ k : Fin d, (S_star k) ^ 2) - (∑ r : Fin 6, ∑ k : Fin d, (W r k) ^ 2) := by
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun r k => (W r k) ^ 2), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      dsimp [S_ext, S_star]
      simp only [Fin.sum_univ_six]
      ring
    refine ⟨h_id1, h_id2, ?_⟩
    intro h_unit
    have h_sum6 : (∑ r : Fin 6, ∑ k : Fin d, (W r k) ^ 2) = 6 := by
      simp only [h_unit, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    linarith
  · intro Z_0 Z_mid Z_R Z_Bh D_0 D_mid D_R t h d V U_bar s r
      hZ0 hZmid hZR _hZBh hD0 hDmid hDR hDR_le1 ht_pos _ht_le1 h_conv h_Bh h_ZR h_Zmid
    have h_lm : Real.log (Z_mid ^ 2 * D_mid) = 2 * Real.log Z_mid + Real.log D_mid := by
      rw [Real.log_mul (ne_of_gt (sq_pos_of_pos hZmid)) (ne_of_gt hDmid), Real.log_pow]
      push_cast; ring
    have h_l0 : Real.log (Z_0 ^ 2 * D_0) = 2 * Real.log Z_0 + Real.log D_0 := by
      rw [Real.log_mul (ne_of_gt (sq_pos_of_pos hZ0)) (ne_of_gt hD0), Real.log_pow]
      push_cast; ring
    have h_lR : Real.log (Z_R ^ 2 * D_R) ≤ 2 * Real.log Z_R := by
      rw [Real.log_mul (ne_of_gt (sq_pos_of_pos hZR)) (ne_of_gt hDR), Real.log_pow]
      push_cast
      have hlog_DR : Real.log D_R ≤ 0 := Real.log_nonpos (le_of_lt hDR) hDR_le1
      linarith
    have h_div : Real.log (D_mid / D_0) = Real.log D_mid - Real.log D_0 :=
      Real.log_div (ne_of_gt hDmid) (ne_of_gt hD0)
    have h_tZR : t * (3 * V * (h - d / t) * s) ≤ t * (Real.log Z_Bh - Real.log Z_R) :=
      mul_le_mul_of_nonneg_left h_ZR (le_of_lt ht_pos)
    have h_tZR_id : t * (3 * V * (h - d / t) * s) = 3 * V * t * h * s - 3 * V * d * s := by
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      field_simp [ht_ne]
    have h_tBh : t * (Real.log Z_Bh - Real.log Z_0) ≤ t * (6 * V * h * U_bar) :=
      mul_le_mul_of_nonneg_left h_Bh (le_of_lt ht_pos)
    have h_tlR : t * Real.log (Z_R ^ 2 * D_R) ≤ t * (2 * Real.log Z_R) :=
      mul_le_mul_of_nonneg_left h_lR (le_of_lt ht_pos)
    rw [h_lm, h_l0] at h_conv
    have h_expand :
        -t * Real.log D_0 + 12 * V * (t * h * (U_bar - s / 2) + (s / 2 - r) * d) =
          -t * Real.log D_0 + 12 * V * t * h * U_bar - 6 * V * t * h * s +
            6 * V * d * s - 12 * V * d * r := by ring
    have h_conv' :
        2 * Real.log Z_mid + Real.log D_mid ≤
          2 * Real.log Z_0 + Real.log D_0 - 2 * (t * Real.log Z_0) - t * Real.log D_0 +
            t * Real.log (Z_R ^ 2 * D_R) := by linarith
    have h_tBh' : t * Real.log Z_Bh - t * Real.log Z_0 ≤ 6 * V * t * h * U_bar := by
      linarith [show t * (Real.log Z_Bh - Real.log Z_0) = t * Real.log Z_Bh - t * Real.log Z_0 by ring,
        show t * (6 * V * h * U_bar) = 6 * V * t * h * U_bar by ring]
    have h_tZR' : 3 * V * t * h * s - 3 * V * d * s ≤ t * Real.log Z_Bh - t * Real.log Z_R := by
      linarith [show t * (Real.log Z_Bh - Real.log Z_R) = t * Real.log Z_Bh - t * Real.log Z_R by ring]
    have h_tlR' : t * Real.log (Z_R ^ 2 * D_R) ≤ 2 * (t * Real.log Z_R) := by
      linarith [show t * (2 * Real.log Z_R) = 2 * (t * Real.log Z_R) by ring]
    linarith
  · -- Zero-float proof of `6714 / 10000 < log((1 - exp(-121/1000)) / (1 - exp(-6/100)))`.
    have ha1 := exp_degree6_rational_sandwich (121 / 1000) (by norm_num) (by norm_num)
    have ha0 := exp_degree6_rational_sandwich (6 / 100) (by norm_num) (by norm_num)
    have hg := exp_degree6_rational_sandwich (6714 / 10000) (by norm_num) (by norm_num)
    have h1 : 1 - Real.exp (-121 / 1000 : ℝ) =
        (Real.exp (121 / 1000 : ℝ) - 1) / Real.exp (121 / 1000 : ℝ) := by
      rw [eq_div_iff (ne_of_gt (Real.exp_pos _)), sub_mul, one_mul, ← Real.exp_add]
      norm_num
    have h0 : 1 - Real.exp (-6 / 100 : ℝ) =
        (Real.exp (6 / 100 : ℝ) - 1) / Real.exp (6 / 100 : ℝ) := by
      rw [eq_div_iff (ne_of_gt (Real.exp_pos _)), sub_mul, one_mul, ← Real.exp_add]
      norm_num
    have he1_pos : 0 < Real.exp (121 / 1000 : ℝ) - 1 := by
      have : (1 : ℝ) < Real.exp (121 / 1000) := Real.one_lt_exp_iff.mpr (by norm_num)
      linarith
    have he0_pos : 0 < Real.exp (6 / 100 : ℝ) - 1 := by
      have : (1 : ℝ) < Real.exp (6 / 100) := Real.one_lt_exp_iff.mpr (by norm_num)
      linarith
    have h_poly :
        (expPoly6 (6714 / 10000) + (6714 / 10000 : ℝ) ^ 7 / 4320) *
          ((expPoly6 (6 / 100) + (6 / 100 : ℝ) ^ 7 / 4320 - 1) *
            (expPoly6 (121 / 1000) + (121 / 1000 : ℝ) ^ 7 / 4320)) <
        (expPoly6 (121 / 1000) - 1) * expPoly6 (6 / 100) := by
      unfold expPoly6
      norm_num
    have h_prod_lt :
        Real.exp (6714 / 10000 : ℝ) *
            ((Real.exp (6 / 100 : ℝ) - 1) * Real.exp (121 / 1000 : ℝ)) <
          (Real.exp (121 / 1000 : ℝ) - 1) * Real.exp (6 / 100 : ℝ) := by
      have h_inner :
          (Real.exp (6 / 100 : ℝ) - 1) * Real.exp (121 / 1000 : ℝ) ≤
            (expPoly6 (6 / 100) + (6 / 100 : ℝ) ^ 7 / 4320 - 1) *
              (expPoly6 (121 / 1000) + (121 / 1000 : ℝ) ^ 7 / 4320) :=
        mul_le_mul (by linarith [ha0.2]) ha1.2 (le_of_lt (Real.exp_pos _))
          (by linarith [ha0.2, he0_pos])
      have h_lhs :
          Real.exp (6714 / 10000 : ℝ) *
              ((Real.exp (6 / 100 : ℝ) - 1) * Real.exp (121 / 1000 : ℝ)) ≤
            (expPoly6 (6714 / 10000) + (6714 / 10000 : ℝ) ^ 7 / 4320) *
              ((expPoly6 (6 / 100) + (6 / 100 : ℝ) ^ 7 / 4320 - 1) *
                (expPoly6 (121 / 1000) + (121 / 1000 : ℝ) ^ 7 / 4320)) :=
        mul_le_mul hg.2 h_inner (by positivity)
          (le_trans (le_of_lt (Real.exp_pos _)) hg.2)
      have h_rhs :
          (expPoly6 (121 / 1000) - 1) * expPoly6 (6 / 100) ≤
            (Real.exp (121 / 1000 : ℝ) - 1) * Real.exp (6 / 100 : ℝ) :=
        mul_le_mul (by linarith [ha1.1]) ha0.1
          (by unfold expPoly6; norm_num) (le_of_lt he1_pos)
      linarith
    have h_quot :
        Real.exp (6714 / 10000 : ℝ) <
          (1 - Real.exp (-121 / 1000 : ℝ)) / (1 - Real.exp (-6 / 100 : ℝ)) := by
      have h_den_sub : 0 < 1 - Real.exp (-6 / 100 : ℝ) := by
        rw [h0]; exact div_pos he0_pos (Real.exp_pos _)
      rw [lt_div_iff₀ h_den_sub, h1, h0]
      have h_den : 0 < (Real.exp (6 / 100 : ℝ) - 1) * Real.exp (121 / 1000 : ℝ) :=
        mul_pos he0_pos (Real.exp_pos _)
      have h_mul_id :
          Real.exp (6714 / 10000 : ℝ) *
              ((Real.exp (6 / 100 : ℝ) - 1) / Real.exp (6 / 100 : ℝ)) =
            (Real.exp (6714 / 10000 : ℝ) * (Real.exp (6 / 100 : ℝ) - 1)) /
              Real.exp (6 / 100 : ℝ) := by ring
      rw [h_mul_id, div_lt_div_iff₀ (Real.exp_pos _) (Real.exp_pos _)]
      linarith [h_prod_lt]
    have hlog := Real.log_lt_log (Real.exp_pos _) h_quot
    rwa [Real.log_exp] at hlog

/-- Half-torus slice mutual-information Rényi-2 upper bound (`α_L ≤ 2 I_L`) and center-symmetry
sector-twist lower obstruction (`|q| ≤ 1/100 ⟹ α_L > 0.69`, `I_L > 0.345`):
1. For any finite configuration space `X` and nonnegative symmetric half-torus transfer kernel
   `A : X → X → ℝ` with `Z = ∑_{x,y} A(x,y)^2 > 0`, joint slice law `J(x,y) = A(x,y)^2 / Z`,
   marginal `ρ(x) = ∑_y J(x,y)`, mutual information `I_L = D_KL(J ‖ ρ ⊗ ρ)`, classical fidelity
   `ℱ = ∑_{x,y} √(J(x,y) ρ(x) ρ(y))`, top singular bound `lam0 ≥ 0`, `p0 = lam0^2 / Z`, and
   `exp(-α_L) ≥ p0^2`, one has `exp(-I_L / 2) ≤ ℱ ≤ √p0`, `exp(-I_L) ≤ p0`, and `α_L ≤ 2 I_L`.
2. Conversely, if a spectral probability vector `p` splits across a `ℤ₂` center involution
   `S : ι → Bool` with sector totals `(1 + q)/2` and `(1 - q)/2`, then `∑ p_i^2 ≤ (1 + q^2)/2`,
   and `|q| ≤ 1/100` forces `α_L > 69 / 100` (and `I_L > 69 / 200` whenever `α_L ≤ 2 I_L`). -/
public theorem slice_mutual_information_renyi_bound_and_center_blind_obstruction :
    (∀ {X : Type*} [Fintype X] [DecidableEq X]
      (A : X → X → ℝ) (lam0 α_L : ℝ),
      (∀ x y, 0 ≤ A x y) →
      (∀ x y, A x y = A y x) →
      0 < (∑ x : X, ∑ y : X, (A x y) ^ 2) →
      0 ≤ lam0 →
      (∀ v : X → ℝ, (∑ x : X, ∑ y : X, v x * A x y * v y) ≤ lam0 * (∑ x : X, (v x) ^ 2)) →
      let Z := ∑ x : X, ∑ y : X, (A x y) ^ 2
      let J : X → X → ℝ := fun x y => (A x y) ^ 2 / Z
      let ρ : X → ℝ := fun x => ∑ y : X, J x y
      let I_L := ∑ x : X, ∑ y : X, J x y * Real.log (J x y / (ρ x * ρ y))
      let ℱ := ∑ x : X, ∑ y : X, Real.sqrt (J x y * (ρ x * ρ y))
      let p0 := lam0 ^ 2 / Z
      p0 ^ 2 ≤ Real.exp (-α_L) →
      Real.exp (-I_L / 2) ≤ ℱ ∧ ℱ ≤ Real.sqrt p0 ∧ Real.exp (-I_L) ≤ p0 ∧ α_L ≤ 2 * I_L) ∧
    (∀ {ι : Type*} [Fintype ι] (p : ι → ℝ) (S : ι → Bool) (q α_L : ℝ),
      (∀ i, 0 ≤ p i) →
      (∑ i ∈ Finset.univ.filter (fun i => S i = true), p i) = (1 + q) / 2 →
      (∑ i ∈ Finset.univ.filter (fun i => S i = false), p i) = (1 - q) / 2 →
      Real.exp (-α_L) = (∑ i, (p i) ^ 2) →
      (∑ i, (p i) ^ 2) ≤ (1 + q ^ 2) / 2 ∧
        (|q| ≤ 1 / 100 → (69 / 100 : ℝ) < α_L)) := by
  refine ⟨?_, ?_⟩
  · intro X _ _ A lam0 α_L hA_nn hA_sym hZ_pos hlam0 hA_op Z J ρ I_L ℱ p0 hP_ge
    have hJ_nn : ∀ x y, 0 ≤ J x y := fun x y => div_nonneg (sq_nonneg _) (le_of_lt hZ_pos)
    have hJ_sym : ∀ x y, J x y = J y x := fun x y => by dsimp [J]; rw [hA_sym x y]
    have hJ_sum : (∑ x : X, ∑ y : X, J x y) = 1 := by
      dsimp [J, Z]
      simp only [← Finset.sum_div]
      exact div_self (ne_of_gt hZ_pos)
    have hρ_nn : ∀ x, 0 ≤ ρ x := fun x => Finset.sum_nonneg (fun y _ => hJ_nn x y)
    have hρ_sum : (∑ x : X, ρ x) = 1 := hJ_sum
    have hρ_ge : ∀ x y, J x y ≤ ρ x ∧ J x y ≤ ρ y := by
      intro x y
      refine ⟨Finset.single_le_sum (fun y' _ => hJ_nn x y') (Finset.mem_univ y), ?_⟩
      rw [hJ_sym x y]
      exact Finset.single_le_sum (fun x' _ => hJ_nn y x') (Finset.mem_univ x)
    -- Strictly positive fidelity `0 < ℱ`:
    have hℱ_pos : 0 < ℱ := by
      by_contra h_not
      have hℱ_nn : 0 ≤ ℱ :=
        Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => Real.sqrt_nonneg _))
      have hℱ_zero : ℱ = 0 := le_antisymm (not_lt.mp h_not) hℱ_nn
      have hall_zero : ∀ x y : X, J x y = 0 := by
        intro x y
        by_contra hne
        have hJ_gt : 0 < J x y := lt_of_le_of_ne (hJ_nn x y) (Ne.symm hne)
        have hρx_gt : 0 < ρ x := lt_of_lt_of_le hJ_gt (hρ_ge x y).1
        have hρy_gt : 0 < ρ y := lt_of_lt_of_le hJ_gt (hρ_ge x y).2
        have h_term_pos : 0 < Real.sqrt (J x y * (ρ x * ρ y)) :=
          Real.sqrt_pos.mpr (by positivity)
        have h_row_le : Real.sqrt (J x y * (ρ x * ρ y)) ≤ ∑ y' : X, Real.sqrt (J x y' * (ρ x * ρ y')) :=
          Finset.single_le_sum (f := fun y' => Real.sqrt (J x y' * (ρ x * ρ y')))
            (fun y' _ => Real.sqrt_nonneg _) (Finset.mem_univ y)
        have h_tot_le : (∑ y' : X, Real.sqrt (J x y' * (ρ x * ρ y'))) ≤ ℱ :=
          Finset.single_le_sum
            (f := fun x' => ∑ y' : X, Real.sqrt (J x' y' * (ρ x' * ρ y')))
            (fun x' _ => Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
            (Finset.mem_univ x)
        linarith
      have : (∑ x : X, ∑ y : X, J x y) = 0 := by simp [hall_zero]
      linarith
    -- Concavity of `log` (`log u ≤ u - 1` on `u = √(ρ x ρ y / J x y) / ℱ` for `J x y > 0`):
    have h_jensen_term : ∀ x y : X,
        -(1 / 2 : ℝ) * (J x y * Real.log (J x y / (ρ x * ρ y))) - J x y * Real.log ℱ ≤
          Real.sqrt (J x y * (ρ x * ρ y)) / ℱ - J x y := by
      intro x y
      by_cases hJ0 : J x y = 0
      · simp [hJ0]
      · have hJ_gt : 0 < J x y := lt_of_le_of_ne (hJ_nn x y) (Ne.symm hJ0)
        have hρx_gt : 0 < ρ x := lt_of_lt_of_le hJ_gt (hρ_ge x y).1
        have hρy_gt : 0 < ρ y := lt_of_lt_of_le hJ_gt (hρ_ge x y).2
        let u := Real.sqrt ((ρ x * ρ y) / J x y) / ℱ
        have hu_pos : 0 < u := by
          dsimp [u]; exact div_pos (Real.sqrt_pos.mpr (by positivity)) hℱ_pos
        have h_log_le : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
        have h_mul := mul_le_mul_of_nonneg_left h_log_le (le_of_lt hJ_gt)
        have h_ju : J x y * (u - 1) = Real.sqrt (J x y * (ρ x * ρ y)) / ℱ - J x y := by
          have h_sq_id : J x y * Real.sqrt ((ρ x * ρ y) / J x y) = Real.sqrt (J x y * (ρ x * ρ y)) := by
            conv_lhs => arg 1; rw [← Real.sqrt_sq (le_of_lt hJ_gt)]
            rw [← Real.sqrt_mul (sq_nonneg _)]
            congr 1
            field_simp [ne_of_gt hJ_gt]
          calc
            J x y * (u - 1) = (J x y * Real.sqrt ((ρ x * ρ y) / J x y)) / ℱ - J x y := by
              dsimp [u]; ring
            _ = Real.sqrt (J x y * (ρ x * ρ y)) / ℱ - J x y := by rw [h_sq_id]
        have h_logu :
            J x y * Real.log u =
              -(1 / 2 : ℝ) * (J x y * Real.log (J x y / (ρ x * ρ y))) - J x y * Real.log ℱ := by
          dsimp [u]
          have h_sqrt_pos : 0 < Real.sqrt ((ρ x * ρ y) / J x y) :=
            Real.sqrt_pos.mpr (by positivity)
          rw [Real.log_div (ne_of_gt h_sqrt_pos) (ne_of_gt hℱ_pos),
              Real.log_sqrt (by positivity),
              Real.log_div (by positivity) (ne_of_gt hJ_gt),
              Real.log_div (ne_of_gt hJ_gt) (by positivity)]
          ring
        linarith
    have h_sum_ineq :
        (∑ x : X, ∑ y : X, (-(1 / 2 : ℝ) * (J x y * Real.log (J x y / (ρ x * ρ y))) -
          J x y * Real.log ℱ)) ≤
        (∑ x : X, ∑ y : X, (Real.sqrt (J x y * (ρ x * ρ y)) / ℱ - J x y)) :=
      Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => h_jensen_term x y))
    have h_lhs_id :
        (∑ x : X, ∑ y : X, (-(1 / 2 : ℝ) * (J x y * Real.log (J x y / (ρ x * ρ y))) -
          J x y * Real.log ℱ)) = -I_L / 2 - Real.log ℱ := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hJ_sum]
      dsimp [I_L]; ring
    have h_rhs_id :
        (∑ x : X, ∑ y : X, (Real.sqrt (J x y * (ρ x * ρ y)) / ℱ - J x y)) = 0 := by
      simp only [Finset.sum_sub_distrib, ← Finset.sum_div, hJ_sum]
      change ℱ / ℱ - 1 = 0
      rw [div_self (ne_of_gt hℱ_pos), sub_self]
    have h_logℱ : -I_L / 2 ≤ Real.log ℱ := by linarith
    have h_exp_le_ℱ : Real.exp (-I_L / 2) ≤ ℱ := by
      have := Real.exp_le_exp.mpr h_logℱ
      rwa [Real.exp_log hℱ_pos] at this
    -- Upper bound `ℱ ≤ √p0` via `v x = √(ρ x)`:
    let v : X → ℝ := fun x => Real.sqrt (ρ x)
    have hv_norm : (∑ x : X, (v x) ^ 2) = 1 := by
      dsimp [v]
      simp only [Real.sq_sqrt (hρ_nn _)]
      exact hρ_sum
    have hℱ_eq_quad : ℱ = (∑ x : X, ∑ y : X, v x * A x y * v y) / Real.sqrt Z := by
      dsimp [ℱ, J, v]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [div_mul_eq_mul_div, Real.sqrt_div (by positivity),
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hA_nn x y),
          Real.sqrt_mul (hρ_nn x)]
      ring
    have hℱ_le_p0 : ℱ ≤ Real.sqrt p0 := by
      rw [hℱ_eq_quad]
      have h_op := hA_op v
      rw [hv_norm, mul_one] at h_op
      have h_sqrt_p0 : Real.sqrt p0 = lam0 / Real.sqrt Z := by
        dsimp [p0]
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hlam0]
      rw [h_sqrt_p0]
      exact div_le_div_of_nonneg_right h_op (Real.sqrt_nonneg Z)
    have hp0_ge : Real.exp (-I_L) ≤ p0 := by
      have h1 : Real.exp (-I_L / 2) ≤ Real.sqrt p0 := le_trans h_exp_le_ℱ hℱ_le_p0
      have hsq := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 2
      have hp0_nn : 0 ≤ p0 := div_nonneg (sq_nonneg _) (le_of_lt hZ_pos)
      rw [Real.sq_sqrt hp0_nn, ← Real.exp_nat_mul] at hsq
      have : (2 : ℕ) * (-I_L / 2) = -I_L := by push_cast; ring
      rwa [this] at hsq
    have hα_le : α_L ≤ 2 * I_L := by
      have hsq := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hp0_ge 2
      rw [← Real.exp_nat_mul] at hsq
      have : (2 : ℕ) * (-I_L) = -(2 * I_L) := by push_cast; ring
      rw [this] at hsq
      have h_exp : Real.exp (-(2 * I_L)) ≤ Real.exp (-α_L) := le_trans hsq hP_ge
      have h_lt := Real.exp_le_exp.mp h_exp
      linarith
    exact ⟨h_exp_le_ℱ, hℱ_le_p0, hp0_ge, hα_le⟩
  · intro ι _ p S q α_L hp_nn hS_true hS_false hP_eq
    let St := Finset.univ.filter (fun i : ι => S i = true)
    let Sf := Finset.univ.filter (fun i : ι => S i = false)
    have h_sq_le_sum_sq : ∀ s : Finset ι, (∑ i ∈ s, (p i) ^ 2) ≤ (∑ i ∈ s, p i) ^ 2 := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have h_sum_nn : 0 ≤ ∑ i ∈ s, p i := Finset.sum_nonneg (fun i _ => hp_nn i)
        have h_pa_nn : 0 ≤ p a := hp_nn a
        nlinarith
    have h_part :
        (∑ i : ι, (p i) ^ 2) = (∑ i ∈ St, (p i) ^ 2) + (∑ i ∈ Sf, (p i) ^ 2) := by
      classical
      have h_disj : Disjoint St Sf := by
        rw [Finset.disjoint_filter]
        intro i _ ht hf; rw [ht] at hf; exact Bool.noConfusion hf
      have h_union : St ∪ Sf = Finset.univ := by
        ext i; simp only [St, Sf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        cases S i <;> simp
      rw [← h_union, Finset.sum_union h_disj]
    have h_p_bound : (∑ i : ι, (p i) ^ 2) ≤ (1 + q ^ 2) / 2 := by
      have ht := h_sq_le_sum_sq St
      have hf := h_sq_le_sum_sq Sf
      change (∑ i ∈ St, p i) = (1 + q) / 2 at hS_true
      change (∑ i ∈ Sf, p i) = (1 - q) / 2 at hS_false
      rw [hS_true] at ht
      rw [hS_false] at hf
      linarith
    refine ⟨h_p_bound, ?_⟩
    intro hq_abs
    have hq2 : q ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by
      have h := abs_le.mp hq_abs
      nlinarith
    have h_sum_hi : (∑ i : ι, (p i) ^ 2) ≤ 10001 / 20000 := by linarith
    have h_exp69 := (exp_degree6_rational_sandwich (69 / 100) (by norm_num) (by norm_num)).2
    have h_poly :
        (10001 / 20000 : ℝ) * (expPoly6 (69 / 100) + (69 / 100 : ℝ) ^ 7 / 4320) < 1 := by
      unfold expPoly6; norm_num
    have h_prod : Real.exp (-α_L) * Real.exp (69 / 100 : ℝ) < 1 := by
      rw [hP_eq]
      have h_sum_nn : 0 ≤ ∑ i : ι, (p i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have h_le : (∑ i : ι, (p i) ^ 2) * Real.exp (69 / 100 : ℝ) ≤
          (10001 / 20000 : ℝ) * (expPoly6 (69 / 100) + (69 / 100 : ℝ) ^ 7 / 4320) :=
        mul_le_mul h_sum_hi h_exp69 (le_of_lt (Real.exp_pos _)) (by norm_num)
      linarith
    rw [← Real.exp_add] at h_prod
    have h_lt0 : -α_L + (69 / 100 : ℝ) < 0 := Real.exp_lt_one_iff.mp h_prod
    linarith

/-! ## Section 2: Exact 4D Orthogonal-Seam `T`-Uniform Factorization, Pointwise `m_*⁻⁴` Obstruction vs. Integrated `m_*⁻²`, & Dyadic Series -/

/-- Periodic distance from `0` on `ZMod n` (`min(u, n - u)`). -/
public def torusNorm (n : ℕ) [NeZero n] (u : ZMod n) : ℕ :=
  min u.val (n - u.val)

/-- Periodic Lee/torus metric `d_n(u, v) = min(|u - v|, n - |u - v|)` on `ZMod n`. -/
public def torusDist (n : ℕ) [NeZero n] (u v : ZMod n) : ℕ :=
  torusNorm n (u - v)

/-- 1D periodic exponential sum `g_n(m) = ∑_{u ∈ ℤ/nℤ} exp(-m d_n(u, 0))`. -/
public noncomputable def torusGeomSum (n : ℕ) [NeZero n] (m : ℝ) : ℝ :=
  ∑ u : ZMod n, Real.exp (-m * (torusNorm n u : ℝ))

/-- Period-independent geometric upper envelope `q(m) = coth(m / 2) = (1 + e^{-m}) / (1 - e^{-m})`. -/
public noncomputable def cothHalf (m : ℝ) : ℝ :=
  (1 + Real.exp (-m)) / (1 - Real.exp (-m))

/-- 4D periodic Manhattan/Lee distance on `ZMod L × ZMod M₂ × ZMod M₃ × ZMod T`. -/
public def torusDist4D (L M₂ M₃ T : ℕ) [NeZero L] [NeZero M₂] [NeZero M₃] [NeZero T]
    (x y : ZMod L × ZMod M₂ × ZMod M₃ × ZMod T) : ℕ :=
  torusDist L x.1 y.1 + torusDist M₂ x.2.1 y.2.1 +
    torusDist M₃ x.2.2.1 y.2.2.1 + torusDist T x.2.2.2 y.2.2.2

/-- Symmetry, translation invariance, and period-independent `coth(m / 2)` bound for 1D periodic sums:
1. `torusNorm n (-u) = torusNorm n u`, `torusDist n u v = torusDist n v u`, and
   `∑_{u ∈ ZMod n} f(d_n(u, v)) = ∑_{w ∈ ZMod n} f(d_n(w, 0))` for every `v`.
2. For all `n ≥ 1` (`[NeZero n]`) and `m > 0`, `0 < torusGeomSum n m` and `torusGeomSum n m < cothHalf m`.
3. For `0 < m ≤ 1`, `cothHalf m ≤ 1 + 2 / m ≤ 3 / m`. -/
public theorem torus_periodic_sum_coth_bound (n : ℕ) [NeZero n] :
    (∀ u : ZMod n, torusNorm n (-u) = torusNorm n u) ∧
      (∀ u v : ZMod n, torusDist n u v = torusDist n v u) ∧
      (∀ (f : ℕ → ℝ) (v : ZMod n),
        (∑ u : ZMod n, f (torusDist n u v)) = ∑ w : ZMod n, f (torusNorm n w)) ∧
      (∀ m : ℝ, 0 < m → 0 < torusGeomSum n m ∧ torusGeomSum n m < cothHalf m) ∧
      (∀ m : ℝ, 0 < m → m ≤ 1 → cothHalf m ≤ 1 + 2 / m ∧ 1 + 2 / m ≤ 3 / m) := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have h_neg_norm : ∀ u : ZMod n, torusNorm n (-u) = torusNorm n u := by
    intro u
    unfold torusNorm
    rw [ZMod.neg_val]
    split_ifs with h0
    · subst h0; simp
    · have hlt : u.val < n := ZMod.val_lt u
      have h_sub : n - (n - u.val) = u.val := Nat.sub_sub_self (le_of_lt hlt)
      rw [h_sub, min_comm]
  have h_sym : ∀ u v : ZMod n, torusDist n u v = torusDist n v u := by
    intro u v
    unfold torusDist
    have : v - u = -(u - v) := by ring
    rw [this, h_neg_norm]
  have h_trans : ∀ (f : ℕ → ℝ) (v : ZMod n),
      (∑ u : ZMod n, f (torusDist n u v)) = ∑ w : ZMod n, f (torusNorm n w) := by
    intro f v
    unfold torusDist
    exact Equiv.sum_comp (Equiv.subRight v) (fun w => f (torusNorm n w))
  refine ⟨h_neg_norm, h_sym, h_trans, ?_, ?_⟩
  · intro m hm
    have hg_pos : 0 < torusGeomSum n m := by
      unfold torusGeomSum
      refine Finset.sum_pos (fun u _ => Real.exp_pos _) ?_
      exact ⟨0, Finset.mem_univ 0⟩
    refine ⟨hg_pos, ?_⟩
    let r : ℝ := Real.exp (-m)
    have hr_pos : 0 < r := Real.exp_pos (-m)
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1mr_pos : 0 < 1 - r := by linarith
    -- Rewrite `torusGeomSum n m` as `∑ k ∈ Finset.range n, r ^ min k (n - k)`:
    have h_to_range :
        torusGeomSum n m = ∑ k ∈ Finset.range n, r ^ (min k (n - k)) := by
      unfold torusGeomSum
      refine Finset.sum_bij (fun (u : ZMod n) _ => u.val) ?_ ?_ ?_ ?_
      · intro u _; exact Finset.mem_range.mpr (ZMod.val_lt u)
      · intro u₁ _ u₂ _ h_eq
        have := congrArg (fun k : ℕ => (k : ZMod n)) h_eq
        simpa [ZMod.natCast_zmod_val] using this
      · intro k hk
        refine ⟨(k : ZMod n), Finset.mem_univ _, ?_⟩
        exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
      · intro u _
        dsimp [r, torusNorm]
        rw [← Real.exp_nat_mul]
        congr 1
        ring
    rw [h_to_range]
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn_pos).symm
    have h_split0 :
        (∑ k ∈ Finset.range n, r ^ min k (n - k)) =
          (∑ j ∈ Finset.range (n - 1), r ^ min (j + 1) (n - (j + 1))) + 1 := by
      conv_lhs => arg 1; rw [hn_eq]
      rw [Finset.sum_range_succ']
      simp
    rw [h_split0]
    -- Bound each `j ∈ range (n - 1)` by `r ^ (j + 1) + r ^ (n - (j + 1))`:
    have h_term_le : ∀ j ∈ Finset.range (n - 1),
        r ^ min (j + 1) (n - (j + 1)) ≤ r ^ (j + 1) + r ^ (n - (j + 1)) := by
      intro j _
      rcases min_cases (j + 1) (n - (j + 1)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin]
        have : 0 ≤ r ^ (n - (j + 1)) := by positivity
        linarith
      · rw [hmin]
        have : 0 ≤ r ^ (j + 1) := by positivity
        linarith
    have h_sum_le :
        (∑ j ∈ Finset.range (n - 1), r ^ min (j + 1) (n - (j + 1))) ≤
          (∑ j ∈ Finset.range (n - 1), r ^ (j + 1)) +
            (∑ j ∈ Finset.range (n - 1), r ^ (n - (j + 1))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum h_term_le
    -- Reflect `∑_{j < n - 1} r ^ (n - (j + 1)) = ∑_{j < n - 1} r ^ (j + 1)`:
    have h_refl :
        (∑ j ∈ Finset.range (n - 1), r ^ (n - (j + 1))) =
          ∑ j ∈ Finset.range (n - 1), r ^ (j + 1) := by
      have href := Finset.sum_range_reflect (fun k => r ^ (k + 1)) (n - 1)
      rw [← href]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj_lt : j < n - 1 := Finset.mem_range.mp hj
      congr 1
      omega
    -- Geometric sum identity `(1 - r) * ∑_{j < M} r^j = 1 - r^M`:
    have h_geom : ∀ M : ℕ, (1 - r) * (∑ j ∈ Finset.range M, r ^ j) = 1 - r ^ M := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
    have h_shift :
        (∑ j ∈ Finset.range (n - 1), r ^ (j + 1)) =
          r * (∑ j ∈ Finset.range (n - 1), r ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    have h_geom_lt : (∑ j ∈ Finset.range (n - 1), r ^ j) < 1 / (1 - r) := by
      rw [lt_div_iff₀' h1mr_pos, h_geom (n - 1)]
      have : 0 < r ^ (n - 1) := pow_pos hr_pos _
      linarith
    have h_coth_id : cothHalf m = 1 + 2 * r * (1 / (1 - r)) := by
      unfold cothHalf
      change (1 + r) / (1 - r) = 1 + 2 * r * (1 / (1 - r))
      field_simp [ne_of_gt h1mr_pos]
      ring
    rw [h_coth_id]
    nlinarith
  · intro m hm0 hm1
    have hr_lt1 : Real.exp (-m) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h1mr : 0 < 1 - Real.exp (-m) := by linarith
    have hexp_ge : 1 + m ≤ Real.exp m := by
      have := Real.add_one_le_exp m; linarith
    have h_prod : Real.exp (-m) * (1 + m) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left hexp_ge (le_of_lt (Real.exp_pos (-m)))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      exact hmul
    have h_first : cothHalf m ≤ 1 + 2 / m := by
      unfold cothHalf
      rw [div_le_iff₀ h1mr]
      have h_rhs : (1 + 2 / m) * (1 - Real.exp (-m)) =
          (m + 2 - (m + 2) * Real.exp (-m)) / m := by
        field_simp [ne_of_gt hm0]
      rw [h_rhs, le_div_iff₀ hm0]
      nlinarith
    have h_second : 1 + 2 / m ≤ 3 / m := by
      rw [le_div_iff₀ hm0]
      have : (1 + 2 / m) * m = m + 2 := by field_simp [ne_of_gt hm0]
      linarith
    exact ⟨h_first, h_second⟩

private lemma sum6_factor {α₁ α₂ α₃ α₄ : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype α₄]
    (f₁ : α₁ → ℝ) (f₄ : α₄ → ℝ) (f₂ : α₂ → α₂ → ℝ) (f₃ : α₃ → α₃ → ℝ) :
    (∑ x₂ : α₂, ∑ x₃ : α₃, ∑ x₄ : α₄, ∑ y₁ : α₁, ∑ y₂ : α₂, ∑ y₃ : α₃,
      f₁ y₁ * f₄ x₄ * f₂ x₂ y₂ * f₃ x₃ y₃) =
    (∑ y₁ : α₁, f₁ y₁) * (∑ x₄ : α₄, f₄ x₄) *
      (∑ x₂ : α₂, ∑ y₂ : α₂, f₂ x₂ y₂) * (∑ x₃ : α₃, ∑ y₃ : α₃, f₃ x₃ y₃) := by
  have step_y : ∀ (x₂ : α₂) (x₃ : α₃) (x₄ : α₄),
      (∑ y₁ : α₁, ∑ y₂ : α₂, ∑ y₃ : α₃, f₁ y₁ * f₄ x₄ * f₂ x₂ y₂ * f₃ x₃ y₃) =
        (∑ y₁ : α₁, f₁ y₁) * f₄ x₄ * (∑ y₂ : α₂, f₂ x₂ y₂) * (∑ y₃ : α₃, f₃ x₃ y₃) := by
    intro x₂ x₃ x₄
    have s3 : ∀ (y₁ : α₁) (y₂ : α₂),
        (∑ y₃ : α₃, f₁ y₁ * f₄ x₄ * f₂ x₂ y₂ * f₃ x₃ y₃) =
          (f₁ y₁ * f₄ x₄ * f₂ x₂ y₂) * (∑ y₃ : α₃, f₃ x₃ y₃) :=
      fun _ _ => (Finset.mul_sum _ _ _).symm
    simp_rw [s3]
    have s2 : ∀ (y₁ : α₁),
        (∑ y₂ : α₂, (f₁ y₁ * f₄ x₄ * f₂ x₂ y₂) * (∑ y₃ : α₃, f₃ x₃ y₃)) =
          f₁ y₁ * (f₄ x₄ * (∑ y₂ : α₂, f₂ x₂ y₂) * (∑ y₃ : α₃, f₃ x₃ y₃)) := by
      intro y₁; rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    simp_rw [s2, ← Finset.sum_mul]
    ring
  simp_rw [step_y]
  have step_x4 : ∀ (x₂ : α₂) (x₃ : α₃),
      (∑ x₄ : α₄, (∑ y₁ : α₁, f₁ y₁) * f₄ x₄ * (∑ y₂ : α₂, f₂ x₂ y₂) * (∑ y₃ : α₃, f₃ x₃ y₃)) =
        ((∑ y₁ : α₁, f₁ y₁) * (∑ x₄ : α₄, f₄ x₄) * (∑ y₂ : α₂, f₂ x₂ y₂)) *
          (∑ y₃ : α₃, f₃ x₃ y₃) := by
    intro x₂ x₃
    have h_re : ∀ x₄ : α₄,
        (∑ y₁ : α₁, f₁ y₁) * f₄ x₄ * (∑ y₂ : α₂, f₂ x₂ y₂) * (∑ y₃ : α₃, f₃ x₃ y₃) =
          ((∑ y₁ : α₁, f₁ y₁) * (∑ y₂ : α₂, f₂ x₂ y₂) * (∑ y₃ : α₃, f₃ x₃ y₃)) * f₄ x₄ :=
      fun _ => by ring
    simp_rw [h_re, ← Finset.mul_sum]
    ring
  simp_rw [step_x4, ← Finset.mul_sum]
  have step_x2 : ∀ x₂ : α₂,
      ((∑ y₁ : α₁, f₁ y₁) * (∑ x₄ : α₄, f₄ x₄) * (∑ y₂ : α₂, f₂ x₂ y₂)) *
        (∑ x₃ : α₃, ∑ y₃ : α₃, f₃ x₃ y₃) =
      ((∑ y₁ : α₁, f₁ y₁) * (∑ x₄ : α₄, f₄ x₄) * (∑ x₃ : α₃, ∑ y₃ : α₃, f₃ x₃ y₃)) *
        (∑ y₂ : α₂, f₂ x₂ y₂) := fun _ => by ring
  simp_rw [step_x2, ← Finset.mul_sum]
  ring

private lemma sum8_factor {α₁ α₂ α₃ α₄ : Type*} [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype α₄]
    (g₁ : α₁ → α₁ → ℝ) (g₂ : α₂ → α₂ → ℝ) (g₃ : α₃ → α₃ → ℝ) (g₄ : α₄ → α₄ → ℝ) :
    (∑ x₁ : α₁, ∑ x₂ : α₂, ∑ x₃ : α₃, ∑ x₄ : α₄,
      ∑ y₁ : α₁, ∑ y₂ : α₂, ∑ y₃ : α₃, ∑ y₄ : α₄,
        g₁ x₁ y₁ * g₂ x₂ y₂ * g₃ x₃ y₃ * g₄ x₄ y₄) =
    (∑ x₁ : α₁, ∑ y₁ : α₁, g₁ x₁ y₁) * (∑ x₂ : α₂, ∑ y₂ : α₂, g₂ x₂ y₂) *
      (∑ x₃ : α₃, ∑ y₃ : α₃, g₃ x₃ y₃) * (∑ x₄ : α₄, ∑ y₄ : α₄, g₄ x₄ y₄) := by
  have step_y : ∀ (x₁ : α₁) (x₂ : α₂) (x₃ : α₃) (x₄ : α₄),
      (∑ y₁ : α₁, ∑ y₂ : α₂, ∑ y₃ : α₃, ∑ y₄ : α₄,
        g₁ x₁ y₁ * g₂ x₂ y₂ * g₃ x₃ y₃ * g₄ x₄ y₄) =
      ((∑ y₁ : α₁, g₁ x₁ y₁) * (∑ y₂ : α₂, g₂ x₂ y₂) * (∑ y₃ : α₃, g₃ x₃ y₃)) *
        (∑ y₄ : α₄, g₄ x₄ y₄) := by
    intro x₁ x₂ x₃ x₄
    have s4 : ∀ (y₁ : α₁) (y₂ : α₂) (y₃ : α₃),
        (∑ y₄ : α₄, g₁ x₁ y₁ * g₂ x₂ y₂ * g₃ x₃ y₃ * g₄ x₄ y₄) =
          (g₁ x₁ y₁ * g₂ x₂ y₂ * g₃ x₃ y₃) * (∑ y₄ : α₄, g₄ x₄ y₄) :=
      fun _ _ _ => (Finset.mul_sum _ _ _).symm
    simp_rw [s4]
    have s3 : ∀ (y₁ : α₁) (y₂ : α₂),
        (∑ y₃ : α₃, (g₁ x₁ y₁ * g₂ x₂ y₂ * g₃ x₃ y₃) * (∑ y₄ : α₄, g₄ x₄ y₄)) =
          (g₁ x₁ y₁ * g₂ x₂ y₂) * ((∑ y₃ : α₃, g₃ x₃ y₃) * (∑ y₄ : α₄, g₄ x₄ y₄)) := by
      intro y₁ y₂; rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    simp_rw [s3]
    have s2 : ∀ (y₁ : α₁),
        (∑ y₂ : α₂, (g₁ x₁ y₁ * g₂ x₂ y₂) * ((∑ y₃ : α₃, g₃ x₃ y₃) * (∑ y₄ : α₄, g₄ x₄ y₄))) =
          g₁ x₁ y₁ * ((∑ y₂ : α₂, g₂ x₂ y₂) * (∑ y₃ : α₃, g₃ x₃ y₃) * (∑ y₄ : α₄, g₄ x₄ y₄)) := by
      intro y₁; rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    simp_rw [s2, ← Finset.sum_mul]
    ring
  simp_rw [step_y, ← Finset.mul_sum]
  have step_x3 : ∀ (x₁ : α₁) (x₂ : α₂),
      (∑ x₃ : α₃, ((∑ y₁ : α₁, g₁ x₁ y₁) * (∑ y₂ : α₂, g₂ x₂ y₂) * (∑ y₃ : α₃, g₃ x₃ y₃)) *
        (∑ x₄ : α₄, ∑ y₄ : α₄, g₄ x₄ y₄)) =
      ((∑ y₁ : α₁, g₁ x₁ y₁) * (∑ x₃ : α₃, ∑ y₃ : α₃, g₃ x₃ y₃) *
        (∑ x₄ : α₄, ∑ y₄ : α₄, g₄ x₄ y₄)) * (∑ y₂ : α₂, g₂ x₂ y₂) := by
    intro x₁ x₂; rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
  simp_rw [step_x3, ← Finset.mul_sum]
  have step_x1 : ∀ x₁ : α₁,
      ((∑ y₁ : α₁, g₁ x₁ y₁) * (∑ x₃ : α₃, ∑ y₃ : α₃, g₃ x₃ y₃) *
        (∑ x₄ : α₄, ∑ y₄ : α₄, g₄ x₄ y₄)) * (∑ x₂ : α₂, ∑ y₂ : α₂, g₂ x₂ y₂) =
      (∑ y₁ : α₁, g₁ x₁ y₁) * ((∑ x₂ : α₂, ∑ y₂ : α₂, g₂ x₂ y₂) *
        (∑ x₃ : α₃, ∑ y₃ : α₃, g₃ x₃ y₃) * (∑ x₄ : α₄, ∑ y₄ : α₄, g₄ x₄ y₄)) :=
    fun _ => by ring
  simp_rw [step_x1, ← Finset.sum_mul]
  ring

/-- Exact 4D orthogonal-seam lattice factorization (`Lemma 3.1`) and exponentially thickened
seam `T`-uniform surface bound (`Lemma 3.2`):
on `𝕋_L × 𝕋_{M₂} × 𝕋_{M₃} × 𝕋_T`,
1. Summing `exp(-m d(x, y))` over `x = (0, x₂, x₃, x₄) ∈ F₁` and `y = (y₁, y₂, y₃, 0) ∈ F₄`
   yields `M₂ M₃ g_L(m) g_T(m) g_{M₂}(m) g_{M₃}(m)`, strictly bounded for `m > 0` by
   `M₂ M₃ coth(m / 2)^4` (and by `81 M₂ M₃ / m^4` for `0 < m ≤ 1`).
2. Summing `exp(-a d₁(x₁, 0) - a d₄(y₄, 0) - m d(x, y))` over all `x, y` in the 4-torus yields
   `M₂ M₃ g_L(a) g_T(a) g_L(m) g_T(m) g_{M₂}(m) g_{M₃}(m) ≤ M₂ M₃ coth(a / 2)^2 coth(m / 2)^4`
   uniformly in both `L` and `T`. -/
public theorem orthogonal_seam_exact_factorization_and_thickened_bound
    (L M₂ M₃ T : ℕ) [NeZero L] [NeZero M₂] [NeZero M₃] [NeZero T] :
    (∀ m : ℝ,
      (∑ x₂ : ZMod M₂, ∑ x₃ : ZMod M₃, ∑ x₄ : ZMod T,
        ∑ y₁ : ZMod L, ∑ y₂ : ZMod M₂, ∑ y₃ : ZMod M₃,
          Real.exp (-m * (torusDist4D L M₂ M₃ T (0, x₂, x₃, x₄) (y₁, y₂, y₃, 0) : ℝ))) =
        (M₂ : ℝ) * (M₃ : ℝ) *
          torusGeomSum L m * torusGeomSum T m * torusGeomSum M₂ m * torusGeomSum M₃ m) ∧
    (∀ m : ℝ, 0 < m →
      (∑ x₂ : ZMod M₂, ∑ x₃ : ZMod M₃, ∑ x₄ : ZMod T,
        ∑ y₁ : ZMod L, ∑ y₂ : ZMod M₂, ∑ y₃ : ZMod M₃,
          Real.exp (-m * (torusDist4D L M₂ M₃ T (0, x₂, x₃, x₄) (y₁, y₂, y₃, 0) : ℝ))) ≤
        (M₂ : ℝ) * (M₃ : ℝ) * (cothHalf m) ^ 4) ∧
    (∀ a m : ℝ, 0 < a → 0 < m →
      (∑ x : ZMod L × ZMod M₂ × ZMod M₃ × ZMod T,
        ∑ y : ZMod L × ZMod M₂ × ZMod M₃ × ZMod T,
          Real.exp (-a * (torusNorm L x.1 : ℝ) - a * (torusNorm T y.2.2.2 : ℝ) -
            m * (torusDist4D L M₂ M₃ T x y : ℝ))) ≤
        (M₂ : ℝ) * (M₃ : ℝ) * (cothHalf a) ^ 2 * (cothHalf m) ^ 4) := by
  have h1d_double : ∀ (n : ℕ) [NeZero n] (μ : ℝ),
      (∑ u : ZMod n, ∑ v : ZMod n, Real.exp (-μ * (torusDist n u v : ℝ))) =
        (n : ℝ) * torusGeomSum n μ := by
    intro n _ μ
    have htr := (torus_periodic_sum_coth_bound n).2.2.1 (fun d => Real.exp (-μ * (d : ℝ)))
    have hrow : ∀ v : ZMod n,
        (∑ u : ZMod n, Real.exp (-μ * (torusDist n u v : ℝ))) = torusGeomSum n μ := by
      intro v; exact htr v
    rw [Finset.sum_comm]
    simp only [hrow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have h1d_thick : ∀ (n : ℕ) [NeZero n] (a m : ℝ),
      (∑ u : ZMod n, ∑ v : ZMod n,
        Real.exp (-a * (torusNorm n u : ℝ)) * Real.exp (-m * (torusDist n u v : ℝ))) =
        torusGeomSum n a * torusGeomSum n m := by
    intro n _ a m
    have htr := (torus_periodic_sum_coth_bound n).2.2.1 (fun d => Real.exp (-m * (d : ℝ)))
    have hrow : ∀ u : ZMod n,
        (∑ v : ZMod n, Real.exp (-m * (torusDist n u v : ℝ))) = torusGeomSum n m := by
      intro u
      have hsym := (torus_periodic_sum_coth_bound n).2.1
      simp_rw [hsym u]
      exact htr u
    have h_pull :
        (∑ u : ZMod n, ∑ v : ZMod n,
          Real.exp (-a * (torusNorm n u : ℝ)) * Real.exp (-m * (torusDist n u v : ℝ))) =
          ∑ u : ZMod n, Real.exp (-a * (torusNorm n u : ℝ)) * torusGeomSum n m := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [← Finset.mul_sum, hrow u]
    rw [h_pull, ← Finset.sum_mul]
    rfl
  have h_fac1 : ∀ m : ℝ,
      (∑ x₂ : ZMod M₂, ∑ x₃ : ZMod M₃, ∑ x₄ : ZMod T,
        ∑ y₁ : ZMod L, ∑ y₂ : ZMod M₂, ∑ y₃ : ZMod M₃,
          Real.exp (-m * (torusDist4D L M₂ M₃ T (0, x₂, x₃, x₄) (y₁, y₂, y₃, 0) : ℝ))) =
        (M₂ : ℝ) * (M₃ : ℝ) *
          torusGeomSum L m * torusGeomSum T m * torusGeomSum M₂ m * torusGeomSum M₃ m := by
    intro m
    have h_exp_split : ∀ (x₂ y₂ : ZMod M₂) (x₃ y₃ : ZMod M₃) (x₄ : ZMod T) (y₁ : ZMod L),
        Real.exp (-m * (torusDist4D L M₂ M₃ T (0, x₂, x₃, x₄) (y₁, y₂, y₃, 0) : ℝ)) =
          Real.exp (-m * (torusNorm L y₁ : ℝ)) *
            Real.exp (-m * (torusNorm T x₄ : ℝ)) *
            Real.exp (-m * (torusDist M₂ x₂ y₂ : ℝ)) *
            Real.exp (-m * (torusDist M₃ x₃ y₃ : ℝ)) := by
      intro x₂ y₂ x₃ y₃ x₄ y₁
      unfold torusDist4D
      have hd1 : torusDist L 0 y₁ = torusNorm L y₁ := by
        rw [(torus_periodic_sum_coth_bound L).2.1 0 y₁]; unfold torusDist; simp
      have hd4 : torusDist T x₄ 0 = torusNorm T x₄ := by unfold torusDist; simp
      rw [hd1, hd4]
      push_cast
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    simp_rw [h_exp_split]
    rw [sum6_factor
      (fun y₁ : ZMod L => Real.exp (-m * (torusNorm L y₁ : ℝ)))
      (fun x₄ : ZMod T => Real.exp (-m * (torusNorm T x₄ : ℝ)))
      (fun x₂ y₂ : ZMod M₂ => Real.exp (-m * (torusDist M₂ x₂ y₂ : ℝ)))
      (fun x₃ y₃ : ZMod M₃ => Real.exp (-m * (torusDist M₃ x₃ y₃ : ℝ)))]
    rw [h1d_double M₂ m, h1d_double M₃ m]
    change torusGeomSum L m * torusGeomSum T m * ((M₂ : ℝ) * torusGeomSum M₂ m) *
      ((M₃ : ℝ) * torusGeomSum M₃ m) = _
    ring
  refine ⟨h_fac1, ?_, ?_⟩
  · intro m hm
    rw [h_fac1 m]
    have bL := (torus_periodic_sum_coth_bound L).2.2.2.1 m hm
    have bT := (torus_periodic_sum_coth_bound T).2.2.2.1 m hm
    have b2 := (torus_periodic_sum_coth_bound M₂).2.2.2.1 m hm
    have b3 := (torus_periodic_sum_coth_bound M₃).2.2.2.1 m hm
    have hq_pos : 0 ≤ cothHalf m := le_of_lt (lt_trans bL.1 bL.2)
    have hp1 : torusGeomSum L m * torusGeomSum T m ≤ cothHalf m * cothHalf m :=
      mul_le_mul (le_of_lt bL.2) (le_of_lt bT.2) (le_of_lt bT.1) hq_pos
    have hp2 : torusGeomSum M₂ m * torusGeomSum M₃ m ≤ cothHalf m * cothHalf m :=
      mul_le_mul (le_of_lt b2.2) (le_of_lt b3.2) (le_of_lt b3.1) hq_pos
    have hp4 : (torusGeomSum L m * torusGeomSum T m) * (torusGeomSum M₂ m * torusGeomSum M₃ m) ≤
        (cothHalf m * cothHalf m) * (cothHalf m * cothHalf m) :=
      mul_le_mul hp1 hp2 (mul_nonneg (le_of_lt b2.1) (le_of_lt b3.1)) (mul_nonneg hq_pos hq_pos)
    have hA_nn : 0 ≤ (M₂ : ℝ) * (M₃ : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hp4 hA_nn
    linarith [show (M₂ : ℝ) * (M₃ : ℝ) * ((cothHalf m * cothHalf m) * (cothHalf m * cothHalf m)) =
      (M₂ : ℝ) * (M₃ : ℝ) * (cothHalf m) ^ 4 by ring,
      show (M₂ : ℝ) * (M₃ : ℝ) * ((torusGeomSum L m * torusGeomSum T m) *
        (torusGeomSum M₂ m * torusGeomSum M₃ m)) =
      (M₂ : ℝ) * (M₃ : ℝ) * torusGeomSum L m * torusGeomSum T m *
        torusGeomSum M₂ m * torusGeomSum M₃ m by ring]
  · intro a m ha hm
    -- Expand product sums over `ZMod L × ZMod M₂ × ZMod M₃ × ZMod T`:
    have h_thick_eq :
        (∑ x : ZMod L × ZMod M₂ × ZMod M₃ × ZMod T,
          ∑ y : ZMod L × ZMod M₂ × ZMod M₃ × ZMod T,
            Real.exp (-a * (torusNorm L x.1 : ℝ) - a * (torusNorm T y.2.2.2 : ℝ) -
              m * (torusDist4D L M₂ M₃ T x y : ℝ))) =
          (torusGeomSum L a * torusGeomSum L m) *
            ((M₂ : ℝ) * torusGeomSum M₂ m) *
            ((M₃ : ℝ) * torusGeomSum M₃ m) *
            (torusGeomSum T a * torusGeomSum T m) := by
      simp only [Fintype.sum_prod_type]
      have h_split : ∀ (x₁ y₁ : ZMod L) (x₂ y₂ : ZMod M₂) (x₃ y₃ : ZMod M₃) (x₄ y₄ : ZMod T),
          Real.exp (-a * (torusNorm L x₁ : ℝ) - a * (torusNorm T y₄ : ℝ) -
              m * (torusDist4D L M₂ M₃ T (x₁, x₂, x₃, x₄) (y₁, y₂, y₃, y₄) : ℝ)) =
            (Real.exp (-a * (torusNorm L x₁ : ℝ)) * Real.exp (-m * (torusDist L x₁ y₁ : ℝ))) *
              Real.exp (-m * (torusDist M₂ x₂ y₂ : ℝ)) *
              Real.exp (-m * (torusDist M₃ x₃ y₃ : ℝ)) *
              (Real.exp (-a * (torusNorm T y₄ : ℝ)) * Real.exp (-m * (torusDist T y₄ x₄ : ℝ))) := by
        intro x₁ y₁ x₂ y₂ x₃ y₃ x₄ y₄
        unfold torusDist4D
        rw [(torus_periodic_sum_coth_bound T).2.1 x₄ y₄]
        push_cast
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      simp_rw [h_split]
      have hT_thick :
          (∑ x₄ : ZMod T, ∑ y₄ : ZMod T,
            Real.exp (-a * (torusNorm T y₄ : ℝ)) * Real.exp (-m * (torusDist T y₄ x₄ : ℝ))) =
            torusGeomSum T a * torusGeomSum T m := by
        rw [Finset.sum_comm]
        exact h1d_thick T a m
      rw [sum8_factor
        (fun x₁ y₁ : ZMod L =>
          Real.exp (-a * (torusNorm L x₁ : ℝ)) * Real.exp (-m * (torusDist L x₁ y₁ : ℝ)))
        (fun x₂ y₂ : ZMod M₂ => Real.exp (-m * (torusDist M₂ x₂ y₂ : ℝ)))
        (fun x₃ y₃ : ZMod M₃ => Real.exp (-m * (torusDist M₃ x₃ y₃ : ℝ)))
        (fun x₄ y₄ : ZMod T =>
          Real.exp (-a * (torusNorm T y₄ : ℝ)) * Real.exp (-m * (torusDist T y₄ x₄ : ℝ)))]
      rw [h1d_thick L a m, h1d_double M₂ m, h1d_double M₃ m, hT_thick]
    rw [h_thick_eq]
    have bLa := (torus_periodic_sum_coth_bound L).2.2.2.1 a ha
    have bTa := (torus_periodic_sum_coth_bound T).2.2.2.1 a ha
    have bLm := (torus_periodic_sum_coth_bound L).2.2.2.1 m hm
    have bTm := (torus_periodic_sum_coth_bound T).2.2.2.1 m hm
    have b2m := (torus_periodic_sum_coth_bound M₂).2.2.2.1 m hm
    have b3m := (torus_periodic_sum_coth_bound M₃).2.2.2.1 m hm
    have hqa : 0 ≤ cothHalf a := le_of_lt (lt_trans bLa.1 bLa.2)
    have hqm : 0 ≤ cothHalf m := le_of_lt (lt_trans bLm.1 bLm.2)
    have p1 : torusGeomSum L a * torusGeomSum L m ≤ cothHalf a * cothHalf m :=
      mul_le_mul (le_of_lt bLa.2) (le_of_lt bLm.2) (le_of_lt bLm.1) hqa
    have p4 : torusGeomSum T a * torusGeomSum T m ≤ cothHalf a * cothHalf m :=
      mul_le_mul (le_of_lt bTa.2) (le_of_lt bTm.2) (le_of_lt bTm.1) hqa
    have p23 : ((M₂ : ℝ) * torusGeomSum M₂ m) * ((M₃ : ℝ) * torusGeomSum M₃ m) ≤
        ((M₂ : ℝ) * cothHalf m) * ((M₃ : ℝ) * cothHalf m) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_left (le_of_lt b2m.2) (by positivity))
        (mul_le_mul_of_nonneg_left (le_of_lt b3m.2) (by positivity))
        (mul_nonneg (by positivity) (le_of_lt b3m.1))
        (mul_nonneg (by positivity) hqm)
    have p123 : (torusGeomSum L a * torusGeomSum L m) *
        (((M₂ : ℝ) * torusGeomSum M₂ m) * ((M₃ : ℝ) * torusGeomSum M₃ m)) ≤
        (cothHalf a * cothHalf m) * (((M₂ : ℝ) * cothHalf m) * ((M₃ : ℝ) * cothHalf m)) :=
      mul_le_mul p1 p23
        (mul_nonneg (mul_nonneg (by positivity) (le_of_lt b2m.1))
          (mul_nonneg (by positivity) (le_of_lt b3m.1)))
        (mul_nonneg hqa hqm)
    have pall := mul_le_mul p123 p4 (mul_nonneg (le_of_lt bTa.1) (le_of_lt bTm.1))
      (mul_nonneg (mul_nonneg hqa hqm)
        (mul_nonneg (mul_nonneg (by positivity) hqm) (mul_nonneg (by positivity) hqm)))
    linarith [show (torusGeomSum L a * torusGeomSum L m) *
        (((M₂ : ℝ) * torusGeomSum M₂ m) * ((M₃ : ℝ) * torusGeomSum M₃ m)) *
        (torusGeomSum T a * torusGeomSum T m) =
      (torusGeomSum L a * torusGeomSum L m) *
        ((M₂ : ℝ) * torusGeomSum M₂ m) * ((M₃ : ℝ) * torusGeomSum M₃ m) *
        (torusGeomSum T a * torusGeomSum T m) by ring,
      show (cothHalf a * cothHalf m) * (((M₂ : ℝ) * cothHalf m) * ((M₃ : ℝ) * cothHalf m)) *
        (cothHalf a * cothHalf m) =
      (M₂ : ℝ) * (M₃ : ℝ) * (cothHalf a) ^ 2 * (cothHalf m) ^ 4 by ring]

/-- Pointwise-clustering `A m_*⁻⁴` lower-bound obstruction (`Counterexample 4.1`) vs. integrated-transverse
`9 C_∥ A / m_*²` repair, `T`-uniform dyadic spatial-doubling series `≤ 6 C_cov / M` (`Corollary 5.1`),
and `+3 log 2` bounded holonomy-anomaly compatibility (`< 24 log 2 / (7 M³)`):
1. On any 4-torus with periods `L, M₂, M₃, T ≥ 2 R + 1` (`R ≥ 1`), the finite-range indicator
   kernel `K(x, y) = c₀` (`c₀ > 0`) on `max_i d_i(x_i, y_i) ≤ R` satisfies pointwise exponential
   clustering `0 ≤ K(x, y) ≤ c₀ e^4 exp(-d(x, y) / R)` (`m_* = 1 / R`), yet its orthogonal-seam
   sum is at least `c₀ M₂ M₃ (R + 1)^4 > c₀ M₂ M₃ / m_*^4`.
2. Under integrated transverse decay `C_par A coth(m_* / 2)^2` (`0 < m_* ≤ 1`), the orthogonal-seam
   covariance is bounded by `9 C_par A / m_*^2`.
3. Summing `3 C_cov / (2^n M)` over any finite dyadic depth `N` is bounded by `6 C_cov / M`, while a
   bounded `3 log 2` holonomy anomaly normalized by `(2^n M)^3` sums to `< 24 log 2 / (7 M^3)`. -/
public theorem pointwise_clustering_m4_obstruction_vs_integrated_m2_and_dyadic_series :
    (∀ (L M₂ M₃ T R : ℕ) [NeZero L] [NeZero M₂] [NeZero M₃] [NeZero T] (c₀ : ℝ),
      1 ≤ R → 2 * R + 1 ≤ L → 2 * R + 1 ≤ M₂ → 2 * R + 1 ≤ M₃ → 2 * R + 1 ≤ T → 0 < c₀ →
      let K : (ZMod L × ZMod M₂ × ZMod M₃ × ZMod T) →
          (ZMod L × ZMod M₂ × ZMod M₃ × ZMod T) → ℝ := fun x y =>
        if torusDist L x.1 y.1 ≤ R ∧ torusDist M₂ x.2.1 y.2.1 ≤ R ∧
          torusDist M₃ x.2.2.1 y.2.2.1 ≤ R ∧ torusDist T x.2.2.2 y.2.2.2 ≤ R then c₀ else 0
      (∀ x y, 0 ≤ K x y ∧
        K x y ≤ c₀ * Real.exp 4 * Real.exp (-(torusDist4D L M₂ M₃ T x y : ℝ) / (R : ℝ))) ∧
      c₀ * (M₂ : ℝ) * (M₃ : ℝ) * ((R + 1 : ℝ) ^ 4) ≤
        (∑ x₂ : ZMod M₂, ∑ x₃ : ZMod M₃, ∑ x₄ : ZMod T,
          ∑ y₁ : ZMod L, ∑ y₂ : ZMod M₂, ∑ y₃ : ZMod M₃,
            K (0, x₂, x₃, x₄) (y₁, y₂, y₃, 0))) ∧
    (∀ (C_par A m_star : ℝ),
      0 ≤ C_par → 0 ≤ A → 0 < m_star → m_star ≤ 1 →
      C_par * A * (cothHalf m_star) ^ 2 ≤ 9 * C_par * A / m_star ^ 2) ∧
    (∀ (C_cov M : ℝ) (N : ℕ),
      0 ≤ C_cov → 0 < M →
      (∑ n ∈ Finset.range N, (3 * C_cov) / ((2 ^ n : ℝ) * M)) ≤ (6 * C_cov) / M ∧
        (∑ n ∈ Finset.range N, (3 * Real.log 2) / (((2 ^ n : ℝ) * M) ^ 3)) ≤
          (24 * Real.log 2) / (7 * M ^ 3)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L M₂ M₃ T R _ _ _ _ c₀ hR hL hM₂ hM₃ hT hc₀ K
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR)
    refine ⟨?_, ?_⟩
    · intro x y
      dsimp [K]
      split_ifs with hcond
      · refine ⟨le_of_lt hc₀, ?_⟩
        have hd_le : torusDist4D L M₂ M₃ T x y ≤ 4 * R := by
          unfold torusDist4D; omega
        have h_div_le : (torusDist4D L M₂ M₃ T x y : ℝ) / (R : ℝ) ≤ 4 := by
          rw [div_le_iff₀ hR_pos]
          have : (torusDist4D L M₂ M₃ T x y : ℝ) ≤ ((4 * R : ℕ) : ℝ) := by exact_mod_cast hd_le
          push_cast at this; linarith
        have h_exp_ge : 1 ≤ Real.exp 4 * Real.exp (-(torusDist4D L M₂ M₃ T x y : ℝ) / (R : ℝ)) := by
          rw [← Real.exp_add, neg_div]
          exact Real.one_le_exp (by linarith)
        nlinarith
      · refine ⟨le_rfl, by positivity⟩
    · -- Count at least `R + 1` elements `{0, 1, …, R}` with `torusNorm n u ≤ R` whenever `2 R + 1 ≤ n`:
      have h1d_count : ∀ (n : ℕ) [NeZero n], 2 * R + 1 ≤ n →
          (R + 1 : ℝ) ≤ ∑ u : ZMod n, (if torusNorm n u ≤ R then (1 : ℝ) else 0) := by
        intro n _ hn
        let S : Finset (ZMod n) := (Finset.range (R + 1)).image (fun k : ℕ => (k : ZMod n))
        have hS_card : S.card = R + 1 := by
          rw [Finset.card_image_of_injOn]
          · exact Finset.card_range (R + 1)
          · intro k₁ hk₁ k₂ hk₂ h_eq
            have h1 : k₁ < n := by have := Finset.mem_range.mp hk₁; omega
            have h2 : k₂ < n := by have := Finset.mem_range.mp hk₂; omega
            have hv := congrArg ZMod.val h_eq
            rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
        have hS_on : ∀ u ∈ S, torusNorm n u ≤ R := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
          have hk_le : k ≤ R := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hk_lt : k < n := by omega
          unfold torusNorm
          rw [ZMod.val_natCast_of_lt hk_lt]
          exact le_trans (min_le_left _ _) hk_le
        calc
          (R + 1 : ℝ) = ∑ u ∈ S, (1 : ℝ) := by
            rw [Finset.sum_const, hS_card, nsmul_eq_mul, mul_one]; push_cast; rfl
          _ = ∑ u ∈ S, (if torusNorm n u ≤ R then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl (fun u hu => by simp [hS_on u hu])
          _ ≤ ∑ u : ZMod n, (if torusNorm n u ≤ R then (1 : ℝ) else 0) :=
            Finset.sum_le_univ_sum_of_nonneg (fun u => by split_ifs <;> norm_num)
      have h1d_shift : ∀ (n : ℕ) [NeZero n] (x : ZMod n), 2 * R + 1 ≤ n →
          (R + 1 : ℝ) ≤ ∑ y : ZMod n, (if torusDist n x y ≤ R then (1 : ℝ) else 0) := by
        intro n _ x hn
        have hsym := (torus_periodic_sum_coth_bound n).2.1
        have htr := (torus_periodic_sum_coth_bound n).2.2.1
          (fun d => if d ≤ R then (1 : ℝ) else 0) x
        simp_rw [hsym x]
        rw [htr]
        exact h1d_count n hn
      -- Factor indicator `K` into the product of four `{0, 1}` indicators times `c₀`:
      have hK_prod : ∀ (x₂ y₂ : ZMod M₂) (x₃ y₃ : ZMod M₃) (x₄ : ZMod T) (y₁ : ZMod L),
          K (0, x₂, x₃, x₄) (y₁, y₂, y₃, 0) =
            (c₀ * (if torusNorm L y₁ ≤ R then (1 : ℝ) else 0)) *
              (if torusNorm T x₄ ≤ R then (1 : ℝ) else 0) *
              (if torusDist M₂ x₂ y₂ ≤ R then (1 : ℝ) else 0) *
              (if torusDist M₃ x₃ y₃ ≤ R then (1 : ℝ) else 0) := by
        intro x₂ y₂ x₃ y₃ x₄ y₁
        dsimp [K]
        have hd1 : torusDist L 0 y₁ = torusNorm L y₁ := by
          rw [(torus_periodic_sum_coth_bound L).2.1 0 y₁]; unfold torusDist; simp
        have hd4 : torusDist T x₄ 0 = torusNorm T x₄ := by unfold torusDist; simp
        rw [hd1, hd4]
        by_cases c1 : torusNorm L y₁ ≤ R <;>
          by_cases c2 : torusDist M₂ x₂ y₂ ≤ R <;>
          by_cases c3 : torusDist M₃ x₃ y₃ ≤ R <;>
          by_cases c4 : torusNorm T x₄ ≤ R <;>
          simp [c1, c2, c3, c4]
      simp_rw [hK_prod]
      have h_fact :
          (∑ x₂ : ZMod M₂, ∑ x₃ : ZMod M₃, ∑ x₄ : ZMod T,
            ∑ y₁ : ZMod L, ∑ y₂ : ZMod M₂, ∑ y₃ : ZMod M₃,
              (c₀ * (if torusNorm L y₁ ≤ R then (1 : ℝ) else 0)) *
                (if torusNorm T x₄ ≤ R then (1 : ℝ) else 0) *
                (if torusDist M₂ x₂ y₂ ≤ R then (1 : ℝ) else 0) *
                (if torusDist M₃ x₃ y₃ ≤ R then (1 : ℝ) else 0)) =
            c₀ * (∑ y₁ : ZMod L, (if torusNorm L y₁ ≤ R then (1 : ℝ) else 0)) *
              (∑ x₄ : ZMod T, (if torusNorm T x₄ ≤ R then (1 : ℝ) else 0)) *
              (∑ x₂ : ZMod M₂, ∑ y₂ : ZMod M₂, (if torusDist M₂ x₂ y₂ ≤ R then (1 : ℝ) else 0)) *
              (∑ x₃ : ZMod M₃, ∑ y₃ : ZMod M₃, (if torusDist M₃ x₃ y₃ ≤ R then (1 : ℝ) else 0)) := by
        rw [sum6_factor
          (fun y₁ : ZMod L => c₀ * (if torusNorm L y₁ ≤ R then (1 : ℝ) else 0))
          (fun x₄ : ZMod T => if torusNorm T x₄ ≤ R then (1 : ℝ) else 0)
          (fun x₂ y₂ : ZMod M₂ => if torusDist M₂ x₂ y₂ ≤ R then (1 : ℝ) else 0)
          (fun x₃ y₃ : ZMod M₃ => if torusDist M₃ x₃ y₃ ≤ R then (1 : ℝ) else 0)]
        rw [← Finset.mul_sum]
      rw [h_fact]
      have bL := h1d_count L hL
      have bT := h1d_count T hT
      have b2 : (M₂ : ℝ) * (R + 1 : ℝ) ≤
          ∑ x₂ : ZMod M₂, ∑ y₂ : ZMod M₂, (if torusDist M₂ x₂ y₂ ≤ R then (1 : ℝ) else 0) := by
        calc
          (M₂ : ℝ) * (R + 1 : ℝ) = ∑ _x₂ : ZMod M₂, (R + 1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum (fun x₂ _ => h1d_shift M₂ x₂ hM₂)
      have b3 : (M₃ : ℝ) * (R + 1 : ℝ) ≤
          ∑ x₃ : ZMod M₃, ∑ y₃ : ZMod M₃, (if torusDist M₃ x₃ y₃ ≤ R then (1 : ℝ) else 0) := by
        calc
          (M₃ : ℝ) * (R + 1 : ℝ) = ∑ _x₃ : ZMod M₃, (R + 1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum (fun x₃ _ => h1d_shift M₃ x₃ hM₃)
      have p1 : (R + 1 : ℝ) * (R + 1 : ℝ) ≤
          (∑ y₁ : ZMod L, (if torusNorm L y₁ ≤ R then (1 : ℝ) else 0)) *
            (∑ x₄ : ZMod T, (if torusNorm T x₄ ≤ R then (1 : ℝ) else 0)) :=
        mul_le_mul bL bT (by positivity) (le_trans (by positivity) bL)
      have p2 : ((M₂ : ℝ) * (R + 1 : ℝ)) * ((M₃ : ℝ) * (R + 1 : ℝ)) ≤
          (∑ x₂ : ZMod M₂, ∑ y₂ : ZMod M₂, (if torusDist M₂ x₂ y₂ ≤ R then (1 : ℝ) else 0)) *
            (∑ x₃ : ZMod M₃, ∑ y₃ : ZMod M₃, (if torusDist M₃ x₃ y₃ ≤ R then (1 : ℝ) else 0)) :=
        mul_le_mul b2 b3 (by positivity) (le_trans (by positivity) b2)
      have p12 := mul_le_mul p1 p2 (by positivity) (le_trans (by positivity) p1)
      have pmul := mul_le_mul_of_nonneg_left p12 (le_of_lt hc₀)
      linarith [show c₀ * (((R + 1 : ℝ) * (R + 1 : ℝ)) *
          (((M₂ : ℝ) * (R + 1 : ℝ)) * ((M₃ : ℝ) * (R + 1 : ℝ)))) =
        c₀ * (M₂ : ℝ) * (M₃ : ℝ) * ((R + 1 : ℝ) ^ 4) by ring,
        show c₀ * (((∑ y₁ : ZMod L, if torusNorm L y₁ ≤ R then (1 : ℝ) else 0) *
          (∑ x₄ : ZMod T, if torusNorm T x₄ ≤ R then (1 : ℝ) else 0)) *
          ((∑ x₂ : ZMod M₂, ∑ y₂ : ZMod M₂, if torusDist M₂ x₂ y₂ ≤ R then (1 : ℝ) else 0) *
          (∑ x₃ : ZMod M₃, ∑ y₃ : ZMod M₃, if torusDist M₃ x₃ y₃ ≤ R then (1 : ℝ) else 0))) =
        c₀ * (∑ y₁ : ZMod L, if torusNorm L y₁ ≤ R then (1 : ℝ) else 0) *
          (∑ x₄ : ZMod T, if torusNorm T x₄ ≤ R then (1 : ℝ) else 0) *
          (∑ x₂ : ZMod M₂, ∑ y₂ : ZMod M₂, if torusDist M₂ x₂ y₂ ≤ R then (1 : ℝ) else 0) *
          (∑ x₃ : ZMod M₃, ∑ y₃ : ZMod M₃, if torusDist M₃ x₃ y₃ ≤ R then (1 : ℝ) else 0) by ring]
  · intro C_par A m_star hCp hA hm0 hm1
    have hq_b := (torus_periodic_sum_coth_bound 1).2.2.2.2 m_star hm0 hm1
    have hq_le : cothHalf m_star ≤ 3 / m_star := le_trans hq_b.1 hq_b.2
    have hq_nn : 0 ≤ cothHalf m_star :=
      le_of_lt (lt_trans ((torus_periodic_sum_coth_bound 1).2.2.2.1 m_star hm0).1
        ((torus_periodic_sum_coth_bound 1).2.2.2.1 m_star hm0).2)
    have hsq : (cothHalf m_star) ^ 2 ≤ (3 / m_star) ^ 2 :=
      pow_le_pow_left₀ hq_nn hq_le 2
    have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hCp hA)
    have hid : C_par * A * (3 / m_star) ^ 2 = 9 * C_par * A / m_star ^ 2 := by ring
    linarith
  · intro C_cov M N hCc hM
    -- Finite geometric sums `∑_{n < N} (1/2)^n ≤ 2` and `∑_{n < N} (1/8)^n ≤ 8/7`:
    have h_half : (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n) ≤ 2 := by
      have hid : ∀ K : ℕ, (1 / 2 : ℝ) * (∑ n ∈ Finset.range K, (1 / 2 : ℝ) ^ n) =
          1 - (1 / 2 : ℝ) ^ K := by
        intro K; induction K with
        | zero => simp
        | succ K ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
      have hpos : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
      linarith [hid N]
    have h_eighth : (∑ n ∈ Finset.range N, (1 / 8 : ℝ) ^ n) ≤ 8 / 7 := by
      have hid : ∀ K : ℕ, (7 / 8 : ℝ) * (∑ n ∈ Finset.range K, (1 / 8 : ℝ) ^ n) =
          1 - (1 / 8 : ℝ) ^ K := by
        intro K; induction K with
        | zero => simp
        | succ K ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
      have hpos : 0 ≤ (1 / 8 : ℝ) ^ N := by positivity
      linarith [hid N]
    refine ⟨?_, ?_⟩
    · have h_rw :
          (∑ n ∈ Finset.range N, (3 * C_cov) / ((2 ^ n : ℝ) * M)) =
            ((3 * C_cov) / M) * (∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [one_div_pow]
        field_simp [ne_of_gt hM]
      rw [h_rw]
      have h_coef : 0 ≤ (3 * C_cov) / M := div_nonneg (by linarith) (le_of_lt hM)
      have hmul := mul_le_mul_of_nonneg_left h_half h_coef
      linarith [show ((3 * C_cov) / M) * 2 = (6 * C_cov) / M by ring]
    · have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have h_rw :
          (∑ n ∈ Finset.range N, (3 * Real.log 2) / (((2 ^ n : ℝ) * M) ^ 3)) =
            ((3 * Real.log 2) / M ^ 3) * (∑ n ∈ Finset.range N, (1 / 8 : ℝ) ^ n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        have h8 : ((2 ^ n : ℝ) ^ 3) = (8 : ℝ) ^ n := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [mul_pow, h8, one_div_pow]
        field_simp [ne_of_gt hM]
      rw [h_rw]
      have h_coef : 0 ≤ (3 * Real.log 2) / M ^ 3 :=
        div_nonneg (by linarith) (pow_nonneg (le_of_lt hM) 3)
      have hmul := mul_le_mul_of_nonneg_left h_eighth h_coef
      linarith [show ((3 * Real.log 2) / M ^ 3) * (8 / 7) = (24 * Real.log 2) / (7 * M ^ 3) by ring]

/-! ## Section 3: Geodesic-Wasserstein `W₁` Cusp Blow-Up vs. Sharp `(1/2) ‖V‖_∞` Tilt TV, `4×`-Sharpened Conditional Influence Perturbation, & Dobrushin `e^{-c L}` Corner Suppression -/

/-- Global non-asymptotic geodesic-Wasserstein `W₁` quartic-cusp blow-up at arbitrarily small KP
norm (`Theorem 7.1`):
for any finite space `Ω`, probability law `p : Ω → ℝ` (`∑ p = 1`), observable `0 ≤ A ω ≤ 2`
with positive variance `v₀ = Var_p(A) > 0`, and any arbitrarily small coupling `lam > 0`, the
reflection-symmetric cube-plaquette perturbation `W_θ(ω) = 2 lam (A(ω) (1 - cos θ)^{1/4} + A(ω)^{1/4} (1 - cos θ))`
has uniform sup-norm `0 ≤ W_θ(ω) ≤ 8 lam`, satisfies for every `θ ∈ (0, 1]` the global expectation-shift
lower bound `(𝔼_p[A] - 𝔼_{p_θ}[A]) / θ ≥ (lam exp(-8 lam) v₀) / √θ` (via Chebyshev comonotonicity
`Cov_{q_s}(A, A^{1/4}) ≥ 0` and tilted variance persistence), and hence produces unbounded
Kantorovich–Rubinstein difference quotients `> M` for every `M > 0`. -/
public theorem kp_quartic_cusp_wasserstein_influence_blowup
    {Ω : Type*} [Fintype Ω]
    (p A : Ω → ℝ) (lam : ℝ)
    (hp_nn : ∀ ω, 0 ≤ p ω) (hp_sum : (∑ ω : Ω, p ω) = 1)
    (hA_lo : ∀ ω, 0 ≤ A ω) (hA_hi : ∀ ω, A ω ≤ 2)
    (hlam : 0 < lam)
    (hv₀ : 0 < ∑ ω : Ω, p ω * (A ω - ∑ ω' : Ω, p ω' * A ω') ^ 2) :
    let v₀ := ∑ ω : Ω, p ω * (A ω - ∑ ω' : Ω, p ω' * A ω') ^ 2
    let A4 : Ω → ℝ := fun ω => Real.sqrt (Real.sqrt (A ω))
    (∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      let b := 1 - Real.cos θ
      let b4 := Real.sqrt (Real.sqrt b)
      let W : Ω → ℝ := fun ω => 2 * lam * (A ω * b4 + A4 ω * b)
      let Z_θ := ∑ ω : Ω, p ω * Real.exp (-W ω)
      let μ_0 := ∑ ω : Ω, p ω * A ω
      let μ_θ := (∑ ω : Ω, p ω * Real.exp (-W ω) * A ω) / Z_θ
      (∀ ω : Ω, 0 ≤ W ω ∧ W ω ≤ 8 * lam) ∧
        (lam * Real.exp (-8 * lam) * v₀) / Real.sqrt θ ≤ (μ_0 - μ_θ) / θ) ∧
    (∀ M : ℝ, 0 < M → ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      let b := 1 - Real.cos θ
      let b4 := Real.sqrt (Real.sqrt b)
      let W : Ω → ℝ := fun ω => 2 * lam * (A ω * b4 + A4 ω * b)
      let Z_θ := ∑ ω : Ω, p ω * Real.exp (-W ω)
      let μ_0 := ∑ ω : Ω, p ω * A ω
      let μ_θ := (∑ ω : Ω, p ω * Real.exp (-W ω) * A ω) / Z_θ
      M < (μ_0 - μ_θ) / θ) := by
  intro v₀ A4
  -- Elementary 4-step trigonometric bound `θ² / 4 ≤ 1 - cos θ ≤ 1` on `(0, 1]`:
  have h_cos_sandwich : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → θ ^ 2 / 4 ≤ 1 - Real.cos θ ∧ 1 - Real.cos θ ≤ 1 := by
    intro θ hθ0 hθ1
    have h_sin_le : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ x := by
      intro x hx
      let g0 : ℝ → ℝ := fun t => t - Real.sin t
      have hg0 : ∀ t : ℝ, HasDerivAt g0 (1 - Real.cos t) t := fun t =>
        (hasDerivAt_id' t).sub (Real.hasDerivAt_sin t)
      have hm : MonotoneOn g0 (Set.Icc 0 x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
          (fun t _ => (hg0 t).continuousAt.continuousWithinAt)
          (fun t _ => (hg0 t).differentiableAt.differentiableWithinAt) ?_
        intro t _; rw [(hg0 t).deriv]; linarith [Real.cos_le_one t]
      have hle := hm ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
      dsimp [g0] at hle; rw [Real.sin_zero] at hle; linarith
    have h_cos_ge : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x := by
      intro x hx
      let g2 : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
      have hg2 : ∀ t : ℝ, HasDerivAt g2 (-Real.sin t + t) t := by
        intro t
        have hp : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-t) t := by
          convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
        convert (Real.hasDerivAt_cos t).sub hp using 1; ring
      have hm : MonotoneOn g2 (Set.Icc 0 x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
          (fun t _ => (hg2 t).continuousAt.continuousWithinAt)
          (fun t _ => (hg2 t).differentiableAt.differentiableWithinAt) ?_
        intro t ht; rw [(hg2 t).deriv]
        have ht0 : 0 ≤ t := (interior_subset ht).1
        linarith [h_sin_le t ht0]
      have hle := hm ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
      dsimp [g2] at hle; rw [Real.cos_zero] at hle; norm_num at hle; linarith
    have h_sin_ge : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x / 2 ≤ Real.sin x := by
      intro x hx0 hx1
      let g1 : ℝ → ℝ := fun t => Real.sin t - t / 2
      have hg1 : ∀ t : ℝ, HasDerivAt g1 (Real.cos t - 1 / 2) t := by
        intro t
        exact ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).div_const 2)).congr_deriv (by ring)
      have hm : MonotoneOn g1 (Set.Icc 0 x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
          (fun t _ => (hg1 t).continuousAt.continuousWithinAt)
          (fun t _ => (hg1 t).differentiableAt.differentiableWithinAt) ?_
        intro t ht; rw [(hg1 t).deriv]
        have ht0 : 0 ≤ t := (interior_subset ht).1
        have htx : t ≤ x := (interior_subset ht).2
        have ht2 : t ^ 2 ≤ 1 := by nlinarith
        linarith [h_cos_ge t ht0]
      have hle := hm ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
      dsimp [g1] at hle; rw [Real.sin_zero] at hle; linarith
    let g3 : ℝ → ℝ := fun t => (1 - Real.cos t) - t ^ 2 / 4
    have hg3 : ∀ t : ℝ, HasDerivAt g3 (Real.sin t - t / 2) t := by
      intro t
      have hc : HasDerivAt (fun y : ℝ => 1 - Real.cos y) (Real.sin t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t) using 1; ring
      have hp : HasDerivAt (fun y : ℝ => y ^ 2 / 4) (t / 2) t := by
        convert (hasDerivAt_pow 2 t).div_const 4 using 1; ring
      exact hc.sub hp
    have hm3 : MonotoneOn g3 (Set.Icc 0 θ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 θ)
        (fun t _ => (hg3 t).continuousAt.continuousWithinAt)
        (fun t _ => (hg3 t).differentiableAt.differentiableWithinAt) ?_
      intro t ht; rw [(hg3 t).deriv]
      have ht0 : 0 ≤ t := (interior_subset ht).1
      have htθ : t ≤ θ := (interior_subset ht).2
      linarith [h_sin_ge t ht0 (le_trans htθ hθ1)]
    have hle3 := hm3 ⟨le_rfl, le_of_lt hθ0⟩ ⟨le_of_lt hθ0, le_rfl⟩ (le_of_lt hθ0)
    dsimp [g3] at hle3; rw [Real.cos_zero] at hle3
    have hcos_pos : 0 ≤ Real.cos θ := by
      have : θ ^ 2 ≤ 1 := by nlinarith
      linarith [h_cos_ge θ (le_of_lt hθ0)]
    refine ⟨by linarith, by linarith⟩
  have hA4_bound : ∀ ω : Ω, 0 ≤ A4 ω ∧ A4 ω ≤ 2 := by
    intro ω
    dsimp [A4]
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    have h1 : Real.sqrt (A ω) ≤ 2 := by
      have : A ω ≤ 2 ^ 2 := by linarith [hA_hi ω]
      exact (Real.sqrt_le_iff).mpr ⟨by norm_num, this⟩
    have h2 : Real.sqrt (A ω) ≤ 2 ^ 2 := by linarith
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, h2⟩
  have h_main : ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
      let b := 1 - Real.cos θ
      let b4 := Real.sqrt (Real.sqrt b)
      let W : Ω → ℝ := fun ω => 2 * lam * (A ω * b4 + A4 ω * b)
      let Z_θ := ∑ ω : Ω, p ω * Real.exp (-W ω)
      let μ_0 := ∑ ω : Ω, p ω * A ω
      let μ_θ := (∑ ω : Ω, p ω * Real.exp (-W ω) * A ω) / Z_θ
      (∀ ω : Ω, 0 ≤ W ω ∧ W ω ≤ 8 * lam) ∧
        (lam * Real.exp (-8 * lam) * v₀) / Real.sqrt θ ≤ (μ_0 - μ_θ) / θ := by
    intro θ hθ0 hθ1 b b4 W Z_θ μ_0 μ_θ
    have hb_sand := h_cos_sandwich θ hθ0 hθ1
    have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hb_sand.1
    have hb_le1 : b ≤ 1 := hb_sand.2
    have hb4_le1 : b4 ≤ 1 := by
      dsimp [b4]
      have hs1 : Real.sqrt b ≤ 1 := (Real.sqrt_le_one).mpr hb_le1
      exact (Real.sqrt_le_one).mpr hs1
    have hb4_ge : Real.sqrt θ / 2 ≤ b4 := by
      have hs1 : θ / 2 ≤ Real.sqrt b := by
        have hsq : (θ / 2) ^ 2 ≤ b := by linarith [hb_sand.1]
        rw [← Real.sqrt_sq (by positivity : 0 ≤ θ / 2)]
        exact Real.sqrt_le_sqrt hsq
      have hs2 : (Real.sqrt θ / 2) ^ 2 ≤ θ / 2 := by
        rw [div_pow, Real.sq_sqrt (le_of_lt hθ0)]
        linarith
      dsimp [b4]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt θ / 2)]
      exact Real.sqrt_le_sqrt (le_trans hs2 hs1)
    have hW_bounds : ∀ ω : Ω, 0 ≤ W ω ∧ W ω ≤ 8 * lam := by
      intro ω
      dsimp [W]
      have ha_lo := hA_lo ω; have ha_hi := hA_hi ω
      have ha4 := hA4_bound ω
      have hb4_nn : 0 ≤ b4 := Real.sqrt_nonneg _
      refine ⟨by positivity, ?_⟩
      have hp1 : A ω * b4 ≤ 2 * 1 := mul_le_mul ha_hi hb4_le1 hb4_nn (by norm_num)
      have hp2 : A4 ω * b ≤ 2 * 1 := mul_le_mul ha4.2 hb_le1 (le_of_lt hb_pos) (by norm_num)
      nlinarith [hlam, hp1, hp2]
    refine ⟨hW_bounds, ?_⟩
    -- Differentiate `E(s) = (∑ p exp(-s W) A) / (∑ p exp(-s W))` on `s ∈ [0, 1]`:
    let N_s : ℝ → ℝ := fun s => ∑ ω : Ω, p ω * Real.exp (-s * W ω) * A ω
    let D_s : ℝ → ℝ := fun s => ∑ ω : Ω, p ω * Real.exp (-s * W ω)
    let E_s : ℝ → ℝ := fun s => N_s s / D_s s
    have hD_pos : ∀ s : ℝ, 0 < D_s s := by
      intro s
      have h_le : (∑ ω : Ω, p ω * Real.exp (-|s| * (8 * lam))) ≤ D_s s := by
        refine Finset.sum_le_sum (fun ω _ => ?_)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hp_nn ω)
        have hW := (hW_bounds ω).2
        have h_abs : |s * W ω| ≤ |s| * (8 * lam) := by
          rw [abs_mul, abs_of_nonneg (hW_bounds ω).1]
          exact mul_le_mul_of_nonneg_left hW (abs_nonneg s)
        linarith [(abs_le.mp h_abs).2]
      rw [← Finset.sum_mul, hp_sum, one_mul] at h_le
      exact lt_of_lt_of_le (Real.exp_pos _) h_le
    have hD_le1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, D_s s ≤ 1 := by
      intro s hs
      calc
        D_s s ≤ ∑ ω : Ω, p ω * 1 := by
          refine Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left ?_ (hp_nn ω))
          exact Real.exp_le_one_iff.mpr (by nlinarith [hs.1, (hW_bounds ω).1])
        _ = 1 := by simp [hp_sum]
    have hN_deriv : ∀ s : ℝ,
        HasDerivAt N_s (∑ ω : Ω, -(p ω * Real.exp (-s * W ω) * A ω * W ω)) s := by
      intro s
      dsimp [N_s]
      refine HasDerivAt.fun_sum (fun ω _ => ?_)
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t * W ω))
          (Real.exp (-s * W ω) * (-W ω)) s := by
        have hlin : HasDerivAt (fun t : ℝ => -t * W ω) (-W ω) s :=
          (((hasDerivAt_id' s).neg).mul_const (W ω)).congr_deriv (by ring)
        exact (Real.hasDerivAt_exp (-s * W ω)).comp s hlin
      exact ((hexp.const_mul (p ω)).mul_const (A ω)).congr_deriv (by ring)
    have hD_deriv : ∀ s : ℝ,
        HasDerivAt D_s (∑ ω : Ω, -(p ω * Real.exp (-s * W ω) * W ω)) s := by
      intro s
      dsimp [D_s]
      refine HasDerivAt.fun_sum (fun ω _ => ?_)
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t * W ω))
          (Real.exp (-s * W ω) * (-W ω)) s := by
        have hlin : HasDerivAt (fun t : ℝ => -t * W ω) (-W ω) s :=
          (((hasDerivAt_id' s).neg).mul_const (W ω)).congr_deriv (by ring)
        exact (Real.hasDerivAt_exp (-s * W ω)).comp s hlin
      exact (hexp.const_mul (p ω)).congr_deriv (by ring)
    have hE_deriv : ∀ s : ℝ,
        HasDerivAt E_s
          (((∑ ω : Ω, -(p ω * Real.exp (-s * W ω) * A ω * W ω)) * D_s s -
            N_s s * (∑ ω : Ω, -(p ω * Real.exp (-s * W ω) * W ω))) / (D_s s) ^ 2) s :=
      fun s => (hN_deriv s).div (hD_deriv s) (ne_of_gt (hD_pos s))
    -- Pointwise slope lower bound `-E'(s) ≥ 2 * lam * b4 * exp(-8 * lam) * v₀` on `s ∈ [0, 1]`:
    have h_slope : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        2 * lam * b4 * Real.exp (-8 * lam) * v₀ ≤
          -(((∑ ω : Ω, -(p ω * Real.exp (-s * W ω) * A ω * W ω)) * D_s s -
            N_s s * (∑ ω : Ω, -(p ω * Real.exp (-s * W ω) * W ω))) / (D_s s) ^ 2) := by
      intro s hs
      let q : Ω → ℝ := fun ω => (p ω * Real.exp (-s * W ω)) / D_s s
      have hq_nn : ∀ ω, 0 ≤ q ω := fun ω =>
        div_nonneg (mul_nonneg (hp_nn ω) (le_of_lt (Real.exp_pos _))) (le_of_lt (hD_pos s))
      have hq_sum : (∑ ω : Ω, q ω) = 1 := by
        dsimp [q]; rw [← Finset.sum_div]; exact div_self (ne_of_gt (hD_pos s))
      have hq_ge : ∀ ω : Ω, Real.exp (-8 * lam) * p ω ≤ q ω := by
        intro ω
        dsimp [q]
        have h1 : Real.exp (-8 * lam) ≤ Real.exp (-s * W ω) :=
          Real.exp_le_exp.mpr (by nlinarith [hs.2, (hW_bounds ω).1, (hW_bounds ω).2])
        have h2 : D_s s ≤ 1 := hD_le1 s hs
        rw [le_div_iff₀ (hD_pos s)]
        have hp1 : Real.exp (-8 * lam) * p ω * D_s s ≤ Real.exp (-8 * lam) * p ω * 1 :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (le_of_lt (Real.exp_pos _)) (hp_nn ω))
        have hp2 : Real.exp (-8 * lam) * p ω * 1 ≤ p ω * Real.exp (-s * W ω) := by
          have := mul_le_mul_of_nonneg_left h1 (hp_nn ω); linarith
        linarith
      -- Express `-E'(s)` as `(1/2) ∑_{ω₁, ω₂} q(ω₁) q(ω₂) (A ω₁ - A ω₂)(W ω₁ - W ω₂)`:
      have h_cheb_id :
          -(((∑ ω : Ω, -(p ω * Real.exp (-s * W ω) * A ω * W ω)) * D_s s -
            N_s s * (∑ ω : Ω, -(p ω * Real.exp (-s * W ω) * W ω))) / (D_s s) ^ 2) =
          (1 / 2 : ℝ) * (∑ ω₁ : Ω, ∑ ω₂ : Ω,
            q ω₁ * q ω₂ * (A ω₁ - A ω₂) * (W ω₁ - W ω₂)) := by
        have hD_ne : D_s s ≠ 0 := ne_of_gt (hD_pos s)
        have h_lhs :
            -(((∑ ω : Ω, -(p ω * Real.exp (-s * W ω) * A ω * W ω)) * D_s s -
              N_s s * (∑ ω : Ω, -(p ω * Real.exp (-s * W ω) * W ω))) / (D_s s) ^ 2) =
            (∑ ω : Ω, q ω * A ω * W ω) - (∑ ω : Ω, q ω * A ω) * (∑ ω : Ω, q ω * W ω) := by
          dsimp [q, N_s]
          have s1 : (∑ ω : Ω, p ω * Real.exp (-s * W ω) / D_s s * A ω * W ω) =
              (∑ ω : Ω, p ω * Real.exp (-s * W ω) * A ω * W ω) / D_s s := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun ω _ => by ring)
          have s2 : (∑ ω : Ω, p ω * Real.exp (-s * W ω) / D_s s * A ω) =
              (∑ ω : Ω, p ω * Real.exp (-s * W ω) * A ω) / D_s s := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun ω _ => by ring)
          have s3 : (∑ ω : Ω, p ω * Real.exp (-s * W ω) / D_s s * W ω) =
              (∑ ω : Ω, p ω * Real.exp (-s * W ω) * W ω) / D_s s := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun ω _ => by ring)
          have n1 : (∑ ω : Ω, -(p ω * Real.exp (-s * W ω) * A ω * W ω)) =
              -(∑ ω : Ω, p ω * Real.exp (-s * W ω) * A ω * W ω) := by
            simp only [Finset.sum_neg_distrib]
          have n3 : (∑ ω : Ω, -(p ω * Real.exp (-s * W ω) * W ω)) =
              -(∑ ω : Ω, p ω * Real.exp (-s * W ω) * W ω) := by
            simp only [Finset.sum_neg_distrib]
          rw [s1, s2, s3, n1, n3]
          field_simp [hD_ne]
          ring
        have h_rhs :
            (∑ ω₁ : Ω, ∑ ω₂ : Ω, q ω₁ * q ω₂ * (A ω₁ - A ω₂) * (W ω₁ - W ω₂)) =
              2 * ((∑ ω : Ω, q ω * A ω * W ω) -
                (∑ ω : Ω, q ω * A ω) * (∑ ω : Ω, q ω * W ω)) := by
          have h_expand : ∀ ω₁ ω₂ : Ω,
              q ω₁ * q ω₂ * (A ω₁ - A ω₂) * (W ω₁ - W ω₂) =
                (q ω₁ * A ω₁ * W ω₁) * q ω₂ + q ω₁ * (q ω₂ * A ω₂ * W ω₂) -
                (q ω₁ * A ω₁) * (q ω₂ * W ω₂) - (q ω₁ * W ω₁) * (q ω₂ * A ω₂) :=
            fun _ _ => by ring
          simp_rw [h_expand, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.sum_mul, hq_sum]
          ring
        rw [h_lhs, h_rhs]; ring
      -- Comonotonicity `(A ω₁ - A ω₂)(A4 ω₁ - A4 ω₂) ≥ 0`:
      have h_comono : ∀ ω₁ ω₂ : Ω, 0 ≤ (A ω₁ - A ω₂) * (A4 ω₁ - A4 ω₂) := by
        intro ω₁ ω₂
        rcases le_total (A ω₁) (A ω₂) with hle | hge
        · have hs : A4 ω₁ ≤ A4 ω₂ := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hle)
          exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · have hs : A4 ω₂ ≤ A4 ω₁ := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hge)
          exact mul_nonneg (by linarith) (by linarith)
      have h_cheb_ge_var :
          2 * lam * b4 * ((1 / 2 : ℝ) * ∑ ω₁ : Ω, ∑ ω₂ : Ω, q ω₁ * q ω₂ * (A ω₁ - A ω₂) ^ 2) ≤
            (1 / 2 : ℝ) * (∑ ω₁ : Ω, ∑ ω₂ : Ω,
              q ω₁ * q ω₂ * (A ω₁ - A ω₂) * (W ω₁ - W ω₂)) := by
        have hL :
            2 * lam * b4 * ((1 / 2 : ℝ) * ∑ ω₁ : Ω, ∑ ω₂ : Ω, q ω₁ * q ω₂ * (A ω₁ - A ω₂) ^ 2) =
              ∑ ω₁ : Ω, (1 / 2 : ℝ) * ∑ ω₂ : Ω,
                2 * lam * b4 * (q ω₁ * q ω₂ * (A ω₁ - A ω₂) ^ 2) := by
          simp only [← Finset.mul_sum]; ring
        rw [hL, Finset.mul_sum]
        refine Finset.sum_le_sum (fun ω₁ _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun ω₂ _ => ?_)) (by norm_num))
        have hW_diff :
            q ω₁ * q ω₂ * (A ω₁ - A ω₂) * (W ω₁ - W ω₂) -
              2 * lam * b4 * (q ω₁ * q ω₂ * (A ω₁ - A ω₂) ^ 2) =
              2 * lam * b * (q ω₁ * q ω₂) * ((A ω₁ - A ω₂) * (A4 ω₁ - A4 ω₂)) := by
          dsimp [W]; ring
        have h_extra_nn :
            0 ≤ 2 * lam * b * (q ω₁ * q ω₂) * ((A ω₁ - A ω₂) * (A4 ω₁ - A4 ω₂)) :=
          mul_nonneg (by have := hq_nn ω₁; have := hq_nn ω₂; positivity) (h_comono ω₁ ω₂)
        linarith
      -- Lower bound `(1/2) ∑ q(ω₁) q(ω₂) (A ω₁ - A ω₂)² = Var_q(A) ≥ exp(-8 lam) v₀`:
      have h_var_pair : ∀ (r : Ω → ℝ), (∑ ω : Ω, r ω) = 1 →
          (1 / 2 : ℝ) * (∑ ω₁ : Ω, ∑ ω₂ : Ω, r ω₁ * r ω₂ * (A ω₁ - A ω₂) ^ 2) =
            ∑ ω : Ω, r ω * (A ω - ∑ ω' : Ω, r ω' * A ω') ^ 2 := by
        intro r hr
        have h1 : ∀ ω₁ ω₂ : Ω,
            r ω₁ * r ω₂ * (A ω₁ - A ω₂) ^ 2 =
              (r ω₁ * (A ω₁) ^ 2) * r ω₂ + r ω₁ * (r ω₂ * (A ω₂) ^ 2) -
              2 * ((r ω₁ * A ω₁) * (r ω₂ * A ω₂)) := fun _ _ => by ring
        have h2 : ∀ ω : Ω,
            r ω * (A ω - ∑ ω' : Ω, r ω' * A ω') ^ 2 =
              r ω * (A ω) ^ 2 - (2 * (∑ ω' : Ω, r ω' * A ω')) * (r ω * A ω) +
              (∑ ω' : Ω, r ω' * A ω') ^ 2 * r ω := fun _ => by ring
        simp only [h1, h2, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, hr]
        ring
      have h_var_min : ∀ c : ℝ,
          v₀ ≤ ∑ ω : Ω, p ω * (A ω - c) ^ 2 := by
        intro c
        let μ := ∑ ω' : Ω, p ω' * A ω'
        have hid :
            (∑ ω : Ω, p ω * (A ω - c) ^ 2) - v₀ = (μ - c) ^ 2 := by
          have hv₀_eq : v₀ = ∑ ω : Ω, p ω * (A ω - μ) ^ 2 := rfl
          have h_pt : ∀ ω : Ω,
              p ω * (A ω - c) ^ 2 - p ω * (A ω - μ) ^ 2 =
                2 * (μ - c) * (p ω * A ω) + (c ^ 2 - μ ^ 2) * p ω := fun _ => by ring
          rw [hv₀_eq, ← Finset.sum_sub_distrib]
          simp_rw [h_pt, Finset.sum_add_distrib, ← Finset.mul_sum, hp_sum]
          ring
        have := sq_nonneg (μ - c)
        linarith
      have h_var_q_ge :
          Real.exp (-8 * lam) * v₀ ≤
            (1 / 2 : ℝ) * (∑ ω₁ : Ω, ∑ ω₂ : Ω, q ω₁ * q ω₂ * (A ω₁ - A ω₂) ^ 2) := by
        rw [h_var_pair q hq_sum]
        let μ_q := ∑ ω' : Ω, q ω' * A ω'
        calc
          Real.exp (-8 * lam) * v₀
              ≤ Real.exp (-8 * lam) * (∑ ω : Ω, p ω * (A ω - μ_q) ^ 2) :=
            mul_le_mul_of_nonneg_left (h_var_min μ_q) (le_of_lt (Real.exp_pos _))
          _ = ∑ ω : Ω, (Real.exp (-8 * lam) * p ω) * (A ω - μ_q) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun ω _ => by ring)
          _ ≤ ∑ ω : Ω, q ω * (A ω - μ_q) ^ 2 :=
            Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_right (hq_ge ω) (sq_nonneg _))
      have hb4_nn : 0 ≤ 2 * lam * b4 := by dsimp [b4]; positivity
      have h_comb := mul_le_mul_of_nonneg_left h_var_q_ge hb4_nn
      rw [h_cheb_id]
      linarith
    -- Integrate on `s ∈ [0, 1]` using `monotoneOn_of_deriv_nonneg`:
    let F_lin : ℝ → ℝ := fun s =>
      (E_s 0 - E_s s) - (2 * lam * b4 * Real.exp (-8 * lam) * v₀) * s
    have hF_deriv : ∀ s : ℝ,
        HasDerivAt F_lin
          (-(((∑ ω : Ω, -(p ω * Real.exp (-s * W ω) * A ω * W ω)) * D_s s -
            N_s s * (∑ ω : Ω, -(p ω * Real.exp (-s * W ω) * W ω))) / (D_s s) ^ 2) -
            2 * lam * b4 * Real.exp (-8 * lam) * v₀) s := by
      intro s
      have h1 : HasDerivAt (fun t => E_s 0 - E_s t)
          (-(((∑ ω : Ω, -(p ω * Real.exp (-s * W ω) * A ω * W ω)) * D_s s -
            N_s s * (∑ ω : Ω, -(p ω * Real.exp (-s * W ω) * W ω))) / (D_s s) ^ 2)) s := by
        convert (hasDerivAt_const s (E_s 0)).sub (hE_deriv s) using 1; ring
      have h2 : HasDerivAt (fun t => (2 * lam * b4 * Real.exp (-8 * lam) * v₀) * t)
          (2 * lam * b4 * Real.exp (-8 * lam) * v₀) s :=
        ((hasDerivAt_id' s).const_mul (2 * lam * b4 * Real.exp (-8 * lam) * v₀)).congr_deriv (by ring)
      exact h1.sub h2
    have hF_mono : MonotoneOn F_lin (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun s _ => (hF_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (hF_deriv s).differentiableAt.differentiableWithinAt) ?_
      intro s hs; rw [(hF_deriv s).deriv]
      linarith [h_slope s (interior_subset hs)]
    have hF_ge := hF_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    dsimp [F_lin] at hF_ge
    have hE0 : E_s 0 = μ_0 := by
      dsimp [E_s, N_s, D_s, μ_0]; simp [hp_sum]
    have hE1 : E_s 1 = μ_θ := by
      dsimp [E_s, N_s, D_s, μ_θ, Z_θ]
      congr 1 <;> (refine Finset.sum_congr rfl (fun ω _ => ?_); simp)
    have h_diff_ge : 2 * lam * b4 * Real.exp (-8 * lam) * v₀ ≤ μ_0 - μ_θ := by
      linarith
    have h_sqrt_pos : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ0
    have h_num_ge : lam * Real.exp (-8 * lam) * v₀ * Real.sqrt θ ≤ μ_0 - μ_θ := by
      have h1 : lam * Real.exp (-8 * lam) * v₀ * Real.sqrt θ =
          2 * lam * (Real.sqrt θ / 2) * Real.exp (-8 * lam) * v₀ := by ring
      have h2 : 2 * lam * (Real.sqrt θ / 2) * Real.exp (-8 * lam) * v₀ ≤
          2 * lam * b4 * Real.exp (-8 * lam) * v₀ := by
        have hc : 0 ≤ 2 * lam * Real.exp (-8 * lam) * v₀ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hb4_ge hc]
      linarith
    rw [div_le_div_iff₀ h_sqrt_pos hθ0]
    have h_sq_θ : θ = Real.sqrt θ * Real.sqrt θ := by
      rw [← sq, Real.sq_sqrt (le_of_lt hθ0)]
    calc
      lam * Real.exp (-8 * lam) * v₀ * θ
          = (lam * Real.exp (-8 * lam) * v₀ * Real.sqrt θ) * Real.sqrt θ := by
            conv_lhs => rw [h_sq_θ]
            ring
      _ ≤ (μ_0 - μ_θ) * Real.sqrt θ :=
          mul_le_mul_of_nonneg_right h_num_ge (le_of_lt h_sqrt_pos)
  refine ⟨h_main, ?_⟩
  intro M hM
  let c₀ := lam * Real.exp (-8 * lam) * v₀
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let θ₀ := min (1 : ℝ) ((c₀ / (M + 1)) ^ 2)
  have hθ₀_pos : 0 < θ₀ := by dsimp [θ₀]; positivity
  have hθ₀_le1 : θ₀ ≤ 1 := min_le_left _ _
  have hθ₀_le_sq : θ₀ ≤ (c₀ / (M + 1)) ^ 2 := min_le_right _ _
  refine ⟨θ₀, hθ₀_pos, hθ₀_le1, ?_⟩
  have hm := (h_main θ₀ hθ₀_pos hθ₀_le1).2
  have h_sqrt_le : Real.sqrt θ₀ ≤ c₀ / (M + 1) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ c₀ / (M + 1))]
    exact Real.sqrt_le_sqrt hθ₀_le_sq
  have h_quot_ge : M + 1 ≤ c₀ / Real.sqrt θ₀ := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hθ₀_pos)]
    have hmul := mul_le_mul_of_nonneg_left h_sqrt_le (by positivity : 0 ≤ M + 1)
    have hcancel : (M + 1) * (c₀ / (M + 1)) = c₀ := by field_simp [ne_of_gt (by positivity : 0 < M + 1)]
    linarith
  linarith

/-- Sharp `(1/2) ‖V‖_∞` exponential-tilt total-variation bound (`2×` sharper than `‖V‖_∞` in
`Lemma 8.1` Eq. 8.3) and covariance total-variation stability inequality:
1. For any probability mass function `P` on a finite space `Ω` and bounded potential `|V ω| ≤ a`,
   the tilted probability law `Q(ω) = P(ω) exp(-V(ω)) / Z` satisfies
   `‖Q - P‖_TV = (1 / 2) ∑_ω |Q(ω) - P(ω)| ≤ a / 2`.
2. For any two probability distributions `P, Q` on `Ω` and bounded observables `|h ω| ≤ M_h`,
   `|g ω| ≤ M_g`, `|Cov_Q(h, g) - Cov_P(h, g)| ≤ 6 M_h M_g ‖Q - P‖_TV`. -/
public theorem sharp_exponential_tilt_tv_half_norm_and_covariance_stability
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] :
    (∀ (P V : Ω → ℝ) (a : ℝ),
      (∀ ω, 0 ≤ P ω) →
      (∑ ω : Ω, P ω) = 1 →
      0 ≤ a →
      (∀ ω, |V ω| ≤ a) →
      let Z := ∑ ω : Ω, P ω * Real.exp (-V ω)
      let Q : Ω → ℝ := fun ω => (P ω * Real.exp (-V ω)) / Z
      (1 / 2 : ℝ) * (∑ ω : Ω, |Q ω - P ω|) ≤ a / 2) ∧
    (∀ (P Q h g : Ω → ℝ) (M_h M_g : ℝ),
      (∀ ω, 0 ≤ P ω) → (∑ ω : Ω, P ω) = 1 →
      (∀ ω, 0 ≤ Q ω) → (∑ ω : Ω, Q ω) = 1 →
      0 ≤ M_h → (∀ ω, |h ω| ≤ M_h) →
      0 ≤ M_g → (∀ ω, |g ω| ≤ M_g) →
      let covP := (∑ ω : Ω, P ω * (h ω * g ω)) - (∑ ω : Ω, P ω * h ω) * (∑ ω : Ω, P ω * g ω)
      let covQ := (∑ ω : Ω, Q ω * (h ω * g ω)) - (∑ ω : Ω, Q ω * h ω) * (∑ ω : Ω, Q ω * g ω)
      |covQ - covP| ≤ 6 * M_h * M_g * ((1 / 2 : ℝ) * (∑ ω : Ω, |Q ω - P ω|))) := by
  refine ⟨?_, ?_⟩
  · intro P V a hP_nn hP_sum ha_nn hV_abs Z Q
    let Bplus := Finset.univ.filter (fun ω : Ω => P ω ≤ Q ω)
    let Bminus := Finset.univ.filter (fun ω : Ω => ¬ (P ω ≤ Q ω))
    have hZ_pos_tau : ∀ τ : ℝ, 0 < ∑ ω : Ω, P ω * Real.exp (-τ * V ω) := by
      intro τ
      have h_le : (∑ ω : Ω, P ω * Real.exp (-|τ| * a)) ≤ ∑ ω : Ω, P ω * Real.exp (-τ * V ω) := by
        refine Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hP_nn ω))
        have h_abs : |τ * V ω| ≤ |τ| * a := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hV_abs ω) (abs_nonneg τ)
        linarith [(abs_le.mp h_abs).2]
      rw [← Finset.sum_mul, hP_sum, one_mul] at h_le
      exact lt_of_lt_of_le (Real.exp_pos _) h_le
    have hQ_sum : (∑ ω : Ω, Q ω) = 1 := by
      have hZ_pos : 0 < Z := by simpa [Z] using hZ_pos_tau 1
      dsimp [Q]
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt hZ_pos)
    have h_disj_B : Disjoint Bplus Bminus :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    have h_union_B : Bplus ∪ Bminus = Finset.univ := by
      ext ω; simp [Bplus, Bminus]; exact le_or_gt (P ω) (Q ω)
    -- Discrete Scheffé identity `(1/2) ∑ |Q - P| = ∑_{ω ∈ Bplus} (Q ω - P ω)`:
    have h_scheffe :
        (1 / 2 : ℝ) * (∑ ω : Ω, |Q ω - P ω|) = ∑ ω ∈ Bplus, (Q ω - P ω) := by
      have h_disj : Disjoint Bplus Bminus := h_disj_B
      have h_union : Bplus ∪ Bminus = Finset.univ := h_union_B
      have h_abs_split :
          (∑ ω : Ω, |Q ω - P ω|) =
            (∑ ω ∈ Bplus, (Q ω - P ω)) - (∑ ω ∈ Bminus, (Q ω - P ω)) := by
        rw [← h_union, Finset.sum_union h_disj]
        have s1 : (∑ ω ∈ Bplus, |Q ω - P ω|) = ∑ ω ∈ Bplus, (Q ω - P ω) := by
          refine Finset.sum_congr rfl (fun ω hω => abs_of_nonneg ?_)
          have := (Finset.mem_filter.mp hω).2; linarith
        have s2 : (∑ ω ∈ Bminus, |Q ω - P ω|) = -(∑ ω ∈ Bminus, (Q ω - P ω)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun ω hω => ?_)
          have := not_le.mp (Finset.mem_filter.mp hω).2
          rw [abs_of_neg (by linarith)]
        linarith
      have h_zero_split :
          (∑ ω ∈ Bplus, (Q ω - P ω)) + (∑ ω ∈ Bminus, (Q ω - P ω)) = 0 := by
        rw [← Finset.sum_union h_disj, h_union, Finset.sum_sub_distrib, hQ_sum, hP_sum, sub_self]
      linarith
    -- Differentiate `G(τ) = (∑_{ω ∈ Bplus} P(ω) exp(-τ V(ω))) / (∑_ω P(ω) exp(-τ V(ω)))` on `[0, 1]`:
    let NB : ℝ → ℝ := fun τ => ∑ ω ∈ Bplus, P ω * Real.exp (-τ * V ω)
    let DB : ℝ → ℝ := fun τ => ∑ ω : Ω, P ω * Real.exp (-τ * V ω)
    let GB : ℝ → ℝ := fun τ => NB τ / DB τ
    have hNB_deriv : ∀ τ : ℝ,
        HasDerivAt NB (∑ ω ∈ Bplus, -(P ω * Real.exp (-τ * V ω) * V ω)) τ := by
      intro τ; dsimp [NB]
      refine HasDerivAt.fun_sum (fun ω _ => ?_)
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t * V ω))
          (Real.exp (-τ * V ω) * (-V ω)) τ := by
        have hlin : HasDerivAt (fun t : ℝ => -t * V ω) (-V ω) τ :=
          (((hasDerivAt_id' τ).neg).mul_const (V ω)).congr_deriv (by ring)
        exact (Real.hasDerivAt_exp (-τ * V ω)).comp τ hlin
      exact (hexp.const_mul (P ω)).congr_deriv (by ring)
    have hDB_deriv : ∀ τ : ℝ,
        HasDerivAt DB (∑ ω : Ω, -(P ω * Real.exp (-τ * V ω) * V ω)) τ := by
      intro τ; dsimp [DB]
      refine HasDerivAt.fun_sum (fun ω _ => ?_)
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t * V ω))
          (Real.exp (-τ * V ω) * (-V ω)) τ := by
        have hlin : HasDerivAt (fun t : ℝ => -t * V ω) (-V ω) τ :=
          (((hasDerivAt_id' τ).neg).mul_const (V ω)).congr_deriv (by ring)
        exact (Real.hasDerivAt_exp (-τ * V ω)).comp τ hlin
      exact (hexp.const_mul (P ω)).congr_deriv (by ring)
    have hGB_deriv : ∀ τ : ℝ,
        HasDerivAt GB
          (((∑ ω ∈ Bplus, -(P ω * Real.exp (-τ * V ω) * V ω)) * DB τ -
            NB τ * (∑ ω : Ω, -(P ω * Real.exp (-τ * V ω) * V ω))) / (DB τ) ^ 2) τ :=
      fun τ => (hNB_deriv τ).div (hDB_deriv τ) (ne_of_gt (hZ_pos_tau τ))
    have hGB_slope : ∀ τ : ℝ,
        (((∑ ω ∈ Bplus, -(P ω * Real.exp (-τ * V ω) * V ω)) * DB τ -
          NB τ * (∑ ω : Ω, -(P ω * Real.exp (-τ * V ω) * V ω))) / (DB τ) ^ 2) ≤ a / 2 := by
      intro τ
      let Pτ : Ω → ℝ := fun ω => (P ω * Real.exp (-τ * V ω)) / DB τ
      have hPτ_nn : ∀ ω, 0 ≤ Pτ ω := fun ω =>
        div_nonneg (mul_nonneg (hP_nn ω) (le_of_lt (Real.exp_pos _))) (le_of_lt (hZ_pos_tau τ))
      have hPτ_sum : (∑ ω : Ω, Pτ ω) = 1 := by
        dsimp [Pτ]; rw [← Finset.sum_div]; exact div_self (ne_of_gt (hZ_pos_tau τ))
      have hGB_eq : GB τ = ∑ ω ∈ Bplus, Pτ ω := by
        dsimp [GB, NB, Pτ]; rw [Finset.sum_div]
      have h_disj : Disjoint Bplus Bminus := h_disj_B
      have h_union : Bplus ∪ Bminus = Finset.univ := h_union_B
      have h_comp_sum : (∑ ω ∈ Bminus, Pτ ω) = 1 - GB τ := by
        have : (∑ ω ∈ Bplus, Pτ ω) + (∑ ω ∈ Bminus, Pτ ω) = 1 := by
          rw [← Finset.sum_union h_disj, h_union, hPτ_sum]
        linarith
      have hGB_01 : 0 ≤ GB τ ∧ GB τ ≤ 1 := by
        refine ⟨?_, ?_⟩
        · rw [hGB_eq]; exact Finset.sum_nonneg (fun ω _ => hPτ_nn ω)
        · have : 0 ≤ ∑ ω ∈ Bminus, Pτ ω := Finset.sum_nonneg (fun ω _ => hPτ_nn ω)
          linarith
      have h_deriv_split :
          (((∑ ω ∈ Bplus, -(P ω * Real.exp (-τ * V ω) * V ω)) * DB τ -
            NB τ * (∑ ω : Ω, -(P ω * Real.exp (-τ * V ω) * V ω))) / (DB τ) ^ 2) =
          (1 - GB τ) * (∑ ω ∈ Bplus, Pτ ω * (-V ω)) +
            GB τ * (∑ ω ∈ Bminus, Pτ ω * V ω) := by
        have hD_ne : DB τ ≠ 0 := ne_of_gt (hZ_pos_tau τ)
        have h_all_V :
            (∑ ω : Ω, -(P ω * Real.exp (-τ * V ω) * V ω)) =
              (∑ ω ∈ Bplus, -(P ω * Real.exp (-τ * V ω) * V ω)) +
                (∑ ω ∈ Bminus, -(P ω * Real.exp (-τ * V ω) * V ω)) := by
          rw [← h_union, Finset.sum_union h_disj]
        rw [h_all_V]
        dsimp [GB, Pτ]
        have s1 : (∑ ω ∈ Bplus, P ω * Real.exp (-τ * V ω) / DB τ * (-V ω)) =
            (∑ ω ∈ Bplus, -(P ω * Real.exp (-τ * V ω) * V ω)) / DB τ := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun ω _ => by ring)
        have s2 : (∑ ω ∈ Bminus, P ω * Real.exp (-τ * V ω) / DB τ * V ω) =
            -(∑ ω ∈ Bminus, -(P ω * Real.exp (-τ * V ω) * V ω)) / DB τ := by
          rw [← Finset.sum_neg_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl (fun ω _ => by ring)
        rw [s1, s2]
        field_simp [hD_ne]
        ring
      rw [h_deriv_split]
      have hb1 : (∑ ω ∈ Bplus, Pτ ω * (-V ω)) ≤ (GB τ) * a := by
        rw [hGB_eq, Finset.sum_mul]
        refine Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left ?_ (hPτ_nn ω))
        linarith [(abs_le.mp (hV_abs ω)).1]
      have hb2 : (∑ ω ∈ Bminus, Pτ ω * V ω) ≤ (1 - GB τ) * a := by
        rw [← h_comp_sum, Finset.sum_mul]
        refine Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left ?_ (hPτ_nn ω))
        exact (abs_le.mp (hV_abs ω)).2
      have h_quad : 2 * GB τ * (1 - GB τ) ≤ 1 / 2 := by
        have := sq_nonneg (GB τ - 1 / 2)
        linarith
      have h_p1 : (1 - GB τ) * (∑ ω ∈ Bplus, Pτ ω * (-V ω)) ≤ (1 - GB τ) * (GB τ * a) :=
        mul_le_mul_of_nonneg_left hb1 (by linarith)
      have h_p2 : GB τ * (∑ ω ∈ Bminus, Pτ ω * V ω) ≤ GB τ * ((1 - GB τ) * a) :=
        mul_le_mul_of_nonneg_left hb2 hGB_01.1
      have h_sum_le :
          (1 - GB τ) * (GB τ * a) + GB τ * ((1 - GB τ) * a) ≤ (1 / 2) * a := by
        have hid : (1 - GB τ) * (GB τ * a) + GB τ * ((1 - GB τ) * a) =
            (2 * GB τ * (1 - GB τ)) * a := by ring
        rw [hid]
        exact mul_le_mul_of_nonneg_right h_quad ha_nn
      linarith
    let H_lin : ℝ → ℝ := fun τ => (a / 2) * τ - GB τ
    have hH_deriv : ∀ τ : ℝ,
        HasDerivAt H_lin
          (a / 2 - (((∑ ω ∈ Bplus, -(P ω * Real.exp (-τ * V ω) * V ω)) * DB τ -
            NB τ * (∑ ω : Ω, -(P ω * Real.exp (-τ * V ω) * V ω))) / (DB τ) ^ 2)) τ := by
      intro τ
      have hl : HasDerivAt (fun t => (a / 2) * t) (a / 2) τ :=
        ((hasDerivAt_id' τ).const_mul (a / 2)).congr_deriv (by ring)
      exact hl.sub (hGB_deriv τ)
    have hH_mono : MonotoneOn H_lin (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun τ _ => (hH_deriv τ).continuousAt.continuousWithinAt)
        (fun τ _ => (hH_deriv τ).differentiableAt.differentiableWithinAt) ?_
      intro τ _; rw [(hH_deriv τ).deriv]; linarith [hGB_slope τ]
    have hH_ge := hH_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    dsimp [H_lin] at hH_ge
    have hGB0 : GB 0 = ∑ ω ∈ Bplus, P ω := by
      dsimp [GB, NB, DB]; simp [hP_sum]
    have hGB1 : GB 1 = ∑ ω ∈ Bplus, Q ω := by
      dsimp [GB, NB, DB, Q, Z]; simp [Finset.sum_div]
    rw [h_scheffe, Finset.sum_sub_distrib]
    linarith
  · intro P Q h g M_h M_g hP_nn hP_sum hQ_nn hQ_sum hMh hh hMg hg covP covQ
    let tv := (1 / 2 : ℝ) * (∑ ω : Ω, |Q ω - P ω|)
    have h_exp_diff : ∀ (f : Ω → ℝ) (Mf : ℝ),
        0 ≤ Mf → (∀ ω, |f ω| ≤ Mf) →
        |(∑ ω : Ω, Q ω * f ω) - (∑ ω : Ω, P ω * f ω)| ≤ 2 * Mf * tv := by
      intro f Mf _hMf hf
      rw [← Finset.sum_sub_distrib]
      calc
        |∑ ω : Ω, (Q ω * f ω - P ω * f ω)|
            ≤ ∑ ω : Ω, |Q ω * f ω - P ω * f ω| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ ω : Ω, |Q ω - P ω| * |f ω| := by
          refine Finset.sum_congr rfl (fun ω _ => by rw [← sub_mul, abs_mul])
        _ ≤ ∑ ω : Ω, |Q ω - P ω| * Mf :=
          Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hf ω) (abs_nonneg _))
        _ = 2 * Mf * tv := by rw [← Finset.sum_mul]; dsimp [tv]; ring
    have h_exp_bound : ∀ (R f : Ω → ℝ) (Mf : ℝ),
        (∀ ω, 0 ≤ R ω) → (∑ ω : Ω, R ω) = 1 → (∀ ω, |f ω| ≤ Mf) →
        |∑ ω : Ω, R ω * f ω| ≤ Mf := by
      intro R f Mf hR_nn hR_sum hf
      calc
        |∑ ω : Ω, R ω * f ω| ≤ ∑ ω : Ω, |R ω * f ω| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ ω : Ω, R ω * |f ω| :=
          Finset.sum_congr rfl (fun ω _ => by rw [abs_mul, abs_of_nonneg (hR_nn ω)])
        _ ≤ ∑ ω : Ω, R ω * Mf :=
          Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hf ω) (hR_nn ω))
        _ = Mf := by rw [← Finset.sum_mul, hR_sum, one_mul]
    have d1 := h_exp_diff (fun ω => h ω * g ω) (M_h * M_g) (mul_nonneg hMh hMg)
      (fun ω => by rw [abs_mul]; exact mul_le_mul (hh ω) (hg ω) (abs_nonneg _) hMh)
    have dh := h_exp_diff h M_h hMh hh
    have dg := h_exp_diff g M_g hMg hg
    have bQh := h_exp_bound Q h M_h hQ_nn hQ_sum hh
    have bPg := h_exp_bound P g M_g hP_nn hP_sum hg
    have h_decomp :
        covQ - covP =
          ((∑ ω : Ω, Q ω * (h ω * g ω)) - (∑ ω : Ω, P ω * (h ω * g ω))) -
            (∑ ω : Ω, Q ω * h ω) * ((∑ ω : Ω, Q ω * g ω) - (∑ ω : Ω, P ω * g ω)) -
            ((∑ ω : Ω, Q ω * h ω) - (∑ ω : Ω, P ω * h ω)) * (∑ ω : Ω, P ω * g ω) := by
      dsimp [covQ, covP]; ring
    rw [h_decomp]
    have t2 : |(∑ ω : Ω, Q ω * h ω) * ((∑ ω : Ω, Q ω * g ω) - (∑ ω : Ω, P ω * g ω))| ≤
        M_h * (2 * M_g * tv) := by
      rw [abs_mul]; exact mul_le_mul bQh dg (abs_nonneg _) hMh
    have t3 : |((∑ ω : Ω, Q ω * h ω) - (∑ ω : Ω, P ω * h ω)) * (∑ ω : Ω, P ω * g ω)| ≤
        (2 * M_h * tv) * M_g := by
      rw [abs_mul]; exact mul_le_mul dh bPg (abs_nonneg _)
        (le_trans (abs_nonneg _) dh)
    have h_tri1 := abs_sub ((∑ ω : Ω, Q ω * (h ω * g ω)) - (∑ ω : Ω, P ω * (h ω * g ω)) -
      (∑ ω : Ω, Q ω * h ω) * ((∑ ω : Ω, Q ω * g ω) - (∑ ω : Ω, P ω * g ω)))
      (((∑ ω : Ω, Q ω * h ω) - (∑ ω : Ω, P ω * h ω)) * (∑ ω : Ω, P ω * g ω))
    have h_tri2 := abs_sub ((∑ ω : Ω, Q ω * (h ω * g ω)) - (∑ ω : Ω, P ω * (h ω * g ω)))
      ((∑ ω : Ω, Q ω * h ω) * ((∑ ω : Ω, Q ω * g ω) - (∑ ω : Ω, P ω * g ω)))
    dsimp [tv] at d1 t2 t3
    linarith

/-- `4×`-sharpened conditional Wasserstein influence perturbation bound (`Lemma 8.1` upgraded from
`6 a_e b_{ef} + l_{ef}` to `(3 / 2) a_e b_{ef} + l_{ef}`) and KP-only Total-Variation Dobrushin
landing (`Theorem 8.2` & `Theorem 9.1`):
1. Under base measure `p` on `Ω`, linearly interpolated reference potentials `U₀, U₁`
   (`|U₁ ω - U₀ ω| ≤ b_ef * r`) and perturbation potentials `V₀, V₁` (`|V₀ ω| ≤ a_e`, `|V₁ ω| ≤ a_e`,
   `|V₁ ω - V₀ ω| ≤ l_ef * r`), every centered 1-Lipschitz test function `|h ω| ≤ D_G / 2` satisfies
   `|(𝔼_{Q₁}[h] - 𝔼_{Q₀}[h]) - (𝔼_{P₁}[h] - 𝔼_{P₀}[h])| ≤ D_G * ((3 / 2) * a_e * b_ef + l_ef) * r`
   (and in particular `≤ D_G * (6 * a_e * b_ef + l_ef) * r`).
2. For any `w, α, b : ℝ` with `0 ≤ b` and `0 < w - α * b`, every polymer size `n : ℕ` satisfies
   `(b * (n : ℝ)) * exp(-(w - α * b) * n) ≤ b / (exp 1 * (w - α * b))`, and under reference
   contraction `C_land ≤ 1 - 2 δ` and KP-only total-variation perturbation
   `q₀ * (6 * B_osc + 2 * c_wb) * ε_KP ≤ δ`, the effective TV influence norm satisfies `C_land + E_TV ≤ 1 - δ`. -/
public theorem conditional_wasserstein_influence_perturbation_and_tv_kp_landing :
    (∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
      (p U₀ U₁ V₀ V₁ h : Ω → ℝ) (a_e b_ef l_ef r D_G : ℝ),
      (∀ ω, 0 ≤ p ω) → (∑ ω : Ω, p ω) = 1 →
      0 ≤ a_e → 0 ≤ b_ef → 0 ≤ l_ef → 0 ≤ r → 0 ≤ D_G →
      (∀ ω, |V₀ ω| ≤ a_e) → (∀ ω, |V₁ ω| ≤ a_e) →
      (∀ ω, |U₁ ω - U₀ ω| ≤ b_ef * r) →
      (∀ ω, |V₁ ω - V₀ ω| ≤ l_ef * r) →
      (∀ ω, |h ω| ≤ D_G / 2) →
      let P₀h := (∑ ω : Ω, p ω * Real.exp (-U₀ ω) * h ω) / (∑ ω : Ω, p ω * Real.exp (-U₀ ω))
      let P₁h := (∑ ω : Ω, p ω * Real.exp (-U₁ ω) * h ω) / (∑ ω : Ω, p ω * Real.exp (-U₁ ω))
      let Q₀h := (∑ ω : Ω, p ω * Real.exp (-U₀ ω - V₀ ω) * h ω) /
        (∑ ω : Ω, p ω * Real.exp (-U₀ ω - V₀ ω))
      let Q₁h := (∑ ω : Ω, p ω * Real.exp (-U₁ ω - V₁ ω) * h ω) /
        (∑ ω : Ω, p ω * Real.exp (-U₁ ω - V₁ ω))
      |(Q₁h - Q₀h) - (P₁h - P₀h)| ≤ D_G * ((3 / 2 : ℝ) * a_e * b_ef + l_ef) * r ∧
        D_G * ((3 / 2 : ℝ) * a_e * b_ef + l_ef) * r ≤ D_G * (6 * a_e * b_ef + l_ef) * r) ∧
    (∀ (w α b : ℝ) (n : ℕ),
      0 ≤ b → 0 < w - α * b →
      (b * (n : ℝ)) * Real.exp (-(w - α * b) * (n : ℝ)) ≤ b / (Real.exp 1 * (w - α * b))) ∧
    (∀ (C_land E_TV q₀ B_osc c_wb ε_KP δ : ℝ),
      C_land ≤ 1 - 2 * δ →
      E_TV ≤ q₀ * (6 * B_osc + 2 * c_wb) * ε_KP →
      q₀ * (6 * B_osc + 2 * c_wb) * ε_KP ≤ δ →
      C_land + E_TV ≤ 1 - δ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ _ p U₀ U₁ V₀ V₁ h a_e b_ef l_ef r D_G
      hp_nn hp_sum ha hb hl hr hDG hV₀ hV₁ hdU hdV hh P₀h P₁h Q₀h Q₁h
    have h_tight_le :
        D_G * ((3 / 2 : ℝ) * a_e * b_ef + l_ef) * r ≤ D_G * (6 * a_e * b_ef + l_ef) * r := by
      have : 0 ≤ D_G * a_e * b_ef * r := by positivity
      linarith
    -- Existence of at least one `ω₀` with `0 < p ω₀` since `∑ p = 1`:
    have hp_exists_pos : ∃ ω₀ : Ω, 0 < p ω₀ := by
      by_contra h_all
      simp only [not_exists, not_lt] at h_all
      have hall0 : ∀ ω : Ω, p ω = 0 := fun ω => le_antisymm (h_all ω) (hp_nn ω)
      have : (∑ ω : Ω, p ω) = 0 := by simp [hall0]
      linarith
    let dU : Ω → ℝ := fun ω => U₁ ω - U₀ ω
    let dV : Ω → ℝ := fun ω => V₁ ω - V₀ ω
    let Uτ : ℝ → Ω → ℝ := fun τ ω => (1 - τ) * U₀ ω + τ * U₁ ω
    let Vτ : ℝ → Ω → ℝ := fun τ ω => (1 - τ) * V₀ ω + τ * V₁ ω
    have hZ_pos : ∀ W : Ω → ℝ, 0 < ∑ ω : Ω, p ω * Real.exp (W ω) := by
      intro W
      rcases hp_exists_pos with ⟨ω₀, hω₀⟩
      exact lt_of_lt_of_le (mul_pos hω₀ (Real.exp_pos _))
        (Finset.single_le_sum (fun ω _ => mul_nonneg (hp_nn ω) (le_of_lt (Real.exp_pos _)))
          (Finset.mem_univ ω₀))
    let NP : ℝ → ℝ := fun τ => ∑ ω : Ω, p ω * Real.exp (-Uτ τ ω) * h ω
    let DP : ℝ → ℝ := fun τ => ∑ ω : Ω, p ω * Real.exp (-Uτ τ ω)
    let NQ : ℝ → ℝ := fun τ => ∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * h ω
    let DQ : ℝ → ℝ := fun τ => ∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω)
    let Δ : ℝ → ℝ := fun τ => NQ τ / DQ τ - NP τ / DP τ
    have hNP_d : ∀ τ : ℝ,
        HasDerivAt NP (∑ ω : Ω, -(p ω * Real.exp (-Uτ τ ω) * h ω * dU ω)) τ := by
      intro τ; dsimp [NP]
      refine HasDerivAt.fun_sum (fun ω _ => ?_)
      have hl_u : HasDerivAt (fun t : ℝ => -Uτ t ω) (-dU ω) τ := by
        dsimp [Uτ, dU]
        exact (((((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id' τ)).mul_const (U₀ ω)).add
          ((hasDerivAt_id' τ).mul_const (U₁ ω))).neg).congr_deriv (by ring)
      exact ((((Real.hasDerivAt_exp _).comp τ hl_u).const_mul (p ω)).mul_const (h ω)).congr_deriv
        (by ring)
    have hDP_d : ∀ τ : ℝ,
        HasDerivAt DP (∑ ω : Ω, -(p ω * Real.exp (-Uτ τ ω) * dU ω)) τ := by
      intro τ; dsimp [DP]
      refine HasDerivAt.fun_sum (fun ω _ => ?_)
      have hl_u : HasDerivAt (fun t : ℝ => -Uτ t ω) (-dU ω) τ := by
        dsimp [Uτ, dU]
        exact (((((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id' τ)).mul_const (U₀ ω)).add
          ((hasDerivAt_id' τ).mul_const (U₁ ω))).neg).congr_deriv (by ring)
      exact (((Real.hasDerivAt_exp _).comp τ hl_u).const_mul (p ω)).congr_deriv (by ring)
    have hNQ_d : ∀ τ : ℝ,
        HasDerivAt NQ (∑ ω : Ω, -(p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * h ω * (dU ω + dV ω))) τ := by
      intro τ; dsimp [NQ]
      refine HasDerivAt.fun_sum (fun ω _ => ?_)
      have hl_uv : HasDerivAt (fun t : ℝ => -Uτ t ω - Vτ t ω) (-(dU ω + dV ω)) τ := by
        dsimp [Uτ, Vτ, dU, dV]
        have hu : HasDerivAt (fun t : ℝ => (1 - t) * U₀ ω + t * U₁ ω) (U₁ ω - U₀ ω) τ :=
          ((((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id' τ)).mul_const (U₀ ω)).add
            ((hasDerivAt_id' τ).mul_const (U₁ ω))).congr_deriv (by ring)
        have hv : HasDerivAt (fun t : ℝ => (1 - t) * V₀ ω + t * V₁ ω) (V₁ ω - V₀ ω) τ :=
          ((((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id' τ)).mul_const (V₀ ω)).add
            ((hasDerivAt_id' τ).mul_const (V₁ ω))).congr_deriv (by ring)
        exact ((hu.neg).sub hv).congr_deriv (by ring)
      exact ((((Real.hasDerivAt_exp _).comp τ hl_uv).const_mul (p ω)).mul_const (h ω)).congr_deriv
        (by ring)
    have hDQ_d : ∀ τ : ℝ,
        HasDerivAt DQ (∑ ω : Ω, -(p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * (dU ω + dV ω))) τ := by
      intro τ; dsimp [DQ]
      refine HasDerivAt.fun_sum (fun ω _ => ?_)
      have hl_uv : HasDerivAt (fun t : ℝ => -Uτ t ω - Vτ t ω) (-(dU ω + dV ω)) τ := by
        dsimp [Uτ, Vτ, dU, dV]
        have hu : HasDerivAt (fun t : ℝ => (1 - t) * U₀ ω + t * U₁ ω) (U₁ ω - U₀ ω) τ :=
          ((((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id' τ)).mul_const (U₀ ω)).add
            ((hasDerivAt_id' τ).mul_const (U₁ ω))).congr_deriv (by ring)
        have hv : HasDerivAt (fun t : ℝ => (1 - t) * V₀ ω + t * V₁ ω) (V₁ ω - V₀ ω) τ :=
          ((((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_id' τ)).mul_const (V₀ ω)).add
            ((hasDerivAt_id' τ).mul_const (V₁ ω))).congr_deriv (by ring)
        exact ((hu.neg).sub hv).congr_deriv (by ring)
      exact (((Real.hasDerivAt_exp _).comp τ hl_uv).const_mul (p ω)).congr_deriv (by ring)
    let Δ' : ℝ → ℝ := fun τ =>
      (((∑ ω : Ω, -(p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * h ω * (dU ω + dV ω))) * DQ τ -
        NQ τ * (∑ ω : Ω, -(p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * (dU ω + dV ω)))) / (DQ τ) ^ 2) -
      (((∑ ω : Ω, -(p ω * Real.exp (-Uτ τ ω) * h ω * dU ω)) * DP τ -
        NP τ * (∑ ω : Ω, -(p ω * Real.exp (-Uτ τ ω) * dU ω))) / (DP τ) ^ 2)
    have hΔ_d : ∀ τ : ℝ, HasDerivAt Δ (Δ' τ) τ := fun τ =>
      ((hNQ_d τ).div (hDQ_d τ) (ne_of_gt (hZ_pos _))).sub
        ((hNP_d τ).div (hDP_d τ) (ne_of_gt (hZ_pos _)))
    -- Bound `|Δ'(τ)| ≤ D_G * ((3/2) * a_e * b_ef + l_ef) * r` for `τ ∈ [0, 1]`:
    have hΔ'_bound : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        |Δ' τ| ≤ D_G * ((3 / 2 : ℝ) * a_e * b_ef + l_ef) * r := by
      intro τ hτ
      let Pτ : Ω → ℝ := fun ω => (p ω * Real.exp (-Uτ τ ω)) / DP τ
      let Qτ : Ω → ℝ := fun ω => (p ω * Real.exp (-Uτ τ ω - Vτ τ ω)) / DQ τ
      have hDP_pos : 0 < DP τ := hZ_pos _
      have hDQ_pos : 0 < DQ τ := hZ_pos _
      have hPτ_nn : ∀ ω, 0 ≤ Pτ ω := fun ω =>
        div_nonneg (mul_nonneg (hp_nn ω) (le_of_lt (Real.exp_pos _))) (le_of_lt hDP_pos)
      have hPτ_sum : (∑ ω : Ω, Pτ ω) = 1 := by
        dsimp [Pτ]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hDP_pos)
      have hQτ_nn : ∀ ω, 0 ≤ Qτ ω := fun ω =>
        div_nonneg (mul_nonneg (hp_nn ω) (le_of_lt (Real.exp_pos _))) (le_of_lt hDQ_pos)
      have hQτ_sum : (∑ ω : Ω, Qτ ω) = 1 := by
        dsimp [Qτ]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hDQ_pos)
      -- Notice `Qτ` IS the exponential tilt of `Pτ` by `Vτ τ` with `|Vτ τ ω| ≤ a_e`!
      have hVτ_abs : ∀ ω : Ω, |Vτ τ ω| ≤ a_e := by
        intro ω; dsimp [Vτ]
        have h0 := abs_le.mp (hV₀ ω)
        have h1 := abs_le.mp (hV₁ ω)
        rw [abs_le]
        refine ⟨by nlinarith [hτ.1, hτ.2], by nlinarith [hτ.1, hτ.2]⟩
      have hQτ_tilt : ∀ ω : Ω,
          Qτ ω = (Pτ ω * Real.exp (-Vτ τ ω)) / (∑ ω' : Ω, Pτ ω' * Real.exp (-Vτ τ ω')) := by
        intro ω
        dsimp [Qτ, Pτ, DQ]
        have h_exp : ∀ ω' : Ω, Real.exp (-Uτ τ ω' - Vτ τ ω') =
            Real.exp (-Uτ τ ω') * Real.exp (-Vτ τ ω') := fun ω' => by
          rw [sub_eq_add_neg, Real.exp_add]
        simp_rw [h_exp]
        have h_sum_div :
            (∑ ω' : Ω, p ω' * Real.exp (-Uτ τ ω') / DP τ * Real.exp (-Vτ τ ω')) =
              (∑ ω' : Ω, p ω' * (Real.exp (-Uτ τ ω') * Real.exp (-Vτ τ ω'))) / DP τ := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun ω' _ => by ring)
        rw [h_sum_div]
        field_simp [ne_of_gt hDP_pos]
      have h_tv_le : (1 / 2 : ℝ) * (∑ ω : Ω, |Qτ ω - Pτ ω|) ≤ a_e / 2 := by
        have ht := (sharp_exponential_tilt_tv_half_norm_and_covariance_stability (Ω := Ω)).1
          Pτ (Vτ τ) a_e hPτ_nn hPτ_sum ha hVτ_abs
        simpa [← hQτ_tilt] using ht
      have h_cov_stab :=
        (sharp_exponential_tilt_tv_half_norm_and_covariance_stability (Ω := Ω)).2
          Pτ Qτ h dU (D_G / 2) (b_ef * r) hPτ_nn hPτ_sum hQτ_nn hQτ_sum
          (by positivity) hh (by positivity) hdU
      -- Also bound `|Cov_{Qτ}(h, dV)| ≤ D_G * l_ef * r`:
      have h_cov_dV :
          |(∑ ω : Ω, Qτ ω * (h ω * dV ω)) -
            (∑ ω : Ω, Qτ ω * h ω) * (∑ ω : Ω, Qτ ω * dV ω)| ≤ D_G * l_ef * r := by
        have b1 : |∑ ω : Ω, Qτ ω * (h ω * dV ω)| ≤ (D_G / 2) * (l_ef * r) := by
          calc
            |∑ ω : Ω, Qτ ω * (h ω * dV ω)| ≤ ∑ ω : Ω, |Qτ ω * (h ω * dV ω)| :=
              Finset.abs_sum_le_sum_abs _ _
            _ = ∑ ω : Ω, Qτ ω * (|h ω| * |dV ω|) :=
              Finset.sum_congr rfl (fun ω _ => by rw [abs_mul, abs_mul, abs_of_nonneg (hQτ_nn ω)])
            _ ≤ ∑ ω : Ω, Qτ ω * ((D_G / 2) * (l_ef * r)) :=
              Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left
                (mul_le_mul (hh ω) (hdV ω) (abs_nonneg _) (by positivity)) (hQτ_nn ω))
            _ = (D_G / 2) * (l_ef * r) := by rw [← Finset.sum_mul, hQτ_sum, one_mul]
        have bh : |∑ ω : Ω, Qτ ω * h ω| ≤ D_G / 2 := by
          calc
            |∑ ω : Ω, Qτ ω * h ω| ≤ ∑ ω : Ω, Qτ ω * |h ω| := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
              refine le_of_eq (Finset.sum_congr rfl (fun ω _ => by
                rw [abs_mul, abs_of_nonneg (hQτ_nn ω)]))
            _ ≤ ∑ ω : Ω, Qτ ω * (D_G / 2) :=
              Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hh ω) (hQτ_nn ω))
            _ = D_G / 2 := by rw [← Finset.sum_mul, hQτ_sum, one_mul]
        have bdV : |∑ ω : Ω, Qτ ω * dV ω| ≤ l_ef * r := by
          calc
            |∑ ω : Ω, Qτ ω * dV ω| ≤ ∑ ω : Ω, Qτ ω * |dV ω| := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
              refine le_of_eq (Finset.sum_congr rfl (fun ω _ => by
                rw [abs_mul, abs_of_nonneg (hQτ_nn ω)]))
            _ ≤ ∑ ω : Ω, Qτ ω * (l_ef * r) :=
              Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hdV ω) (hQτ_nn ω))
            _ = l_ef * r := by rw [← Finset.sum_mul, hQτ_sum, one_mul]
        have b2 : |(∑ ω : Ω, Qτ ω * h ω) * (∑ ω : Ω, Qτ ω * dV ω)| ≤ (D_G / 2) * (l_ef * r) := by
          rw [abs_mul]; exact mul_le_mul bh bdV (abs_nonneg _) (by positivity)
        have htri := abs_sub (∑ ω : Ω, Qτ ω * (h ω * dV ω))
          ((∑ ω : Ω, Qτ ω * h ω) * (∑ ω : Ω, Qτ ω * dV ω))
        linarith
      -- Relate `Δ' τ` to `-(Cov_{Qτ}(h, dU) - Cov_{Pτ}(h, dU)) - Cov_{Qτ}(h, dV)`:
      have hΔ'_id :
          Δ' τ =
            -(((∑ ω : Ω, Qτ ω * (h ω * dU ω)) -
                (∑ ω : Ω, Qτ ω * h ω) * (∑ ω : Ω, Qτ ω * dU ω)) -
              ((∑ ω : Ω, Pτ ω * (h ω * dU ω)) -
                (∑ ω : Ω, Pτ ω * h ω) * (∑ ω : Ω, Pτ ω * dU ω))) -
            ((∑ ω : Ω, Qτ ω * (h ω * dV ω)) -
              (∑ ω : Ω, Qτ ω * h ω) * (∑ ω : Ω, Qτ ω * dV ω)) := by
        dsimp [Δ', Qτ, Pτ, NQ, NP]
        have q_huv :
            (∑ ω : Ω, -(p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * h ω * (dU ω + dV ω))) / DQ τ =
              -(∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) / DQ τ * (h ω * dU ω)) -
              (∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) / DQ τ * (h ω * dV ω)) := by
          rw [Finset.sum_neg_distrib, neg_div]
          have : (∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * h ω * (dU ω + dV ω)) =
              (∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * h ω * dU ω) +
              (∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * h ω * dV ω) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun _ _ => by ring)
          rw [this, add_div, Finset.sum_div, Finset.sum_div]
          have s1 : (∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * h ω * dU ω / DQ τ) =
              ∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) / DQ τ * (h ω * dU ω) :=
            Finset.sum_congr rfl (fun _ _ => by ring)
          have s2 : (∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * h ω * dV ω / DQ τ) =
              ∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) / DQ τ * (h ω * dV ω) :=
            Finset.sum_congr rfl (fun _ _ => by ring)
          rw [s1, s2]; ring
        have q_uv :
            (∑ ω : Ω, -(p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * (dU ω + dV ω))) / DQ τ =
              -(∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) / DQ τ * dU ω) -
              (∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) / DQ τ * dV ω) := by
          rw [Finset.sum_neg_distrib, neg_div]
          have : (∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * (dU ω + dV ω)) =
              (∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * dU ω) +
              (∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * dV ω) := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun _ _ => by ring)
          rw [this, add_div, Finset.sum_div, Finset.sum_div]
          have s1 : (∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * dU ω / DQ τ) =
              ∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) / DQ τ * dU ω :=
            Finset.sum_congr rfl (fun _ _ => by ring)
          have s2 : (∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * dV ω / DQ τ) =
              ∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) / DQ τ * dV ω :=
            Finset.sum_congr rfl (fun _ _ => by ring)
          rw [s1, s2]; ring
        have q_h :
            (∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * h ω) / DQ τ =
              ∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) / DQ τ * h ω := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        have p_hu :
            (∑ ω : Ω, -(p ω * Real.exp (-Uτ τ ω) * h ω * dU ω)) / DP τ =
              -(∑ ω : Ω, p ω * Real.exp (-Uτ τ ω) / DP τ * (h ω * dU ω)) := by
          rw [Finset.sum_neg_distrib, neg_div, Finset.sum_div]
          congr 1; exact Finset.sum_congr rfl (fun _ _ => by ring)
        have p_u :
            (∑ ω : Ω, -(p ω * Real.exp (-Uτ τ ω) * dU ω)) / DP τ =
              -(∑ ω : Ω, p ω * Real.exp (-Uτ τ ω) / DP τ * dU ω) := by
          rw [Finset.sum_neg_distrib, neg_div, Finset.sum_div]
          congr 1; exact Finset.sum_congr rfl (fun _ _ => by ring)
        have p_h :
            (∑ ω : Ω, p ω * Real.exp (-Uτ τ ω) * h ω) / DP τ =
              ∑ ω : Ω, p ω * Real.exp (-Uτ τ ω) / DP τ * h ω := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        have hq_div :
            ((∑ ω : Ω, -(p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * h ω * (dU ω + dV ω))) * DQ τ -
              (∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * h ω) *
                (∑ ω : Ω, -(p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * (dU ω + dV ω)))) / (DQ τ) ^ 2 =
            ((∑ ω : Ω, -(p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * h ω * (dU ω + dV ω))) / DQ τ) -
              ((∑ ω : Ω, p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * h ω) / DQ τ) *
                ((∑ ω : Ω, -(p ω * Real.exp (-Uτ τ ω - Vτ τ ω) * (dU ω + dV ω))) / DQ τ) := by
          field_simp [ne_of_gt hDQ_pos]
        have hp_div :
            ((∑ ω : Ω, -(p ω * Real.exp (-Uτ τ ω) * h ω * dU ω)) * DP τ -
              (∑ ω : Ω, p ω * Real.exp (-Uτ τ ω) * h ω) *
                (∑ ω : Ω, -(p ω * Real.exp (-Uτ τ ω) * dU ω))) / (DP τ) ^ 2 =
            ((∑ ω : Ω, -(p ω * Real.exp (-Uτ τ ω) * h ω * dU ω)) / DP τ) -
              ((∑ ω : Ω, p ω * Real.exp (-Uτ τ ω) * h ω) / DP τ) *
                ((∑ ω : Ω, -(p ω * Real.exp (-Uτ τ ω) * dU ω)) / DP τ) := by
          field_simp [ne_of_gt hDP_pos]
        rw [hq_div, hp_div, q_huv, q_uv, q_h, p_hu, p_u, p_h]
        ring
      rw [hΔ'_id]
      have h_tri := abs_sub
        (-(((∑ ω : Ω, Qτ ω * (h ω * dU ω)) -
            (∑ ω : Ω, Qτ ω * h ω) * (∑ ω : Ω, Qτ ω * dU ω)) -
          ((∑ ω : Ω, Pτ ω * (h ω * dU ω)) -
            (∑ ω : Ω, Pτ ω * h ω) * (∑ ω : Ω, Pτ ω * dU ω))))
        ((∑ ω : Ω, Qτ ω * (h ω * dV ω)) -
          (∑ ω : Ω, Qτ ω * h ω) * (∑ ω : Ω, Qτ ω * dV ω))
      rw [abs_neg] at h_tri
      have h_tv_prod :
          6 * (D_G / 2) * (b_ef * r) * ((1 / 2 : ℝ) * (∑ ω : Ω, |Qτ ω - Pτ ω|)) ≤
            6 * (D_G / 2) * (b_ef * r) * (a_e / 2) :=
        mul_le_mul_of_nonneg_left h_tv_le (by positivity)
      linarith
    -- Integrate `|Δ'(τ)| ≤ M_lip` over `[0, 1]` using `M_lip * τ ± Δ(τ)`:
    let M_lip := D_G * ((3 / 2 : ℝ) * a_e * b_ef + l_ef) * r
    let gp : ℝ → ℝ := fun τ => M_lip * τ - Δ τ
    let gm : ℝ → ℝ := fun τ => M_lip * τ + Δ τ
    have hgp_m : MonotoneOn gp (Set.Icc 0 1) := by
      have hd : ∀ τ : ℝ, HasDerivAt gp (M_lip - Δ' τ) τ := fun τ => by
        have hl : HasDerivAt (fun t => M_lip * t) M_lip τ :=
          ((hasDerivAt_id' τ).const_mul M_lip).congr_deriv (by ring)
        exact hl.sub (hΔ_d τ)
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun τ _ => (hd τ).continuousAt.continuousWithinAt)
        (fun τ _ => (hd τ).differentiableAt.differentiableWithinAt) ?_
      intro τ hτ; rw [(hd τ).deriv]; dsimp [M_lip]
      linarith [(abs_le.mp (hΔ'_bound τ (interior_subset hτ))).2]
    have hgm_m : MonotoneOn gm (Set.Icc 0 1) := by
      have hd : ∀ τ : ℝ, HasDerivAt gm (M_lip + Δ' τ) τ := fun τ => by
        have hl : HasDerivAt (fun t => M_lip * t) M_lip τ :=
          ((hasDerivAt_id' τ).const_mul M_lip).congr_deriv (by ring)
        exact hl.add (hΔ_d τ)
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun τ _ => (hd τ).continuousAt.continuousWithinAt)
        (fun τ _ => (hd τ).differentiableAt.differentiableWithinAt) ?_
      intro τ hτ; rw [(hd τ).deriv]; dsimp [M_lip]
      linarith [(abs_le.mp (hΔ'_bound τ (interior_subset hτ))).1]
    have hp01 := hgp_m ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hm01 := hgm_m ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    dsimp [gp, gm] at hp01 hm01
    have hΔ0 : Δ 0 = Q₀h - P₀h := by dsimp [Δ, NQ, DQ, NP, DP, Uτ, Vτ, Q₀h, P₀h]; simp
    have hΔ1 : Δ 1 = Q₁h - P₁h := by dsimp [Δ, NQ, DQ, NP, DP, Uτ, Vτ, Q₁h, P₁h]; simp
    have h_abs_Δ : |(Q₁h - Q₀h) - (P₁h - P₀h)| ≤ M_lip := by
      rw [abs_le]
      refine ⟨by linarith, by linarith⟩
    exact ⟨h_abs_Δ, h_tight_le⟩
  · intro w α b n hb hγ
    let γ := w - α * b
    have h_ineq := Real.add_one_le_exp (γ * (n : ℝ) - 1)
    have h_sub : γ * (n : ℝ) - 1 + 1 = γ * (n : ℝ) := by ring
    rw [h_sub, sub_eq_add_neg, Real.exp_add] at h_ineq
    have h_mul := mul_le_mul_of_nonneg_left h_ineq
      (mul_nonneg hb (le_of_lt (Real.exp_pos (-(γ * (n : ℝ))))))
    have h_lhs :
        b * Real.exp (-(γ * (n : ℝ))) * (γ * (n : ℝ)) =
          γ * ((b * (n : ℝ)) * Real.exp (-γ * (n : ℝ))) := by
      have : -(γ * (n : ℝ)) = -γ * (n : ℝ) := by ring
      rw [this]; ring
    have h_rhs :
        b * Real.exp (-(γ * (n : ℝ))) * (Real.exp (γ * (n : ℝ)) * Real.exp (-1)) =
          b * Real.exp (-1) := by
      have : Real.exp (-(γ * (n : ℝ))) * Real.exp (γ * (n : ℝ)) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc
        b * Real.exp (-(γ * (n : ℝ))) * (Real.exp (γ * (n : ℝ)) * Real.exp (-1))
            = b * (Real.exp (-(γ * (n : ℝ))) * Real.exp (γ * (n : ℝ))) * Real.exp (-1) := by ring
        _ = b * Real.exp (-1) := by rw [this, mul_one]
    rw [h_lhs, h_rhs] at h_mul
    rw [le_div_iff₀ (mul_pos (Real.exp_pos 1) hγ)]
    have h_e1 : b * Real.exp (-1) * Real.exp 1 = b := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have h_mul2 := mul_le_mul_of_nonneg_right h_mul (le_of_lt (Real.exp_pos 1))
    linarith [show γ * (b * (n : ℝ) * Real.exp (-γ * (n : ℝ))) * Real.exp 1 =
      b * (n : ℝ) * Real.exp (-γ * (n : ℝ)) * (Real.exp 1 * γ) by ring]
  · intro C_land E_TV q₀ B_osc c_wb ε_KP δ h1 h2 h3
    linarith

/-- Weighted Dobrushin disagreement maximum-principle decay (`Equation 10.5`) and exponential
corner-functional suppression by moving the spatial sheet-exchange seam (`Theorem 10.1`):
1. On any finite link set `E` with distance `d : E → E → ℝ`, non-negative influence matrix `C`
   satisfying `∀ e, ∑_f exp(α d(e, f)) C_{ef} ≤ 1 - δ` (`α > 0`, `0 < δ ≤ 1`), defect subset
   `B ⊆ E`, and 1-Lipschitz distance-to-`B` function `d_B : E → ℝ` (`∀ e ∈ B, d_B e ≤ 0` and
   `∀ e f, d_B e ≤ d e f + d_B f`), every stationary disagreement vector `p : E → ℝ`
   (`p e ≤ ∑_f C_{ef} p f + 1_B(e)`) satisfies `∀ e : E, p e ≤ (1 / δ) exp(-α d_B(e))`.
2. Consequently, for any temporal-seam observable `F` supported on `S₄ ⊆ E` with link oscillations
   `0 ≤ osc e ≤ ω_max` (`e ∈ S₄`), `|S₄| = A` (`= M₂ M₃`), and separation `∀ e ∈ S₄, c₁ L - R₀ ≤ d_B e`
   from the relocated spatial sheet-exchange cut `B`, any expectation difference bounded by
   `|Δ_F| ≤ ∑_{e ∈ S₄} osc e · p e` obeys the exponential suppression
   `|Δ_F| ≤ (ω_max * exp(α R₀) / δ) * A * exp(-α c₁ L)`. -/
public theorem dobrushin_neumann_decay_and_sheet_relabelling_exponential_corner_bound
    {E : Type*} [Fintype E] [DecidableEq E]
    (d : E → E → ℝ) (C : E → E → ℝ) (B : Finset E) (d_B p : E → ℝ)
    (α δ : ℝ)
    (hα : 0 < α) (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1)
    (hC_nn : ∀ e f, 0 ≤ C e f)
    (hC_row : ∀ e : E, (∑ f : E, Real.exp (α * d e f) * C e f) ≤ 1 - δ)
    (hdB_zero : ∀ e ∈ B, d_B e ≤ 0)
    (hdB_lip : ∀ e f : E, d_B e ≤ d e f + d_B f)
    (hp_nn : ∀ e, 0 ≤ p e)
    (hp_stat : ∀ e : E, p e ≤ (∑ f : E, C e f * p f) + (if e ∈ B then (1 : ℝ) else 0)) :
    (∀ e : E, p e ≤ (1 / δ) * Real.exp (-α * d_B e)) ∧
    (∀ (S₄ : Finset E) (osc : E → ℝ) (Δ_F ω_max c₁ L R₀ : ℝ),
      0 ≤ ω_max →
      (∀ e ∈ S₄, 0 ≤ osc e ∧ osc e ≤ ω_max) →
      (∀ e ∈ S₄, c₁ * L - R₀ ≤ d_B e) →
      |Δ_F| ≤ (∑ e ∈ S₄, osc e * p e) →
      |Δ_F| ≤ ((ω_max * Real.exp (α * R₀)) / δ) * (S₄.card : ℝ) * Real.exp (-α * c₁ * L)) := by
  have h_decay : ∀ e : E, p e ≤ (1 / δ) * Real.exp (-α * d_B e) := by
    intro e₀
    -- `Finset.univ` is nonempty since `e₀ : E`:
    let w : E → ℝ := fun e => Real.exp (α * d_B e) * p e
    have hne : (Finset.univ : Finset E).Nonempty := ⟨e₀, Finset.mem_univ e₀⟩
    rcases Finset.exists_max_image Finset.univ w hne with ⟨e_star, _, hmax⟩
    have hw_nn : ∀ e, 0 ≤ w e := fun e =>
      mul_nonneg (le_of_lt (Real.exp_pos _)) (hp_nn e)
    have h_star_ineq : w e_star ≤ (1 - δ) * w e_star + 1 := by
      have hst := mul_le_mul_of_nonneg_left (hp_stat e_star)
        (le_of_lt (Real.exp_pos (α * d_B e_star)))
      have h_sum_le :
          Real.exp (α * d_B e_star) * (∑ f : E, C e_star f * p f) ≤ (1 - δ) * w e_star := by
        rw [Finset.mul_sum]
        calc
          (∑ f : E, Real.exp (α * d_B e_star) * (C e_star f * p f))
              ≤ ∑ f : E, (Real.exp (α * d e_star f) * C e_star f) * w f := by
            refine Finset.sum_le_sum (fun f _ => ?_)
            dsimp [w]
            have h_exp_lip :
                Real.exp (α * d_B e_star) ≤ Real.exp (α * d e_star f) * Real.exp (α * d_B f) := by
              rw [← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith [hdB_lip e_star f])
            have hmul := mul_le_mul_of_nonneg_right h_exp_lip
              (mul_nonneg (hC_nn e_star f) (hp_nn f))
            linarith [show Real.exp (α * d e_star f) * Real.exp (α * d_B f) * (C e_star f * p f) =
              (Real.exp (α * d e_star f) * C e_star f) * (Real.exp (α * d_B f) * p f) by ring]
          _ ≤ ∑ f : E, (Real.exp (α * d e_star f) * C e_star f) * w e_star :=
            Finset.sum_le_sum (fun f hf => mul_le_mul_of_nonneg_left (hmax f hf)
              (mul_nonneg (le_of_lt (Real.exp_pos _)) (hC_nn e_star f)))
          _ = (∑ f : E, Real.exp (α * d e_star f) * C e_star f) * w e_star := by
            rw [← Finset.sum_mul]
          _ ≤ (1 - δ) * w e_star :=
            mul_le_mul_of_nonneg_right (hC_row e_star) (hw_nn e_star)
      have h_ind_le :
          Real.exp (α * d_B e_star) * (if e_star ∈ B then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs with hmem
        · rw [mul_one]
          exact Real.exp_le_one_iff.mpr (by nlinarith [hdB_zero e_star hmem])
        · rw [mul_zero]; norm_num
      rw [mul_add] at hst
      change w e_star ≤ _ at hst
      linarith
    have hw_star_le : w e_star ≤ 1 / δ := by
      rw [le_div_iff₀ hδ0]
      nlinarith
    have hw_e0 : Real.exp (α * d_B e₀) * p e₀ ≤ 1 / δ :=
      le_trans (hmax e₀ (Finset.mem_univ e₀)) hw_star_le
    have hmul := mul_le_mul_of_nonneg_right hw_e0 (le_of_lt (Real.exp_pos (-α * d_B e₀)))
    have hcancel : Real.exp (α * d_B e₀) * p e₀ * Real.exp (-α * d_B e₀) = p e₀ := by
      calc
        Real.exp (α * d_B e₀) * p e₀ * Real.exp (-α * d_B e₀)
            = (Real.exp (α * d_B e₀) * Real.exp (-α * d_B e₀)) * p e₀ := by ring
        _ = p e₀ := by
          rw [← Real.exp_add]
          have : α * d_B e₀ + (-α * d_B e₀) = 0 := by ring
          rw [this, Real.exp_zero, one_mul]
    linarith
  refine ⟨h_decay, ?_⟩
  intro S₄ osc Δ_F ω_max c₁ L R₀ hω hosc hsep hΔ
  calc
    |Δ_F| ≤ ∑ e ∈ S₄, osc e * p e := hΔ
    _ ≤ ∑ _e ∈ S₄, ω_max * ((1 / δ) * Real.exp (-α * (c₁ * L - R₀))) := by
      refine Finset.sum_le_sum (fun e he => ?_)
      have ho := hosc e he
      have hs := hsep e he
      have hp_le : p e ≤ (1 / δ) * Real.exp (-α * (c₁ * L - R₀)) := by
        refine le_trans (h_decay e) (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul ho.2 hp_le (hp_nn e) hω
    _ = ((ω_max * Real.exp (α * R₀)) / δ) * (S₄.card : ℝ) * Real.exp (-α * c₁ * L) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hexp : Real.exp (-α * (c₁ * L - R₀)) = Real.exp (α * R₀) * Real.exp (-α * c₁ * L) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring

end TruthMines.Results.YangMills4DMassGap.ResearchWeld.SchattenSpeedLimitAndSeamLanding

end
