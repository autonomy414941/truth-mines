import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Minimax Single-Plaquette Mayer Activity Identity and Uniform `L^∞` Plaquette Bound Ceiling on `SU(N)`

Naive pointwise single-plaquette majorants bound the Wilson single-plaquette Mayer activity
`γ(U) = exp(β * χ(U)) / Z - 1` uniformly across group elements `U` via an `L^∞` condition of the
form `M * sup_U |exp(β * χ(U)) / Z - 1| < 1` (`M > 1`, `Z > 0`) prior to Haar link integration or
multiscale small-field / large-field decomposition. (By contrast, convergence criteria for
polymer and cluster expansions themselves act on Haar-integrated polymer weights rather than
pointwise single-plaquette suprema; see Jansen and Kolesnikov, *J. Stat. Phys.* 189:33 (2022),
`10.1007/s10955-022-02992-6`.)

This module characterizes the exact Coupling-Normalizer minimax behavior of the uniform
single-plaquette Mayer-activity bound:
1. **Interval Supremum and Minimax Mayer Activity Identity**: For every normalized plaquette range
   `[c₀, 1]` (`c₀ < 1`), coupling `β > 0`, and positive reference normalization `Z > 0`,
   `sup_{x ∈ [c₀, 1]} |exp(β x)/Z - 1| = max(|exp(β c₀)/Z - 1|, |exp(β)/Z - 1|) ≥
   (exp((1 - c₀) β) - 1) / (exp((1 - c₀) β) + 1)`, with exact equality at
   `Z* = (exp(β c₀) + exp(β)) / 2`.
2. **Exact Uniform Single-Plaquette Bound Equivalence**: There exists `Z > 0` with
   `M * max(|exp(β c₀)/Z - 1|, |exp(β)/Z - 1|) < 1` if and only if
   `β < log((M + 1) / (M - 1)) / (1 - c₀)`.
3. **Explicit `SU(N)` Center-Element Violation of the Uniform Single-Plaquette Bound (`N ≥ 2`)**:
   The scalar center matrix `diag(exp(2πi / N), …, exp(2πi / N))` satisfies `U * Uᴴ = I`,
   `det U = 1`, and normalized real trace `Re Tr(U) / N = cos(2π / N) < 1` (while
   `Re Tr(I) / N = 1`). Consequently, for every `N ≥ 2`, every constant `M > 1`, every coupling
   `β ≥ log((M + 1) / (M - 1)) / (1 - cos(2π / N))`, and every `Z > 0`, there is an explicit matrix
   `U ∈ SU(N)` violating the uniform single-plaquette inequality
   `M * |exp(β Re Tr(U)/N)/Z - 1| < 1`.
-/

namespace TruthMines.YangMillsMassGapBarriers

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Two-endpoint uniform Mayer single-plaquette activity on a normalized action interval `[c₀, 1]`
with reference normalization constant `Z`. -/
noncomputable def mayerEndpointActivity (c0 beta Z : ℝ) : ℝ :=
  max |Real.exp (beta * c0) / Z - 1| |Real.exp beta / Z - 1|

/-- Exact minimax single-plaquette Mayer activity
`(exp((1 - c₀) β) - 1) / (exp((1 - c₀) β) + 1) = tanh((1 - c₀) β / 2)`. -/
noncomputable def minimaxMayerActivity (c0 beta : ℝ) : ℝ :=
  (Real.exp ((1 - c0) * beta) - 1) / (Real.exp ((1 - c0) * beta) + 1)

/-- Optimal midpoint Mayer normalizer `Z* = (exp(β c₀) + exp(β)) / 2`. -/
noncomputable def optimalMayerNormalizer (c0 beta : ℝ) : ℝ :=
  (Real.exp (beta * c0) + Real.exp beta) / 2

/-- Finite coupling threshold `β_max(c₀, M) = log((M + 1) / (M - 1)) / (1 - c₀)` above which no
positive normalizer `Z > 0` can satisfy the uniform single-plaquette bound
`M * mayerEndpointActivity c₀ β Z < 1`. -/
noncomputable def uniformActivityThresholdBeta (c0 M : ℝ) : ℝ :=
  Real.log ((M + 1) / (M - 1)) / (1 - c0)

/-- Monotonicity shows that for every `x ∈ [c₀, 1]`, `β ≥ 0`, and `Z > 0`, the single-plaquette
Mayer activity `|exp(β x)/Z - 1|` is bounded above by the two-endpoint maximum
`mayerEndpointActivity c₀ β Z`. -/
theorem abs_mayerActivity_le_mayerEndpointActivity {c0 x beta Z : ℝ}
    (hx_lo : c0 ≤ x) (hx_hi : x ≤ 1) (hb : 0 ≤ beta) (hZ : 0 < Z) :
    |Real.exp (beta * x) / Z - 1| ≤ mayerEndpointActivity c0 beta Z := by
  unfold mayerEndpointActivity
  have hlo : Real.exp (beta * c0) / Z - 1 ≤ Real.exp (beta * x) / Z - 1 := by
    have hexp : Real.exp (beta * c0) ≤ Real.exp (beta * x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx_lo hb)
    exact sub_le_sub_right (div_le_div_of_nonneg_right hexp (le_of_lt hZ)) 1
  have hhi : Real.exp (beta * x) / Z - 1 ≤ Real.exp beta / Z - 1 := by
    have hexp : Real.exp (beta * x) ≤ Real.exp beta := by
      have hbx : beta * x ≤ beta := by nlinarith
      exact Real.exp_le_exp.mpr hbx
    exact sub_le_sub_right (div_le_div_of_nonneg_right hexp (le_of_lt hZ)) 1
  rw [abs_le]
  constructor
  · have h1 : -|Real.exp (beta * c0) / Z - 1| ≤ Real.exp (beta * c0) / Z - 1 :=
      neg_abs_le _
    have h2 : -max |Real.exp (beta * c0) / Z - 1| |Real.exp beta / Z - 1| ≤
        -|Real.exp (beta * c0) / Z - 1| :=
      neg_le_neg (le_max_left _ _)
    linarith
  · exact le_trans hhi (le_trans (le_abs_self _) (le_max_right _ _))

/-- Positivity of the optimal Mayer normalizer `Z*`. -/
theorem optimalMayerNormalizer_pos (c0 beta : ℝ) :
    0 < optimalMayerNormalizer c0 beta := by
  unfold optimalMayerNormalizer
  have h1 : 0 < Real.exp (beta * c0) := Real.exp_pos _
  have h2 : 0 < Real.exp beta := Real.exp_pos _
  linarith

/-- Universal minimax lower bound: for every `c₀ < 1`, `β > 0`, and `Z > 0`, the two-endpoint Mayer
activity is at least `(exp((1 - c₀) β) - 1) / (exp((1 - c₀) β) + 1)`. -/
theorem minimaxMayerActivity_le_mayerEndpointActivity {c0 beta Z : ℝ}
    (hc0 : c0 < 1) (hb : 0 < beta) (hZ : 0 < Z) :
    minimaxMayerActivity c0 beta ≤ mayerEndpointActivity c0 beta Z := by
  unfold minimaxMayerActivity mayerEndpointActivity
  set A := Real.exp (beta * c0)
  set B := Real.exp beta
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 < B := Real.exp_pos _
  have _ : A < B := Real.exp_lt_exp.mpr (by nlinarith)
  have hratio : Real.exp ((1 - c0) * beta) = B / A := by
    dsimp [A, B]
    rw [← Real.exp_sub]
    congr 1
    ring
  have htarget :
      (Real.exp ((1 - c0) * beta) - 1) / (Real.exp ((1 - c0) * beta) + 1) =
        (B - A) / (B + A) := by
    rw [hratio]
    have hAne : A ≠ 0 := ne_of_gt hA
    field_simp [hAne]
  rw [htarget]
  have hBA_pos : 0 < B + A := by linarith
  have hZne : Z ≠ 0 := ne_of_gt hZ
  by_cases hZmid : Z ≤ (A + B) / 2
  · refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_abs_self _)
    rw [div_le_iff₀ hBA_pos, ← sub_nonneg]
    have hid : (B / Z - 1) * (B + A) - (B - A) = 2 * B * ((A + B) / 2 - Z) / Z := by
      field_simp [hZne]
      ring
    rw [hid]
    have hmid_nn : 0 ≤ (A + B) / 2 - Z := sub_nonneg.mpr hZmid
    positivity
  · have hZgt : (A + B) / 2 < Z := lt_of_not_ge hZmid
    refine le_trans ?_ (le_max_left _ _)
    have hneg_le : 1 - A / Z ≤ |A / Z - 1| := by
      rw [← abs_neg]
      have h1 : -(A / Z - 1) = 1 - A / Z := by ring
      rw [h1]
      exact le_abs_self _
    refine le_trans ?_ hneg_le
    rw [div_le_iff₀ hBA_pos, ← sub_nonneg]
    have hid : (1 - A / Z) * (B + A) - (B - A) = 2 * A * (Z - (A + B) / 2) / Z := by
      field_simp [hZne]
      ring
    rw [hid]
    have hmid_pos : 0 < Z - (A + B) / 2 := sub_pos.mpr hZgt
    positivity

/-- Exact attainment of the minimax single-plaquette Mayer activity at the midpoint normalizer
`Z*`. -/
theorem mayerEndpointActivity_optimalMayerNormalizer {c0 beta : ℝ}
    (hc0 : c0 < 1) (hb : 0 < beta) :
    mayerEndpointActivity c0 beta (optimalMayerNormalizer c0 beta) =
      minimaxMayerActivity c0 beta := by
  unfold mayerEndpointActivity optimalMayerNormalizer minimaxMayerActivity
  set A := Real.exp (beta * c0)
  set B := Real.exp beta
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 < B := Real.exp_pos _
  have hAB : A < B := Real.exp_lt_exp.mpr (by nlinarith)
  have hsum_ne : A + B ≠ 0 := ne_of_gt (by linarith)
  have hratio : Real.exp ((1 - c0) * beta) = B / A := by
    dsimp [A, B]
    rw [← Real.exp_sub]
    congr 1
    ring
  have htarget :
      (Real.exp ((1 - c0) * beta) - 1) / (Real.exp ((1 - c0) * beta) + 1) =
        (B - A) / (B + A) := by
    rw [hratio]
    have hAne : A ≠ 0 := ne_of_gt hA
    field_simp [hAne]
  rw [htarget]
  have hleft : A / ((A + B) / 2) - 1 = -((B - A) / (B + A)) := by
    field_simp [hsum_ne]
    ring
  have hright : B / ((A + B) / 2) - 1 = (B - A) / (B + A) := by
    field_simp [hsum_ne]
    ring
  have hpos_val : 0 ≤ (B - A) / (B + A) := by
    have hnum : 0 ≤ B - A := by linarith
    have hden : 0 < B + A := by linarith
    positivity
  rw [hleft, hright, abs_neg, abs_of_nonneg hpos_val, max_self]

/-- **Exact Uniform Single-Plaquette Bound Equivalence**: for `c₀ < 1`, factor `M > 1`, and coupling
`β > 0`, there exists a positive normalization `Z > 0` satisfying
`M * mayerEndpointActivity c₀ β Z < 1` if and only if `β < uniformActivityThresholdBeta c₀ M`. -/
theorem uniform_single_plaquette_bound_iff_beta_lt_threshold {c0 M beta : ℝ}
    (hc0 : c0 < 1) (hM : 1 < M) (hb : 0 < beta) :
    (∃ Z : ℝ, 0 < Z ∧ M * mayerEndpointActivity c0 beta Z < 1) ↔
      beta < uniformActivityThresholdBeta c0 M := by
  have h1mc0 : 0 < 1 - c0 := sub_pos.mpr hc0
  have hMm1 : 0 < M - 1 := sub_pos.mpr hM
  have hMp1 : 0 < M + 1 := by linarith
  have hexp_den : 0 < Real.exp ((1 - c0) * beta) + 1 := by
    have h1 : 0 < Real.exp ((1 - c0) * beta) := Real.exp_pos _
    linarith
  have hcore :
      M * minimaxMayerActivity c0 beta < 1 ↔ beta < uniformActivityThresholdBeta c0 M := by
    unfold minimaxMayerActivity uniformActivityThresholdBeta
    rw [mul_div_assoc', div_lt_one hexp_den]
    have hlin :
        M * (Real.exp ((1 - c0) * beta) - 1) < Real.exp ((1 - c0) * beta) + 1 ↔
          Real.exp ((1 - c0) * beta) < (M + 1) / (M - 1) := by
      rw [lt_div_iff₀ hMm1]
      constructor <;> intro h <;> linarith
    rw [hlin, ← Real.log_lt_log_iff (Real.exp_pos _) (div_pos hMp1 hMm1), Real.log_exp,
      lt_div_iff₀ h1mc0, mul_comm]
  constructor
  · rintro ⟨Z, hZ, hMZ⟩
    have hmin := minimaxMayerActivity_le_mayerEndpointActivity hc0 hb hZ
    have hMpos : 0 < M := by linarith
    have hMmin : M * minimaxMayerActivity c0 beta < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmin (le_of_lt hMpos)) hMZ
    exact hcore.mp hMmin
  · intro hbeta
    refine ⟨optimalMayerNormalizer c0 beta, optimalMayerNormalizer_pos c0 beta, ?_⟩
    rw [mayerEndpointActivity_optimalMayerNormalizer hc0 hb]
    exact hcore.mpr hbeta

/-- Above the finite threshold `uniformActivityThresholdBeta c₀ M`, *every* positive normalizer
`Z > 0` and *every* plaquette functional `χ : Ω → ℝ` attaining `c₀` and `1` violates the uniform
single-plaquette inequality `M * |exp(β * χ(ω)) / Z - 1| < 1`. -/
theorem uniform_single_plaquette_bound_fails_above_threshold {Ω : Type*}
    (χ : Ω → ℝ) {ω0 ω1 : Ω} {c0 M beta Z : ℝ}
    (hω0 : χ ω0 = c0) (hω1 : χ ω1 = 1)
    (hc0 : c0 < 1) (hM : 1 < M) (hZ : 0 < Z)
    (hbeta : uniformActivityThresholdBeta c0 M ≤ beta) :
    ∃ ω : Ω, 1 ≤ M * |Real.exp (beta * χ ω) / Z - 1| := by
  have h1mc0 : 0 < 1 - c0 := sub_pos.mpr hc0
  have hMm1 : 0 < M - 1 := sub_pos.mpr hM
  have hratio_gt_one : 1 < (M + 1) / (M - 1) := by
    rw [one_lt_div hMm1]
    linarith
  have hbreak_pos : 0 < uniformActivityThresholdBeta c0 M := by
    unfold uniformActivityThresholdBeta
    exact div_pos (Real.log_pos hratio_gt_one) h1mc0
  have hb : 0 < beta := lt_of_lt_of_le hbreak_pos hbeta
  have hnot : ¬ (M * mayerEndpointActivity c0 beta Z < 1) := by
    intro hlt
    have hlt_beta : beta < uniformActivityThresholdBeta c0 M :=
      (uniform_single_plaquette_bound_iff_beta_lt_threshold hc0 hM hb).mp ⟨Z, hZ, hlt⟩
    linarith
  have hge : 1 ≤ M * mayerEndpointActivity c0 beta Z := le_of_not_gt hnot
  unfold mayerEndpointActivity at hge
  by_cases hmax : |Real.exp (beta * c0) / Z - 1| ≤ |Real.exp beta / Z - 1|
  · rw [max_eq_right hmax] at hge
    refine ⟨ω1, ?_⟩
    simpa [hω1] using hge
  · have hlt : |Real.exp beta / Z - 1| ≤ |Real.exp (beta * c0) / Z - 1| :=
      le_of_lt (lt_of_not_ge hmax)
    rw [max_eq_left hlt] at hge
    refine ⟨ω0, ?_⟩
    simpa [hω0] using hge

/-- Primitive `N`-th root phase `exp(2πi / N)` generating the center of `SU(N)`. -/
noncomputable def suNCenterPhase (N : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I)

/-- Scalar center matrix `diag(exp(2πi / N), …, exp(2πi / N))` in `M_N(ℂ)`. -/
noncomputable def suNCenterMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun _ : Fin N => suNCenterPhase N)

/-- Unitarity `U_N * U_Nᴴ = I_N`, unit determinant `det U_N = 1`, and normalized real trace
`Re Tr(U_N) / N = cos(2π / N)` for the `SU(N)` center element (`N ≥ 1`). -/
theorem suNCenterMatrix_in_SUN_and_trace {N : ℕ} (hN : 1 ≤ N) :
    suNCenterMatrix N * (suNCenterMatrix N).conjTranspose = 1 ∧
      (suNCenterMatrix N).det = 1 ∧
      ((suNCenterMatrix N).trace).re / (N : ℝ) = Real.cos (2 * Real.pi / (N : ℝ)) ∧
      (((1 : Matrix (Fin N) (Fin N) ℂ).trace).re / (N : ℝ) = 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN)
  have hNneR : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hNneC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le zero_lt_one hN))
  have hphase_unit : suNCenterPhase N * star (suNCenterPhase N) = 1 := by
    unfold suNCenterPhase
    rw [Complex.star_def, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
        -(((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [hconj, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hunitary : suNCenterMatrix N * (suNCenterMatrix N).conjTranspose = 1 := by
    unfold suNCenterMatrix
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    have hfn : (fun i : Fin N => suNCenterPhase N * (star (fun _ : Fin N => suNCenterPhase N)) i) =
        fun _ : Fin N => (1 : ℂ) := by
      funext _
      exact hphase_unit
    rw [hfn, Matrix.diagonal_one]
  have hdet : (suNCenterMatrix N).det = 1 := by
    unfold suNCenterMatrix
    rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    unfold suNCenterPhase
    rw [← Complex.exp_nat_mul]
    have harg : (N : ℂ) * (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
        2 * (Real.pi : ℂ) * Complex.I := by
      push_cast
      field_simp [hNneC]
    rw [harg, Complex.exp_two_pi_mul_I]
  have htr : ((suNCenterMatrix N).trace).re / (N : ℝ) = Real.cos (2 * Real.pi / (N : ℝ)) := by
    unfold suNCenterMatrix
    rw [Matrix.trace_diagonal, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hre : ((N • suNCenterPhase N)).re = (N : ℝ) * (suNCenterPhase N).re := by
      simp
    rw [hre]
    have hpre : (suNCenterPhase N).re = Real.cos (2 * Real.pi / (N : ℝ)) := by
      unfold suNCenterPhase
      exact Complex.exp_ofReal_mul_I_re (2 * Real.pi / (N : ℝ))
    rw [hpre, mul_div_cancel_left₀ _ hNneR]
  have htr_id : ((1 : Matrix (Fin N) (Fin N) ℂ).trace).re / (N : ℝ) = 1 := by
    rw [Matrix.trace_one, Fintype.card_fin]
    simp [hNneR]
  exact ⟨hunitary, hdet, htr, htr_id⟩

/-- Strict inequality `cos(2π / N) < 1` for every `N ≥ 2`. -/
theorem cos_two_pi_div_nat_lt_one {N : ℕ} (hN : 2 ≤ N) :
    Real.cos (2 * Real.pi / (N : ℝ)) < 1 := by
  have hNR : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos_angle : 0 < 2 * Real.pi / (N : ℝ) := by positivity
  have hle_pi : 2 * Real.pi / (N : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hNpos]
    nlinarith
  have hanti := Real.strictAntiOn_cos
    (Set.left_mem_Icc.mpr (le_of_lt hpi))
    ⟨le_of_lt hpos_angle, hle_pi⟩
    hpos_angle
  simpa [Real.cos_zero] using hanti

/-- **Finite-Coupling Failure of the Uniform Single-Plaquette Bound on `SU(N)` (`N ≥ 2`)**: for
every `N ≥ 2`, every factor `M > 1`, every coupling
`β ≥ log((M + 1)/(M - 1)) / (1 - cos(2π / N))`, and every reference normalization constant `Z > 0`,
there exists an explicit special unitary matrix `U ∈ SU(N)` (`U * Uᴴ = I` and `det U = 1`) such
that `1 ≤ M * |exp(β * (Re Tr(U) / N)) / Z - 1|`. -/
theorem suN_uniform_single_plaquette_bound_fails_at_finite_coupling {N : ℕ} (hN : 2 ≤ N)
    {M beta Z : ℝ} (hM : 1 < M) (hZ : 0 < Z)
    (hbeta : uniformActivityThresholdBeta (Real.cos (2 * Real.pi / (N : ℝ))) M ≤ beta) :
    ∃ U : Matrix (Fin N) (Fin N) ℂ,
      U * U.conjTranspose = 1 ∧
        U.det = 1 ∧
        1 ≤ M * |Real.exp (beta * ((U.trace).re / (N : ℝ))) / Z - 1| := by
  have hN1 : 1 ≤ N := le_trans (by decide : 1 ≤ 2) hN
  obtain ⟨hU_unit, hU_det, hU_tr, hI_tr⟩ := suNCenterMatrix_in_SUN_and_trace hN1
  have hc0 : Real.cos (2 * Real.pi / (N : ℝ)) < 1 := cos_two_pi_div_nat_lt_one hN
  let Ω := {A : Matrix (Fin N) (Fin N) ℂ // A * A.conjTranspose = 1 ∧ A.det = 1}
  let ω0 : Ω := ⟨suNCenterMatrix N, hU_unit, hU_det⟩
  let ω1 : Ω := ⟨1, by simp, Matrix.det_one⟩
  obtain ⟨⟨U, hUu, hUd⟩, hfail⟩ :=
    uniform_single_plaquette_bound_fails_above_threshold
      (fun ω : Ω => ((ω.1.trace).re / (N : ℝ)))
      (ω0 := ω0) (ω1 := ω1)
      hU_tr hI_tr hc0 hM hZ hbeta
  exact ⟨U, hUu, hUd, hfail⟩

end TruthMines.YangMillsMassGapBarriers
