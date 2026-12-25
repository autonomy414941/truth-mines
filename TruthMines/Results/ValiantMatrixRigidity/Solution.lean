module

public import TruthMines.Results.ValiantMatrixRigidity.Statement
import TruthMines.Results.ValiantMatrixRigidity.SupercriticalShellProjectionRigidity

/-!
# Solution: Valiant's Matrix Rigidity and Ternary Walsh–Hadamard Rigidity
-/

set_option autoImplicit false

public section

namespace TruthMines.Results.ValiantMatrixRigidity

theorem walshHadamardSupercriticalTernaryQuadraticRigidity :
    Claim.walshHadamardSupercriticalTernaryQuadraticRigidity := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hlo : (2 - Real.sqrt 3) / 3 < (1 : ℝ) / 10 := by
    have h17 : (17 : ℝ) / 10 < Real.sqrt 3 := by
      by_contra hle; push Not at hle
      nlinarith only [hsq3, hle, hnn]
    linarith
  have hhi : ((1 : ℝ) / 10) < (2 * Real.sqrt 3 - 3) / 3 := by
    have h33 : (33 : ℝ) / 20 < Real.sqrt 3 := by
      by_contra hle; push Not at hle
      nlinarith only [hsq3, hle, hnn]
    linarith
  obtain ⟨c, N_min, hc_pos, hrig⟩ :=
    walshHadamard_ternary_quadratic_rigidity_below_supercritical_threshold
      (δ := (1 : ℝ) / 10) (by norm_num) hhi
  exact ⟨(1 : ℝ) / 10, c, N_min, hlo, by norm_num, hc_pos, hrig⟩

theorem supercriticalShellWalshHadamardTernaryQuadraticRigidity :
    Claim.supercriticalShellWalshHadamardTernaryQuadraticRigidity :=
  ⟨fun _ hn => walshHadamard_ternary_rigidity_5pct_div_24 hn,
   fun _ hn => walshHadamard_ternary_rigidity_8pct_div_36 hn,
   fun _ hn => walshHadamard_ternary_rigidity_8pct_div_135_from_120 hn,
   fun _ hn => walshHadamard_ternary_rigidity_10pct_div_48 hn,
   fun _ hn => walshHadamard_ternary_rigidity_10pct_div_60 hn,
   fun _ hn => walshHadamard_ternary_rigidity_12p5pct_div_80 hn,
   fun _ hn => walshHadamard_ternary_rigidity_15pct_div_600 hn,
   fun _ hpos hlt => walshHadamard_ternary_quadratic_rigidity_below_supercritical_threshold hpos hlt⟩

theorem valiantLinearCircuitRigidityReduction :
    Claim.valiantLinearCircuitRigidityReduction := by
  intro F _ _ inDim outDim gateDim Δ L k r M C level hΔpos hL hk hmat hΔ hdepth
  refine ⟨?_, ?_⟩
  · rw [← hmat]
    exact valiant_linearCircuit_rigidity_bound C hΔpos hΔ hL hk hdepth
  · intro hrig
    exact valiant_circuit_lower_bound_of_matrixRigidity M hΔpos hL hk hrig C hmat hΔ hdepth

theorem almanWilliamsWalshHadamardSublinearNonRigidity :
    Claim.almanWilliamsWalshHadamardSublinearNonRigidity :=
  fun F _ _ q hq => almanWilliams_walshHadamard_sublinear_nonrigidity F q hq

theorem improvedWalshHadamardTernaryQuadraticRigidity :
    Claim.improvedWalshHadamardTernaryQuadraticRigidity :=
  ⟨fun _ hn => walshHadamard_ternary_rigidity_1pct_div_16 hn,
   fun _ hn => walshHadamard_ternary_rigidity_1pct_div_15 hn,
   fun _ hn => walshHadamard_ternary_rigidity_5pct_div_32 hn,
   fun _ hn => walshHadamard_ternary_rigidity_8pct_div_135 hn,
   fun _ hpos hlt => walshHadamard_ternary_quadratic_rigidity_below_critical_threshold hpos hlt⟩

theorem signedColumnPhaseMethodCriticalCollapse :
    Claim.signedColumnPhaseMethodCriticalCollapse :=
  ⟨fun ψ hz hadd hne => nontrivial_ternary_character_re_im_locked ψ hz hadd hne,
   fun _ _ s _ hk hkn hα => diagonal_fourier_overlap_moment_ge hk hkn s hα,
   fun _ _ s _ _ hk hkn hα hge hle =>
     signed_column_phase_method_collapses_at_critical_threshold hk hkn s hα hge hle⟩

end TruthMines.Results.ValiantMatrixRigidity
