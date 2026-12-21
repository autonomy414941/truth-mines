module

public import Mathlib.MeasureTheory.Integral.Pi
public import TruthMines.YangMills4DMassGap.SingleTorusStrongCouplingAndFidelityCriteria

/-!
# Single-Torus Opposite-Cut Mutual Information, Infinite-Dimensional Symmetric-Kernel Fidelity, Independent Two-Slice Gauge Factorization, and Axial-Gauge `cosh`-Lyapunov Contraction

Unconditional machine-checked theorems advancing the single-torus partition-function ratio route
`a_N(b; β) = singleTorusPartitionDefect N b β = log Z_N(b, 2b, 2b, 2b; β) - (1 / 2) log Z_N([2b]⁴; β)`:

1. **Kullback–Leibler / Shannon Mutual-Information Upper Bound & Markov Data-Processing**:
   - `neg_two_log_bhattacharyya_le_klDiv`: `-2 log(∫ √(P Q) ∂μ) ≤ ∫ P log(P / Q) ∂μ = D_KL(P ‖ Q)`
     for arbitrary strictly positive continuous probability densities on any compact space;
   - `one_sub_half_L1_le_bhattacharyya`: `1 - (1 / 2) ∫ |P - Q| ∂μ ≤ ∫ √(P Q) ∂μ`;
   - `bhattacharyya_markovKernel_ge` & `L1_markovKernel_le`: data-processing monotonicity of
     Bhattacharyya fidelity and `L¹` total-variation distance under arbitrary continuous Markov
     transition kernels.
2. **Spectrum-Free Infinite-Dimensional Symmetric-Kernel Fidelity & Mutual-Information Bounds, plus
   4D `SU(N)` Independent Two-Slice `G_{3D} × G_{3D}` Gauge Invariance**:
   - `symmetricKernel_bhattacharyya_pow_four_le_traceFour`,
     `symmetricKernel_partitionDefect_le_mutualInfo`, and
     `symmetricKernel_partitionDefect_lt_one_hundredth_of_tv_le`: for **any** continuous symmetric
     strictly positive integral kernel `K : S × S → ℝ` on a compact finite-measure space `(S, μ_S)`
     (without any finite-spectrum or eigenfunction decomposition hypothesis), setting
     `Z₂ = ∫∫ K(x, y)²`, `Z₄ = ∫∫∫∫ K(x₀, x₁) K(x₁, x₂) K(x₂, x₃) K(x₃, x₀)`, joint density
     `p(x, y) = K(x, y)² / Z₂`, and single-slice marginal `π(x) = ∫ y, p(x, y)`, proves
     `log Z₂ - (1 / 2) log Z₄ ≤ -2 log F(p, π ⊗ π) ≤ I_KL(p ‖ π ⊗ π)` and
     `(1 / 2) ∫∫ |p - π ⊗ π| ≤ 498 / 100000 ⟹ log Z₂ - (1 / 2) log Z₄ < 1 / 100`;
   - `wilsonExpectation_oppositeSlice_indepGaugeInvariant`: on `halfTorusDim (2 * m)` (`m ≥ 1`),
     the joint 4D Wilson Gibbs law of the two opposite 3D spatial link slices `t = 0` and `t = m`
     is invariant under **independent** 3D spatial gauge transformations `(h₀, h_m) ∈ G_{3D} × G_{3D}`
     with zero boundary-pin obstructions (`∂((ℤ / 4mℤ)³) = ∅`).
3. **Open-Slab Temporal-Tree Axial Gauge Reduction, `14 * tanh β < 1` Symmetric `cosh`-Lyapunov
   Contraction, and Explicit Finite-Volume `|a_N(b; β)| ≤ 1 / 100` Certificate (`b ≥ 24`, `β ≤ 1/20`)**:
   - Exact open-slab temporal-tree gauge transformation eliminating all `(2R + 1)(2b)³` interior
     temporal links and cutting fluctuating link-neighbor degree from `18` down to `14` (`12`
     same-slice magnetic + `1` upward electric + `1` downward electric);
   - Exact 1D-Laplacian `cosh` eigenweight contraction across `0 ≤ β` with `(12 + r + r⁻¹) tanh β < 1`
     (`14 * tanh β < 1`), yielding explicit concrete threshold `|a_N(b; β)| < 1 / 100` for **all**
     `N : ℕ`, `0 ≤ β ≤ 1 / 20`, and `b ≥ 24`.
4. **Concrete 4D `SU(N)` Half-Torus Transfer Kernel `halfTorusSliceKernel`, Exact `k`-Chord Torus
   Fubini Disintegration, and Unconditional Opposite-Slice Mutual-Information / TV Bounds**:
   - `partitionFunction_halfTorus_even_eq_integral_sliceKernel_sq`,
     `wilsonExpectation_oppositeSlice_eq_integral_jointDensity`, and
     `partitionFunction_isoDoubleTorus_even_eq_integral_sliceKernelTwo_sq`: exact measure-preserving
     `k`-chord disintegration of `configHaar` and `boltzmannWeight` proving `Z_N(2m, (4m)³; β) =
     ∫∫ K(u₀, u_m)²`, `Z_N([4m]⁴; β) = ∫∫ (∫ K(u₀, u₁) K(u₁, u₂))²`, and identifying
     `p(u₀, u_m) = K(u₀, u_m)² / Z₂` as the exact 4D Wilson joint law of `(U|_{t=0}, U|_{t=m})`;
   - `singleTorusPartitionDefect_even_le_oppositeSlice_mutualInfo` &
     `singleTorusPartitionDefect_even_lt_one_hundredth_of_oppositeSlice_tv_le`: unconditional
     proofs that `a_N(2m; β) ≤ I_KL(U|_{t=0} ; U|_{t=m})` and
     `d_TV(p, π ⊗ π) ≤ 498 / 100000 ⟹ a_N(2m; β) < 1 / 100` for all `N : ℕ`, `m ≥ 1`, and `β ∈ ℝ`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix

/-! ## Section 1: Integral Cauchy–Schwarz, `-2 log F ≤ D_KL`, and Markov Data-Processing -/

/-- Discriminant Cauchy–Schwarz inequality `(∫ f g ∂μ)² ≤ (∫ f² ∂μ) * (∫ g² ∂μ)` for continuous
functions on any compact finite-measure space `(Ω, μ)`. -/
theorem sq_integral_mul_le_integral_sq_mul
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, (f ω) ^ 2 ∂μ) * (∫ ω, (g ω) ^ 2 ∂μ) := by
  have hint_c : ∀ {h : Ω → ℝ}, Continuous h → Integrable h μ := fun hh =>
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set A : ℝ := ∫ ω, (f ω) ^ 2 ∂μ
  set B : ℝ := ∫ ω, f ω * g ω ∂μ
  set C : ℝ := ∫ ω, (g ω) ^ 2 ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg fun ω => sq_nonneg (f ω)
  have hC_nn : 0 ≤ C := integral_nonneg fun ω => sq_nonneg (g ω)
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := by
    intro t
    have hnn : 0 ≤ ∫ ω, (t * f ω + g ω) ^ 2 ∂μ :=
      integral_nonneg fun ω => sq_nonneg _
    have hexp : (∫ ω, (t * f ω + g ω) ^ 2 ∂μ) = A * t ^ 2 + 2 * B * t + C := by
      have hfn : (fun ω => (t * f ω + g ω) ^ 2) =
          fun ω => (t ^ 2 * (f ω) ^ 2 + (2 * t) * (f ω * g ω)) + (g ω) ^ 2 := by
        funext ω; ring
      rw [hfn,
        integral_add
          (f := fun ω => t ^ 2 * (f ω) ^ 2 + (2 * t) * (f ω * g ω))
          (g := fun ω => (g ω) ^ 2)
          ((hint_c (continuous_const.mul (hf.pow 2))).add
            (hint_c (continuous_const.mul (hf.mul hg))))
          (hint_c (hg.pow 2)),
        integral_add
          (f := fun ω => t ^ 2 * (f ω) ^ 2)
          (g := fun ω => (2 * t) * (f ω * g ω))
          (hint_c (continuous_const.mul (hf.pow 2)))
          (hint_c (continuous_const.mul (hf.mul hg))),
        integral_const_mul, integral_const_mul]
      dsimp only [A, B, C]
      ring
    linarith
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hBne
      have hq := hquad (-(C + 1) / (2 * B))
      rw [hA0, zero_mul, zero_add] at hq
      have hsimp : 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by
        field_simp [hBne]; ring
      linarith
    rw [hA0, hB0]; simp
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hq := hquad (-B / A)
    have hmul : 0 ≤ A * (A * (-B / A) ^ 2 + 2 * B * (-B / A) + C) :=
      mul_nonneg hA_nn hq
    have hsimp : A * (A * (-B / A) ^ 2 + 2 * B * (-B / A) + C) = A * C - B ^ 2 := by
      field_simp [hA0]; ring
    linarith

/-- Total-variation lower bound on Bhattacharyya fidelity: for continuous nonnegative probability
densities `P, Q : Ω → ℝ` (`∫ P ∂μ = 1`, `∫ Q ∂μ = 1`) on a compact finite-measure space,
`1 - (1 / 2) * ∫ |P - Q| ∂μ ≤ ∫ √(P * Q) ∂μ`. -/
theorem one_sub_half_L1_le_bhattacharyya
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {P Q : Ω → ℝ} (hP_cont : Continuous P) (hQ_cont : Continuous Q)
    (hP_nn : ∀ ω, 0 ≤ P ω) (hQ_nn : ∀ ω, 0 ≤ Q ω)
    (hP_int : ∫ ω, P ω ∂μ = 1) (hQ_int : ∫ ω, Q ω ∂μ = 1) :
    1 - (1 / 2 : ℝ) * (∫ ω, |P ω - Q ω| ∂μ) ≤ ∫ ω, Real.sqrt (P ω * Q ω) ∂μ := by
  have hint_c : ∀ {h : Ω → ℝ}, Continuous h → Integrable h μ := fun hh =>
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmono : (∫ ω, (P ω + Q ω - |P ω - Q ω|) / 2 ∂μ) ≤
      ∫ ω, Real.sqrt (P ω * Q ω) ∂μ :=
    integral_mono
      (hint_c (((hP_cont.add hQ_cont).sub (hP_cont.sub hQ_cont).abs).div_const 2))
      (hint_c (Real.continuous_sqrt.comp (hP_cont.mul hQ_cont)))
      (fun ω => half_add_sub_abs_le_sqrt_mul (hP_nn ω) (hQ_nn ω))
  have hlhs : (∫ ω, (P ω + Q ω - |P ω - Q ω|) / 2 ∂μ) =
      1 - (1 / 2 : ℝ) * (∫ ω, |P ω - Q ω| ∂μ) := by
    rw [integral_div,
      integral_sub (f := fun ω => P ω + Q ω) (g := fun ω => |P ω - Q ω|)
        (hint_c (hP_cont.add hQ_cont)) (hint_c (hP_cont.sub hQ_cont).abs),
      integral_add (f := P) (g := Q) (hint_c hP_cont) (hint_c hQ_cont), hP_int, hQ_int]
    ring
  linarith

/-- **Exact Kullback–Leibler Upper Bound `-2 log F(P, Q) ≤ D_KL(P ‖ Q)`**:
For strictly positive continuous probability densities `P, Q : Ω → ℝ` (`∫ P ∂μ = 1`, `∫ Q ∂μ = 1`)
on a compact finite-measure space `(Ω, μ)`, `0 < ∫ √(P * Q) ∂μ` and
`-2 * log (∫ √(P * Q) ∂μ) ≤ ∫ P * log(P / Q) ∂μ`. -/
theorem neg_two_log_bhattacharyya_le_klDiv
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {P Q : Ω → ℝ} (hP_cont : Continuous P) (hQ_cont : Continuous Q)
    (hP_pos : ∀ ω, 0 < P ω) (hQ_pos : ∀ ω, 0 < Q ω)
    (hP_int : ∫ ω, P ω ∂μ = 1) :
    let F := ∫ ω, Real.sqrt (P ω * Q ω) ∂μ
    0 < F ∧ -2 * Real.log F ≤ ∫ ω, P ω * Real.log (P ω / Q ω) ∂μ := by
  intro F
  have hint_c : ∀ {h : Ω → ℝ}, Continuous h → Integrable h μ := fun hh =>
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have _hne : Nonempty Ω := by
    by_contra hempty
    have hI : IsEmpty Ω := not_nonempty_iff.mp hempty
    have h0 : μ = 0 :=
      Measure.measure_univ_eq_zero.mp (by rw [Set.univ_eq_empty_iff.mpr hI, measure_empty])
    rw [h0, integral_zero_measure] at hP_int
    norm_num at hP_int
  have hPQ_cont : Continuous (fun ω => Real.sqrt (P ω * Q ω)) :=
    Real.continuous_sqrt.comp (hP_cont.mul hQ_cont)
  -- Strictly positive lower bound on `F = ∫ √(P * Q) ∂μ` via compactness + `∫ P = 1`
  have hF_pos : 0 < F := by
    let ratio : Ω → ℝ := fun ω => Real.sqrt (Q ω / P ω)
    have hrat_cont : Continuous ratio :=
      Real.continuous_sqrt.comp (hQ_cont.div hP_cont fun ω => ne_of_gt (hP_pos ω))
    obtain ⟨ωm, _, hωm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hrat_cont.continuousOn
    have hmin_pos : 0 < ratio ωm := Real.sqrt_pos.mpr (div_pos (hQ_pos ωm) (hP_pos ωm))
    have hpt : ∀ ω, ratio ωm * P ω ≤ Real.sqrt (P ω * Q ω) := by
      intro ω
      have hm := hωm (Set.mem_univ ω)
      have hmul := mul_le_mul_of_nonneg_right hm (le_of_lt (hP_pos ω))
      have hrew : ratio ω * P ω = Real.sqrt (P ω * Q ω) := by
        dsimp only [ratio]
        have hp_nn : 0 ≤ P ω := le_of_lt (hP_pos ω)
        calc
          Real.sqrt (Q ω / P ω) * P ω
              = Real.sqrt (Q ω / P ω) * Real.sqrt ((P ω) ^ 2) := by rw [Real.sqrt_sq hp_nn]
          _ = Real.sqrt ((Q ω / P ω) * (P ω) ^ 2) :=
                (Real.sqrt_mul (div_nonneg (le_of_lt (hQ_pos ω)) hp_nn) _).symm
          _ = Real.sqrt (P ω * Q ω) := by
                congr 1; field_simp [ne_of_gt (hP_pos ω)]
      linarith
    have hint_le : (∫ ω, ratio ωm * P ω ∂μ) ≤ F :=
      integral_mono (hint_c (continuous_const.mul hP_cont)) (hint_c hPQ_cont) hpt
    rw [integral_const_mul, hP_int, mul_one] at hint_le
    exact lt_of_lt_of_le hmin_pos hint_le
  refine ⟨hF_pos, ?_⟩
  -- Pointwise bound: `2 * P(ω) - (2 / F) * √(P(ω) Q(ω)) ≤ P(ω) * log(P(ω) / Q(ω)) + 2 * log F * P(ω)`
  have hkl_cont : Continuous (fun ω => P ω * Real.log (P ω / Q ω)) :=
    hP_cont.mul ((Continuous.div hP_cont hQ_cont fun ω => ne_of_gt (hQ_pos ω)).log
      fun ω => ne_of_gt (div_pos (hP_pos ω) (hQ_pos ω)))
  have hpt_kl : ∀ ω,
      2 * P ω - (2 / F) * Real.sqrt (P ω * Q ω) ≤
        P ω * Real.log (P ω / Q ω) + (2 * Real.log F) * P ω := by
    intro ω
    let t : ℝ := Real.sqrt (Q ω / P ω) / F
    have ht_pos : 0 < t :=
      div_pos (Real.sqrt_pos.mpr (div_pos (hQ_pos ω) (hP_pos ω))) hF_pos
    have hlog_le : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
    have hlog_eq : Real.log t = -(1 / 2 : ℝ) * Real.log (P ω / Q ω) - Real.log F := by
      dsimp only [t]
      have hqp_pos : 0 < Q ω / P ω := div_pos (hQ_pos ω) (hP_pos ω)
      rw [Real.log_div (ne_of_gt (Real.sqrt_pos.mpr hqp_pos)) (ne_of_gt hF_pos),
        Real.log_sqrt (le_of_lt hqp_pos),
        Real.log_div (ne_of_gt (hQ_pos ω)) (ne_of_gt (hP_pos ω)),
        Real.log_div (ne_of_gt (hP_pos ω)) (ne_of_gt (hQ_pos ω))]
      ring
    have ht_mul : P ω * t = Real.sqrt (P ω * Q ω) / F := by
      dsimp only [t]
      have hp_nn : 0 ≤ P ω := le_of_lt (hP_pos ω)
      have hrew : P ω * Real.sqrt (Q ω / P ω) = Real.sqrt (P ω * Q ω) := by
        calc
          P ω * Real.sqrt (Q ω / P ω)
              = Real.sqrt ((P ω) ^ 2) * Real.sqrt (Q ω / P ω) := by rw [Real.sqrt_sq hp_nn]
          _ = Real.sqrt ((P ω) ^ 2 * (Q ω / P ω)) :=
                (Real.sqrt_mul (sq_nonneg _) _).symm
          _ = Real.sqrt (P ω * Q ω) := by
                congr 1; field_simp [ne_of_gt (hP_pos ω)]
      rw [← mul_div_assoc, hrew]
    have hmul2 : 2 * P ω * Real.log t ≤ 2 * P ω * (t - 1) :=
      mul_le_mul_of_nonneg_left hlog_le (by linarith [hP_pos ω])
    rw [hlog_eq] at hmul2
    have hlin1 : 2 * P ω * (-(1 / 2 : ℝ) * Real.log (P ω / Q ω) - Real.log F) =
        -(P ω * Real.log (P ω / Q ω) + (2 * Real.log F) * P ω) := by ring
    have hlin2 : 2 * P ω * (t - 1) = 2 * (P ω * t) - 2 * P ω := by ring
    rw [hlin1, hlin2, ht_mul] at hmul2
    have hdiv : 2 * (Real.sqrt (P ω * Q ω) / F) = (2 / F) * Real.sqrt (P ω * Q ω) := by ring
    linarith
  have hint_ineq : (∫ ω, (2 * P ω - (2 / F) * Real.sqrt (P ω * Q ω)) ∂μ) ≤
      ∫ ω, (P ω * Real.log (P ω / Q ω) + (2 * Real.log F) * P ω) ∂μ :=
    integral_mono
      ((hint_c (continuous_const.mul hP_cont)).sub (hint_c (continuous_const.mul hPQ_cont)))
      ((hint_c hkl_cont).add (hint_c (continuous_const.mul hP_cont)))
      hpt_kl
  have hlhs : (∫ ω, (2 * P ω - (2 / F) * Real.sqrt (P ω * Q ω)) ∂μ) = 0 := by
    rw [integral_sub (f := fun ω => 2 * P ω) (g := fun ω => (2 / F) * Real.sqrt (P ω * Q ω))
          (hint_c (continuous_const.mul hP_cont))
          (hint_c (continuous_const.mul hPQ_cont)),
      integral_const_mul, integral_const_mul, hP_int]
    change 2 * 1 - (2 / F) * F = 0
    field_simp [ne_of_gt hF_pos]; ring
  have hrhs : (∫ ω, (P ω * Real.log (P ω / Q ω) + (2 * Real.log F) * P ω) ∂μ) =
      (∫ ω, P ω * Real.log (P ω / Q ω) ∂μ) + 2 * Real.log F := by
    rw [integral_add (f := fun ω => P ω * Real.log (P ω / Q ω))
          (g := fun ω => (2 * Real.log F) * P ω)
          (hint_c hkl_cont) (hint_c (continuous_const.mul hP_cont)),
      integral_const_mul, hP_int, mul_one]
  linarith

/-- **Markov Data-Processing Monotonicity for Bhattacharyya Fidelity (`F(P_in, Q_in) ≤ F(P_out, Q_out)`)**:
Let `M : Γ → β → ℝ` (`M z y ≥ 0`, `∫ y, M z y ∂μ_β = 1`) be a continuous Markov transition kernel
pushing `(P_in, Q_in)` on `α × Γ` to `P_out x y = ∫ z, P_in x z * M z y ∂μ_Γ` and
`Q_out x y = ∫ z, Q_in x z * M z y ∂μ_Γ` on `α × β`. Then
`∫ x, ∫ z, √(P_in x z * Q_in x z) ∂μ_Γ ∂μ_α ≤ ∫ x, ∫ y, √(P_out x y * Q_out x y) ∂μ_β ∂μ_α`. -/
theorem bhattacharyya_markovKernel_ge
    {α Γ β : Type*}
    [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace Γ] [CompactSpace Γ] [T2Space Γ] [SecondCountableTopology Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
    [TopologicalSpace β] [CompactSpace β] [T2Space β] [SecondCountableTopology β]
    [MeasurableSpace β] [OpensMeasurableSpace β]
    (μ_α : Measure α) [IsFiniteMeasure μ_α]
    (μ_Γ : Measure Γ) [IsFiniteMeasure μ_Γ]
    (μ_β : Measure β) [IsFiniteMeasure μ_β]
    {P_in Q_in : α → Γ → ℝ} {M : Γ → β → ℝ}
    (hP_cont : Continuous (Function.uncurry P_in))
    (hQ_cont : Continuous (Function.uncurry Q_in))
    (hM_cont : Continuous (Function.uncurry M))
    (hP_nn : ∀ x z, 0 ≤ P_in x z) (hQ_nn : ∀ x z, 0 ≤ Q_in x z)
    (hM_nn : ∀ z y, 0 ≤ M z y) (hM_norm : ∀ z, ∫ y, M z y ∂μ_β = 1) :
    let P_out : α → β → ℝ := fun x y => ∫ z, P_in x z * M z y ∂μ_Γ
    let Q_out : α → β → ℝ := fun x y => ∫ z, Q_in x z * M z y ∂μ_Γ
    (∫ x, ∫ z, Real.sqrt (P_in x z * Q_in x z) ∂μ_Γ ∂μ_α) ≤
      ∫ x, ∫ y, Real.sqrt (P_out x y * Q_out x y) ∂μ_β ∂μ_α := by
  intro P_out Q_out
  -- Pointwise Cauchy–Schwarz on `Γ`: `∫ z, √(P_in * Q_in) * M ≤ √(P_out * Q_out)`
  have hP_slice : ∀ x, Continuous (fun z => P_in x z) := fun x =>
    Continuous.comp (g := Function.uncurry P_in) (f := fun z : Γ => (x, z))
      hP_cont (Continuous.prodMk (continuous_const (y := x)) continuous_id)
  have hQ_slice : ∀ x, Continuous (fun z => Q_in x z) := fun x =>
    Continuous.comp (g := Function.uncurry Q_in) (f := fun z : Γ => (x, z))
      hQ_cont (Continuous.prodMk (continuous_const (y := x)) continuous_id)
  have hM_left : ∀ y, Continuous (fun z => M z y) := fun y =>
    Continuous.comp (g := Function.uncurry M) (f := fun z : Γ => (z, y))
      hM_cont (Continuous.prodMk continuous_id (continuous_const (y := y)))
  have hM_right : ∀ z, Continuous (fun y => M z y) := fun z =>
    Continuous.comp (g := Function.uncurry M) (f := fun y : β => (z, y))
      hM_cont (Continuous.prodMk (continuous_const (y := z)) continuous_id)
  have hpt : ∀ x y,
      (∫ z, Real.sqrt (P_in x z * Q_in x z) * M z y ∂μ_Γ) ≤
        Real.sqrt (P_out x y * Q_out x y) := by
    intro x y
    let f : Γ → ℝ := fun z => Real.sqrt (P_in x z * M z y)
    let g : Γ → ℝ := fun z => Real.sqrt (Q_in x z * M z y)
    have hf_c : Continuous f := Real.continuous_sqrt.comp ((hP_slice x).mul (hM_left y))
    have hg_c : Continuous g := Real.continuous_sqrt.comp ((hQ_slice x).mul (hM_left y))
    have hcs := sq_integral_mul_le_integral_sq_mul μ_Γ hf_c hg_c
    have hfg : ∀ z, f z * g z = Real.sqrt (P_in x z * Q_in x z) * M z y := by
      intro z
      dsimp only [f, g]
      rw [← Real.sqrt_mul (mul_nonneg (hP_nn x z) (hM_nn z y))]
      have hrew : P_in x z * M z y * (Q_in x z * M z y) =
          (P_in x z * Q_in x z) * (M z y) ^ 2 := by ring
      rw [hrew, Real.sqrt_mul (mul_nonneg (hP_nn x z) (hQ_nn x z)),
        Real.sqrt_sq (hM_nn z y)]
    have hf2 : (∫ z, (f z) ^ 2 ∂μ_Γ) = P_out x y := by
      dsimp only [f, P_out]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z =>
        Real.sq_sqrt (mul_nonneg (hP_nn x z) (hM_nn z y)))
    have hg2 : (∫ z, (g z) ^ 2 ∂μ_Γ) = Q_out x y := by
      dsimp only [g, Q_out]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z =>
        Real.sq_sqrt (mul_nonneg (hQ_nn x z) (hM_nn z y)))
    simp_rw [hfg] at hcs
    rw [hf2, hg2] at hcs
    have hlhs_nn : 0 ≤ ∫ z, Real.sqrt (P_in x z * Q_in x z) * M z y ∂μ_Γ :=
      integral_nonneg fun z => mul_nonneg (Real.sqrt_nonneg _) (hM_nn z y)
    rw [← Real.sqrt_sq hlhs_nn]
    exact Real.sqrt_le_sqrt hcs
  -- Continuity of `P_out` and `Q_out` on `α × β`
  have hPM_unc : Continuous (fun q : (α × β) × Γ => P_in q.1.1 q.2 * M q.2 q.1.2) :=
    (hP_cont.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) continuous_snd)).mul
      (hM_cont.comp (Continuous.prodMk continuous_snd (continuous_snd.comp continuous_fst)))
  have hQM_unc : Continuous (fun q : (α × β) × Γ => Q_in q.1.1 q.2 * M q.2 q.1.2) :=
    (hQ_cont.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) continuous_snd)).mul
      (hM_cont.comp (Continuous.prodMk continuous_snd (continuous_snd.comp continuous_fst)))
  have hPout_c : Continuous (Function.uncurry P_out) := by
    have hc := continuous_parametric_integral_of_continuous (μ := μ_Γ)
      (f := fun p : α × β => fun z : Γ => P_in p.1 z * M z p.2)
      hPM_unc (s := Set.univ) isCompact_univ
    rw [Measure.restrict_univ] at hc
    exact hc.congr fun ⟨_, _⟩ => rfl
  have hQout_c : Continuous (Function.uncurry Q_out) := by
    have hc := continuous_parametric_integral_of_continuous (μ := μ_Γ)
      (f := fun p : α × β => fun z : Γ => Q_in p.1 z * M z p.2)
      hQM_unc (s := Set.univ) isCompact_univ
    rw [Measure.restrict_univ] at hc
    exact hc.congr fun ⟨_, _⟩ => rfl
  -- Integrate `hpt x y` over `y : β` (swapping `y` and `z` via Fubini and `∫ M z y dy = 1`), then `x : α`
  refine integral_mono
    (by
      have hc := continuous_parametric_integral_of_continuous (μ := μ_Γ)
        (f := fun x z => Real.sqrt (P_in x z * Q_in x z))
        (Real.continuous_sqrt.comp (hP_cont.mul hQ_cont)) (s := Set.univ) isCompact_univ
      simpa only [Measure.restrict_univ] using
        hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (by
      have hc := continuous_parametric_integral_of_continuous (μ := μ_β)
        (f := fun x y => Real.sqrt (P_out x y * Q_out x y))
        (Real.continuous_sqrt.comp (hPout_c.mul hQout_c)) (s := Set.univ) isCompact_univ
      simpa only [Measure.restrict_univ] using
        hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun x => ?_
  have hswap : (∫ y, (∫ z, Real.sqrt (P_in x z * Q_in x z) * M z y ∂μ_Γ) ∂μ_β) =
      ∫ z, Real.sqrt (P_in x z * Q_in x z) ∂μ_Γ := by
    let H : β → Γ → ℝ := fun y z => Real.sqrt (P_in x z * Q_in x z) * M z y
    have hH_c : Continuous (Function.uncurry H) :=
      ((Real.continuous_sqrt.comp ((hP_slice x).mul (hQ_slice x))).comp continuous_snd).mul
        (hM_cont.comp (Continuous.prodMk continuous_snd continuous_fst))
    have hH_int : Integrable (Function.uncurry H) (μ_β.prod μ_Γ) :=
      hH_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [MeasureTheory.integral_integral_swap hH_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [H]
    rw [integral_const_mul, hM_norm z, mul_one]
  rw [← hswap]
  have hlhs_y_c : Continuous (fun y : β =>
      ∫ z, Real.sqrt (P_in x z * Q_in x z) * M z y ∂μ_Γ) := by
    have hunc : Continuous (fun q : β × Γ =>
        Real.sqrt (P_in x q.2 * Q_in x q.2) * M q.2 q.1) :=
      ((Real.continuous_sqrt.comp ((hP_slice x).mul (hQ_slice x))).comp continuous_snd).mul
        (hM_cont.comp (Continuous.prodMk continuous_snd continuous_fst))
    have hc := continuous_parametric_integral_of_continuous (μ := μ_Γ)
      (f := fun y z => Real.sqrt (P_in x z * Q_in x z) * M z y)
      hunc (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  have hrhs_y_c : Continuous (fun y : β => Real.sqrt (P_out x y * Q_out x y)) :=
    (Real.continuous_sqrt.comp (hPout_c.mul hQout_c)).comp
      (Continuous.prodMk (continuous_const (y := x)) continuous_id)
  exact integral_mono
    (hlhs_y_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hrhs_y_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hpt x)

/-- **Markov Data-Processing Contraction for `L¹` Total Variation (`‖P_out - Q_out‖₁ ≤ ‖P_in - Q_in‖₁`)**. -/
theorem L1_markovKernel_le
    {α Γ β : Type*}
    [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace Γ] [CompactSpace Γ] [T2Space Γ] [SecondCountableTopology Γ]
    [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
    [TopologicalSpace β] [CompactSpace β] [T2Space β] [SecondCountableTopology β]
    [MeasurableSpace β] [OpensMeasurableSpace β]
    (μ_α : Measure α) [IsFiniteMeasure μ_α]
    (μ_Γ : Measure Γ) [IsFiniteMeasure μ_Γ]
    (μ_β : Measure β) [IsFiniteMeasure μ_β]
    {P_in Q_in : α → Γ → ℝ} {M : Γ → β → ℝ}
    (hP_cont : Continuous (Function.uncurry P_in))
    (hQ_cont : Continuous (Function.uncurry Q_in))
    (hM_cont : Continuous (Function.uncurry M))
    (hM_nn : ∀ z y, 0 ≤ M z y) (hM_norm : ∀ z, ∫ y, M z y ∂μ_β = 1) :
    let P_out : α → β → ℝ := fun x y => ∫ z, P_in x z * M z y ∂μ_Γ
    let Q_out : α → β → ℝ := fun x y => ∫ z, Q_in x z * M z y ∂μ_Γ
    (∫ x, ∫ y, |P_out x y - Q_out x y| ∂μ_β ∂μ_α) ≤
      ∫ x, ∫ z, |P_in x z - Q_in x z| ∂μ_Γ ∂μ_α := by
  intro P_out Q_out
  have hP_slice : ∀ x, Continuous (fun z => P_in x z) := fun x =>
    Continuous.comp (g := Function.uncurry P_in) (f := fun z : Γ => (x, z))
      hP_cont (Continuous.prodMk (continuous_const (y := x)) continuous_id)
  have hQ_slice : ∀ x, Continuous (fun z => Q_in x z) := fun x =>
    Continuous.comp (g := Function.uncurry Q_in) (f := fun z : Γ => (x, z))
      hQ_cont (Continuous.prodMk (continuous_const (y := x)) continuous_id)
  have hM_left : ∀ y, Continuous (fun z => M z y) := fun y =>
    Continuous.comp (g := Function.uncurry M) (f := fun z : Γ => (z, y))
      hM_cont (Continuous.prodMk continuous_id (continuous_const (y := y)))
  have hPM_unc : Continuous (fun q : (α × β) × Γ => P_in q.1.1 q.2 * M q.2 q.1.2) :=
    (hP_cont.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) continuous_snd)).mul
      (hM_cont.comp (Continuous.prodMk continuous_snd (continuous_snd.comp continuous_fst)))
  have hQM_unc : Continuous (fun q : (α × β) × Γ => Q_in q.1.1 q.2 * M q.2 q.1.2) :=
    (hQ_cont.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) continuous_snd)).mul
      (hM_cont.comp (Continuous.prodMk continuous_snd (continuous_snd.comp continuous_fst)))
  have hPout_c : Continuous (Function.uncurry P_out) := by
    have hc := continuous_parametric_integral_of_continuous (μ := μ_Γ)
      (f := fun p : α × β => fun z : Γ => P_in p.1 z * M z p.2)
      hPM_unc (s := Set.univ) isCompact_univ
    rw [Measure.restrict_univ] at hc
    exact hc.congr fun ⟨_, _⟩ => rfl
  have hQout_c : Continuous (Function.uncurry Q_out) := by
    have hc := continuous_parametric_integral_of_continuous (μ := μ_Γ)
      (f := fun p : α × β => fun z : Γ => Q_in p.1 z * M z p.2)
      hQM_unc (s := Set.univ) isCompact_univ
    rw [Measure.restrict_univ] at hc
    exact hc.congr fun ⟨_, _⟩ => rfl
  refine integral_mono
    (by
      have hc := continuous_parametric_integral_of_continuous (μ := μ_β)
        (f := fun x y => |P_out x y - Q_out x y|)
        ((hPout_c.sub hQout_c).abs) (s := Set.univ) isCompact_univ
      simpa only [Measure.restrict_univ] using
        hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (by
      have hc := continuous_parametric_integral_of_continuous (μ := μ_Γ)
        (f := fun x z => |P_in x z - Q_in x z|)
        ((hP_cont.sub hQ_cont).abs) (s := Set.univ) isCompact_univ
      simpa only [Measure.restrict_univ] using
        hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun x => ?_
  have hpt : ∀ y, |P_out x y - Q_out x y| ≤ ∫ z, |P_in x z - Q_in x z| * M z y ∂μ_Γ := by
    intro y
    dsimp only [P_out, Q_out]
    rw [← integral_sub
      (f := fun z => P_in x z * M z y) (g := fun z => Q_in x z * M z y)
      (((hP_slice x).mul (hM_left y)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((hQ_slice x).mul (hM_left y)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    have hfn : (fun z => P_in x z * M z y - Q_in x z * M z y) =
        fun z => (P_in x z - Q_in x z) * M z y := by funext z; ring
    rw [hfn]
    calc
      |∫ z, (P_in x z - Q_in x z) * M z y ∂μ_Γ|
          ≤ ∫ z, |(P_in x z - Q_in x z) * M z y| ∂μ_Γ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun z => (P_in x z - Q_in x z) * M z y)
      _ = ∫ z, |P_in x z - Q_in x z| * M z y ∂μ_Γ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
            dsimp only
            rw [abs_mul, abs_of_nonneg (hM_nn z y)]
  have hswap : (∫ y, (∫ z, |P_in x z - Q_in x z| * M z y ∂μ_Γ) ∂μ_β) =
      ∫ z, |P_in x z - Q_in x z| ∂μ_Γ := by
    let H : β → Γ → ℝ := fun y z => |P_in x z - Q_in x z| * M z y
    have hH_c : Continuous (Function.uncurry H) :=
      ((((hP_slice x).sub (hQ_slice x)).abs).comp continuous_snd).mul
        (hM_cont.comp (Continuous.prodMk continuous_snd continuous_fst))
    rw [MeasureTheory.integral_integral_swap
      (hH_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [H]
    rw [integral_const_mul, hM_norm z, mul_one]
  rw [← hswap]
  have hlhs_c : Continuous (fun y => |P_out x y - Q_out x y|) :=
    ((hPout_c.sub hQout_c).abs).comp
      (Continuous.prodMk (continuous_const (y := x)) continuous_id)
  have hrhs_c : Continuous (fun y => ∫ z, |P_in x z - Q_in x z| * M z y ∂μ_Γ) := by
    have hunc : Continuous (fun q : β × Γ => |P_in x q.2 - Q_in x q.2| * M q.2 q.1) :=
      ((((hP_slice x).sub (hQ_slice x)).abs).comp continuous_snd).mul
        (hM_cont.comp (Continuous.prodMk continuous_snd continuous_fst))
    have hc := continuous_parametric_integral_of_continuous (μ := μ_Γ)
      (f := fun y z => |P_in x z - Q_in x z| * M z y)
      hunc (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  exact integral_mono
    (hlhs_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hrhs_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hpt

/-! ## Section 2: Spectrum-Free Infinite-Dimensional Symmetric-Kernel Fidelity / Mutual-Information
    Bounds & 4D `SU(N)` Independent Two-Slice `G_{3D} × G_{3D}` Gauge Invariance -/

/-- **Spectrum-Free Infinite-Dimensional Opposite-Cut Fourth-Power Fidelity Bound
(`F⁴ * Z₂² ≤ Z₄`)**:
Let `(S, μ)` be any compact finite-measure space (such as the infinite-dimensional compact Lie
group slice `SU(N)^{3(2b)³}` or its 3D gauge-orbit quotient) and `K : S → S → ℝ` any continuous,
nonnegative, symmetric half-period transfer kernel (`K x y = K y x ≥ 0`) with
`Z₂ = ∫ x, ∫ y, (K x y)² ∂μ ∂μ > 0` and
`Z₄ = ∫ x₀, ∫ x₂, (∫ x₁, K x₀ x₁ * K x₁ x₂ ∂μ)² ∂μ ∂μ` (`= Tr(K⁴)`).
Then for the opposite-cut joint probability density `p(x, y) = (K x y)² / Z₂` and **every**
continuous reference probability density `ν : S → ℝ` (`ν ≥ 0`, `∫ ν ∂μ = 1`),
`F = ∫ x, ∫ y, √(p x y * ν x * ν y) ∂μ ∂μ` satisfies `F ^ 4 * Z₂ ^ 2 ≤ Z₄`. -/
theorem symmetricKernel_bhattacharyya_pow_four_le_traceFour
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    (K : S → S → ℝ) (ν : S → ℝ)
    (hK_cont : Continuous (Function.uncurry K))
    (hK_nn : ∀ x y, 0 ≤ K x y)
    (hK_symm : ∀ x y, K x y = K y x)
    (hν_cont : Continuous ν)
    (hν_nn : ∀ x, 0 ≤ ν x)
    (hν_norm : ∫ x, ν x ∂μ = 1)
    (hZ2_pos : 0 < ∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ) :
    let Z₂ := ∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ
    let K₂ : S → S → ℝ := fun x₀ x₂ => ∫ x₁, K x₀ x₁ * K x₁ x₂ ∂μ
    let Z₄ := ∫ x₀, ∫ x₂, (K₂ x₀ x₂) ^ 2 ∂μ ∂μ
    let p : S → S → ℝ := fun x y => (K x y) ^ 2 / Z₂
    let F := ∫ x, ∫ y, Real.sqrt (p x y * ν x * ν y) ∂μ ∂μ
    F ^ 4 * Z₂ ^ 2 ≤ Z₄ := by
  intro Z₂ K₂ Z₄ p F
  let φ : S → ℝ := fun x => Real.sqrt (ν x)
  have hφ_cont : Continuous φ := Real.continuous_sqrt.comp hν_cont
  have hφ_sq : ∫ x, (φ x) ^ 2 ∂μ = 1 := by
    have h1 : (∫ x, (φ x) ^ 2 ∂μ) = ∫ x, ν x ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => Real.sq_sqrt (hν_nn x))
    rw [h1, hν_norm]
  -- Define `(Kφ)(x₁) = ∫ y, K x₁ y * φ y ∂μ`
  let Kφ : S → ℝ := fun x₁ => ∫ y, K x₁ y * φ y ∂μ
  have hKφ_cont : Continuous Kφ := by
    have hunc : Continuous (fun q : S × S => K q.1 q.2 * φ q.2) :=
      hK_cont.mul (hφ_cont.comp continuous_snd)
    have hc := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun x₁ y => K x₁ y * φ y) hunc (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  -- Step 0: `F = (∫ x, φ x * Kφ x ∂μ) / √Z₂`
  have hF_eq : F = (∫ x, φ x * Kφ x ∂μ) / Real.sqrt Z₂ := by
    dsimp only [F]
    have hpt : ∀ x y, Real.sqrt (p x y * ν x * ν y) =
        (φ x * (K x y * φ y)) / Real.sqrt Z₂ := by
      intro x y
      dsimp only [p, φ]
      have h1 : (K x y) ^ 2 / Z₂ * ν x * ν y =
          (K x y / Real.sqrt Z₂) ^ 2 * (ν x * ν y) := by
        rw [div_pow, Real.sq_sqrt (le_of_lt hZ2_pos)]; ring
      rw [h1, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (div_nonneg (hK_nn x y) (Real.sqrt_nonneg _)),
        Real.sqrt_mul (hν_nn x)]
      ring
    have hinner : ∀ x, (∫ y, Real.sqrt (p x y * ν x * ν y) ∂μ) =
        (φ x * Kφ x) / Real.sqrt Z₂ := by
      intro x
      simp_rw [hpt x, integral_div, integral_const_mul]
      rfl
    simp_rw [hinner, integral_div]
  -- Step 1: `(∫ x, φ x * Kφ x ∂μ)² ≤ ∫ x₁, (Kφ x₁)² ∂μ`
  have hcs1 : (∫ x, φ x * Kφ x ∂μ) ^ 2 ≤ ∫ x₁, (Kφ x₁) ^ 2 ∂μ := by
    have h := sq_integral_mul_le_integral_sq_mul μ hφ_cont hKφ_cont
    rw [hφ_sq, one_mul] at h
    exact h
  -- Express `∫ x₁, (Kφ x₁)² ∂μ = ∫ x₀, ∫ x₂, K₂ x₀ x₂ * (φ x₀ * φ x₂) ∂μ ∂μ` via symmetry + Fubini
  have hK2_cont : Continuous (Function.uncurry K₂) := by
    have hunc : Continuous (fun q : (S × S) × S => K q.1.1 q.2 * K q.2 q.1.2) :=
      (hK_cont.comp (Continuous.prodMk (continuous_fst.comp continuous_fst) continuous_snd)).mul
        (hK_cont.comp (Continuous.prodMk continuous_snd (continuous_snd.comp continuous_fst)))
    have hc := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun p : S × S => fun x₁ : S => K p.1 x₁ * K x₁ p.2)
      hunc (s := Set.univ) isCompact_univ
    rw [Measure.restrict_univ] at hc
    exact hc.congr fun ⟨_, _⟩ => rfl
  have hKφ_sq_eq : (∫ x₁, (Kφ x₁) ^ 2 ∂μ) =
      ∫ x₀, ∫ x₂, K₂ x₀ x₂ * (φ x₀ * φ x₂) ∂μ ∂μ := by
    have hpt1 : ∀ x₁, (Kφ x₁) ^ 2 =
        ∫ x₀, (∫ x₂, (K x₀ x₁ * K x₁ x₂) * (φ x₀ * φ x₂) ∂μ) ∂μ := by
      intro x₁
      dsimp only [Kφ]
      rw [sq, ← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ => ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x₂ => ?_)
      rw [hK_symm x₁ x₀]
      ring
    simp_rw [hpt1]
    -- Swap `x₁` and `x₀`, then `x₁` and `x₂`
    let H1 : S → S → ℝ := fun x₁ x₀ =>
      ∫ x₂, (K x₀ x₁ * K x₁ x₂) * (φ x₀ * φ x₂) ∂μ
    have hH1_c : Continuous (Function.uncurry H1) := by
      have hunc : Continuous (fun q : (S × S) × S =>
          (K q.1.2 q.1.1 * K q.1.1 q.2) * (φ q.1.2 * φ q.2)) :=
        ((hK_cont.comp (Continuous.prodMk
            (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_fst))).mul
          (hK_cont.comp (Continuous.prodMk
            (continuous_fst.comp continuous_fst) continuous_snd))).mul
        ((hφ_cont.comp (continuous_snd.comp continuous_fst)).mul (hφ_cont.comp continuous_snd))
      have hc := continuous_parametric_integral_of_continuous (μ := μ)
        (f := fun p : S × S => fun x₂ : S => (K p.2 p.1 * K p.1 x₂) * (φ p.2 * φ x₂))
        hunc (s := Set.univ) isCompact_univ
      rw [Measure.restrict_univ] at hc
      exact hc.congr fun ⟨_, _⟩ => rfl
    rw [MeasureTheory.integral_integral_swap
      (hH1_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ => ?_)
    dsimp only [H1]
    let H2 : S → S → ℝ := fun x₁ x₂ => (K x₀ x₁ * K x₁ x₂) * (φ x₀ * φ x₂)
    have hH2_c : Continuous (Function.uncurry H2) :=
      ((hK_cont.comp (Continuous.prodMk (continuous_const (y := x₀)) continuous_fst)).mul
        hK_cont).mul
      (continuous_const.mul (hφ_cont.comp continuous_snd))
    rw [MeasureTheory.integral_integral_swap
      (hH2_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x₂ => ?_)
    dsimp only [H2, K₂]
    rw [← integral_mul_const]
  -- Step 2: Cauchy–Schwarz on `S × S` (`μ.prod μ`) gives `(∫∫ K₂ (φ ⊗ φ))² ≤ Z₄ * 1`
  have hcs2 : (∫ x₀, ∫ x₂, K₂ x₀ x₂ * (φ x₀ * φ x₂) ∂μ ∂μ) ^ 2 ≤ Z₄ := by
    let Φ2 : S × S → ℝ := fun q => φ q.1 * φ q.2
    have hΦ2_c : Continuous Φ2 := (hφ_cont.comp continuous_fst).mul (hφ_cont.comp continuous_snd)
    have hprod_cs := sq_integral_mul_le_integral_sq_mul (μ.prod μ) hK2_cont hΦ2_c
    have h1 : (∫ q : S × S, Function.uncurry K₂ q * Φ2 q ∂(μ.prod μ)) =
        ∫ x₀, ∫ x₂, K₂ x₀ x₂ * (φ x₀ * φ x₂) ∂μ ∂μ :=
      MeasureTheory.integral_prod _
        ((hK2_cont.mul hΦ2_c).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    have h2 : (∫ q : S × S, (Function.uncurry K₂ q) ^ 2 ∂(μ.prod μ)) = Z₄ :=
      MeasureTheory.integral_prod _
        ((hK2_cont.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    have h3 : (∫ q : S × S, (Φ2 q) ^ 2 ∂(μ.prod μ)) = 1 := by
      rw [MeasureTheory.integral_prod (fun q : S × S => (Φ2 q) ^ 2)
        ((hΦ2_c.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
      dsimp only [Φ2]
      have hinner : ∀ x₀, (∫ x₂, (φ x₀ * φ x₂) ^ 2 ∂μ) = (φ x₀) ^ 2 := by
        intro x₀
        have hfn : (fun x₂ => (φ x₀ * φ x₂) ^ 2) = fun x₂ => (φ x₀) ^ 2 * (φ x₂) ^ 2 := by
          funext x₂; ring
        rw [hfn, integral_const_mul, hφ_sq, mul_one]
      simp_rw [hinner]
      exact hφ_sq
    rw [h1, h2, h3, mul_one] at hprod_cs
    exact hprod_cs
  -- Combine Step 1 and Step 2: `F^4 * Z₂^2 ≤ Z₄`
  have hpow4 : (∫ x, φ x * Kφ x ∂μ) ^ 4 ≤ Z₄ := by
    rw [hKφ_sq_eq] at hcs1
    have hsq_mono : ((∫ x, φ x * Kφ x ∂μ) ^ 2) ^ 2 ≤
        (∫ x₀, ∫ x₂, K₂ x₀ x₂ * (φ x₀ * φ x₂) ∂μ ∂μ) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    have hp4 : ((∫ x, φ x * Kφ x ∂μ) ^ 2) ^ 2 = (∫ x, φ x * Kφ x ∂μ) ^ 4 := by ring
    linarith
  rw [hF_eq, div_pow]
  have hsqrt4 : (Real.sqrt Z₂) ^ 4 = Z₂ ^ 2 := by
    have h2 : (Real.sqrt Z₂) ^ 2 = Z₂ := Real.sq_sqrt (le_of_lt hZ2_pos)
    calc
      (Real.sqrt Z₂) ^ 4 = ((Real.sqrt Z₂) ^ 2) ^ 2 := by ring
      _ = Z₂ ^ 2 := by rw [h2]
  rw [hsqrt4, div_mul_cancel₀ _ (pow_ne_zero 2 (ne_of_gt hZ2_pos))]
  exact hpow4

/-- **Spectrum-Free Opposite-Cut Shannon Mutual-Information Bound on `log Z₂ - (1/2) log Z₄`**:
For any continuous symmetric strictly positive half-period kernel `K : S → S → ℝ` (`K x y = K y x > 0`)
on a compact probability/finite-measure space `(S, μ)` (`[Nonempty S]`, `μ(S) > 0`, e.g.,
`[IsProbabilityMeasure μ]`), let `p(x, y) = K(x, y)² / Z₂` and `π(x) = ∫ y, p(x, y) ∂μ` be its
single-slice marginal on the **single** period-`2` cylinder (`Z₂`) itself. Then
`log Z₂ - (1 / 2) * log Z₄ ≤ ∫ x, ∫ y, p x y * log(p x y / (π x * π y)) ∂μ ∂μ = I_KL(X₀ ; X_{b/2})`. -/
theorem symmetricKernel_partitionDefect_le_mutualInfo
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (K : S → S → ℝ)
    (hK_cont : Continuous (Function.uncurry K))
    (hK_pos : ∀ x y, 0 < K x y)
    (hK_symm : ∀ x y, K x y = K y x) :
    let Z₂ := ∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ
    let K₂ : S → S → ℝ := fun x₀ x₂ => ∫ x₁, K x₀ x₁ * K x₁ x₂ ∂μ
    let Z₄ := ∫ x₀, ∫ x₂, (K₂ x₀ x₂) ^ 2 ∂μ ∂μ
    let p : S → S → ℝ := fun x y => (K x y) ^ 2 / Z₂
    let π : S → ℝ := fun x => ∫ y, p x y ∂μ
    Real.log Z₂ - (1 / 2 : ℝ) * Real.log Z₄ ≤
      ∫ x, ∫ y, p x y * Real.log (p x y / (π x * π y)) ∂μ ∂μ := by
  intro Z₂ K₂ Z₄ p π
  have hne : Nonempty S := by
    by_contra hempty
    have hI : IsEmpty S := not_nonempty_iff.mp hempty
    have hμ0 : (1 : ENNReal) = 0 := by
      rw [← measure_univ (μ := μ), Set.univ_eq_empty_iff.mpr hI, measure_empty]
    exact one_ne_zero hμ0
  -- Minimum of `K` on compact `S × S` is strictly positive, so `Z₂ > 0`, `Z₄ > 0`, `p > 0`, `π > 0`
  obtain ⟨qm, _, hqm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hK_cont.continuousOn
  set kmin : ℝ := K qm.1 qm.2
  have hkmin_pos : 0 < kmin := hK_pos qm.1 qm.2
  have hK_ge : ∀ x y, kmin ≤ K x y := fun x y => hqm (Set.mem_univ (x, y))
  have hZ2_prod : Z₂ = ∫ q : S × S, (Function.uncurry K q) ^ 2 ∂(μ.prod μ) :=
    (MeasureTheory.integral_prod _
      ((hK_cont.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).symm
  have hZ2_pos : 0 < Z₂ := by
    rw [hZ2_prod]
    have hle : (∫ _q : S × S, kmin ^ 2 ∂(μ.prod μ)) ≤
        ∫ q : S × S, (Function.uncurry K q) ^ 2 ∂(μ.prod μ) :=
      integral_mono (integrable_const _)
        ((hK_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun q => pow_le_pow_left₀ (le_of_lt hkmin_pos) (hK_ge q.1 q.2) 2)
    have hc : (∫ _q : S × S, kmin ^ 2 ∂(μ.prod μ)) = kmin ^ 2 := by
      simp [Measure.real, measure_univ]
    exact lt_of_lt_of_le (pow_pos hkmin_pos 2) (hc ▸ hle)
  have hp_cont : Continuous (Function.uncurry p) := (hK_cont.pow 2).div_const Z₂
  have hp_pos : ∀ x y, 0 < p x y := fun x y => div_pos (pow_pos (hK_pos x y) 2) hZ2_pos
  have hp_norm_prod : ∫ q : S × S, Function.uncurry p q ∂(μ.prod μ) = 1 := by
    have hZ2_eq : (∫ q : S × S, (K q.1 q.2) ^ 2 ∂(μ.prod μ)) = Z₂ := by
      simpa only [Function.uncurry] using hZ2_prod.symm
    dsimp only [p, Function.uncurry]
    rw [integral_div, hZ2_eq, div_self (ne_of_gt hZ2_pos)]
  have hπ_cont : Continuous π := by
    have hc := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun x y => p x y) hp_cont (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  have hπ_pos : ∀ x, 0 < π x := by
    intro x
    have hle : (∫ _y : S, kmin ^ 2 / Z₂ ∂μ) ≤ π x := by
      dsimp only [π, p]
      exact integral_mono (integrable_const _)
        (((hp_cont.comp (Continuous.prodMk (continuous_const (y := x)) continuous_id))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (fun y => div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (le_of_lt hkmin_pos) (hK_ge x y) 2) (le_of_lt hZ2_pos))
    have hc : (∫ _y : S, kmin ^ 2 / Z₂ ∂μ) = kmin ^ 2 / Z₂ := by
      simp [Measure.real, measure_univ]
    exact lt_of_lt_of_le (div_pos (pow_pos hkmin_pos 2) hZ2_pos) (hc ▸ hle)
  have hπ_norm : ∫ x, π x ∂μ = 1 := by
    have hp_int : Integrable (Function.uncurry p) (μ.prod μ) :=
      hp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hprod := MeasureTheory.integral_prod (Function.uncurry p) hp_int
    dsimp only [Function.uncurry] at hprod
    dsimp only [π]
    rw [← hprod]
    exact hp_norm_prod
  -- Apply `symmetricKernel_bhattacharyya_pow_four_le_traceFour` with `ν = π`
  have hpow4 := symmetricKernel_bhattacharyya_pow_four_le_traceFour μ K π
    hK_cont (fun x y => le_of_lt (hK_pos x y)) hK_symm
    hπ_cont (fun x => le_of_lt (hπ_pos x)) hπ_norm hZ2_pos
  -- Apply `neg_two_log_bhattacharyya_le_klDiv` on `(S × S, μ.prod μ)` with `P = p` and `Q = π ⊗ π`
  let Q : S × S → ℝ := fun q => π q.1 * π q.2
  have hQ_cont : Continuous Q := (hπ_cont.comp continuous_fst).mul (hπ_cont.comp continuous_snd)
  have hQ_pos : ∀ q : S × S, 0 < Q q := fun q => mul_pos (hπ_pos q.1) (hπ_pos q.2)
  obtain ⟨hF_prod_pos, hkl_prod⟩ := neg_two_log_bhattacharyya_le_klDiv (μ.prod μ)
    hp_cont hQ_cont (fun q => hp_pos q.1 q.2) hQ_pos hp_norm_prod
  have hF_eq : (∫ q : S × S, Real.sqrt (Function.uncurry p q * Q q) ∂(μ.prod μ)) =
      ∫ x, ∫ y, Real.sqrt (p x y * π x * π y) ∂μ ∂μ := by
    rw [MeasureTheory.integral_prod (fun q : S × S => Real.sqrt (Function.uncurry p q * Q q))
      ((Real.continuous_sqrt.comp (hp_cont.mul hQ_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [Function.uncurry, Q]
    rw [mul_assoc]
  have hkl_eq : (∫ q : S × S, Function.uncurry p q * Real.log (Function.uncurry p q / Q q)
      ∂(μ.prod μ)) =
      ∫ x, ∫ y, p x y * Real.log (p x y / (π x * π y)) ∂μ ∂μ := by
    have hkl_c : Continuous (fun q : S × S =>
        Function.uncurry p q * Real.log (Function.uncurry p q / Q q)) :=
      hp_cont.mul ((Continuous.div hp_cont hQ_cont fun q => ne_of_gt (hQ_pos q)).log
        fun q => ne_of_gt (div_pos (hp_pos q.1 q.2) (hQ_pos q)))
    exact MeasureTheory.integral_prod _
      (hkl_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hF_eq] at hF_prod_pos hkl_prod
  rw [hkl_eq] at hkl_prod
  have hZ4_pos : 0 < Z₄ :=
    lt_of_lt_of_le (mul_pos (pow_pos hF_prod_pos 4) (pow_pos hZ2_pos 2)) hpow4
  have hdef_le := partitionDefect_le_neg_two_log_of_pow_four_le hZ2_pos hZ4_pos hF_prod_pos hpow4
  exact hdef_le.trans hkl_prod

/-- **Spectrum-Free Opposite-Cut Total-Variation Criterion `d_TV(p, π ⊗ π) ≤ 0.00498 ⟹ a < 0.01`**:
For any continuous symmetric strictly positive half-period kernel `K : S → S → ℝ` on a compact
probability space `(S, μ)`, if the `L¹` total-variation distance
`(1 / 2) * ∫ x, ∫ y, |p x y - π x * π y| ∂μ ∂μ ≤ 498 / 100000`, then
`log Z₂ - (1 / 2) * log Z₄ < 1 / 100`. -/
theorem symmetricKernel_partitionDefect_lt_one_hundredth_of_tv_le
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (K : S → S → ℝ)
    (hK_cont : Continuous (Function.uncurry K))
    (hK_pos : ∀ x y, 0 < K x y)
    (hK_symm : ∀ x y, K x y = K y x)
    (htv :
      let Z₂ := ∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ
      let p : S → S → ℝ := fun x y => (K x y) ^ 2 / Z₂
      let π : S → ℝ := fun x => ∫ y, p x y ∂μ
      (1 / 2 : ℝ) * (∫ x, ∫ y, |p x y - π x * π y| ∂μ ∂μ) ≤ 498 / 100000) :
    let Z₂ := ∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ
    let K₂ : S → S → ℝ := fun x₀ x₂ => ∫ x₁, K x₀ x₁ * K x₁ x₂ ∂μ
    let Z₄ := ∫ x₀, ∫ x₂, (K₂ x₀ x₂) ^ 2 ∂μ ∂μ
    Real.log Z₂ - (1 / 2 : ℝ) * Real.log Z₄ < 1 / 100 := by
  intro Z₂ K₂ Z₄
  let p : S → S → ℝ := fun x y => (K x y) ^ 2 / Z₂
  let π : S → ℝ := fun x => ∫ y, p x y ∂μ
  have hne : Nonempty S := by
    by_contra hempty
    have hI : IsEmpty S := not_nonempty_iff.mp hempty
    have hμ0 : (1 : ENNReal) = 0 := by
      rw [← measure_univ (μ := μ), Set.univ_eq_empty_iff.mpr hI, measure_empty]
    exact one_ne_zero hμ0
  obtain ⟨qm, _, hqm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hK_cont.continuousOn
  set kmin : ℝ := K qm.1 qm.2
  have hkmin_pos : 0 < kmin := hK_pos qm.1 qm.2
  have hK_ge : ∀ x y, kmin ≤ K x y := fun x y => hqm (Set.mem_univ (x, y))
  have hZ2_prod : Z₂ = ∫ q : S × S, (Function.uncurry K q) ^ 2 ∂(μ.prod μ) :=
    (MeasureTheory.integral_prod _
      ((hK_cont.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).symm
  have hZ2_pos : 0 < Z₂ := by
    rw [hZ2_prod]
    have hle : (∫ _q : S × S, kmin ^ 2 ∂(μ.prod μ)) ≤
        ∫ q : S × S, (Function.uncurry K q) ^ 2 ∂(μ.prod μ) :=
      integral_mono (integrable_const _)
        ((hK_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun q => pow_le_pow_left₀ (le_of_lt hkmin_pos) (hK_ge q.1 q.2) 2)
    have hc : (∫ _q : S × S, kmin ^ 2 ∂(μ.prod μ)) = kmin ^ 2 := by
      simp [Measure.real, measure_univ]
    exact lt_of_lt_of_le (pow_pos hkmin_pos 2) (hc ▸ hle)
  have hp_cont : Continuous (Function.uncurry p) := (hK_cont.pow 2).div_const Z₂
  have hp_nn : ∀ q : S × S, 0 ≤ Function.uncurry p q :=
    fun q => div_nonneg (sq_nonneg _) (le_of_lt hZ2_pos)
  have hp_norm_prod : ∫ q : S × S, Function.uncurry p q ∂(μ.prod μ) = 1 := by
    have hZ2_eq : (∫ q : S × S, (K q.1 q.2) ^ 2 ∂(μ.prod μ)) = Z₂ := by
      simpa only [Function.uncurry] using hZ2_prod.symm
    dsimp only [p, Function.uncurry]
    rw [integral_div, hZ2_eq, div_self (ne_of_gt hZ2_pos)]
  have hπ_cont : Continuous π := by
    have hc := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun x y => p x y) hp_cont (s := Set.univ) isCompact_univ
    simpa only [Measure.restrict_univ] using hc
  have hπ_nn : ∀ x, 0 ≤ π x := fun x => integral_nonneg fun y => hp_nn (x, y)
  have hπ_norm : ∫ x, π x ∂μ = 1 := by
    have hp_int : Integrable (Function.uncurry p) (μ.prod μ) :=
      hp_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hprod := MeasureTheory.integral_prod (Function.uncurry p) hp_int
    dsimp only [Function.uncurry] at hprod
    dsimp only [π]
    rw [← hprod]
    exact hp_norm_prod
  let Q : S × S → ℝ := fun q => π q.1 * π q.2
  have hQ_cont : Continuous Q := (hπ_cont.comp continuous_fst).mul (hπ_cont.comp continuous_snd)
  have hQ_nn : ∀ q : S × S, 0 ≤ Q q := fun q => mul_nonneg (hπ_nn q.1) (hπ_nn q.2)
  have hQ_norm_prod : ∫ q : S × S, Q q ∂(μ.prod μ) = 1 := by
    rw [MeasureTheory.integral_prod Q
      (hQ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    dsimp only [Q]
    have hinner : ∀ x, (∫ y, π x * π y ∂μ) = π x := by
      intro x
      rw [integral_const_mul, hπ_norm, mul_one]
    simp_rw [hinner]
    exact hπ_norm
  have hpow4 := symmetricKernel_bhattacharyya_pow_four_le_traceFour μ K π
    hK_cont (fun x y => le_of_lt (hK_pos x y)) hK_symm
    hπ_cont hπ_nn hπ_norm hZ2_pos
  have htv_bhat := one_sub_half_L1_le_bhattacharyya (μ.prod μ)
    hp_cont hQ_cont hp_nn hQ_nn hp_norm_prod hQ_norm_prod
  have hL1_eq : (∫ q : S × S, |Function.uncurry p q - Q q| ∂(μ.prod μ)) =
      ∫ x, ∫ y, |p x y - π x * π y| ∂μ ∂μ :=
    MeasureTheory.integral_prod _
      (((hp_cont.sub hQ_cont).abs).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
  have hF_eq : (∫ q : S × S, Real.sqrt (Function.uncurry p q * Q q) ∂(μ.prod μ)) =
      ∫ x, ∫ y, Real.sqrt (p x y * π x * π y) ∂μ ∂μ := by
    rw [MeasureTheory.integral_prod (fun q : S × S => Real.sqrt (Function.uncurry p q * Q q))
      ((Real.continuous_sqrt.comp (hp_cont.mul hQ_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [Function.uncurry, Q]
    rw [mul_assoc]
  rw [hL1_eq, hF_eq] at htv_bhat
  set F := ∫ x, ∫ y, Real.sqrt (p x y * π x * π y) ∂μ ∂μ
  have hdtv : (1 / 2 : ℝ) * (∫ x, ∫ y, |p x y - π x * π y| ∂μ ∂μ) ≤ 498 / 100000 := htv
  have hF_pos : 0 < F := by linarith
  have hZ4_pos : 0 < Z₄ :=
    lt_of_lt_of_le (mul_pos (pow_pos hF_pos 4) (pow_pos hZ2_pos 2)) hpow4
  have hdef_le := partitionDefect_le_neg_two_log_of_pow_four_le hZ2_pos hZ4_pos hF_pos hpow4
  exact lt_of_le_of_lt hdef_le (neg_two_log_lt_one_hundredth_of_tv_le hdtv htv_bhat)

private instance instNeZeroTwoMulAxial (m : ℕ) [NeZero m] : NeZero (2 * m) :=
  ⟨by have := NeZero.ne m; omega⟩

private instance instNeZeroFourMulAxial (m : ℕ) [NeZero m] : NeZero (4 * m) :=
  ⟨by have := NeZero.ne m; omega⟩

/-- 3D spatial gauge configuration on a single temporal slice of `halfTorusDim b` (`3 (2b)³` links). -/
abbrev SpatialSlice3DConfig (N b : ℕ) := (Spatial3D b × Fin 3) → SUN N

/-- Local 3D spatial gauge transformation `u^h(x, i) = h(x) * u(x, i) * h(x + e_i)⁻¹` on a
closed 3-torus slice `(ℤ / 2bℤ)³` (`∂((ℤ / 2bℤ)³) = ∅`). -/
def spatialSlice3DGaugeTransform {N b : ℕ}
    (h : Spatial3D b → SUN N) (u : SpatialSlice3DConfig N b) : SpatialSlice3DConfig N b :=
  fun e => h e.1 * u e * (h (shiftSpatial3D e.1 e.2))⁻¹

/-- Site constructor on `halfTorusDim b = vec4Dim b (2b) (2b) (2b)` from `(t₀, x)`. -/
def mkHalfTorusSite {b : ℕ} (t₀ : ZMod b) (x : Spatial3D b) : Site4D (halfTorusDim b)
  | 0 => t₀
  | 1 => x 0
  | 2 => x 1
  | 3 => x 2

/-- Spatial 3-coordinate projection of a site `X : Site4D (halfTorusDim b)`. -/
def halfTorusSpatialProj {b : ℕ} (X : Site4D (halfTorusDim b)) : Spatial3D b
  | 0 => X 1
  | 1 => X 2
  | 2 => X 3

/-- Restriction of a 4D gauge configuration `U : GaugeConfig N (halfTorusDim b)` to the 3D spatial
links on temporal slice `t₀ : ZMod b`. -/
def restrictToSpatialSlice3D {N b : ℕ} (t₀ : ZMod b)
    (U : GaugeConfig N (halfTorusDim b)) : SpatialSlice3DConfig N b :=
  fun e => U (mkHalfTorusSite t₀ e.1, e.2.succ)

/-- Temporal `ℕ`-coordinate `(X 0).val ∈ {0, …, b - 1}` of `X : Site4D (halfTorusDim b)`. -/
def halfTorusTimeVal {b : ℕ} (X : Site4D (halfTorusDim b)) : ℕ :=
  @ZMod.val b (X 0)

@[simp]
lemma halfTorusTimeVal_mk {b : ℕ} (t₀ : ZMod b) (x : Spatial3D b) :
    halfTorusTimeVal (mkHalfTorusSite t₀ x) = t₀.val := rfl

@[simp]
lemma halfTorusSpatialProj_mk {b : ℕ} (t₀ : ZMod b) (x : Spatial3D b) :
    halfTorusSpatialProj (mkHalfTorusSite t₀ x) = x := by
  ext j; fin_cases j <;> rfl

/-- Joint 4D gauge transformation lifting **two independent** 3D spatial gauge transformations
`h₀, h_m : Spatial3D (2 * m) → SUN N` onto opposite temporal slices `t = 0` and `t = m` of
`halfTorusDim (2 * m) = (2m, 4m, 4m, 4m)` (and `1` on all other temporal slices). -/
def twoOppositeSliceGaugeLift {N m : ℕ}
    (h₀ hm : Spatial3D (2 * m) → SUN N) : Site4D (halfTorusDim (2 * m)) → SUN N :=
  fun X =>
    if halfTorusTimeVal X = 0 then h₀ (halfTorusSpatialProj X)
    else if halfTorusTimeVal X = m then hm (halfTorusSpatialProj X)
    else 1

/-- **Independent Two-Slice `G_{3D} × G_{3D}` Local Gauge Invariance on `halfTorusDim (2 * m)`**:
For every `N : ℕ`, every `m ≥ 1` (`[NeZero m]`), every `β : ℝ`, every pair of **independent** 3D
spatial gauge transformations `h₀, hm : Spatial3D (2 * m) → SUN N`, and every observable
`Φ : SpatialSlice3DConfig N (2 * m) → SpatialSlice3DConfig N (2 * m) → ℝ` of the two opposite 3D
spatial slices `t = 0` and `t = m`,
`⟨Φ(U₀^{h₀}, U_m^{hm})⟩_{N, halfTorusDim(2m), β} = ⟨Φ(U₀, U_m)⟩_{N, halfTorusDim(2m), β}`.
Because `∂((ℤ / 4mℤ)³) = ∅`, this proves that the two-slice marginal density and its mutual
information / total-variation distance factor identically to the 3D gauge-orbit quotient
`𝒳_{4m} × 𝒳_{4m}` with zero pinned-boundary Wilson lines. -/
theorem wilsonExpectation_oppositeSlice_indepGaugeInvariant
    (N m : ℕ) [NeZero m] (β : ℝ)
    (h₀ hm : Spatial3D (2 * m) → SUN N)
    (Φ : SpatialSlice3DConfig N (2 * m) → SpatialSlice3DConfig N (2 * m) → ℝ) :
    wilsonExpectation N (halfTorusDim (2 * m)) β
      (fun U => Φ
        (spatialSlice3DGaugeTransform h₀ (restrictToSpatialSlice3D 0 U))
        (spatialSlice3DGaugeTransform hm (restrictToSpatialSlice3D (m : ZMod (2 * m)) U))) =
    wilsonExpectation N (halfTorusDim (2 * m)) β
      (fun U => Φ
        (restrictToSpatialSlice3D 0 U)
        (restrictToSpatialSlice3D (m : ZMod (2 * m)) U)) := by
  let g : Site4D (halfTorusDim (2 * m)) → SUN N := twoOppositeSliceGaugeLift h₀ hm
  have hm_ne : m ≠ 0 := NeZero.ne m
  have hm_val : ((m : ZMod (2 * m))).val = m :=
    ZMod.val_natCast_of_lt (by omega)
  have hshift_sp : ∀ (t₀ : ZMod (2 * m)) (x : Spatial3D (2 * m)) (i : Fin 3),
      shiftSite (L := halfTorusDim (2 * m)) (mkHalfTorusSite t₀ x) i.succ =
        mkHalfTorusSite t₀ (shiftSpatial3D x i) := by
    intro t₀ x i
    ext σ
    fin_cases i <;> fin_cases σ <;> rfl
  have hslice0 : ∀ U : GaugeConfig N (halfTorusDim (2 * m)),
      restrictToSpatialSlice3D 0 (gaugeTransform g U) =
        spatialSlice3DGaugeTransform h₀ (restrictToSpatialSlice3D 0 U) := by
    intro U
    funext e
    rcases e with ⟨x, i⟩
    unfold restrictToSpatialSlice3D gaugeTransform spatialSlice3DGaugeTransform
    rw [hshift_sp 0 x i]
    have hg1 : g (mkHalfTorusSite 0 x) = h₀ x := by
      simp [g, twoOppositeSliceGaugeLift]
    have hg2 : g (mkHalfTorusSite 0 (shiftSpatial3D x i)) = h₀ (shiftSpatial3D x i) := by
      simp [g, twoOppositeSliceGaugeLift]
    rw [hg1, hg2]
  have hslicem : ∀ U : GaugeConfig N (halfTorusDim (2 * m)),
      restrictToSpatialSlice3D (m : ZMod (2 * m)) (gaugeTransform g U) =
        spatialSlice3DGaugeTransform hm (restrictToSpatialSlice3D (m : ZMod (2 * m)) U) := by
    intro U
    funext e
    rcases e with ⟨x, i⟩
    unfold restrictToSpatialSlice3D gaugeTransform spatialSlice3DGaugeTransform
    rw [hshift_sp (m : ZMod (2 * m)) x i]
    have hg1 : g (mkHalfTorusSite (m : ZMod (2 * m)) x) = hm x := by
      simp [g, twoOppositeSliceGaugeLift, hm_val, hm_ne]
    have hg2 : g (mkHalfTorusSite (m : ZMod (2 * m)) (shiftSpatial3D x i)) =
        hm (shiftSpatial3D x i) := by
      simp [g, twoOppositeSliceGaugeLift, hm_val, hm_ne]
    rw [hg1, hg2]
  have hpull := wilsonExpectation_of_gaugeInvariant (N := N) (L := halfTorusDim (2 * m)) β g
    (fun V => Φ (restrictToSpatialSlice3D 0 V)
      (restrictToSpatialSlice3D (m : ZMod (2 * m)) V))
  rw [← hpull]
  congr 1
  funext U
  rw [hslice0 U, hslicem U]

/-! ## Section 3: Open-Slab Temporal-Tree Axial Gauge Reduction, `14 * tanh β < 1` Symmetric
    `cosh`-Lyapunov Contraction, and Explicit Finite-Volume `|a_N(b; β)| < 1 / 100` Certificate
    (`b ≥ 24`, `0 ≤ β ≤ 1 / 20`) -/

/-- Axial-gauge projection on `SlabConfig N b R` setting all slab temporal links (`e.1.2 = 0`)
to `1 : SUN N` while keeping all spatial links (`e.1.2 ≠ 0`) unchanged. -/
def axialExtend {N b R : ℕ} (u : SlabConfig N b R) : SlabConfig N b R :=
  fun e => if e.1.2 = 0 then 1 else u e

theorem continuous_axialExtend {N b R : ℕ} :
    Continuous (axialExtend (N := N) (b := b) (R := R)) := by
  refine continuous_pi fun e => ?_
  unfold axialExtend
  by_cases he : e.1.2 = 0
  · simp only [he, ↓reduceIte]; exact continuous_const
  · simp only [he, ↓reduceIte]; exact continuous_apply e

@[simp]
theorem axialExtend_idem {N b R : ℕ} (u : SlabConfig N b R) :
    axialExtend (axialExtend u) = axialExtend u := by
  funext e
  unfold axialExtend
  by_cases he : e.1.2 = 0 <;> simp [he]

theorem axialExtend_update_temporal {N b R : ℕ}
    (u : SlabConfig N b R) {e : SlabLink b R} (he : e.1.2 = 0) (g : SUN N) :
    axialExtend (Function.update u e g) = axialExtend u := by
  funext e'
  unfold axialExtend
  by_cases he' : e'.1.2 = 0
  · simp [he']
  · have hne : e' ≠ e := fun h => he' (h ▸ he)
    simp [he', Function.update_of_ne hne]

theorem axialExtend_update_spatial {N b R : ℕ}
    (u : SlabConfig N b R) {e : SlabLink b R} (he : e.1.2 ≠ 0) (g : SUN N) :
    axialExtend (Function.update u e g) = Function.update (axialExtend u) e g := by
  funext e'
  by_cases hee' : e' = e
  · subst hee'
    unfold axialExtend
    simp [he, Function.update_self]
  · unfold axialExtend
    by_cases he' : e'.1.2 = 0 <;> simp [he', Function.update_of_ne hee']

/-- For any continuous `F : SlabConfig N b R → ℝ`, `F ∘ axialExtend` has zero oscillation along
every slab temporal link (`e.1.2 = 0`). -/
theorem coordOsc_comp_axialExtend_temporal {N b R : ℕ}
    {F : SlabConfig N b R → ℝ} (hF : Continuous F)
    {e : SlabLink b R} (he : e.1.2 = 0) :
    coordOsc (F ∘ axialExtend) e = 0 := by
  have hle : coordOsc (F ∘ axialExtend) e ≤ 0 := by
    refine coordOsc_le_of_forall (F ∘ axialExtend) e le_rfl fun u g => ?_
    dsimp only [Function.comp_apply]
    rw [axialExtend_update_temporal u he g, sub_self, abs_zero]
  linarith [coordOsc_nonneg (hF.comp continuous_axialExtend) e]

/-- Precomposing with `axialExtend` never increases `coordOsc` along any slab link. -/
theorem coordOsc_comp_axialExtend_le {N b R : ℕ}
    {F : SlabConfig N b R → ℝ} (hF : Continuous F) (e : SlabLink b R) :
    coordOsc (F ∘ axialExtend) e ≤ coordOsc F e := by
  by_cases he : e.1.2 = 0
  · rw [coordOsc_comp_axialExtend_temporal hF he]
    exact coordOsc_nonneg hF e
  · refine coordOsc_le_of_forall (F ∘ axialExtend) e (coordOsc_nonneg hF e) fun u g => ?_
    dsimp only [Function.comp_apply]
    rw [axialExtend_update_spatial u he g]
    exact abs_sub_update_le_coordOsc hF (axialExtend u) e g

/-- Site constructor `(k : ZMod L0, x)` on `vec4Dim L0 (2b) (2b) (2b)`. -/
def mkTorusSite (L0 : ℕ) {b : ℕ} (k : ℕ) (x : Spatial3D b) :
    Site4D (vec4Dim L0 (2 * b) (2 * b) (2 * b))
  | 0 => (k : ZMod L0)
  | 1 => x 0
  | 2 => x 1
  | 3 => x 2

/-- Temporal `ℕ`-coordinate `(X 0).val ∈ {0, …, L0 - 1}` of `X : Site4D (vec4Dim L0 (2b) (2b) (2b))`. -/
def torusTimeVal (L0 : ℕ) {b : ℕ}
    (X : Site4D (vec4Dim L0 (2 * b) (2 * b) (2 * b))) : ℕ :=
  @ZMod.val L0 (X 0)

/-- Spatial 3-coordinate projection of `X : Site4D (vec4Dim L0 (2b) (2b) (2b))`. -/
def torusSpatialProj (L0 : ℕ) {b : ℕ}
    (X : Site4D (vec4Dim L0 (2 * b) (2 * b) (2 * b))) : Spatial3D b
  | 0 => X 1
  | 1 => X 2
  | 2 => X 3

@[simp]
lemma torusTimeVal_mkTorusSite (L0 : ℕ) {b : ℕ} (k : ℕ) (x : Spatial3D b) :
    torusTimeVal L0 (mkTorusSite L0 k x) = @ZMod.val L0 (k : ZMod L0) := rfl

@[simp]
lemma torusSpatialProj_mkTorusSite (L0 : ℕ) {b : ℕ} (k : ℕ) (x : Spatial3D b) :
    torusSpatialProj L0 (mkTorusSite L0 k x) = x := by
  ext j; fin_cases j <;> rfl

/-- Open-line temporal Wilson holonomy from slice `0` up to slice `k` along spatial column `x`. -/
def slabTemporalLine {N b : ℕ} (L0 : ℕ)
    (U : GaugeConfig N (vec4Dim L0 (2 * b) (2 * b) (2 * b))) (x : Spatial3D b) : ℕ → SUN N
  | 0 => 1
  | k + 1 => slabTemporalLine L0 U x k * U (mkTorusSite L0 k x, 0)

/-- Open-slab temporal-tree gauge transformation `g_U` trivializing all slab temporal links. -/
def axialGaugeMap {N b : ℕ} (L0 : ℕ)
    (U : GaugeConfig N (vec4Dim L0 (2 * b) (2 * b) (2 * b))) :
    Site4D (vec4Dim L0 (2 * b) (2 * b) (2 * b)) → SUN N :=
  fun X => slabTemporalLine L0 U (torusSpatialProj L0 X) (torusTimeVal L0 X)

/-- Axial-gauge-fixed 4D configuration `V(U) = gaugeTransform (axialGaugeMap L0 U) U`. -/
def axialGaugeFixed {N b : ℕ} (L0 : ℕ)
    (U : GaugeConfig N (vec4Dim L0 (2 * b) (2 * b) (2 * b))) :
    GaugeConfig N (vec4Dim L0 (2 * b) (2 * b) (2 * b)) :=
  gaugeTransform (axialGaugeMap L0 U) U

theorem continuous_slabTemporalLine {N b : ℕ} (L0 : ℕ) (x : Spatial3D b) (k : ℕ) :
    Continuous (fun U : GaugeConfig N (vec4Dim L0 (2 * b) (2 * b) (2 * b)) =>
      slabTemporalLine L0 U x k) := by
  induction k with
  | zero => exact continuous_const
  | succ m ih => exact ih.mul (continuous_apply (mkTorusSite L0 m x, 0))

theorem continuous_axialGaugeFixed {N b : ℕ} (L0 : ℕ) :
    Continuous (axialGaugeFixed (N := N) (b := b) L0) := by
  refine continuous_pi fun e => ?_
  unfold axialGaugeFixed gaugeTransform axialGaugeMap
  have c1 : Continuous (fun U : GaugeConfig N (vec4Dim L0 (2 * b) (2 * b) (2 * b)) =>
      slabTemporalLine L0 U (torusSpatialProj L0 e.1) (torusTimeVal L0 e.1)) :=
    continuous_slabTemporalLine L0 _ _
  have c2 : Continuous (fun U : GaugeConfig N (vec4Dim L0 (2 * b) (2 * b) (2 * b)) => U e) :=
    continuous_apply e
  have c3 : Continuous (fun U : GaugeConfig N (vec4Dim L0 (2 * b) (2 * b) (2 * b)) =>
      (slabTemporalLine L0 U (torusSpatialProj L0 (shiftSite e.1 e.2))
        (torusTimeVal L0 (shiftSite e.1 e.2)))⁻¹) :=
    (continuous_slabTemporalLine L0 _ _).inv
  exact (c1.mul c2).mul c3

/-- Every slab temporal link (`e.1.2 = 0`, `t ≤ 2R`) of `axialGaugeFixed L0 U` equals `1`, so
`axialExtend (restrictToSlab L0 (axialGaugeFixed L0 U)) = restrictToSlab L0 (axialGaugeFixed L0 U)`. -/
theorem axialExtend_restrictToSlab_axialGaugeFixed {N b R L0 : ℕ}
    (hL0 : 2 * R + 2 ≤ L0)
    (U : GaugeConfig N (vec4Dim L0 (2 * b) (2 * b) (2 * b))) :
    axialExtend (restrictToSlab (R := R) L0 (axialGaugeFixed L0 U)) =
      restrictToSlab (R := R) L0 (axialGaugeFixed L0 U) := by
  have : NeZero L0 := ⟨by omega⟩
  funext e
  unfold axialExtend restrictToSlab
  by_cases he0 : e.1.2 = 0
  · simp only [he0, ↓reduceIte]
    rcases e with ⟨⟨⟨t, x⟩, μ⟩, hlink⟩
    dsimp only at he0
    subst he0
    have ht_le : t.val ≤ 2 * R := by
      unfold isSlabLink at hlink; simp at hlink; exact hlink
    have ht_lt : t.val < L0 := by omega
    have ht1_lt : t.val + 1 < L0 := by omega
    have hemb : embedSlabSite L0 (t, x) = mkTorusSite L0 t.val x := rfl
    have hshift : shiftSite (mkTorusSite L0 t.val x) 0 = mkTorusSite L0 (t.val + 1) x := by
      ext σ
      by_cases hσ0 : σ = 0
      · subst hσ0
        unfold shiftSite
        rw [Function.update_self]
        dsimp only [mkTorusSite]
        push_cast
        rfl
      · fin_cases σ
        · exact absurd rfl hσ0
        · rfl
        · rfl
        · rfl
    unfold axialGaugeFixed gaugeTransform axialGaugeMap embedSlabLink
    dsimp only
    rw [hemb, hshift]
    simp only [torusSpatialProj_mkTorusSite, torusTimeVal_mkTorusSite,
      ZMod.val_natCast_of_lt ht_lt, ZMod.val_natCast_of_lt ht1_lt, slabTemporalLine]
    exact (mul_inv_cancel (slabTemporalLine L0 U x t.val * U (mkTorusSite L0 t.val x, 0))).symm
  · simp only [he0, ↓reduceIte]

/-- Pointwise gauge-invariance reduction of any slab plaquette trace to `axialExtend` applied to
`restrictToSlab L0 (axialGaugeFixed L0 U)`. -/
theorem normalizedPlaquetteTrace_embedSlabPlaq_eq_axialExtend {N b R L0 : ℕ}
    (hL0 : 2 * R + 2 ≤ L0) (p : SlabPlaquette b R)
    (U : GaugeConfig N (vec4Dim L0 (2 * b) (2 * b) (2 * b))) :
    normalizedPlaquetteTrace (embedSlabPlaq L0 p) U =
      ((fun u : SlabConfig N b R => ((slabPlaqHolonomy u p).1.trace.re) / (N : ℝ)) ∘ axialExtend)
        (restrictToSlab L0 (axialGaugeFixed L0 U)) := by
  dsimp only [Function.comp_apply]
  rw [axialExtend_restrictToSlab_axialGaugeFixed hL0 U, ← plaquetteHolonomy_embedSlabPlaq]
  unfold normalizedPlaquetteTrace axialGaugeFixed
  rw [trace_plaquetteHolonomy_gaugeTransform]

/-- Updating any **spatial** 4-torus link `eL` (`eL.2 ≠ 0`) leaves `axialGaugeMap L0 U` unchanged
and updates `axialGaugeFixed L0 U` only at `eL` by left/right multiplication. -/
theorem axialGaugeFixed_update_of_ne_zero {N b L0 : ℕ}
    (U : GaugeConfig N (vec4Dim L0 (2 * b) (2 * b) (2 * b)))
    {eL : Link4D (vec4Dim L0 (2 * b) (2 * b) (2 * b))} (heL : eL.2 ≠ 0) (h : SUN N) :
    axialGaugeFixed L0 (Function.update U eL h) =
      Function.update (axialGaugeFixed L0 U) eL
        (axialGaugeMap L0 U eL.1 * h * (axialGaugeMap L0 U (shiftSite eL.1 eL.2))⁻¹) := by
  have hline : ∀ (x : Spatial3D b) (k : ℕ),
      slabTemporalLine L0 (Function.update U eL h) x k = slabTemporalLine L0 U x k := by
    intro x k
    induction k with
    | zero => rfl
    | succ m ih =>
      have hne : (mkTorusSite L0 m x, (0 : Fin 4)) ≠ eL := fun heq =>
        heL (congrArg Prod.snd heq).symm
      simp only [slabTemporalLine, ih, Function.update_of_ne hne]
  have hmap : axialGaugeMap L0 (Function.update U eL h) = axialGaugeMap L0 U := by
    funext X
    unfold axialGaugeMap
    exact hline _ _
  funext e
  unfold axialGaugeFixed gaugeTransform
  rw [hmap]
  by_cases he : e = eL
  · subst he; simp [Function.update_self]
  · simp [Function.update_of_ne he]

/-- Axial-gauge spatial single-link conditional Wilson Gibbs expectation operator on `SlabConfig`. -/
noncomputable def axialSlabGibbsUpdate (N : ℕ) {b R : ℕ} [NeZero b]
    (β : ℝ) (e₀ : SlabLink b R) (F : SlabConfig N b R → ℝ) (u : SlabConfig N b R) : ℝ :=
  slabGibbsUpdate N β e₀ (F ∘ axialExtend) (axialExtend u)

theorem continuous_axialSlabGibbsUpdate (N : ℕ) {b R : ℕ} [NeZero b]
    (β : ℝ) (e₀ : SlabLink b R) {F : SlabConfig N b R → ℝ} (hF : Continuous F) :
    Continuous (axialSlabGibbsUpdate N β e₀ F) :=
  (continuous_slabGibbsUpdate N β e₀ (hF.comp continuous_axialExtend)).comp continuous_axialExtend

@[simp]
theorem axialSlabGibbsUpdate_comp_axialExtend (N : ℕ) {b R : ℕ} [NeZero b]
    (β : ℝ) (e₀ : SlabLink b R) (F : SlabConfig N b R → ℝ) :
    (axialSlabGibbsUpdate N β e₀ F) ∘ axialExtend = axialSlabGibbsUpdate N β e₀ F := by
  funext u
  unfold axialSlabGibbsUpdate
  dsimp only [Function.comp_apply]
  rw [axialExtend_idem]

/-- **Exact Torus Stationarity of Interior Spatial Axial-Gauge Single-Link Gibbs Updates**:
On every 4-torus `vec4Dim L0 (2b) (2b) (2b)` with `2R + 2 ≤ L0`, applying
`axialSlabGibbsUpdate N β e₀` at any interior **spatial** slab link `e₀` (`e₀.1.2 ≠ 0`,
`1 ≤ t(e₀) ≤ 2R`) preserves the Wilson Gibbs expectation of `restrictToSlab L0 (axialGaugeFixed L0 U)`
identically. -/
theorem wilsonExpectation_axialSlabGibbsUpdate (N : ℕ) {b R L0 : ℕ} [NeZero b] [NeZero L0]
    (hL0 : 2 * R + 2 ≤ L0) (β : ℝ)
    {e₀ : SlabLink b R} (hint : isInteriorSlabLink R e₀ = true) (hsp : e₀.1.2 ≠ 0)
    {F : SlabConfig N b R → ℝ} (hF : Continuous F) :
    let L := vec4Dim L0 (2 * b) (2 * b) (2 * b)
    wilsonExpectation N L β
      (fun U => axialSlabGibbsUpdate N β e₀ F (restrictToSlab L0 (axialGaugeFixed L0 U))) =
    wilsonExpectation N L β
      (fun U => (F ∘ axialExtend) (restrictToSlab L0 (axialGaugeFixed L0 U))) := by
  intro L
  let G : SlabConfig N b R → ℝ := F ∘ axialExtend
  have hG : Continuous G := hF.comp continuous_axialExtend
  let eL : Link4D L := embedSlabLink L0 e₀
  have heL_sp : eL.2 ≠ 0 := hsp
  have hrestrict_upd : ∀ (V : GaugeConfig N L) (h : SUN N),
      restrictToSlab L0 (Function.update V eL h) =
        Function.update (restrictToSlab L0 V) e₀ h := by
    intro V h
    funext e
    unfold restrictToSlab
    by_cases he : e = e₀
    · subst he; simp [eL, Function.update_self]
    · have hne : embedSlabLink L0 e ≠ eL := fun hh => he (embedSlabLink_injective hL0 hh)
      simp [Function.update_of_ne he, Function.update_of_ne hne]
  let restSet : Finset (Plaquette4D L) :=
    Finset.univ.filter (fun P : Plaquette4D L => P ∉ incidentPlaquettes eL)
  let restWeight : GaugeConfig N L → ℝ := fun V =>
    Real.exp (-β * ∑ P ∈ restSet, (1 - ((plaquetteHolonomy V P).1.trace.re) / (N : ℝ)))
  have hbw_factor : ∀ (V : GaugeConfig N L) (h : SUN N),
      boltzmannWeight β (Function.update V eL h) =
        slabLocalWeight N β e₀ (restrictToSlab L0 V) h * restWeight V := by
    intro V h
    unfold boltzmannWeight wilsonAction slabLocalWeight
    dsimp only [restWeight]
    rw [← Real.exp_add]
    congr 1
    have hsplit : (∑ P : Plaquette4D L,
        (1 - ((plaquetteHolonomy (Function.update V eL h) P).1.trace.re) / (N : ℝ))) =
        (∑ P ∈ incidentPlaquettes eL,
          (1 - ((plaquetteHolonomy (Function.update V eL h) P).1.trace.re) / (N : ℝ))) +
        (∑ P ∈ restSet,
          (1 - ((plaquetteHolonomy (Function.update V eL h) P).1.trace.re) / (N : ℝ))) := by
      have hs := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Plaquette4D L)))
        (p := fun P => P ∈ incidentPlaquettes eL)
        (f := fun P => (1 - ((plaquetteHolonomy (Function.update V eL h) P).1.trace.re) / (N : ℝ)))).symm
      have hfilt : Finset.univ.filter (fun P : Plaquette4D L => P ∈ incidentPlaquettes eL) =
          incidentPlaquettes eL := by ext P; simp
      rw [hfilt] at hs
      exact hs
    have hrest_eq : (∑ P ∈ restSet,
        (1 - ((plaquetteHolonomy (Function.update V eL h) P).1.trace.re) / (N : ℝ))) =
        ∑ P ∈ restSet, (1 - ((plaquetteHolonomy V P).1.trace.re) / (N : ℝ)) := by
      refine Finset.sum_congr rfl fun P hP => ?_
      rw [Finset.mem_filter] at hP
      have hnot : eL ∉ boundaryFinset P := fun hm =>
        hP.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ P, hm⟩)
      rw [plaquetteHolonomy_update_of_not_mem V eL h hnot]
    have hinc_eq : (∑ P ∈ incidentPlaquettes eL,
        (1 - ((plaquetteHolonomy (Function.update V eL h) P).1.trace.re) / (N : ℝ))) =
        ∑ p ∈ slabIncidentPlaquettes e₀,
          (1 - ((slabPlaqHolonomy (Function.update (restrictToSlab L0 V) e₀ h) p).1.trace.re) /
            (N : ℝ)) := by
      rw [← image_embedSlabPlaq_slabIncident_eq hL0 hint,
        Finset.sum_image (fun p _ q _ h' => embedSlabPlaq_injective hL0 h')]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [plaquetteHolonomy_embedSlabPlaq, hrestrict_upd]
    rw [hsplit, hrest_eq, hinc_eq]
    ring
  have hupd_self : ∀ (u : SlabConfig N b R) (h : SUN N),
      slabGibbsUpdate N β e₀ G (Function.update u e₀ h) = slabGibbsUpdate N β e₀ G u := by
    intro u h
    unfold slabGibbsUpdate slabLocalWeight
    have h1 : ∀ h' : SUN N,
        Function.update (Function.update u e₀ h) e₀ h' = Function.update u e₀ h' :=
      fun h' => by funext e; by_cases he : e = e₀ <;> simp [he]
    simp_rw [h1]
  have hhaar_bi : ∀ (φ : SUN N → ℝ) (a b_inv : SUN N),
      (∫ h : SUN N, φ (a * h * b_inv) ∂(sunHaar N)) = ∫ h : SUN N, φ h ∂(sunHaar N) := by
    intro φ a b_inv
    have h1 : (fun h : SUN N => φ (a * h * b_inv)) = fun h => (fun x => φ (a * x)) (h * b_inv) := by
      funext h; dsimp only; rw [mul_assoc]
    rw [h1, integral_mul_right_eq_self (μ := sunHaar N) (fun x => φ (a * x)) b_inv,
      integral_mul_left_eq_self (μ := sunHaar N) φ a]
  unfold wilsonExpectation
  congr 1
  have hLHS_c : Continuous (fun U : GaugeConfig N L =>
      axialSlabGibbsUpdate N β e₀ F (restrictToSlab L0 (axialGaugeFixed L0 U))) :=
    (continuous_axialSlabGibbsUpdate N β e₀ hF).comp
      ((continuous_restrictToSlab L0).comp (continuous_axialGaugeFixed L0))
  have hRHS_c : Continuous (fun U : GaugeConfig N L =>
      G (restrictToSlab L0 (axialGaugeFixed L0 U))) :=
    hG.comp ((continuous_restrictToSlab L0).comp (continuous_axialGaugeFixed L0))
  rw [integral_configHaar_eq_integral_update eL
      (Φ := fun U => axialSlabGibbsUpdate N β e₀ F (restrictToSlab L0 (axialGaugeFixed L0 U)) *
        boltzmannWeight β U)
      (hLHS_c.mul (continuous_boltzmannWeight β)),
    integral_configHaar_eq_integral_update eL
      (Φ := fun U => G (restrictToSlab L0 (axialGaugeFixed L0 U)) * boltzmannWeight β U)
      (hRHS_c.mul (continuous_boltzmannWeight β))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  set V : GaugeConfig N L := axialGaugeFixed L0 U
  set v : SlabConfig N b R := restrictToSlab L0 V
  let a : SUN N := axialGaugeMap L0 U eL.1
  let b_inv : SUN N := (axialGaugeMap L0 U (shiftSite eL.1 eL.2))⁻¹
  have hbw_U : ∀ h : SUN N,
      boltzmannWeight β (Function.update U eL h) =
        boltzmannWeight β (Function.update V eL (a * h * b_inv)) := by
    intro h
    have hgi : boltzmannWeight β (Function.update U eL h) =
        boltzmannWeight β (axialGaugeFixed L0 (Function.update U eL h)) := by
      unfold boltzmannWeight axialGaugeFixed
      rw [wilsonAction_gaugeTransform]
    rw [hgi, axialGaugeFixed_update_of_ne_zero U heL_sp h]
  have hlhs_bi : (∫ h : SUN N,
      axialSlabGibbsUpdate N β e₀ F (restrictToSlab L0 (axialGaugeFixed L0 (Function.update U eL h))) *
        boltzmannWeight β (Function.update U eL h) ∂(sunHaar N)) =
      ∫ h' : SUN N,
        slabGibbsUpdate N β e₀ G (Function.update v e₀ h') *
          boltzmannWeight β (Function.update V eL h') ∂(sunHaar N) := by
    have hpt : (fun h : SUN N =>
        axialSlabGibbsUpdate N β e₀ F
          (restrictToSlab L0 (axialGaugeFixed L0 (Function.update U eL h))) *
          boltzmannWeight β (Function.update U eL h)) =
        fun h => (fun h' : SUN N =>
          slabGibbsUpdate N β e₀ G (Function.update v e₀ h') *
            boltzmannWeight β (Function.update V eL h')) (a * h * b_inv) := by
      funext h
      unfold axialSlabGibbsUpdate
      rw [axialExtend_restrictToSlab_axialGaugeFixed hL0 (Function.update U eL h),
        axialGaugeFixed_update_of_ne_zero U heL_sp h, hrestrict_upd, hbw_U]
    rw [hpt]
    exact hhaar_bi (fun h' : SUN N =>
      slabGibbsUpdate N β e₀ G (Function.update v e₀ h') *
        boltzmannWeight β (Function.update V eL h')) a b_inv
  have hrhs_bi : (∫ h : SUN N,
      G (restrictToSlab L0 (axialGaugeFixed L0 (Function.update U eL h))) *
        boltzmannWeight β (Function.update U eL h) ∂(sunHaar N)) =
      ∫ h' : SUN N,
        G (Function.update v e₀ h') *
          boltzmannWeight β (Function.update V eL h') ∂(sunHaar N) := by
    have hpt : (fun h : SUN N =>
        G (restrictToSlab L0 (axialGaugeFixed L0 (Function.update U eL h))) *
          boltzmannWeight β (Function.update U eL h)) =
        fun h => (fun h' : SUN N =>
          G (Function.update v e₀ h') *
            boltzmannWeight β (Function.update V eL h')) (a * h * b_inv) := by
      funext h
      rw [axialGaugeFixed_update_of_ne_zero U heL_sp h, hrestrict_upd, hbw_U]
    rw [hpt]
    exact hhaar_bi (fun h' : SUN N =>
      G (Function.update v e₀ h') *
        boltzmannWeight β (Function.update V eL h')) a b_inv
  rw [hlhs_bi, hrhs_bi]
  have hden_pos : 0 < ∫ h' : SUN N, slabLocalWeight N β e₀ v h' ∂(sunHaar N) := by
    have hw_cont : Continuous (fun h' : SUN N => slabLocalWeight N β e₀ v h') :=
      continuous_slabLocalWeight_right N β e₀ v
    obtain ⟨gm, _, hgm⟩ := isCompact_univ.exists_isMinOn
      (⟨(1 : SUN N), Set.mem_univ _⟩ : (Set.univ : Set (SUN N)).Nonempty) hw_cont.continuousOn
    have hle : (∫ _h' : SUN N, slabLocalWeight N β e₀ v gm ∂(sunHaar N)) ≤
        ∫ h' : SUN N, slabLocalWeight N β e₀ v h' ∂(sunHaar N) :=
      integral_mono (integrable_const _)
        (hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun h' => hgm (Set.mem_univ h'))
    have hc : (∫ _h' : SUN N, slabLocalWeight N β e₀ v gm ∂(sunHaar N)) =
        slabLocalWeight N β e₀ v gm := by simp [Measure.real, measure_univ]
    exact lt_of_lt_of_le (slabLocalWeight_pos N β e₀ v gm) (hc ▸ hle)
  have hlhs_pt : (fun h' : SUN N =>
      slabGibbsUpdate N β e₀ G (Function.update v e₀ h') *
        boltzmannWeight β (Function.update V eL h')) =
      fun h' => (slabGibbsUpdate N β e₀ G v * restWeight V) * slabLocalWeight N β e₀ v h' := by
    funext h'
    rw [hupd_self, hbw_factor]
    dsimp only [v]; ring
  have hrhs_pt : (fun h' : SUN N =>
      G (Function.update v e₀ h') * boltzmannWeight β (Function.update V eL h')) =
      fun h' => restWeight V * (G (Function.update v e₀ h') * slabLocalWeight N β e₀ v h') := by
    funext h'
    rw [hbw_factor]
    dsimp only [v]; ring
  rw [hlhs_pt, hrhs_pt, integral_const_mul, integral_const_mul]
  unfold slabGibbsUpdate
  have hden_ne : (∫ h' : SUN N, slabLocalWeight N β e₀ v h' ∂(sunHaar N)) ≠ 0 := ne_of_gt hden_pos
  field_simp [hden_ne]

/-- Symmetric 1D-Laplacian `cosh` eigenweight `w_r(t) = (r^{t - R} + r^{R - t}) / 2` centered at
temporal slice `R`. -/
noncomputable def coshTimeWeight (R : ℕ) (r : ℝ) (t : ℤ) : ℝ :=
  (r ^ (t - (R : ℤ)) + r ^ ((R : ℤ) - t)) / 2

/-- Symmetric `cosh` layer weight on `SlabLink b R`. -/
noncomputable def coshLayerWeight {b : ℕ} (R : ℕ) (r : ℝ) (e : SlabLink b R) : ℝ :=
  coshTimeWeight R r (e.1.1.1.val : ℤ)

@[simp]
theorem coshTimeWeight_center (R : ℕ) (r : ℝ) :
    coshTimeWeight R r (R : ℤ) = 1 := by
  unfold coshTimeWeight
  simp

theorem coshTimeWeight_center_add_one (R : ℕ) {r : ℝ} (_hr : r ≠ 0) :
    coshTimeWeight R r ((R : ℤ) + 1) = (r + r⁻¹) / 2 := by
  unfold coshTimeWeight
  have h1 : (R : ℤ) + 1 - (R : ℤ) = 1 := by ring
  have h2 : (R : ℤ) - ((R : ℤ) + 1) = -1 := by ring
  rw [h1, h2, zpow_one, _root_.zpow_neg_one]

theorem coshTimeWeight_ge_one (R : ℕ) {r : ℝ} (hr : 0 < r) (t : ℤ) :
    1 ≤ coshTimeWeight R r t := by
  unfold coshTimeWeight
  set d : ℤ := t - (R : ℤ)
  have hneg : (R : ℤ) - t = -d := by dsimp only [d]; ring
  rw [hneg, _root_.zpow_neg]
  have hp : 0 < r ^ d := zpow_pos hr d
  have hp_ne : r ^ d ≠ 0 := ne_of_gt hp
  have hdiff : (r ^ d + (r ^ d)⁻¹) / 2 - 1 = (r ^ d - 1) ^ 2 / (2 * r ^ d) := by
    field_simp [hp_ne]; ring
  have hnn : 0 ≤ (r ^ d - 1) ^ 2 / (2 * r ^ d) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith

theorem coshLayerWeight_ge_one {b : ℕ} (R : ℕ) {r : ℝ} (hr : 0 < r) (e : SlabLink b R) :
    1 ≤ coshLayerWeight R r e :=
  coshTimeWeight_ge_one R hr (e.1.1.1.val : ℤ)

/-- Exact 1D-Laplacian eigenfunction identity:
`w_r(t + 1) + w_r(t - 1) = (r + r⁻¹) * w_r(t)` for every `t : ℤ` and `r ≠ 0` (including `t = R`
with zero cusp loss). -/
theorem coshTimeWeight_add_one_add_sub_one (R : ℕ) {r : ℝ} (hr : r ≠ 0) (t : ℤ) :
    coshTimeWeight R r (t + 1) + coshTimeWeight R r (t - 1) =
      (r + r⁻¹) * coshTimeWeight R r t := by
  unfold coshTimeWeight
  set d : ℤ := t - (R : ℤ)
  have e1 : t + 1 - (R : ℤ) = d + 1 := by dsimp only [d]; ring
  have e2 : (R : ℤ) - (t + 1) = -d - 1 := by dsimp only [d]; ring
  have e3 : t - 1 - (R : ℤ) = d - 1 := by dsimp only [d]; ring
  have e4 : (R : ℤ) - (t - 1) = -d + 1 := by dsimp only [d]; ring
  have e5 : (R : ℤ) - t = -d := by dsimp only [d]; ring
  rw [e1, e2, e3, e4, e5,
    zpow_add₀ hr d 1, zpow_sub₀ hr (-d) 1,
    zpow_sub₀ hr d 1, zpow_add₀ hr (-d) 1, zpow_one]
  field_simp [hr]
  ring

/-- Every non-interior spatial slab link lies at `t = 0` or `t = 2R + 1`, hence has
`coshLayerWeight R r e ≥ (r ^ R) / 2` for `1 ≤ r`. -/
theorem coshLayerWeight_ge_half_pow_of_not_interior {b R : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {e : SlabLink b R} (hnot : ¬(isInteriorSlabLink R e = true)) :
    (r ^ R) / 2 ≤ coshLayerWeight R r e := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  unfold isInteriorSlabLink at hnot
  by_cases hμ : e.1.2 = 0
  · simp [hμ] at hnot
  · simp only [hμ, ↓reduceIte, decide_eq_true_eq] at hnot
    have hlt : e.1.1.1.val < 2 * R + 2 := e.1.1.1.isLt
    have hcases : e.1.1.1.val = 0 ∨ e.1.1.1.val = 2 * R + 1 := by omega
    unfold coshLayerWeight coshTimeWeight
    rcases hcases with ht0 | htmax
    · rw [ht0]
      simp only [Nat.cast_zero, zero_sub, sub_zero, zpow_natCast]
      have hpos : 0 < r ^ (-(R : ℤ)) := zpow_pos hr_pos _
      linarith
    · rw [htmax]
      have hd1 : ((2 * R + 1 : ℕ) : ℤ) - (R : ℤ) = ((R + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [hd1, zpow_natCast]
      have hpow : r ^ R ≤ r ^ (R + 1) := pow_le_pow_right₀ hr (Nat.le_succ R)
      have hpos : 0 < r ^ ((R : ℤ) - ((2 * R + 1 : ℕ) : ℤ)) := zpow_pos hr_pos _
      linarith

theorem coordOsc_axialSlabGibbsUpdate_temporal (N : ℕ) {b R : ℕ} [NeZero b]
    (β : ℝ) (e₀ : SlabLink b R) {F : SlabConfig N b R → ℝ} (hF : Continuous F)
    {e : SlabLink b R} (he : e.1.2 = 0) :
    coordOsc (axialSlabGibbsUpdate N β e₀ F) e = 0 := by
  change coordOsc ((slabGibbsUpdate N β e₀ (F ∘ axialExtend)) ∘ axialExtend) e = 0
  exact coordOsc_comp_axialExtend_temporal
    (continuous_slabGibbsUpdate N β e₀ (hF.comp continuous_axialExtend)) he

theorem coordOsc_axialSlabGibbsUpdate_self (N : ℕ) {b R : ℕ} [NeZero b]
    (β : ℝ) (e₀ : SlabLink b R) {F : SlabConfig N b R → ℝ} (hF : Continuous F) :
    coordOsc (axialSlabGibbsUpdate N β e₀ F) e₀ = 0 := by
  have hle : coordOsc (axialSlabGibbsUpdate N β e₀ F) e₀ ≤
      coordOsc (slabGibbsUpdate N β e₀ (F ∘ axialExtend)) e₀ :=
    coordOsc_comp_axialExtend_le
      (continuous_slabGibbsUpdate N β e₀ (hF.comp continuous_axialExtend)) e₀
  rw [coordOsc_slabGibbsUpdate_self] at hle
  linarith [coordOsc_nonneg (continuous_axialSlabGibbsUpdate N β e₀ hF) e₀]

section AxialClassicalDecidable
open Classical

theorem coordOsc_axialSlabGibbsUpdate_ne (N : ℕ) {b R : ℕ} [NeZero b]
    {β : ℝ} (hβ : 0 ≤ β) (e₀ e' : SlabLink b R) (hne : e' ≠ e₀)
    {F : SlabConfig N b R → ℝ} (hF : Continuous F) (hax : F ∘ axialExtend = F) :
    let k := ((slabIncidentPlaquettes e₀).filter (fun p => e' ∈ slabBoundaryFinset p)).card
    coordOsc (axialSlabGibbsUpdate N β e₀ F) e' ≤
      coordOsc F e' + (k : ℝ) * Real.tanh β * coordOsc F e₀ := by
  intro k
  have hle : coordOsc (axialSlabGibbsUpdate N β e₀ F) e' ≤
      coordOsc (slabGibbsUpdate N β e₀ (F ∘ axialExtend)) e' :=
    coordOsc_comp_axialExtend_le
      (continuous_slabGibbsUpdate N β e₀ (hF.comp continuous_axialExtend)) e'
  rw [hax] at hle
  exact hle.trans (coordOsc_slabGibbsUpdate_ne N hβ e₀ e' hne hF)

private lemma slabLink_ext {b R : ℕ} {e1 e2 : SlabLink b R}
    (ht : e1.1.1.1.val = e2.1.1.1.val) (hx : e1.1.1.2 = e2.1.1.2) (hd : e1.1.2 = e2.1.2) :
    e1 = e2 :=
  Subtype.ext (Prod.ext (Prod.ext (Fin.ext ht) hx) hd)

private lemma slabPlaq_ext {b R : ℕ} {p1 p2 : SlabPlaquette b R}
    (ht : p1.1.1.1.val = p2.1.1.1.val) (hx : p1.1.1.2 = p2.1.1.2)
    (hμ : p1.1.2.1.1 = p2.1.2.1.1) (hν : p1.1.2.1.2 = p2.1.2.1.2) :
    p1 = p2 :=
  Subtype.ext (Prod.ext (Prod.ext (Fin.ext ht) hx) (Subtype.ext (Prod.ext hμ hν)))

/-- Symmetric `cosh`-weighted total oscillation `Φ_r(F) = ∑_e w_r(e) δ_e(F)`. -/
noncomputable def weightedAxialCoshOsc {N b R : ℕ} [NeZero b]
    (r : ℝ) (F : SlabConfig N b R → ℝ) : ℝ :=
  ∑ e : SlabLink b R, coshLayerWeight R r e * coordOsc F e

/-- **Axial-Gauge `14`-Neighbor `cosh`-Lyapunov Contraction Under Interior Spatial Gibbs Updates**:
For `0 ≤ β`, `1 ≤ r`, any interior **spatial** slab link `e₀` (`e₀.1.2 ≠ 0`, `1 ≤ t(e₀) ≤ 2R`),
and any continuous axial-gauge observable `F` (`F ∘ axialExtend = F`), updating `e₀` via
`axialSlabGibbsUpdate` decreases `weightedAxialCoshOsc r F` by at least
`(1 - (12 + r + r⁻¹) * tanh β) * (coshLayerWeight R r e₀ * coordOsc F e₀)`. -/
theorem weightedAxialCoshOsc_axialSlabGibbsUpdate_le (N : ℕ) {b R : ℕ} [NeZero b]
    {β r : ℝ} (hβ : 0 ≤ β) (hr : 1 ≤ r)
    {e₀ : SlabLink b R} (hint : isInteriorSlabLink R e₀ = true) (hsp : e₀.1.2 ≠ 0)
    {F : SlabConfig N b R → ℝ} (hF : Continuous F) (hax : F ∘ axialExtend = F) :
    weightedAxialCoshOsc r (axialSlabGibbsUpdate N β e₀ F) ≤
      weightedAxialCoshOsc r F -
        (1 - (12 + r + r⁻¹) * Real.tanh β) *
          (coshLayerWeight R r e₀ * coordOsc F e₀) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have ht_bounds : 1 ≤ e₀.1.1.1.val ∧ e₀.1.1.1.val ≤ 2 * R := by
    unfold isInteriorSlabLink at hint
    simp [hsp] at hint
    exact hint
  unfold weightedAxialCoshOsc
  set F' := axialSlabGibbsUpdate N β e₀ F
  have hsplit_new := Finset.add_sum_erase Finset.univ
    (fun e => coshLayerWeight R r e * coordOsc F' e) (Finset.mem_univ e₀)
  have hsplit_old := Finset.add_sum_erase Finset.univ
    (fun e => coshLayerWeight R r e * coordOsc F e) (Finset.mem_univ e₀)
  rw [← hsplit_new, ← hsplit_old, coordOsc_axialSlabGibbsUpdate_self N β e₀ hF, mul_zero, zero_add]
  let kFn : SlabLink b R → ℕ := fun e' =>
    ((slabIncidentPlaquettes e₀).filter (fun p => e' ∈ slabBoundaryFinset p)).card
  let spRest : Finset (SlabLink b R) :=
    (Finset.univ.erase e₀).filter (fun e' => e'.1.2 ≠ 0)
  -- Temporal links have `coordOsc F' e' = 0 = coordOsc F e'`, so only `spRest` contributes
  have hstep : (∑ e' ∈ Finset.univ.erase e₀, coshLayerWeight R r e' * coordOsc F' e') ≤
      (∑ e' ∈ Finset.univ.erase e₀, coshLayerWeight R r e' * coordOsc F e') +
        (∑ e' ∈ spRest, coshLayerWeight R r e' * (kFn e' : ℝ)) *
          (Real.tanh β * coordOsc F e₀) := by
    have hpt : ∀ e' ∈ Finset.univ.erase e₀,
        coshLayerWeight R r e' * coordOsc F' e' ≤
          coshLayerWeight R r e' * coordOsc F e' +
            (if e'.1.2 ≠ 0 then coshLayerWeight R r e' * (kFn e' : ℝ) else 0) *
              (Real.tanh β * coordOsc F e₀) := by
      intro e' he'
      have hw_nn : 0 ≤ coshLayerWeight R r e' :=
        le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos e')
      by_cases he'_sp : e'.1.2 = 0
      · simp only [he'_sp, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, add_zero]
        have h1 : coordOsc F' e' = 0 := coordOsc_axialSlabGibbsUpdate_temporal N β e₀ hF he'_sp
        have h2 : coordOsc F e' = 0 := by
          rw [← hax]
          exact coordOsc_comp_axialExtend_temporal hF he'_sp
        rw [h1, h2]
      · simp only [he'_sp, ne_eq, not_false_eq_true, ↓reduceIte]
        have hne : e' ≠ e₀ := Finset.ne_of_mem_erase he'
        have hc := coordOsc_axialSlabGibbsUpdate_ne N hβ e₀ e' hne hF hax
        have hm := mul_le_mul_of_nonneg_left hc hw_nn
        dsimp only [F', kFn] at hm ⊢
        linarith [show coshLayerWeight R r e' *
            (coordOsc F e' + (kFn e' : ℝ) * Real.tanh β * coordOsc F e₀) =
          coshLayerWeight R r e' * coordOsc F e' +
            (coshLayerWeight R r e' * (kFn e' : ℝ)) * (Real.tanh β * coordOsc F e₀) by ring]
    calc
      (∑ e' ∈ Finset.univ.erase e₀, coshLayerWeight R r e' * coordOsc F' e')
          ≤ ∑ e' ∈ Finset.univ.erase e₀,
              (coshLayerWeight R r e' * coordOsc F e' +
                (if e'.1.2 ≠ 0 then coshLayerWeight R r e' * (kFn e' : ℝ) else 0) *
                  (Real.tanh β * coordOsc F e₀)) :=
            Finset.sum_le_sum hpt
      _ = (∑ e' ∈ Finset.univ.erase e₀, coshLayerWeight R r e' * coordOsc F e') +
            (∑ e' ∈ spRest, coshLayerWeight R r e' * (kFn e' : ℝ)) *
              (Real.tanh β * coordOsc F e₀) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter]
  -- Exact `12 + r + r⁻¹` bound on `∑ e' ∈ spRest, w_r(e') * k(e₀, e')`
  have h14 : (∑ e' ∈ spRest, coshLayerWeight R r e' * (kFn e' : ℝ)) ≤
      (12 + r + r⁻¹) * coshLayerWeight R r e₀ := by
    have hbip : (∑ e' ∈ spRest, coshLayerWeight R r e' * (kFn e' : ℝ)) =
        ∑ p ∈ slabIncidentPlaquettes e₀,
          ∑ e' ∈ ((slabBoundaryFinset p).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
            coshLayerWeight R r e' := by
      have hk_eq : ∀ e' : SlabLink b R,
          coshLayerWeight R r e' * (kFn e' : ℝ) =
            ∑ p ∈ slabIncidentPlaquettes e₀,
              if e' ∈ slabBoundaryFinset p then coshLayerWeight R r e' else 0 := by
        intro e'
        dsimp only [kFn]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
      simp_rw [hk_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_filter]
      congr 1
      ext e'
      simp only [spRest, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ]
      tauto
    rw [hbip]
    let elecSet : Finset (SlabPlaquette b R) :=
      (slabIncidentPlaquettes e₀).filter (fun p => p.1.2.1.1 = 0)
    let magSet : Finset (SlabPlaquette b R) :=
      (slabIncidentPlaquettes e₀).filter (fun p => ¬(p.1.2.1.1 = 0))
    have hsplit_p : (∑ p ∈ slabIncidentPlaquettes e₀,
        ∑ e' ∈ ((slabBoundaryFinset p).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
          coshLayerWeight R r e') =
        (∑ p ∈ elecSet,
          ∑ e' ∈ ((slabBoundaryFinset p).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
            coshLayerWeight R r e') +
        (∑ p ∈ magSet,
          ∑ e' ∈ ((slabBoundaryFinset p).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
            coshLayerWeight R r e') :=
      (Finset.sum_filter_add_sum_filter_not (slabIncidentPlaquettes e₀)
        (fun p => p.1.2.1.1 = 0) _).symm
    rw [hsplit_p]
    -- Identify `elecSet = {p_up, p_down}` explicitly
    let t₀ : ℕ := e₀.1.1.1.val
    let x₀ : Spatial3D b := e₀.1.1.2
    let i₀ : Fin 4 := e₀.1.2
    have hi₀_pos : (0 : Fin 4) < i₀ := Fin.pos_iff_ne_zero.mpr hsp
    let qe : OrientedPlane4D := ⟨(0, i₀), hi₀_pos⟩
    let p_up : SlabPlaquette b R := ⟨((e₀.1.1.1, x₀), qe), by
      unfold isSlabPlaq; simp [qe, ht_bounds.2]⟩
    let p_down : SlabPlaquette b R := ⟨((⟨t₀ - 1, by dsimp only [t₀]; omega⟩, x₀), qe), by
      unfold isSlabPlaq; simp [qe]; dsimp only [t₀]; omega⟩
    have hp_ne : p_up ≠ p_down := by
      intro heq
      have hv : (p_up.1.1.1).val = (p_down.1.1.1).val :=
        congrArg (fun p : SlabPlaquette b R => p.1.1.1.val) heq
      dsimp only [p_up, p_down, t₀] at hv
      omega
    have hp_up_link3 : slabPlaqBoundaryLinks p_up 3 = e₀ :=
      slabLink_ext rfl rfl rfl
    have hp_down_link1 : slabPlaqBoundaryLinks p_down 1 = e₀ := by
      refine slabLink_ext ?_ rfl rfl
      dsimp only [slabPlaqBoundaryLinks, p_down, qe, t₀]
      simp only [↓reduceDIte]
      have := ht_bounds.1
      omega
    have helec_eq : elecSet = {p_up, p_down} := by
      ext p
      simp only [elecSet, slabIncidentPlaquettes, slabBoundaryFinset, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨k, hk⟩, hμ0⟩
        fin_cases k
        · have hd := congrArg (fun e : SlabLink b R => e.1.2) hk
          dsimp only [slabPlaqBoundaryLinks] at hd
          exact absurd (hd.symm.trans hμ0) hsp
        · right
          dsimp only [slabPlaqBoundaryLinks] at hk
          simp only [hμ0, ↓reduceDIte] at hk
          have ht_eq : p.1.1.1.val + 1 = t₀ :=
            congrArg (fun e : SlabLink b R => e.1.1.1.val) hk
          have hx_eq : p.1.1.2 = x₀ :=
            congrArg (fun e : SlabLink b R => e.1.1.2) hk
          have hν_eq : p.1.2.1.2 = i₀ :=
            congrArg (fun e : SlabLink b R => e.1.2) hk
          exact slabPlaq_ext (by dsimp only [p_down]; omega) hx_eq hμ0 hν_eq
        · have hd := congrArg (fun e : SlabLink b R => e.1.2) hk
          dsimp only [slabPlaqBoundaryLinks] at hd
          exact absurd (hd.symm.trans hμ0) hsp
        · left
          dsimp only [slabPlaqBoundaryLinks] at hk
          have ht_eq : p.1.1.1.val = t₀ :=
            congrArg (fun e : SlabLink b R => e.1.1.1.val) hk
          have hx_eq : p.1.1.2 = x₀ :=
            congrArg (fun e : SlabLink b R => e.1.1.2) hk
          have hν_eq : p.1.2.1.2 = i₀ :=
            congrArg (fun e : SlabLink b R => e.1.2) hk
          exact slabPlaq_ext ht_eq hx_eq hμ0 hν_eq
      · rintro (rfl | rfl)
        · exact ⟨⟨3, hp_up_link3⟩, rfl⟩
        · exact ⟨⟨1, hp_down_link1⟩, rfl⟩
    -- Electric contribution `≤ w_r(t₀ + 1) + w_r(t₀ - 1) = (r + r⁻¹) * w_r(e₀)`
    have helec_le : (∑ p ∈ elecSet,
        ∑ e' ∈ ((slabBoundaryFinset p).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
          coshLayerWeight R r e') ≤
        (r + r⁻¹) * coshLayerWeight R r e₀ := by
      rw [helec_eq, Finset.sum_pair hp_ne]
      let e_up : SlabLink b R := slabPlaqBoundaryLinks p_up 1
      let e_down : SlabLink b R := slabPlaqBoundaryLinks p_down 3
      have hsub_up : ((slabBoundaryFinset p_up).erase e₀).filter (fun e' => e'.1.2 ≠ 0) ⊆
          {e_up} := by
        intro e' he'
        simp only [Finset.mem_filter, Finset.mem_erase, slabBoundaryFinset,
          Finset.mem_image, Finset.mem_univ, true_and] at he'
        rcases he' with ⟨⟨hne0, ⟨k, rfl⟩⟩, hsp'⟩
        rw [Finset.mem_singleton]
        fin_cases k
        · exact absurd rfl hsp'
        · rfl
        · exact absurd rfl hsp'
        · exact absurd hp_up_link3 hne0
      have hsub_down : ((slabBoundaryFinset p_down).erase e₀).filter (fun e' => e'.1.2 ≠ 0) ⊆
          {e_down} := by
        intro e' he'
        simp only [Finset.mem_filter, Finset.mem_erase, slabBoundaryFinset,
          Finset.mem_image, Finset.mem_univ, true_and] at he'
        rcases he' with ⟨⟨hne0, ⟨k, rfl⟩⟩, hsp'⟩
        rw [Finset.mem_singleton]
        fin_cases k
        · exact absurd rfl hsp'
        · exact absurd hp_down_link1 hne0
        · exact absurd rfl hsp'
        · rfl
      have hup_val : (∑ e' ∈ ((slabBoundaryFinset p_up).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
          coshLayerWeight R r e') ≤ coshTimeWeight R r ((t₀ : ℤ) + 1) := by
        have h1 : (∑ e' ∈ ((slabBoundaryFinset p_up).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
            coshLayerWeight R r e') ≤ ∑ e' ∈ ({e_up} : Finset (SlabLink b R)),
              coshLayerWeight R r e' :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_up fun e' _ _ =>
            le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos e')
        rw [Finset.sum_singleton] at h1
        have he_up_w : coshLayerWeight R r e_up = coshTimeWeight R r ((t₀ : ℤ) + 1) := by
          unfold coshLayerWeight
          have ht_up : e_up.1.1.1.val = t₀ + 1 := rfl
          rw [ht_up]
          push_cast; rfl
        rwa [he_up_w] at h1
      have hdown_val : (∑ e' ∈ ((slabBoundaryFinset p_down).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
          coshLayerWeight R r e') ≤ coshTimeWeight R r ((t₀ : ℤ) - 1) := by
        have h1 : (∑ e' ∈ ((slabBoundaryFinset p_down).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
            coshLayerWeight R r e') ≤ ∑ e' ∈ ({e_down} : Finset (SlabLink b R)),
              coshLayerWeight R r e' :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_down fun e' _ _ =>
            le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos e')
        rw [Finset.sum_singleton] at h1
        have he_down_w : coshLayerWeight R r e_down = coshTimeWeight R r ((t₀ : ℤ) - 1) := by
          unfold coshLayerWeight
          have ht_down : e_down.1.1.1.val = t₀ - 1 := rfl
          rw [ht_down]
          have hcast : ((t₀ - 1 : ℕ) : ℤ) = (t₀ : ℤ) - 1 := by
            have h1' : 1 ≤ t₀ := ht_bounds.1
            omega
          rw [hcast]
        rwa [he_down_w] at h1
      calc
        (∑ e' ∈ ((slabBoundaryFinset p_up).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
            coshLayerWeight R r e') +
          (∑ e' ∈ ((slabBoundaryFinset p_down).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
            coshLayerWeight R r e')
            ≤ coshTimeWeight R r ((t₀ : ℤ) + 1) + coshTimeWeight R r ((t₀ : ℤ) - 1) :=
              add_le_add hup_val hdown_val
        _ = (r + r⁻¹) * coshLayerWeight R r e₀ :=
              coshTimeWeight_add_one_add_sub_one R hr_ne (t₀ : ℤ)
    -- Magnetic contribution: `magSet.card ≤ 4` (from `6 - 2 = 4`) and `3` same-slice links each
    have hmag_card : magSet.card ≤ 4 := by
      have htot := Finset.card_filter_add_card_filter_not (s := slabIncidentPlaquettes e₀)
        (fun p => p.1.2.1.1 = 0)
      change elecSet.card + magSet.card = (slabIncidentPlaquettes e₀).card at htot
      have he2 : elecSet.card = 2 := by rw [helec_eq, Finset.card_pair hp_ne]
      have hc6 := card_slabIncidentPlaquettes_le_six e₀
      omega
    have hmag_le : (∑ p ∈ magSet,
        ∑ e' ∈ ((slabBoundaryFinset p).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
          coshLayerWeight R r e') ≤
        12 * coshLayerWeight R r e₀ := by
      have hsame_time : ∀ p ∈ magSet, ∀ e ∈ slabBoundaryFinset p,
          e.1.1.1.val = p.1.1.1.val := by
        intro p hp e he
        have hμ_ne : p.1.2.1.1 ≠ 0 := (Finset.mem_filter.mp hp).2
        rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
        fin_cases k
        · rfl
        · dsimp only [slabPlaqBoundaryLinks]; simp [hμ_ne]
        · rfl
        · rfl
      calc
        (∑ p ∈ magSet,
            ∑ e' ∈ ((slabBoundaryFinset p).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
              coshLayerWeight R r e')
            ≤ ∑ _p ∈ magSet, (3 * coshLayerWeight R r e₀) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hp_inc : e₀ ∈ slabBoundaryFinset p :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
              have ht0_p : e₀.1.1.1.val = p.1.1.1.val := hsame_time p hp e₀ hp_inc
              have hconst : ∀ e' ∈ ((slabBoundaryFinset p).erase e₀).filter (fun e' => e'.1.2 ≠ 0),
                  coshLayerWeight R r e' = coshLayerWeight R r e₀ := by
                intro e' he'
                have he'_mem : e' ∈ slabBoundaryFinset p :=
                  Finset.mem_of_mem_erase (Finset.mem_filter.mp he').1
                unfold coshLayerWeight
                rw [hsame_time p hp e' he'_mem, ht0_p]
              rw [Finset.sum_congr rfl fun e' he' => hconst e' he', Finset.sum_const, nsmul_eq_mul]
              have hc3 : ((((slabBoundaryFinset p).erase e₀).filter
                  (fun e' => e'.1.2 ≠ 0)).card : ℝ) ≤ 3 := by
                have hnat : (((slabBoundaryFinset p).erase e₀).filter
                    (fun e' => e'.1.2 ≠ 0)).card ≤ 3 :=
                  (Finset.card_filter_le _ _).trans (card_erase_slabBoundaryFinset_le_three hp_inc)
                exact_mod_cast hnat
              exact mul_le_mul_of_nonneg_right hc3
                (le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos e₀))
        _ = (magSet.card : ℝ) * (3 * coshLayerWeight R r e₀) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * (3 * coshLayerWeight R r e₀) := by
              have hc4 : (magSet.card : ℝ) ≤ 4 := by exact_mod_cast hmag_card
              have hw_nn : 0 ≤ 3 * coshLayerWeight R r e₀ :=
                mul_nonneg (by norm_num) (le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos e₀))
              exact mul_le_mul_of_nonneg_right hc4 hw_nn
        _ = 12 * coshLayerWeight R r e₀ := by ring
    linarith
  have ht_nn : 0 ≤ Real.tanh β * coordOsc F e₀ := by
    have ht : 0 ≤ Real.tanh β := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
      exact div_nonneg (by have := Real.exp_le_exp.mpr (show -β ≤ β by linarith); linarith)
        (le_of_lt (Real.cosh_pos β))
    exact mul_nonneg ht (coordOsc_nonneg hF e₀)
  have hmul14 := mul_le_mul_of_nonneg_right h14 ht_nn
  linarith

end AxialClassicalDecidable

/-- **Unconditional Axial-Gauge `cosh`-Lyapunov Exponential Decay of the Plaquette Difference**:
For every `N : ℕ`, every torus size `b ≥ 4`, every coupling `0 ≤ β`, and every rate `1 ≤ r`
satisfying `(12 + r + r⁻¹) * tanh β < 1`,
`|avgPlaquetteTrace N (halfTorusDim b) β - avgPlaquetteTrace N (isoDoubleTorusDim b) β| ≤
  2 * max 8 (2 + r + r⁻¹) / r ^ (b / 2 - 1)`. -/
theorem abs_avgPlaquetteTrace_halfTorus_sub_isoDoubleTorus_le_axialCosh
    (N b : ℕ) (hb : 4 ≤ b) {β r : ℝ} (hβ : 0 ≤ β) (hr : 1 ≤ r)
    (hCoshDob : (12 + r + r⁻¹) * Real.tanh β < 1) :
    haveI : NeZero b := ⟨by omega⟩
    |avgPlaquetteTrace N (halfTorusDim b) β -
      avgPlaquetteTrace N (isoDoubleTorusDim b) β| ≤
      2 * max 8 (2 + r + r⁻¹) / r ^ (b / 2 - 1) := by
  classical
  have : NeZero b := ⟨by omega⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  set R : ℕ := b / 2 - 1
  have hR1 : 1 ≤ R := by dsimp only [R]; omega
  have h2R_b : 2 * R + 2 ≤ b := by dsimp only [R]; omega
  have h2R_2b : 2 * R + 2 ≤ 2 * b := by omega
  let sCenter : SlabSite b R := (⟨R, by omega⟩, 0)
  let xHalf : Site4D (halfTorusDim b) := embedSlabSite b sCenter
  let xIso : Site4D (isoDoubleTorusDim b) := embedSlabSite (2 * b) sCenter
  set C0 : ℝ := max 8 (2 + r + r⁻¹)
  have hC0_pos : 0 < C0 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8) (le_max_left _ _)
  rw [avgPlaquetteTrace_eq_avg_six_orientations N (halfTorusDim b) β xHalf,
    avgPlaquetteTrace_eq_avg_six_orientations N (isoDoubleTorusDim b) β xIso,
    ← sub_div, abs_div, show |(6 : ℝ)| = 6 by norm_num, div_le_iff₀ (by norm_num : (0 : ℝ) < 6),
    ← Finset.sum_sub_distrib]
  suffices hplane : ∀ q : OrientedPlane4D,
      |wilsonExpectation N (halfTorusDim b) β (normalizedPlaquetteTrace ⟨(xHalf, q.1), q.2⟩) -
        wilsonExpectation N (isoDoubleTorusDim b) β (normalizedPlaquetteTrace ⟨(xIso, q.1), q.2⟩)| ≤
        2 * C0 / r ^ R by
    calc
      |∑ q : OrientedPlane4D,
          (wilsonExpectation N (halfTorusDim b) β (normalizedPlaquetteTrace ⟨(xHalf, q.1), q.2⟩) -
            wilsonExpectation N (isoDoubleTorusDim b) β
              (normalizedPlaquetteTrace ⟨(xIso, q.1), q.2⟩))|
          ≤ ∑ q : OrientedPlane4D,
              |wilsonExpectation N (halfTorusDim b) β
                  (normalizedPlaquetteTrace ⟨(xHalf, q.1), q.2⟩) -
                wilsonExpectation N (isoDoubleTorusDim b) β
                  (normalizedPlaquetteTrace ⟨(xIso, q.1), q.2⟩)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q : OrientedPlane4D, (2 * C0 / r ^ R) :=
            Finset.sum_le_sum fun q _ => hplane q
      _ = (2 * C0 / r ^ R) * 6 := by
            simp [Finset.sum_const, card_orientedPlane4D, nsmul_eq_mul]; ring
  intro q
  let p0 : SlabPlaquette b R := ⟨(sCenter, q), by
    unfold isSlabPlaq
    by_cases hq0 : q.1.1 = 0
    · simp [hq0, sCenter]; omega
    · simp [hq0]⟩
  have hp0_half : embedSlabPlaq b p0 = ⟨(xHalf, q.1), q.2⟩ := rfl
  have hp0_iso : embedSlabPlaq (2 * b) p0 = ⟨(xIso, q.1), q.2⟩ := rfl
  let F0 : SlabConfig N b R → ℝ := fun u =>
    ((slabPlaqHolonomy u p0).1.trace.re) / (N : ℝ)
  have hF0_cont : Continuous F0 := continuous_slabPlaqTrace p0
  let G0 : SlabConfig N b R → ℝ := F0 ∘ axialExtend
  have hG0_cont : Continuous G0 := hF0_cont.comp continuous_axialExtend
  have hG0_ax : G0 ∘ axialExtend = G0 := by
    funext u; dsimp only [G0, Function.comp_apply]; rw [axialExtend_idem]
  have hG0_half : (normalizedPlaquetteTrace (N := N) ⟨(xHalf, q.1), q.2⟩) =
      fun U => G0 (restrictToSlab b (axialGaugeFixed b U)) := by
    funext U
    rw [← hp0_half]
    exact normalizedPlaquetteTrace_embedSlabPlaq_eq_axialExtend h2R_b p0 U
  have hG0_iso : (normalizedPlaquetteTrace (N := N) ⟨(xIso, q.1), q.2⟩) =
      fun U => G0 (restrictToSlab (2 * b) (axialGaugeFixed (2 * b) U)) := by
    funext U
    rw [← hp0_iso]
    exact normalizedPlaquetteTrace_embedSlabPlaq_eq_axialExtend h2R_2b p0 U
  rw [hG0_half, hG0_iso]
  set Δq : ℝ :=
    |wilsonExpectation N (halfTorusDim b) β
        (fun U => G0 (restrictToSlab b (axialGaugeFixed b U))) -
      wilsonExpectation N (isoDoubleTorusDim b) β
        (fun U => G0 (restrictToSlab (2 * b) (axialGaugeFixed (2 * b) U)))|
  -- Helper: expectation difference on axial-gauge-fixed slab restrictions is bounded by total `coordOsc`
  have hexp_diff_le_osc : ∀ {G : SlabConfig N b R → ℝ}, Continuous G →
      |wilsonExpectation N (halfTorusDim b) β
          (fun U => G (restrictToSlab b (axialGaugeFixed b U))) -
        wilsonExpectation N (isoDoubleTorusDim b) β
          (fun U => G (restrictToSlab (2 * b) (axialGaugeFixed (2 * b) U)))| ≤
        ∑ e : SlabLink b R, coordOsc G e := by
    intro G hG
    set B_osc : ℝ := ∑ e : SlabLink b R, coordOsc G e
    let μ1 := configHaar N (halfTorusDim b)
    let μ2 := configHaar N (isoDoubleTorusDim b)
    set Z1 : ℝ := partitionFunction N (halfTorusDim b) β
    set Z2 : ℝ := partitionFunction N (isoDoubleTorusDim b) β
    have hZ1_pos : 0 < Z1 := partitionFunction_pos N (halfTorusDim b) β
    have hZ2_pos : 0 < Z2 := partitionFunction_pos N (isoDoubleTorusDim b) β
    have hG1_c : Continuous (fun U : GaugeConfig N (halfTorusDim b) =>
        G (restrictToSlab b (axialGaugeFixed b U))) :=
      hG.comp ((continuous_restrictToSlab b).comp (continuous_axialGaugeFixed b))
    have hG2_c : Continuous (fun U : GaugeConfig N (isoDoubleTorusDim b) =>
        G (restrictToSlab (2 * b) (axialGaugeFixed (2 * b) U))) :=
      hG.comp ((continuous_restrictToSlab (2 * b)).comp (continuous_axialGaugeFixed (2 * b)))
    have h1 : ∀ U2 : GaugeConfig N (isoDoubleTorusDim b),
        |wilsonExpectation N (halfTorusDim b) β
            (fun U1 => G (restrictToSlab b (axialGaugeFixed b U1))) -
          G (restrictToSlab (2 * b) (axialGaugeFixed (2 * b) U2))| ≤ B_osc := by
      intro U2
      set c2 : ℝ := G (restrictToSlab (2 * b) (axialGaugeFixed (2 * b) U2))
      have hrew : wilsonExpectation N (halfTorusDim b) β
          (fun U1 => G (restrictToSlab b (axialGaugeFixed b U1))) - c2 =
          (∫ U1, (G (restrictToSlab b (axialGaugeFixed b U1)) - c2) *
            boltzmannWeight β U1 ∂μ1) / Z1 := by
        apply (eq_div_iff (ne_of_gt hZ1_pos)).mpr
        have hintG : Integrable (fun U1 =>
            G (restrictToSlab b (axialGaugeFixed b U1)) * boltzmannWeight β U1) μ1 :=
          (hG1_c.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hintC : Integrable (fun U1 => c2 * boltzmannWeight β U1) μ1 :=
          (continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have h1' : wilsonExpectation N (halfTorusDim b) β
            (fun U1 => G (restrictToSlab b (axialGaugeFixed b U1))) * Z1 =
            ∫ U1, G (restrictToSlab b (axialGaugeFixed b U1)) * boltzmannWeight β U1 ∂μ1 :=
          div_mul_cancel₀ _ (ne_of_gt hZ1_pos)
        have h2' : c2 * Z1 = ∫ U1, c2 * boltzmannWeight β U1 ∂μ1 :=
          (integral_const_mul c2 _).symm
        rw [sub_mul, h1', h2', ← integral_sub hintG hintC]
        exact integral_congr_ae (Filter.Eventually.of_forall fun U1 => by ring)
      rw [hrew, abs_div, abs_of_pos hZ1_pos, div_le_iff₀ hZ1_pos]
      calc
        |∫ U1, (G (restrictToSlab b (axialGaugeFixed b U1)) - c2) * boltzmannWeight β U1 ∂μ1|
            ≤ ∫ U1, |(G (restrictToSlab b (axialGaugeFixed b U1)) - c2) *
                boltzmannWeight β U1| ∂μ1 := by
              simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun U1 => (G (restrictToSlab b (axialGaugeFixed b U1)) - c2) *
                  boltzmannWeight β U1)
        _ ≤ ∫ U1, B_osc * boltzmannWeight β U1 ∂μ1 := by
              refine integral_mono
                ((((hG1_c.sub continuous_const).mul
                  (continuous_boltzmannWeight β)).abs).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                fun U1 => ?_
              rw [abs_mul, abs_of_pos (boltzmannWeight_pos β U1)]
              exact mul_le_mul_of_nonneg_right
                (abs_sub_le_sum_coordOsc hG
                  (restrictToSlab b (axialGaugeFixed b U1))
                  (restrictToSlab (2 * b) (axialGaugeFixed (2 * b) U2)))
                (le_of_lt (boltzmannWeight_pos β U1))
        _ = B_osc * Z1 := integral_const_mul _ _
    set E1 : ℝ := wilsonExpectation N (halfTorusDim b) β
      (fun U1 => G (restrictToSlab b (axialGaugeFixed b U1)))
    have hrew2 : E1 - wilsonExpectation N (isoDoubleTorusDim b) β
        (fun U2 => G (restrictToSlab (2 * b) (axialGaugeFixed (2 * b) U2))) =
        (∫ U2, (E1 - G (restrictToSlab (2 * b) (axialGaugeFixed (2 * b) U2))) *
          boltzmannWeight β U2 ∂μ2) / Z2 := by
      apply (eq_div_iff (ne_of_gt hZ2_pos)).mpr
      have hintE : Integrable (fun U2 => E1 * boltzmannWeight β U2) μ2 :=
        (continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hintG : Integrable (fun U2 =>
          G (restrictToSlab (2 * b) (axialGaugeFixed (2 * b) U2)) * boltzmannWeight β U2) μ2 :=
        (hG2_c.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h1' : E1 * Z2 = ∫ U2, E1 * boltzmannWeight β U2 ∂μ2 :=
        (integral_const_mul E1 _).symm
      have h2' : wilsonExpectation N (isoDoubleTorusDim b) β
          (fun U2 => G (restrictToSlab (2 * b) (axialGaugeFixed (2 * b) U2))) * Z2 =
          ∫ U2, G (restrictToSlab (2 * b) (axialGaugeFixed (2 * b) U2)) *
            boltzmannWeight β U2 ∂μ2 :=
        div_mul_cancel₀ _ (ne_of_gt hZ2_pos)
      rw [sub_mul, h1', h2', ← integral_sub hintE hintG]
      exact integral_congr_ae (Filter.Eventually.of_forall fun U2 => by ring)
    rw [hrew2, abs_div, abs_of_pos hZ2_pos, div_le_iff₀ hZ2_pos]
    calc
      |∫ U2, (E1 - G (restrictToSlab (2 * b) (axialGaugeFixed (2 * b) U2))) *
          boltzmannWeight β U2 ∂μ2|
          ≤ ∫ U2, |(E1 - G (restrictToSlab (2 * b) (axialGaugeFixed (2 * b) U2))) *
              boltzmannWeight β U2| ∂μ2 := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (fun U2 => (E1 - G (restrictToSlab (2 * b) (axialGaugeFixed (2 * b) U2))) *
                boltzmannWeight β U2)
      _ ≤ ∫ U2, B_osc * boltzmannWeight β U2 ∂μ2 := by
            refine integral_mono
              ((((continuous_const.sub hG2_c).mul
                (continuous_boltzmannWeight β)).abs).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              fun U2 => ?_
            rw [abs_mul, abs_of_pos (boltzmannWeight_pos β U2)]
            exact mul_le_mul_of_nonneg_right (h1 U2) (le_of_lt (boltzmannWeight_pos β U2))
      _ = B_osc * Z2 := integral_const_mul _ _
  -- Bound initial Lyapunov functional `weightedAxialCoshOsc r G0 ≤ C0 = max 8 (2 + r + r⁻¹)`
  have hG0_init : weightedAxialCoshOsc r G0 ≤ C0 := by
    unfold weightedAxialCoshOsc
    have hosc_le2 : ∀ e : SlabLink b R, coordOsc G0 e ≤ 2 := by
      intro e
      refine (coordOsc_comp_axialExtend_le hF0_cont e).trans ?_
      refine coordOsc_le_of_forall F0 e (by norm_num) fun u g => ?_
      have htr1 : ∀ w : SlabConfig N b R, |F0 w| ≤ 1 := by
        intro w
        dsimp only [F0]
        by_cases hN0 : N = 0
        · subst hN0; norm_num
        · have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
          rw [abs_div, abs_of_pos hNr, div_le_one hNr]
          exact abs_re_trace_le_dim_of_mem_unitaryGroup
            ((Matrix.mem_specialUnitaryGroup_iff.mp (slabPlaqHolonomy w p0).2).1)
      have h1 := htr1 (Function.update u e g)
      have h2 := htr1 u
      have htri := abs_sub (F0 (Function.update u e g)) (F0 u)
      linarith
    have hout_zero : ∀ e : SlabLink b R, e ∉ slabBoundaryFinset p0 → coordOsc G0 e = 0 := by
      intro e he
      have hF0_z : coordOsc F0 e ≤ 0 := by
        refine coordOsc_le_of_forall F0 e le_rfl fun u g => ?_
        have hn : ∀ idx : Fin 4, slabPlaqBoundaryLinks p0 idx ≠ e := fun idx hidx =>
          he (Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, hidx⟩)
        have hsame : slabPlaqHolonomy (Function.update u e g) p0 = slabPlaqHolonomy u p0 := by
          unfold slabPlaqHolonomy
          rw [Function.update_of_ne (hn 0), Function.update_of_ne (hn 1),
            Function.update_of_ne (hn 2), Function.update_of_ne (hn 3)]
        dsimp only [F0]
        rw [hsame, sub_self, abs_zero]
      linarith [coordOsc_nonneg hG0_cont e, coordOsc_comp_axialExtend_le hF0_cont e]
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (SlabLink b R)))
      (p := fun e => e ∈ slabBoundaryFinset p0)
      (f := fun e => coshLayerWeight R r e * coordOsc G0 e)).symm
    rw [hsplit]
    have hfilt_in : Finset.univ.filter (fun e : SlabLink b R => e ∈ slabBoundaryFinset p0) =
        slabBoundaryFinset p0 := by ext e; simp
    have hout_sum : (∑ e ∈ Finset.univ.filter (fun e : SlabLink b R => e ∉ slabBoundaryFinset p0),
        coshLayerWeight R r e * coordOsc G0 e) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      rw [hout_zero e (Finset.mem_filter.mp he).2, mul_zero]
    rw [hfilt_in, hout_sum, add_zero]
    by_cases hq0 : q.1.1 = 0
    · -- Electric central plaquette: only `idx = 1` (`t = R + 1`) and `idx = 3` (`t = R`) are spatial
      refine le_trans ?_ (le_max_right 8 (2 + r + r⁻¹))
      let e1 : SlabLink b R := slabPlaqBoundaryLinks p0 1
      let e3 : SlabLink b R := slabPlaqBoundaryLinks p0 3
      have he1_ne_e3 : e1 ≠ e3 := by
        intro heq
        have hv : e1.1.1.1.val = e3.1.1.1.val :=
          congrArg (fun e : SlabLink b R => e.1.1.1.val) heq
        dsimp only [e1, e3, slabPlaqBoundaryLinks, p0, sCenter] at hv
        simp only [hq0, ↓reduceDIte] at hv
        omega
      have hsp_split := (Finset.sum_filter_add_sum_filter_not
        (s := slabBoundaryFinset p0)
        (p := fun e => e.1.2 ≠ 0)
        (f := fun e => coshLayerWeight R r e * coordOsc G0 e)).symm
      rw [hsp_split]
      have htemp_zero : (∑ e ∈ (slabBoundaryFinset p0).filter (fun e => ¬(e.1.2 ≠ 0)),
          coshLayerWeight R r e * coordOsc G0 e) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        have he0 : e.1.2 = 0 := not_not.mp (Finset.mem_filter.mp he).2
        rw [coordOsc_comp_axialExtend_temporal hF0_cont he0, mul_zero]
      rw [htemp_zero, add_zero]
      have hsub13 : (slabBoundaryFinset p0).filter (fun e => e.1.2 ≠ 0) ⊆ {e1, e3} := by
        intro e he
        simp only [Finset.mem_filter, slabBoundaryFinset, Finset.mem_image,
          Finset.mem_univ, true_and] at he
        rcases he with ⟨⟨k, rfl⟩, hsp_e⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        fin_cases k
        · exact absurd hq0 hsp_e
        · left; rfl
        · exact absurd hq0 hsp_e
        · right; rfl
      have hle13 : (∑ e ∈ (slabBoundaryFinset p0).filter (fun e => e.1.2 ≠ 0),
          coshLayerWeight R r e * coordOsc G0 e) ≤
          ∑ e ∈ ({e1, e3} : Finset (SlabLink b R)), coshLayerWeight R r e * coordOsc G0 e :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub13 fun e _ _ =>
          mul_nonneg (le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos e))
            (coordOsc_nonneg hG0_cont e)
      rw [Finset.sum_pair he1_ne_e3] at hle13
      have hw1 : coshLayerWeight R r e1 = (r + r⁻¹) / 2 := by
        unfold coshLayerWeight
        have ht1 : e1.1.1.1.val = R + 1 := by
          dsimp only [e1, slabPlaqBoundaryLinks, p0, sCenter]
          simp [hq0]
        rw [ht1]
        push_cast
        exact coshTimeWeight_center_add_one R hr_ne
      have hw3 : coshLayerWeight R r e3 = 1 := by
        unfold coshLayerWeight
        have ht3 : e3.1.1.1.val = R := rfl
        rw [ht3, coshTimeWeight_center]
      have hb1 : coshLayerWeight R r e1 * coordOsc G0 e1 ≤ r + r⁻¹ := by
        rw [hw1]
        have hnn : 0 ≤ (r + r⁻¹) / 2 := by positivity
        linarith [mul_le_mul_of_nonneg_left (hosc_le2 e1) hnn]
      have hb3 : coshLayerWeight R r e3 * coordOsc G0 e3 ≤ 2 := by
        rw [hw3, one_mul]
        exact hosc_le2 e3
      linarith
    · -- Magnetic central plaquette: all 4 boundary links lie at `t = R` (`w_r(R) = 1`)
      refine le_trans ?_ (le_max_left 8 (2 + r + r⁻¹))
      have hin_le : ∀ e ∈ slabBoundaryFinset p0,
          coshLayerWeight R r e * coordOsc G0 e ≤ 2 := by
        intro e he
        have hwR : coshLayerWeight R r e = 1 := by
          rcases Finset.mem_image.mp he with ⟨idx, _, rfl⟩
          unfold coshLayerWeight
          have htR : (slabPlaqBoundaryLinks p0 idx).1.1.1.val = R := by
            fin_cases idx
            · rfl
            · dsimp only [slabPlaqBoundaryLinks, p0, sCenter]; simp [hq0]
            · rfl
            · rfl
          rw [htR, coshTimeWeight_center]
        rw [hwR, one_mul]
        exact hosc_le2 e
      calc
        (∑ e ∈ slabBoundaryFinset p0, coshLayerWeight R r e * coordOsc G0 e)
            ≤ ∑ _e ∈ slabBoundaryFinset p0, (2 : ℝ) := Finset.sum_le_sum hin_le
        _ = ((slabBoundaryFinset p0).card : ℝ) * 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * 2 := by
              have hc4 : ((slabBoundaryFinset p0).card : ℝ) ≤ 4 := by
                have : (slabBoundaryFinset p0).card ≤ 4 :=
                  Finset.card_image_le.trans (by simp)
                exact_mod_cast this
              linarith
        _ = 8 := by norm_num
  -- Greedy contraction over `intSpatialSet` with positive gap `1 - (12 + r + r⁻¹) * tanh β > 0`
  set gap : ℝ := 1 - (12 + r + r⁻¹) * Real.tanh β
  have hgap_pos : 0 < gap := sub_pos.mpr hCoshDob
  let intSpatialSet : Finset (SlabLink b R) :=
    Finset.univ.filter (fun e : SlabLink b R => isInteriorSlabLink R e = true ∧ e.1.2 ≠ 0)
  let bdrySet : Finset (SlabLink b R) :=
    Finset.univ.filter (fun e : SlabLink b R => ¬(isInteriorSlabLink R e = true))
  have hint_ne : intSpatialSet.Nonempty := by
    let eWit : SlabLink b R := ⟨(sCenter, 1), by simp [isSlabLink]⟩
    have heWit_sp : eWit.1.2 ≠ 0 := by dsimp only [eWit]; exact one_ne_zero
    refine ⟨eWit, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, heWit_sp⟩⟩
    unfold isInteriorSlabLink
    dsimp only [eWit, sCenter]
    simp; omega
  let greedyLink : (SlabConfig N b R → ℝ) → SlabLink b R := fun G =>
    Classical.choose (intSpatialSet.exists_max_image
      (fun e => coshLayerWeight R r e * coordOsc G e) hint_ne)
  have hgreedy_mem : ∀ G, greedyLink G ∈ intSpatialSet := fun G =>
    (Classical.choose_spec (intSpatialSet.exists_max_image
      (fun e => coshLayerWeight R r e * coordOsc G e) hint_ne)).1
  have hgreedy_max : ∀ G, ∀ e ∈ intSpatialSet,
      coshLayerWeight R r e * coordOsc G e ≤
        coshLayerWeight R r (greedyLink G) * coordOsc G (greedyLink G) := fun G =>
    (Classical.choose_spec (intSpatialSet.exists_max_image
      (fun e => coshLayerWeight R r e * coordOsc G e) hint_ne)).2
  let iterG : ℕ → SlabConfig N b R → ℝ := fun t =>
    Nat.recOn t G0 (fun _ G => axialSlabGibbsUpdate N β (greedyLink G) G)
  have hiter_cont : ∀ t : ℕ, Continuous (iterG t) := by
    intro t
    induction t with
    | zero => exact hG0_cont
    | succ k ih => exact continuous_axialSlabGibbsUpdate N β (greedyLink (iterG k)) ih
  have hiter_ax : ∀ t : ℕ, (iterG t) ∘ axialExtend = iterG t := by
    intro t
    induction t with
    | zero => exact hG0_ax
    | succ k _ => exact axialSlabGibbsUpdate_comp_axialExtend N β (greedyLink (iterG k)) (iterG k)
  have hiter_exp : ∀ (L0 : ℕ) [NeZero L0], 2 * R + 2 ≤ L0 → ∀ t : ℕ,
      wilsonExpectation N (vec4Dim L0 (2 * b) (2 * b) (2 * b)) β
        (fun U => iterG t (restrictToSlab L0 (axialGaugeFixed L0 U))) =
      wilsonExpectation N (vec4Dim L0 (2 * b) (2 * b) (2 * b)) β
        (fun U => G0 (restrictToSlab L0 (axialGaugeFixed L0 U))) := by
    intro L0 _ hL0 t
    induction t with
    | zero => rfl
    | succ k ih =>
      have hmem := (Finset.mem_filter.mp (hgreedy_mem (iterG k))).2
      change wilsonExpectation N (vec4Dim L0 (2 * b) (2 * b) (2 * b)) β
        (fun U => axialSlabGibbsUpdate N β (greedyLink (iterG k)) (iterG k)
          (restrictToSlab L0 (axialGaugeFixed L0 U))) = _
      rw [wilsonExpectation_axialSlabGibbsUpdate N hL0 β hmem.1 hmem.2 (hiter_cont k),
        hiter_ax k, ih]
  let M : ℕ → ℝ := fun t =>
    coshLayerWeight R r (greedyLink (iterG t)) * coordOsc (iterG t) (greedyLink (iterG t))
  have hM_nn : ∀ t, 0 ≤ M t := fun t =>
    mul_nonneg (le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos _))
      (coordOsc_nonneg (hiter_cont t) _)
  have hdrop : ∀ t, weightedAxialCoshOsc r (iterG (t + 1)) ≤
      weightedAxialCoshOsc r (iterG t) - gap * M t := by
    intro t
    have hmem := (Finset.mem_filter.mp (hgreedy_mem (iterG t))).2
    exact weightedAxialCoshOsc_axialSlabGibbsUpdate_le N hβ hr hmem.1 hmem.2
      (hiter_cont t) (hiter_ax t)
  have hmono_W : ∀ t, weightedAxialCoshOsc r (iterG t) ≤ C0 := by
    intro t
    induction t with
    | zero => exact hG0_init
    | succ k ih =>
      have hd := hdrop k
      have hnn : 0 ≤ gap * M k := mul_nonneg (le_of_lt hgap_pos) (hM_nn k)
      linarith
  have htele : ∀ T : ℕ, gap * (∑ t ∈ Finset.range T, M t) ≤ C0 := by
    intro T
    suffices h1 : gap * (∑ t ∈ Finset.range T, M t) +
        weightedAxialCoshOsc r (iterG T) ≤ weightedAxialCoshOsc r G0 by
      have hW_nn : 0 ≤ weightedAxialCoshOsc r (iterG T) :=
        Finset.sum_nonneg fun e _ =>
          mul_nonneg (le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos e))
            (coordOsc_nonneg (hiter_cont T) e)
      linarith [hG0_init]
    induction T with
    | zero => simp; rfl
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      linarith [hdrop k]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set C_num : ℝ := (intSpatialSet.card : ℝ) * C0 / gap
  have hC_nn : 0 ≤ C_num := by positivity
  obtain ⟨T, hT_gt⟩ := exists_nat_gt (C_num / ε)
  have hT_pos_nat : 1 ≤ T := by
    by_contra hT0
    have h0 : T = 0 := by omega
    subst h0
    simp at hT_gt
    have : 0 ≤ C_num / ε := div_nonneg hC_nn (le_of_lt hε)
    linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨t, _, ht_le⟩ : ∃ t ∈ Finset.range T,
      M t ≤ C0 / (gap * (T : ℝ)) := by
    by_contra hall
    have hgt : ∀ t ∈ Finset.range T, C0 / (gap * (T : ℝ)) < M t := by
      intro t ht
      by_contra hnot_lt
      exact hall ⟨t, ht, not_lt.mp hnot_lt⟩
    have hsum_gt : ∑ _t ∈ Finset.range T, (C0 / (gap * (T : ℝ))) <
        ∑ t ∈ Finset.range T, M t :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hgt
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_gt
    have hmul_gt := mul_lt_mul_of_pos_left hsum_gt hgap_pos
    have hsimp : gap * ((T : ℝ) * (C0 / (gap * (T : ℝ)))) = C0 := by
      rw [← mul_assoc, mul_div_cancel₀ C0 (mul_ne_zero (ne_of_gt hgap_pos) (ne_of_gt hT_pos))]
    rw [hsimp] at hmul_gt
    linarith [htele T]
  have hΔ_t : Δq ≤ ∑ e : SlabLink b R, coordOsc (iterG t) e := by
    dsimp only [Δq]
    rw [← hiter_exp b h2R_b t, ← hiter_exp (2 * b) h2R_2b t]
    exact hexp_diff_le_osc (hiter_cont t)
  have hpart_le : (∑ e : SlabLink b R, coordOsc (iterG t) e) ≤
      (intSpatialSet.card : ℝ) * M t + (∑ e ∈ bdrySet, coordOsc (iterG t) e) := by
    have hpt_e : ∀ e : SlabLink b R,
        coordOsc (iterG t) e ≤
          (if isInteriorSlabLink R e = true ∧ e.1.2 ≠ 0 then M t else 0) +
            (if ¬(isInteriorSlabLink R e = true) then coordOsc (iterG t) e else 0) := by
      intro e
      by_cases hint_e : isInteriorSlabLink R e = true
      · by_cases hsp_e : e.1.2 = 0
        · have hz : coordOsc (iterG t) e = 0 := by
            rw [← hiter_ax t]
            exact coordOsc_comp_axialExtend_temporal (hiter_cont t) hsp_e
          simp [hint_e, hsp_e, hz]
        · simp only [hint_e, hsp_e, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
            not_true_eq_false, add_zero]
          have hmem_e : e ∈ intSpatialSet :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ e, hint_e, hsp_e⟩
          have h1 : 1 ≤ coshLayerWeight R r e := coshLayerWeight_ge_one R hr_pos e
          have h2 : coordOsc (iterG t) e ≤ coshLayerWeight R r e * coordOsc (iterG t) e := by
            nlinarith [coordOsc_nonneg (hiter_cont t) e]
          exact h2.trans (hgreedy_max (iterG t) e hmem_e)
      · simp [hint_e]
    calc
      (∑ e : SlabLink b R, coordOsc (iterG t) e)
          ≤ ∑ e : SlabLink b R,
              ((if isInteriorSlabLink R e = true ∧ e.1.2 ≠ 0 then M t else 0) +
                (if ¬(isInteriorSlabLink R e = true) then coordOsc (iterG t) e else 0)) :=
            Finset.sum_le_sum fun e _ => hpt_e e
      _ = (intSpatialSet.card : ℝ) * M t + (∑ e ∈ bdrySet, coordOsc (iterG t) e) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
              Finset.sum_const, nsmul_eq_mul]
  have hbdry_sum : (∑ e ∈ bdrySet, coordOsc (iterG t) e) ≤ 2 * C0 / r ^ R := by
    have hrR_pos : 0 < r ^ R := pow_pos hr_pos R
    have h1 : ((r ^ R) / 2) * (∑ e ∈ bdrySet, coordOsc (iterG t) e) ≤ C0 := by
      rw [Finset.mul_sum]
      calc
        (∑ e ∈ bdrySet, ((r ^ R) / 2) * coordOsc (iterG t) e)
            ≤ ∑ e ∈ bdrySet, coshLayerWeight R r e * coordOsc (iterG t) e := by
              refine Finset.sum_le_sum fun e he => ?_
              have hnot := (Finset.mem_filter.mp he).2
              exact mul_le_mul_of_nonneg_right
                (coshLayerWeight_ge_half_pow_of_not_interior hr hnot)
                (coordOsc_nonneg (hiter_cont t) e)
        _ ≤ ∑ e : SlabLink b R, coshLayerWeight R r e * coordOsc (iterG t) e :=
              Finset.sum_le_univ_sum_of_nonneg fun e =>
                mul_nonneg (le_trans zero_le_one (coshLayerWeight_ge_one R hr_pos e))
                  (coordOsc_nonneg (hiter_cont t) e)
        _ = weightedAxialCoshOsc r (iterG t) := rfl
        _ ≤ C0 := hmono_W t
    rw [le_div_iff₀ hrR_pos]
    linarith
  have hint_eps : (intSpatialSet.card : ℝ) * M t ≤ ε := by
    calc
      (intSpatialSet.card : ℝ) * M t
          ≤ (intSpatialSet.card : ℝ) * (C0 / (gap * (T : ℝ))) :=
            mul_le_mul_of_nonneg_left ht_le (Nat.cast_nonneg _)
      _ = C_num / (T : ℝ) := by
            dsimp only [C_num]
            rw [mul_div_assoc', div_div]
      _ ≤ ε := by
            rw [div_le_iff₀ hT_pos]
            have hgt' := (div_lt_iff₀ hε).mp hT_gt
            linarith
  linarith [hΔ_t, hpart_le, hbdry_sum, hint_eps]

/-- **Unconditional Axial-Gauge `cosh`-Lyapunov Exponential Decay of `a_N(b; β)` (`14 * tanh β < 1`)**:
For every `N : ℕ`, every torus size `b ≥ 4`, every coupling `0 ≤ β`, and every rate `1 ≤ r`
satisfying `(12 + r + r⁻¹) * tanh β < 1`,
`|singleTorusPartitionDefect N b β| ≤ 96 * b⁴ * β * max 8 (2 + r + r⁻¹) / r ^ (b / 2 - 1)`. -/
theorem abs_singleTorusPartitionDefect_le_axialCosh
    (N b : ℕ) (hb : 4 ≤ b) {β r : ℝ} (hβ : 0 ≤ β) (hr : 1 ≤ r)
    (hCoshDob : (12 + r + r⁻¹) * Real.tanh β < 1) :
    haveI : NeZero b := ⟨by omega⟩
    |singleTorusPartitionDefect N b β| ≤
      96 * (b : ℝ) ^ 4 * β * max 8 (2 + r + r⁻¹) / r ^ (b / 2 - 1) := by
  have : NeZero b := ⟨by omega⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  by_cases hβ0 : β = 0
  · subst hβ0
    rw [singleTorusPartitionDefect_zero]
    simp
  · have hβ_pos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
    have hdiff_all : Differentiable ℝ (singleTorusPartitionDefect N b) :=
      fun x => (hasDerivAt_singleTorusPartitionDefect N b x).differentiableAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (singleTorusPartitionDefect N b)
      (fun x => 48 * (b : ℝ) ^ 4 *
        (avgPlaquetteTrace N (halfTorusDim b) x - avgPlaquetteTrace N (isoDoubleTorusDim b) x))
      hβ_pos hdiff_all.continuous.continuousOn
      (fun x _ => hasDerivAt_singleTorusPartitionDefect N b x)
    rw [Set.mem_Ioo] at hc_mem
    have htanh_mono : ∀ {x y : ℝ}, x ≤ y → Real.tanh x ≤ Real.tanh y := by
      intro x y hxy
      have halt : ∀ z : ℝ, Real.tanh z = 1 - 2 / (Real.exp (2 * z) + 1) := by
        intro z
        rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
        have hexp2 : Real.exp (2 * z) = Real.exp z * Real.exp z := by
          rw [← Real.exp_add]; ring_nf
        rw [Real.exp_neg, hexp2]
        have hz_pos : 0 < Real.exp z := Real.exp_pos z
        have hz_ne : Real.exp z ≠ 0 := ne_of_gt hz_pos
        have hd1 : Real.exp z + (Real.exp z)⁻¹ ≠ 0 :=
          ne_of_gt (add_pos hz_pos (inv_pos.mpr hz_pos))
        have hd2 : Real.exp z * Real.exp z + 1 ≠ 0 := by positivity
        field_simp [hz_ne, hd1, hd2]
        ring
      rw [halt x, halt y]
      have hexp_le : Real.exp (2 * x) ≤ Real.exp (2 * y) := Real.exp_le_exp.mpr (by linarith)
      have hdiv_le : 2 / (Real.exp (2 * y) + 1) ≤ 2 / (Real.exp (2 * x) + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      linarith
    have hc_nn : 0 ≤ c := le_of_lt hc_mem.1
    have hcoef_pos : 0 < 12 + r + r⁻¹ := by positivity
    have htc_le : (12 + r + r⁻¹) * Real.tanh c ≤ (12 + r + r⁻¹) * Real.tanh β :=
      mul_le_mul_of_nonneg_left (htanh_mono (le_of_lt hc_mem.2)) (le_of_lt hcoef_pos)
    have hc_Dob : (12 + r + r⁻¹) * Real.tanh c < 1 := lt_of_le_of_lt htc_le hCoshDob
    have hplaq_c :=
      abs_avgPlaquetteTrace_halfTorus_sub_isoDoubleTorus_le_axialCosh N b hb hc_nn hr hc_Dob
    rw [singleTorusPartitionDefect_zero, sub_zero, sub_zero, eq_div_iff (ne_of_gt hβ_pos)] at hc_eq
    rw [← hc_eq, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 48 * (b : ℝ) ^ 4),
      abs_of_pos hβ_pos]
    calc
      48 * (b : ℝ) ^ 4 *
          |avgPlaquetteTrace N (halfTorusDim b) c - avgPlaquetteTrace N (isoDoubleTorusDim b) c| * β
          ≤ 48 * (b : ℝ) ^ 4 * (2 * max 8 (2 + r + r⁻¹) / r ^ (b / 2 - 1)) * β := by
            refine mul_le_mul_of_nonneg_right ?_ hβ
            exact mul_le_mul_of_nonneg_left hplaq_c (by positivity)
      _ = 96 * (b : ℝ) ^ 4 * β * max 8 (2 + r + r⁻¹) / r ^ (b / 2 - 1) := by ring

/-- **Extended Large-Volume Collapse `lim_{b → ∞} a_N(b; β) = 0` Across `14 * tanh β < 1`**:
Eliminating all interior temporal links via open-slab axial gauge extends the rigorous positive-`β`
exponential collapse of `a_N(b; β)` from `18 * tanh β < 1` (`β < 0.05561`) up to
`14 * tanh β < 1` (`β < artanh(1/14) ≈ 0.07155`). -/
theorem tendsto_singleTorusPartitionDefect_atTop_zero_of_fourteen_tanh_lt_one
    (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (h14 : 14 * Real.tanh β < 1) :
    Filter.Tendsto
      (fun b : ℕ => if h : b = 0 then 0 else
        @singleTorusPartitionDefect N b ⟨h⟩ β)
      Filter.atTop (𝓝 0) := by
  by_cases hβ0 : β = 0
  · subst hβ0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with b hb
    have hne : b ≠ 0 := by omega
    have : NeZero b := ⟨hne⟩
    simp [hne, singleTorusPartitionDefect_zero]
  · have hβ_pos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
    have htanh_pos : 0 < Real.tanh β := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
      exact div_pos (by have := Real.exp_lt_exp.mpr (show -β < β by linarith); linarith)
        (Real.cosh_pos β)
    let δ : ℝ := (1 - 14 * Real.tanh β) / (2 * Real.tanh β)
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr h14) (by positivity)
    let r : ℝ := 1 + δ
    have hr_gt1 : 1 < r := by dsimp only [r]; linarith
    have hr_ge1 : 1 ≤ r := le_of_lt hr_gt1
    have hr_inv_lt1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr_gt1
    have hCoshDob : (12 + r + r⁻¹) * Real.tanh β < 1 := by
      have hsum_lt : 12 + r + r⁻¹ < 14 + δ := by dsimp only [r]; linarith
      have hmul := mul_lt_mul_of_pos_right hsum_lt htanh_pos
      have hrhs : (14 + δ) * Real.tanh β = (1 + 14 * Real.tanh β) / 2 := by
        dsimp only [δ]
        field_simp [ne_of_gt htanh_pos]
        ring
      linarith
    set C_pre : ℝ := 96 * β * max 8 (2 + r + r⁻¹)
    have hbase : Filter.Tendsto (fun k : ℕ => (k : ℝ) ^ 4 / r ^ k) Filter.atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 4 hr_gt1
    have hk_atTop : Filter.Tendsto (fun b : ℕ => b / 2 - 1) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro m
      refine ⟨2 * (m + 1), fun b hb => by omega⟩
    let upper : ℕ → ℝ := fun b =>
      (C_pre * 256) * (((b / 2 - 1 : ℕ) : ℝ) ^ 4 / r ^ (b / 2 - 1))
    have hupper_tend : Filter.Tendsto upper Filter.atTop (𝓝 0) := by
      have hm : Filter.Tendsto (fun b : ℕ => (C_pre * 256) *
          (((fun k : ℕ => (k : ℝ) ^ 4 / r ^ k) ∘ (fun b : ℕ => b / 2 - 1)) b))
          Filter.atTop (𝓝 ((C_pre * 256) * 0)) :=
        tendsto_const_nhds.mul (hbase.comp hk_atTop)
      rw [mul_zero] at hm
      exact hm.congr (fun _ => rfl)
    refine squeeze_zero_norm' ?_ hupper_tend
    filter_upwards [Filter.eventually_ge_atTop 6] with b hb
    have hne : b ≠ 0 := by omega
    have : NeZero b := ⟨hne⟩
    simp only [hne, ↓reduceDIte, Real.norm_eq_abs]
    have hbound := abs_singleTorusPartitionDefect_le_axialCosh N b (by omega) hβ hr_ge1 hCoshDob
    have hb_le : (b : ℝ) ≤ 4 * ((b / 2 - 1 : ℕ) : ℝ) := by
      have hnat : b ≤ 4 * (b / 2 - 1) := by omega
      exact_mod_cast hnat
    have hb4_le : (b : ℝ) ^ 4 ≤ 256 * ((b / 2 - 1 : ℕ) : ℝ) ^ 4 := by
      calc
        (b : ℝ) ^ 4 ≤ (4 * ((b / 2 - 1 : ℕ) : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (Nat.cast_nonneg b) hb_le 4
        _ = 256 * ((b / 2 - 1 : ℕ) : ℝ) ^ 4 := by ring
    refine hbound.trans ?_
    dsimp only [upper, C_pre]
    have hC_nn : 0 ≤ 96 * β * max 8 (2 + r + r⁻¹) := by
      have : 0 ≤ max (8 : ℝ) (2 + r + r⁻¹) := le_trans (by norm_num) (le_max_left _ _)
      positivity
    have hr_pow_pos : 0 < r ^ (b / 2 - 1) := pow_pos (lt_trans zero_lt_one hr_gt1) _
    have hrew1 : 96 * (b : ℝ) ^ 4 * β * max 8 (2 + r + r⁻¹) / r ^ (b / 2 - 1) =
        (96 * β * max 8 (2 + r + r⁻¹)) * ((b : ℝ) ^ 4 / r ^ (b / 2 - 1)) := by ring
    have hrew2 : 96 * β * max 8 (2 + r + r⁻¹) * 256 *
        (((b / 2 - 1 : ℕ) : ℝ) ^ 4 / r ^ (b / 2 - 1)) =
        (96 * β * max 8 (2 + r + r⁻¹)) *
          (256 * ((b / 2 - 1 : ℕ) : ℝ) ^ 4 / r ^ (b / 2 - 1)) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hb4_le (le_of_lt hr_pow_pos)) hC_nn

/-- For every `N : ℕ` and every `0 ≤ β` with `14 * tanh β < 1`, there exists `B₀ ≥ 4` such that
`|singleTorusPartitionDefect N b β| < 1 / 100` for all `b ≥ B₀`. -/
theorem exists_abs_singleTorusPartitionDefect_lt_one_hundredth_of_fourteen_tanh_lt_one
    (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (h14 : 14 * Real.tanh β < 1) :
    ∃ B₀ : ℕ, 4 ≤ B₀ ∧ ∀ (b : ℕ) [NeZero b], B₀ ≤ b →
      |singleTorusPartitionDefect N b β| < 1 / 100 := by
  have htend := tendsto_singleTorusPartitionDefect_atTop_zero_of_fourteen_tanh_lt_one N hβ h14
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend (1 / 100) (by norm_num)
  refine ⟨max 4 N₀, le_max_left 4 N₀, fun b _ hb => ?_⟩
  have hne : b ≠ 0 := NeZero.ne b
  have hd := hN₀ b ((le_max_right 4 N₀).trans hb)
  simpa only [hne, ↓reduceDIte, Real.dist_eq, sub_zero] using hd

/-- Elementary bound `tanh x ≤ x` for all `0 ≤ x`. -/
theorem tanh_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.tanh x ≤ x := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    let g : ℝ → ℝ := fun t =>
      t * (Real.exp t + Real.exp (-t)) - (Real.exp t - Real.exp (-t))
    have hexp_neg : ∀ t : ℝ, HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      intro t
      have hcomp := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      simpa only [Function.comp_def, mul_neg, mul_one] using hcomp
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (t * (Real.exp t - Real.exp (-t))) t := by
      intro t
      have hsum : HasDerivAt (fun s => Real.exp s + Real.exp (-s))
          (Real.exp t + (-Real.exp (-t))) t :=
        (Real.hasDerivAt_exp t).add (hexp_neg t)
      have hdiff : HasDerivAt (fun s => Real.exp s - Real.exp (-s))
          (Real.exp t - (-Real.exp (-t))) t :=
        (Real.hasDerivAt_exp t).sub (hexp_neg t)
      have h1 := ((hasDerivAt_id t).mul hsum).sub hdiff
      have hfn : ((id * fun s => Real.exp s + Real.exp (-s)) -
          fun s => Real.exp s - Real.exp (-s)) = g := rfl
      have hval : 1 * (Real.exp t + Real.exp (-t)) +
          id t * (Real.exp t + (-Real.exp (-t))) -
          (Real.exp t - (-Real.exp (-t))) = t * (Real.exp t - Real.exp (-t)) := by
        dsimp only [id]; ring
      rwa [hfn, hval] at h1
    have hg_cont : Continuous g :=
      (fun t => (hg_deriv t).differentiableAt) |> Differentiable.continuous
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g
      (fun t => t * (Real.exp t - Real.exp (-t)))
      hx_pos hg_cont.continuousOn (fun t _ => hg_deriv t)
    rw [Set.mem_Ioo] at hc_mem
    have hdiff_pos : 0 < Real.exp c - Real.exp (-c) := by
      have hexp := Real.exp_lt_exp.mpr (show -c < c by linarith [hc_mem.1])
      linarith
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hx_pos)] at hc_eq
    have hgx_pos : 0 < g x := by
      rw [← hc_eq]
      exact mul_pos (mul_pos hc_mem.1 hdiff_pos) hx_pos
    have hsinh_le : Real.sinh x ≤ x * Real.cosh x := by
      rw [Real.sinh_eq, Real.cosh_eq]
      dsimp only [g] at hgx_pos
      linarith
    rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos x)]
    exact hsinh_le

/-- **Concrete Uniform Finite-Volume `|a_N(b; β)| < 1 / 100` Certificate (`b ≥ 24`, `0 ≤ β ≤ 1/20`)**:
For **every** `N : ℕ`, **every** coupling `0 ≤ β ≤ 1 / 20`, and **every** finite torus size
`b ≥ 24` (`22×` smaller linear box size and `250,000×` smaller 4D volume than the unfixed
`18 * tanh β < 1` threshold `b = 492`), the single-torus partition-function defect satisfies
`|singleTorusPartitionDefect N b β| < 1 / 100` (`< a_crit = 0.01161462`). -/
theorem abs_singleTorusPartitionDefect_lt_one_hundredth_of_le_one_twentieth
    (N b : ℕ) (hb : 24 ≤ b) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 20) :
    haveI : NeZero b := ⟨by omega⟩
    |singleTorusPartitionDefect N b β| < 1 / 100 := by
  have : NeZero b := ⟨by omega⟩
  have htanh_le : Real.tanh β ≤ 1 / 20 := (tanh_le_self_of_nonneg hβ0).trans hβ
  have hr7 : (1 : ℝ) ≤ 7 := by norm_num
  have hDob7 : (12 + (7 : ℝ) + (7 : ℝ)⁻¹) * Real.tanh β < 1 := by
    have h1 : (12 + (7 : ℝ) + (7 : ℝ)⁻¹) * Real.tanh β ≤ (134 / 7) * (1 / 20) := by
      have hc : (12 : ℝ) + 7 + 7⁻¹ = 134 / 7 := by norm_num
      rw [hc]
      exact mul_le_mul_of_nonneg_left htanh_le (by norm_num)
    linarith
  have hmain := abs_singleTorusPartitionDefect_le_axialCosh N b (by omega) hβ0 hr7 hDob7
  have hmax7 : max (8 : ℝ) (2 + 7 + (7 : ℝ)⁻¹) = 64 / 7 := by
    rw [max_eq_right (by norm_num)]
    norm_num
  rw [hmax7] at hmain
  have hβ_step : 96 * (b : ℝ) ^ 4 * β * (64 / 7) / (7 : ℝ) ^ (b / 2 - 1) ≤
      (1536 / 35 : ℝ) * ((b : ℝ) ^ 4 / (7 : ℝ) ^ (b / 2 - 1)) := by
    have hpow_pos : (0 : ℝ) < (7 : ℝ) ^ (b / 2 - 1) := by positivity
    have hnum : 96 * (b : ℝ) ^ 4 * β * (64 / 7) ≤ (1536 / 35 : ℝ) * (b : ℝ) ^ 4 := by
      nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 4]
    calc
      96 * (b : ℝ) ^ 4 * β * (64 / 7) / (7 : ℝ) ^ (b / 2 - 1)
          ≤ ((1536 / 35 : ℝ) * (b : ℝ) ^ 4) / (7 : ℝ) ^ (b / 2 - 1) :=
            div_le_div_of_nonneg_right hnum (le_of_lt hpow_pos)
      _ = (1536 / 35 : ℝ) * ((b : ℝ) ^ 4 / (7 : ℝ) ^ (b / 2 - 1)) := by ring
  suffices hseq : ∀ m : ℕ, 24 ≤ m →
      (1536 / 35 : ℝ) * ((m : ℝ) ^ 4 / (7 : ℝ) ^ (m / 2 - 1)) < 1 / 100 by
    exact lt_of_le_of_lt (hmain.trans hβ_step) (hseq b hb)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm25 : m ≤ 25
    · have hcases : m = 24 ∨ m = 25 := by omega
      rcases hcases with rfl | rfl <;> norm_num
    · have hm26 : 26 ≤ m := by omega
      let m' : ℕ := m - 2
      have hm'_lt : m' < m := by dsimp only [m']; omega
      have hm'_ge : 24 ≤ m' := by dsimp only [m']; omega
      have hdiv_eq : m / 2 - 1 = (m' / 2 - 1) + 1 := by dsimp only [m']; omega
      have h12_13 : (12 : ℝ) * (m : ℝ) ≤ 13 * (m' : ℝ) := by
        have hnat : 12 * m ≤ 13 * m' := by dsimp only [m']; omega
        exact_mod_cast hnat
      have hpow4 : (m : ℝ) ^ 4 ≤ 7 * (m' : ℝ) ^ 4 := by
        have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 12 * (m : ℝ)) h12_13 4
        have h1 : (12 * (m : ℝ)) ^ 4 = 20736 * (m : ℝ) ^ 4 := by ring
        have h2 : (13 * (m' : ℝ)) ^ 4 = 28561 * (m' : ℝ) ^ 4 := by ring
        rw [h1, h2] at hp
        have hm'4_nn : (0 : ℝ) ≤ (m' : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg _) 4
        linarith
      have hratio_le : (m : ℝ) ^ 4 / (7 : ℝ) ^ (m / 2 - 1) ≤
          (m' : ℝ) ^ 4 / (7 : ℝ) ^ (m' / 2 - 1) := by
        have hp7_succ : (7 : ℝ) ^ (m / 2 - 1) = 7 * (7 : ℝ) ^ (m' / 2 - 1) := by
          rw [hdiv_eq, pow_succ']
        rw [hp7_succ]
        have hp7 : (0 : ℝ) < (7 : ℝ) ^ (m' / 2 - 1) := by positivity
        rw [div_le_div_iff₀ (by positivity) hp7]
        nlinarith
      have hstep_le : (1536 / 35 : ℝ) * ((m : ℝ) ^ 4 / (7 : ℝ) ^ (m / 2 - 1)) ≤
          (1536 / 35 : ℝ) * ((m' : ℝ) ^ 4 / (7 : ℝ) ^ (m' / 2 - 1)) :=
        mul_le_mul_of_nonneg_left hratio_le (by norm_num)
      exact lt_of_le_of_lt hstep_le (ih m' hm'_lt hm'_ge)

/-! ## Section 4: Concrete 4D `SU(N)` Half-Torus Transfer Kernel `K_{N, b, m, β}`, Exact Fubini
    Identities `Z(2m, (2b)³) = ∫∫ K²` & `Z(4m, (2b)³) = ∫∫ K₂²`, and Unconditional Single-Torus
    Opposite-Slice Mutual-Information / Total-Variation Criteria -/

instance instFintypeSpatial3DAxial (b : ℕ) [NeZero b] : Fintype (Spatial3D b) := by
  change Fintype (Fin 3 → ZMod (2 * b))
  infer_instance

/-- Product `SU(N)` Haar probability measure on a single 3D spatial link slice
`SpatialSlice3DConfig N b = ((Spatial3D b × Fin 3) → SUN N)`. -/
noncomputable def slice3DHaar (N b : ℕ) [NeZero b] : Measure (SpatialSlice3DConfig N b) :=
  Measure.pi fun _ => sunHaar N

instance instIsProbabilityMeasureSlice3DHaar (N b : ℕ) [NeZero b] :
    IsProbabilityMeasure (slice3DHaar N b) := by
  unfold slice3DHaar; infer_instance

/-- Oriented magnetic plaquettes `(x, (i < j))` on a single 3D spatial slice `(ℤ / 2bℤ)³`. -/
abbrev MagPlaq3D (b : ℕ) := Spatial3D b × { p : Fin 3 × Fin 3 // p.1 < p.2 }

/-- Oriented magnetic plaquette holonomy on a 3D spatial link slice. -/
def slice3DPlaqHolonomy {N b : ℕ} (u : SpatialSlice3DConfig N b) (P : MagPlaq3D b) : SUN N :=
  u (P.1, P.2.1.1) * u (shiftSpatial3D P.1 P.2.1.1, P.2.1.2) *
    (u (shiftSpatial3D P.1 P.2.1.2, P.2.1.1))⁻¹ * (u (P.1, P.2.1.2))⁻¹

/-- Purely magnetic 3D Wilson action on a single spatial link slice. -/
noncomputable def slice3DMagneticAction {N b : ℕ} [NeZero b]
    (β : ℝ) (u : SpatialSlice3DConfig N b) : ℝ :=
  β * ∑ P : MagPlaq3D b, (1 - ((slice3DPlaqHolonomy u P).1.trace.re) / (N : ℝ))

theorem continuous_slice3DMagneticAction {N b : ℕ} [NeZero b] (β : ℝ) :
    Continuous (slice3DMagneticAction (N := N) (b := b) β) := by
  unfold slice3DMagneticAction
  refine continuous_const.mul (continuous_finsetSum _ fun P _ => ?_)
  refine continuous_const.sub (Continuous.div_const ?_ _)
  have hhol_c : Continuous (fun u : SpatialSlice3DConfig N b => slice3DPlaqHolonomy u P) := by
    unfold slice3DPlaqHolonomy
    have c0 : Continuous (fun u : SpatialSlice3DConfig N b => u (P.1, P.2.1.1)) :=
      continuous_apply (P.1, P.2.1.1)
    have c1 : Continuous (fun u : SpatialSlice3DConfig N b =>
        u (shiftSpatial3D P.1 P.2.1.1, P.2.1.2)) :=
      continuous_apply (shiftSpatial3D P.1 P.2.1.1, P.2.1.2)
    have c2 : Continuous (fun u : SpatialSlice3DConfig N b =>
        (u (shiftSpatial3D P.1 P.2.1.2, P.2.1.1))⁻¹) :=
      (continuous_apply (shiftSpatial3D P.1 P.2.1.2, P.2.1.1)).inv
    have c3 : Continuous (fun u : SpatialSlice3DConfig N b => (u (P.1, P.2.1.2))⁻¹) :=
      (continuous_apply (P.1, P.2.1.2)).inv
    exact ((c0.mul c1).mul c2).mul c3
  have hsum : (fun u : SpatialSlice3DConfig N b => ((slice3DPlaqHolonomy u P).1.trace.re)) =
      fun u => ∑ i : Fin N, (((slice3DPlaqHolonomy u P).1 i i).re) := by
    funext u
    change Complex.reAddGroupHom (∑ i : Fin N, (slice3DPlaqHolonomy u P).1 i i) = _
    exact map_sum Complex.reAddGroupHom _ _
  rw [hsum]
  refine continuous_finsetSum _ fun i _ => ?_
  have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) := by
    change Continuous (fun M : Fin N → Fin N → ℂ => M i i)
    exact (continuous_apply i).comp (continuous_apply i)
  exact Complex.continuous_re.comp (hentry.comp (continuous_subtype_val.comp hhol_c))

/-- Interior links of an open temporal chord of length `m`: all `m` temporal link layers
(`0 ≤ r < m`, `μ = 0`) together with the `m - 1` interior spatial link layers
(`1 ≤ r < m`, `μ ≠ 0`), excluding the bottom (`r = 0`) and top (`r = m`) cut spatial slices. -/
abbrev ChordInteriorLink (b m : ℕ) :=
  { q : (Fin m × Spatial3D b) × Fin 4 // ¬(q.1.1.val = 0 ∧ q.2 ≠ 0) }

/-- Gauge configurations on the interior links of a length-`m` temporal chord. -/
abbrev ChordInteriorConfig (N b m : ℕ) := ChordInteriorLink b m → SUN N

/-- Product `SU(N)` Haar probability measure on `ChordInteriorConfig N b m`. -/
noncomputable def chordHaar (N b m : ℕ) [NeZero b] : Measure (ChordInteriorConfig N b m) :=
  Measure.pi fun _ => sunHaar N

instance instIsProbabilityMeasureChordHaar (N b m : ℕ) [NeZero b] :
    IsProbabilityMeasure (chordHaar N b m) := by
  unfold chordHaar; infer_instance

/-- Elementary 4D plaquettes inside an open temporal chord of length `m`: all `m` electric
plaquette layers (`0 ≤ r < m`, `μ = 0 < ν`) and the `m - 1` interior magnetic plaquette layers
(`1 ≤ r < m`, `0 < μ < ν`), excluding the cut-slice magnetic plaquettes at `r = 0` and `r = m`. -/
abbrev ChordPlaquette (b m : ℕ) :=
  { p : (Fin m × Spatial3D b) × OrientedPlane4D // ¬(p.1.1.val = 0 ∧ p.2.1.1 ≠ 0) }

/-- Unified link lookup at relative time `0 ≤ r ≤ m` inside a chord bounded by bottom spatial slice
`u_bot` (`r = 0`) and top spatial slice `u_top` (`r = m`) with interior links `w`. -/
def evalChordLink {N b m : ℕ}
    (u_bot : SpatialSlice3DConfig N b)
    (w : ChordInteriorConfig N b m)
    (u_top : SpatialSlice3DConfig N b)
    (r : ℕ) (hr : r ≤ m) (x : Spatial3D b) (μ : Fin 4)
    (hμ_lt : μ = 0 → r < m) : SUN N :=
  if h0 : μ = 0 then
    w ⟨((⟨r, hμ_lt h0⟩, x), 0), by simp⟩
  else if hr0 : r = 0 then
    u_bot (x, μ.pred h0)
  else if hrm : r = m then
    u_top (x, μ.pred h0)
  else
    w ⟨((⟨r, by omega⟩, x), μ), by simp [hr0]⟩

/-- Oriented plaquette holonomy for a chord plaquette `p : ChordPlaquette b m`. -/
def chordPlaqHolonomy {N b m : ℕ}
    (u_bot : SpatialSlice3DConfig N b)
    (w : ChordInteriorConfig N b m)
    (u_top : SpatialSlice3DConfig N b)
    (p : ChordPlaquette b m) : SUN N :=
  let r := p.1.1.1.val
  let hr_lt := p.1.1.1.isLt
  let x := p.1.1.2
  let μ := p.1.2.1.1
  let ν := p.1.2.1.2
  have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) p.1.2.2)
  let l0 := evalChordLink u_bot w u_top r (le_of_lt hr_lt) x μ (fun _ => hr_lt)
  let l1 :=
    if hμ : μ = 0 then
      evalChordLink u_bot w u_top (r + 1) (by omega) x ν (fun h => absurd h hν)
    else
      evalChordLink u_bot w u_top r (le_of_lt hr_lt) (shiftSpatial3D x (μ.pred hμ)) ν
        (fun h => absurd h hν)
  let l2 := evalChordLink u_bot w u_top r (le_of_lt hr_lt) (shiftSpatial3D x (ν.pred hν)) μ
    (fun _ => hr_lt)
  let l3 := evalChordLink u_bot w u_top r (le_of_lt hr_lt) x ν (fun h => absurd h hν)
  l0 * l1 * l2⁻¹ * l3⁻¹

/-- Wilson action of all plaquettes strictly inside a length-`m` temporal chord. -/
noncomputable def chordAction {N b m : ℕ} [NeZero b]
    (β : ℝ) (u_bot : SpatialSlice3DConfig N b)
    (w : ChordInteriorConfig N b m)
    (u_top : SpatialSlice3DConfig N b) : ℝ :=
  β * ∑ p : ChordPlaquette b m,
    (1 - ((chordPlaqHolonomy u_bot w u_top p).1.trace.re) / (N : ℝ))

/-- Symmetric `1/2`-boundary-dressed Boltzmann weight of a single length-`m` temporal chord. -/
noncomputable def chordIntegrand {N b m : ℕ} [NeZero b]
    (β : ℝ) (u_bot : SpatialSlice3DConfig N b)
    (w : ChordInteriorConfig N b m)
    (u_top : SpatialSlice3DConfig N b) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * slice3DMagneticAction β u_bot -
    chordAction β u_bot w u_top -
    (1 / 2 : ℝ) * slice3DMagneticAction β u_top)

/-- **Concrete 4D `SU(N)` Symmetric Half-Torus Transfer Kernel `K_{N, b, m, β}(u_bot, u_top)`**:
Integrates out all `m` temporal link layers and `m - 1` interior spatial link layers of an open
length-`m` temporal chord between spatial 3D slices `u_bot` and `u_top`, dressed symmetrically by
`exp(-(1/2) S_{3D}(β, u_bot))` and `exp(-(1/2) S_{3D}(β, u_top))`. -/
noncomputable def halfTorusSliceKernel (N b m : ℕ) [NeZero b]
    (β : ℝ) (u_bot u_top : SpatialSlice3DConfig N b) : ℝ :=
  ∫ w : ChordInteriorConfig N b m, chordIntegrand β u_bot w u_top ∂(chordHaar N b m)

theorem continuous_chordIntegrand_uncurry {N b m : ℕ} [NeZero b] (β : ℝ) :
    Continuous (fun q : (SpatialSlice3DConfig N b × SpatialSlice3DConfig N b) ×
        ChordInteriorConfig N b m =>
      chordIntegrand β q.1.1 q.2 q.1.2) := by
  have heval_c : ∀ (r : ℕ) (hr : r ≤ m) (x : Spatial3D b) (μ : Fin 4) (hμ_lt : μ = 0 → r < m),
      Continuous (fun q : (SpatialSlice3DConfig N b × SpatialSlice3DConfig N b) ×
          ChordInteriorConfig N b m =>
        evalChordLink q.1.1 q.2 q.1.2 r hr x μ hμ_lt) := by
    intro r hr x μ hμ_lt
    unfold evalChordLink
    by_cases h0 : μ = 0
    · simp only [h0, ↓reduceDIte]
      let idx : ChordInteriorLink b m := ⟨((⟨r, hμ_lt h0⟩, x), 0), by simp⟩
      exact (continuous_apply idx).comp continuous_snd
    · simp only [h0, ↓reduceDIte]
      by_cases hr0 : r = 0
      · simp only [hr0, ↓reduceDIte]
        let idx : Spatial3D b × Fin 3 := (x, μ.pred h0)
        exact (continuous_apply idx).comp (continuous_fst.comp continuous_fst)
      · simp only [hr0, ↓reduceDIte]
        by_cases hrm : r = m
        · simp only [hrm, ↓reduceDIte]
          let idx : Spatial3D b × Fin 3 := (x, μ.pred h0)
          exact (continuous_apply idx).comp (continuous_snd.comp continuous_fst)
        · simp only [hrm, ↓reduceDIte]
          let idx : ChordInteriorLink b m := ⟨((⟨r, by omega⟩, x), μ), by simp [hr0]⟩
          exact (continuous_apply idx).comp continuous_snd
  have hhol_c : ∀ p : ChordPlaquette b m,
      Continuous (fun q : (SpatialSlice3DConfig N b × SpatialSlice3DConfig N b) ×
          ChordInteriorConfig N b m =>
        chordPlaqHolonomy q.1.1 q.2 q.1.2 p) := by
    intro p
    unfold chordPlaqHolonomy
    dsimp only
    have c0 := heval_c p.1.1.1.val (le_of_lt p.1.1.1.isLt) p.1.1.2 p.1.2.1.1
      (fun _ => p.1.1.1.isLt)
    have hν : p.1.2.1.2 ≠ 0 :=
      ne_of_gt (lt_of_le_of_lt (Fin.zero_le p.1.2.1.1) p.1.2.2)
    have c1 : Continuous (fun q : (SpatialSlice3DConfig N b × SpatialSlice3DConfig N b) ×
        ChordInteriorConfig N b m =>
        if hμ : p.1.2.1.1 = 0 then
          evalChordLink q.1.1 q.2 q.1.2 (p.1.1.1.val + 1) (by have := p.1.1.1.isLt; omega)
            p.1.1.2 p.1.2.1.2 (fun h => absurd h hν)
        else
          evalChordLink q.1.1 q.2 q.1.2 p.1.1.1.val (le_of_lt p.1.1.1.isLt)
            (shiftSpatial3D p.1.1.2 (p.1.2.1.1.pred hμ)) p.1.2.1.2 (fun h => absurd h hν)) := by
      by_cases hμ : p.1.2.1.1 = 0
      · simp only [hμ, ↓reduceDIte]; exact heval_c _ _ _ _ _
      · simp only [hμ, ↓reduceDIte]; exact heval_c _ _ _ _ _
    have c2 := heval_c p.1.1.1.val (le_of_lt p.1.1.1.isLt)
      (shiftSpatial3D p.1.1.2 (p.1.2.1.2.pred hν)) p.1.2.1.1 (fun _ => p.1.1.1.isLt)
    have c3 := heval_c p.1.1.1.val (le_of_lt p.1.1.1.isLt) p.1.1.2 p.1.2.1.2
      (fun h => absurd h hν)
    exact ((c0.mul c1).mul c2.inv).mul c3.inv
  have hact_c : Continuous (fun q : (SpatialSlice3DConfig N b × SpatialSlice3DConfig N b) ×
      ChordInteriorConfig N b m => chordAction β q.1.1 q.2 q.1.2) := by
    unfold chordAction
    refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
    refine continuous_const.sub (Continuous.div_const ?_ _)
    have hsum : (fun q : (SpatialSlice3DConfig N b × SpatialSlice3DConfig N b) ×
        ChordInteriorConfig N b m => ((chordPlaqHolonomy q.1.1 q.2 q.1.2 p).1.trace.re)) =
        fun q => ∑ i : Fin N, (((chordPlaqHolonomy q.1.1 q.2 q.1.2 p).1 i i).re) := by
      funext q
      change Complex.reAddGroupHom (∑ i : Fin N, (chordPlaqHolonomy q.1.1 q.2 q.1.2 p).1 i i) = _
      exact map_sum Complex.reAddGroupHom _ _
    rw [hsum]
    refine continuous_finsetSum _ fun i _ => ?_
    have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) := by
      change Continuous (fun M : Fin N → Fin N → ℂ => M i i)
      exact (continuous_apply i).comp (continuous_apply i)
    exact Complex.continuous_re.comp (hentry.comp (continuous_subtype_val.comp (hhol_c p)))
  unfold chordIntegrand
  refine Real.continuous_exp.comp ?_
  have hp1 : Continuous (fun q : (SpatialSlice3DConfig N b × SpatialSlice3DConfig N b) ×
      ChordInteriorConfig N b m => q.1.1) := continuous_fst.comp continuous_fst
  have hp2 : Continuous (fun q : (SpatialSlice3DConfig N b × SpatialSlice3DConfig N b) ×
      ChordInteriorConfig N b m => q.1.2) := continuous_snd.comp continuous_fst
  exact ((continuous_const.mul ((continuous_slice3DMagneticAction β).comp hp1)).sub hact_c).sub
    (continuous_const.mul ((continuous_slice3DMagneticAction β).comp hp2))

theorem continuous_halfTorusSliceKernel (N b m : ℕ) [NeZero b] (β : ℝ) :
    Continuous (Function.uncurry (halfTorusSliceKernel N b m β)) := by
  have hc := continuous_parametric_integral_of_continuous
    (μ := chordHaar N b m)
    (f := fun p : SpatialSlice3DConfig N b × SpatialSlice3DConfig N b =>
      fun w : ChordInteriorConfig N b m => chordIntegrand β p.1 w p.2)
    (continuous_chordIntegrand_uncurry β) (s := Set.univ) isCompact_univ
  rw [Measure.restrict_univ] at hc
  exact hc.congr fun ⟨_, _⟩ => rfl

theorem halfTorusSliceKernel_pos (N b m : ℕ) [NeZero b] (β : ℝ)
    (u_bot u_top : SpatialSlice3DConfig N b) :
    0 < halfTorusSliceKernel N b m β u_bot u_top := by
  have hmap : Continuous (fun w : ChordInteriorConfig N b m => ((u_bot, u_top), w)) :=
    Continuous.prodMk continuous_const continuous_id
  have hw_c : Continuous (fun w : ChordInteriorConfig N b m =>
      chordIntegrand β u_bot w u_top) :=
    ((continuous_chordIntegrand_uncurry (N := N) (b := b) (m := m) β).comp hmap).congr
      fun _ => rfl
  obtain ⟨wm, _, hwm⟩ := isCompact_univ.exists_isMinOn
    (⟨(fun _ => 1), Set.mem_univ _⟩ : (Set.univ : Set (ChordInteriorConfig N b m)).Nonempty)
    hw_c.continuousOn
  have hle : (∫ _w : ChordInteriorConfig N b m, chordIntegrand β u_bot wm u_top ∂(chordHaar N b m)) ≤
      halfTorusSliceKernel N b m β u_bot u_top :=
    integral_mono (integrable_const _)
      (hw_c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun w => hwm (Set.mem_univ w))
  have hc : (∫ _w : ChordInteriorConfig N b m, chordIntegrand β u_bot wm u_top ∂(chordHaar N b m)) =
      chordIntegrand β u_bot wm u_top := by simp [Measure.real, measure_univ]
  exact lt_of_lt_of_le (Real.exp_pos _) (hc ▸ hle)

/-- Open-chord link reflection involutive bijection reversing temporal links `r ↦ m - 1 - r` and
interior spatial links `r ↦ m - r` (`1 ≤ r < m`). -/
def chordReflectLink {b m : ℕ} (q : ChordInteriorLink b m) : ChordInteriorLink b m :=
  let r := q.1.1.1
  let x := q.1.1.2
  let μ := q.1.2
  if hμ : μ = 0 then
    ⟨((⟨m - 1 - r.val, by have := r.isLt; omega⟩, x), 0), by simp⟩
  else
    ⟨((⟨m - r.val, by
        have hr_ne0 : r.val ≠ 0 := fun h0 => q.2 ⟨h0, hμ⟩
        have := r.isLt; omega⟩, x), μ),
      by simp [hμ]; have := r.isLt; omega⟩

theorem chordReflectLink_involutive {b m : ℕ} (q : ChordInteriorLink b m) :
    chordReflectLink (chordReflectLink q) = q := by
  rcases q with ⟨⟨⟨r, x⟩, μ⟩, hq⟩
  by_cases hμ : μ = 0
  · subst hμ
    unfold chordReflectLink
    dsimp only
    simp only [↓reduceDIte]
    apply Subtype.ext
    refine Prod.ext (Prod.ext (Fin.ext ?_) rfl) rfl
    dsimp only
    have := r.isLt; omega
  · unfold chordReflectLink
    dsimp only
    simp only [hμ, ↓reduceDIte]
    apply Subtype.ext
    refine Prod.ext (Prod.ext (Fin.ext ?_) rfl) rfl
    dsimp only
    have hr_ne0 : r.val ≠ 0 := fun h0 => hq ⟨h0, hμ⟩
    have := r.isLt; omega

/-- Open-chord configuration time-reversal `w ↦ w^R` (inverting temporal links). -/
def chordReflectCfg {N b m : ℕ} (w : ChordInteriorConfig N b m) : ChordInteriorConfig N b m :=
  fun q => if q.1.2 = 0 then (w (chordReflectLink q))⁻¹ else w (chordReflectLink q)

theorem chordReflectCfg_involutive {N b m : ℕ} (w : ChordInteriorConfig N b m) :
    chordReflectCfg (chordReflectCfg w) = w := by
  funext q
  unfold chordReflectCfg
  by_cases hμ : q.1.2 = 0
  · have hμ' : (chordReflectLink q).1.2 = 0 := by unfold chordReflectLink; simp [hμ]
    simp [hμ, hμ', chordReflectLink_involutive]
  · have hμ' : (chordReflectLink q).1.2 ≠ 0 := by unfold chordReflectLink; simp [hμ]
    simp [hμ, hμ', chordReflectLink_involutive]

noncomputable def chordReflectMeasurableEquiv (N b m : ℕ) :
    ChordInteriorConfig N b m ≃ᵐ ChordInteriorConfig N b m where
  toFun := chordReflectCfg
  invFun := chordReflectCfg
  left_inv := chordReflectCfg_involutive
  right_inv := chordReflectCfg_involutive
  measurable_toFun := by
    refine Measurable.of_eval fun q => ?_
    change Measurable fun w : ChordInteriorConfig N b m => chordReflectCfg w q
    by_cases h : q.1.2 = 0
    · have hfn : (fun w : ChordInteriorConfig N b m => chordReflectCfg w q) =
          fun w => (w (chordReflectLink q))⁻¹ := by
        funext w; simp [chordReflectCfg, h]
      rw [hfn]; exact (measurable_pi_apply _).inv
    · have hfn : (fun w : ChordInteriorConfig N b m => chordReflectCfg w q) =
          fun w => w (chordReflectLink q) := by
        funext w; simp [chordReflectCfg, h]
      rw [hfn]; exact measurable_pi_apply _
  measurable_invFun := by
    refine Measurable.of_eval fun q => ?_
    change Measurable fun w : ChordInteriorConfig N b m => chordReflectCfg w q
    by_cases h : q.1.2 = 0
    · have hfn : (fun w : ChordInteriorConfig N b m => chordReflectCfg w q) =
          fun w => (w (chordReflectLink q))⁻¹ := by
        funext w; simp [chordReflectCfg, h]
      rw [hfn]; exact (measurable_pi_apply _).inv
    · have hfn : (fun w : ChordInteriorConfig N b m => chordReflectCfg w q) =
          fun w => w (chordReflectLink q) := by
        funext w; simp [chordReflectCfg, h]
      rw [hfn]; exact measurable_pi_apply _

theorem measurePreserving_chordReflectCfg (N b m : ℕ) [NeZero b] :
    MeasurePreserving (chordReflectMeasurableEquiv N b m)
      (chordHaar N b m) (chordHaar N b m) := by
  let permEquiv : ChordInteriorLink b m ≃ ChordInteriorLink b m :=
    { toFun := chordReflectLink
      invFun := chordReflectLink
      left_inv := chordReflectLink_involutive
      right_inv := chordReflectLink_involutive }
  have hmp_perm : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : ChordInteriorLink b m => SUN N) permEquiv)
      (chordHaar N b m) (chordHaar N b m) := by
    unfold chordHaar
    exact measurePreserving_piCongrLeft (fun _ : ChordInteriorLink b m => sunHaar N) permEquiv
  have hmp_inv : MeasurePreserving
      (fun (w : ChordInteriorConfig N b m) (q : ChordInteriorLink b m) =>
        if q.1.2 = 0 then (w q)⁻¹ else w q)
      (chordHaar N b m) (chordHaar N b m) := by
    unfold chordHaar
    refine measurePreserving_pi
      (μ := fun _ : ChordInteriorLink b m => sunHaar N)
      (ν := fun _ : ChordInteriorLink b m => sunHaar N)
      (f := fun (q : ChordInteriorLink b m) (g : SUN N) =>
        if q.1.2 = 0 then g⁻¹ else g) fun q => ?_
    by_cases h : q.1.2 = 0
    · simp only [h, ↓reduceIte]; exact Measure.measurePreserving_inv (sunHaar N)
    · simp only [h, ↓reduceIte]; exact MeasurePreserving.id (sunHaar N)
  have hcomp : (chordReflectMeasurableEquiv N b m :
      ChordInteriorConfig N b m → ChordInteriorConfig N b m) =
      (fun (w : ChordInteriorConfig N b m) (q : ChordInteriorLink b m) =>
        if q.1.2 = 0 then (w q)⁻¹ else w q) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : ChordInteriorLink b m => SUN N) permEquiv) := by
    funext w q
    simp [chordReflectMeasurableEquiv, chordReflectCfg, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply, permEquiv]
  simpa only [hcomp] using hmp_inv.comp hmp_perm

private theorem re_trace_conj_inv_sun {N : ℕ} (g W : SUN N) :
    (((g⁻¹ * W⁻¹ * g).1).trace).re = (W.1.trace).re := by
  have htr : ((g⁻¹ * W⁻¹ * g).1).trace = (W⁻¹).1.trace := by
    change ((g⁻¹).1 * (W⁻¹).1 * g.1).trace = _
    rw [Matrix.trace_mul_cycle]
    have h1 : g.1 * (g⁻¹).1 = 1 := by
      change (g * g⁻¹).1 = 1
      rw [mul_inv_cancel]; rfl
    rw [h1, Matrix.one_mul]
  rw [htr, coe_inv_sun, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

/-- **Exact Symmetry `K_{N, b, m, β}(u_bot, u_top) = K_{N, b, m, β}(u_top, u_bot)`** of the
4D `SU(N)` half-torus transfer kernel via open-chord Euclidean time reflection. -/
theorem halfTorusSliceKernel_symm (N b m : ℕ) [NeZero b] [NeZero m]
    (β : ℝ) (u_bot u_top : SpatialSlice3DConfig N b) :
    halfTorusSliceKernel N b m β u_bot u_top = halfTorusSliceKernel N b m β u_top u_bot := by
  have hm_pos : 0 < m := NeZero.pos m
  have hm_ne0 : m ≠ 0 := NeZero.ne m
  have heval0 : ∀ (w : ChordInteriorConfig N b m) (r : ℕ) (hr_lt : r < m) (x : Spatial3D b),
      evalChordLink u_bot (chordReflectCfg w) u_top r (le_of_lt hr_lt) x 0 (fun _ => hr_lt) =
        (evalChordLink u_top w u_bot (m - 1 - r) (by omega) x 0 (by omega))⁻¹ := by
    intro w r hr_lt x
    rfl
  have heval_sp : ∀ (w : ChordInteriorConfig N b m) (r : ℕ) (hr : r ≤ m) (x : Spatial3D b)
      (μ : Fin 4) (hμ : μ ≠ 0),
      evalChordLink u_bot (chordReflectCfg w) u_top r hr x μ (fun h => absurd h hμ) =
        evalChordLink u_top w u_bot (m - r) (by omega) x μ (fun h => absurd h hμ) := by
    intro w r hr x μ hμ
    unfold evalChordLink
    simp only [hμ, ↓reduceDIte]
    by_cases hr0 : r = 0
    · subst hr0
      simp [hm_ne0]
    · by_cases hrm : r = m
      · subst hrm
        simp [hr0]
      · have hmr_ne0 : m - r ≠ 0 := by omega
        have hmr_nem : m - r ≠ m := by omega
        simp only [hr0, hrm, hmr_ne0, hmr_nem, ↓reduceDIte]
        unfold chordReflectCfg chordReflectLink
        dsimp only
        simp [hμ]
  let reflectChordPlaq : ChordPlaquette b m → ChordPlaquette b m := fun p =>
    let r := p.1.1.1
    let x := p.1.1.2
    let q := p.1.2
    if hμ : q.1.1 = 0 then
      ⟨((⟨m - 1 - r.val, by have := r.isLt; omega⟩, x), q), by simp [hμ]⟩
    else
      ⟨((⟨m - r.val, by
          have hr_ne0 : r.val ≠ 0 := fun h0 => p.2 ⟨h0, hμ⟩
          have := r.isLt; omega⟩, x), q),
        by
          have := r.isLt
          simp [hμ]; omega⟩
  have hreflectPlaq_inv : ∀ p : ChordPlaquette b m,
      reflectChordPlaq (reflectChordPlaq p) = p := by
    intro p
    rcases p with ⟨⟨⟨r, x⟩, q⟩, hp⟩
    by_cases hμ : q.1.1 = 0
    · dsimp only [reflectChordPlaq]
      simp only [hμ, ↓reduceDIte]
      apply Subtype.ext
      refine Prod.ext (Prod.ext (Fin.ext ?_) rfl) rfl
      dsimp only
      have := r.isLt; omega
    · dsimp only [reflectChordPlaq]
      simp only [hμ, ↓reduceDIte]
      apply Subtype.ext
      refine Prod.ext (Prod.ext (Fin.ext ?_) rfl) rfl
      dsimp only
      have hr_ne0 : r.val ≠ 0 := fun h0 => hp ⟨h0, hμ⟩
      have := r.isLt; omega
  have hact_ref : ∀ w : ChordInteriorConfig N b m,
      chordAction β u_bot (chordReflectCfg w) u_top = chordAction β u_top w u_bot := by
    intro w
    unfold chordAction
    apply congrArg (β * ·)
    have htr_eq : ∀ p : ChordPlaquette b m,
        ((chordPlaqHolonomy u_bot (chordReflectCfg w) u_top p).1.trace).re =
          ((chordPlaqHolonomy u_top w u_bot (reflectChordPlaq p)).1.trace).re := by
      intro p
      rcases p with ⟨⟨⟨r, x⟩, ⟨⟨μ, ν⟩, hlt⟩⟩, hp⟩
      have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
      have hr_lt : r.val < m := r.isLt
      by_cases hμ : μ = 0
      · subst hμ
        let p' : ChordPlaquette b m :=
          ⟨((⟨m - 1 - r.val, by omega⟩, x), ⟨(0, ν), hlt⟩), by simp⟩
        have hp'_eq : reflectChordPlaq ⟨((r, x), ⟨(0, ν), hlt⟩), hp⟩ = p' := rfl
        rw [hp'_eq]
        have hlhs : chordPlaqHolonomy u_bot (chordReflectCfg w) u_top
            ⟨((r, x), ⟨(0, ν), hlt⟩), hp⟩ =
          evalChordLink u_bot (chordReflectCfg w) u_top r.val (le_of_lt hr_lt) x 0 (fun _ => hr_lt) *
            evalChordLink u_bot (chordReflectCfg w) u_top (r.val + 1) (by omega) x ν
              (fun h => absurd h hν) *
            (evalChordLink u_bot (chordReflectCfg w) u_top r.val (le_of_lt hr_lt)
              (shiftSpatial3D x (ν.pred hν)) 0 (fun _ => hr_lt))⁻¹ *
            (evalChordLink u_bot (chordReflectCfg w) u_top r.val (le_of_lt hr_lt) x ν
              (fun h => absurd h hν))⁻¹ := by
          unfold chordPlaqHolonomy; dsimp only; rfl
        have hrhs : chordPlaqHolonomy u_top w u_bot p' =
          evalChordLink u_top w u_bot (m - 1 - r.val) (by omega) x 0 (by omega) *
            evalChordLink u_top w u_bot ((m - 1 - r.val) + 1) (by omega) x ν
              (fun h => absurd h hν) *
            (evalChordLink u_top w u_bot (m - 1 - r.val) (by omega)
              (shiftSpatial3D x (ν.pred hν)) 0 (by omega))⁻¹ *
            (evalChordLink u_top w u_bot (m - 1 - r.val) (by omega) x ν
              (fun h => absurd h hν))⁻¹ := by
          unfold chordPlaqHolonomy; dsimp only [p']; rfl
        rw [hlhs, hrhs,
          heval0 w r.val hr_lt x,
          heval_sp w (r.val + 1) (by omega) x ν hν,
          heval0 w r.val hr_lt (shiftSpatial3D x (ν.pred hν)),
          heval_sp w r.val (le_of_lt hr_lt) x ν hν]
        have hl1_eq : evalChordLink u_top w u_bot (m - (r.val + 1)) (by omega) x ν
            (fun h => absurd h hν) =
          evalChordLink u_top w u_bot (m - 1 - r.val) (by omega) x ν
            (fun h => absurd h hν) := by
          have hm1 : m - (r.val + 1) = m - 1 - r.val := by omega
          congr 1
        have hl3_eq : evalChordLink u_top w u_bot (m - r.val) (by omega) x ν
            (fun h => absurd h hν) =
          evalChordLink u_top w u_bot ((m - 1 - r.val) + 1) (by omega) x ν
            (fun h => absurd h hν) := by
          have hm2 : m - r.val = (m - 1 - r.val) + 1 := by omega
          congr 1
        rw [hl1_eq, hl3_eq]
        set L0 := evalChordLink u_top w u_bot (m - 1 - r.val) (by omega) x 0 (by omega)
        set L1 := evalChordLink u_top w u_bot ((m - 1 - r.val) + 1) (by omega) x ν
          (fun h => absurd h hν)
        set L2 := evalChordLink u_top w u_bot (m - 1 - r.val) (by omega)
          (shiftSpatial3D x (ν.pred hν)) 0 (by omega)
        set L3 := evalChordLink u_top w u_bot (m - 1 - r.val) (by omega) x ν
          (fun h => absurd h hν)
        have hgrp : L0⁻¹ * L3 * (L2⁻¹)⁻¹ * L1⁻¹ = L0⁻¹ * (L0 * L1 * L2⁻¹ * L3⁻¹)⁻¹ * L0 := by
          group
        rw [hgrp, re_trace_conj_inv_sun]
      · have hr_ne0 : r.val ≠ 0 := fun h0 => hp ⟨h0, hμ⟩
        let p' : ChordPlaquette b m :=
          ⟨((⟨m - r.val, by omega⟩, x), ⟨(μ, ν), hlt⟩), by simp [hμ]; omega⟩
        have hp'_eq : reflectChordPlaq ⟨((r, x), ⟨(μ, ν), hlt⟩), hp⟩ = p' := by
          dsimp only [reflectChordPlaq]; simp only [hμ, ↓reduceDIte]; rfl
        rw [hp'_eq]
        have hlhs : chordPlaqHolonomy u_bot (chordReflectCfg w) u_top
            ⟨((r, x), ⟨(μ, ν), hlt⟩), hp⟩ =
          evalChordLink u_bot (chordReflectCfg w) u_top r.val (le_of_lt hr_lt) x μ
              (fun h => absurd h hμ) *
            evalChordLink u_bot (chordReflectCfg w) u_top r.val (le_of_lt hr_lt)
              (shiftSpatial3D x (μ.pred hμ)) ν (fun h => absurd h hν) *
            (evalChordLink u_bot (chordReflectCfg w) u_top r.val (le_of_lt hr_lt)
              (shiftSpatial3D x (ν.pred hν)) μ (fun h => absurd h hμ))⁻¹ *
            (evalChordLink u_bot (chordReflectCfg w) u_top r.val (le_of_lt hr_lt) x ν
              (fun h => absurd h hν))⁻¹ := by
          unfold chordPlaqHolonomy; dsimp only; simp only [hμ, ↓reduceDIte]
        have hrhs : chordPlaqHolonomy u_top w u_bot p' =
          evalChordLink u_top w u_bot (m - r.val) (by omega) x μ (fun h => absurd h hμ) *
            evalChordLink u_top w u_bot (m - r.val) (by omega)
              (shiftSpatial3D x (μ.pred hμ)) ν (fun h => absurd h hν) *
            (evalChordLink u_top w u_bot (m - r.val) (by omega)
              (shiftSpatial3D x (ν.pred hν)) μ (fun h => absurd h hμ))⁻¹ *
            (evalChordLink u_top w u_bot (m - r.val) (by omega) x ν
              (fun h => absurd h hν))⁻¹ := by
          unfold chordPlaqHolonomy; dsimp only [p']; simp only [hμ, ↓reduceDIte]
        rw [hlhs, hrhs,
          heval_sp w r.val (le_of_lt hr_lt) x μ hμ,
          heval_sp w r.val (le_of_lt hr_lt) (shiftSpatial3D x (μ.pred hμ)) ν hν,
          heval_sp w r.val (le_of_lt hr_lt) (shiftSpatial3D x (ν.pred hν)) μ hμ,
          heval_sp w r.val (le_of_lt hr_lt) x ν hν]
    simp_rw [htr_eq]
    let ePlaq : ChordPlaquette b m ≃ ChordPlaquette b m :=
      { toFun := reflectChordPlaq
        invFun := reflectChordPlaq
        left_inv := hreflectPlaq_inv
        right_inv := hreflectPlaq_inv }
    exact Fintype.sum_equiv ePlaq _ _ (fun _ => rfl)
  unfold halfTorusSliceKernel
  rw [← (measurePreserving_chordReflectCfg N b m).integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only [chordReflectMeasurableEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, chordIntegrand]
  rw [hact_ref w]
  congr 1; ring

/-- Measurable currying equivalence `(I → J → α) ≃ᵐ (I × J → α)`. -/
def uncurryPiMeasurableEquiv (I J α : Type*) [MeasurableSpace α] :
    (I → J → α) ≃ᵐ (I × J → α) where
  toFun f p := f p.1 p.2
  invFun g i j := g (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    Measurable.of_eval fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  measurable_invFun :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => measurable_pi_apply (i, j)

theorem measurePreserving_uncurryPi {I J α : Type*} [Fintype I] [Fintype J]
    [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] :
    MeasurePreserving (uncurryPiMeasurableEquiv I J α)
      (Measure.pi fun _ : I => Measure.pi fun _ : J => μ)
      (Measure.pi fun _ : I × J => μ) where
  measurable := (uncurryPiMeasurableEquiv I J α).measurable
  map_eq := by
    refine (Measure.pi_eq fun s _ => ?_).symm
    rw [MeasurableEquiv.map_apply]
    have hpre : uncurryPiMeasurableEquiv I J α ⁻¹' (Set.univ.pi s) =
        Set.univ.pi (fun i : I => Set.univ.pi (fun j : J => s (i, j))) := by
      ext f; simp [uncurryPiMeasurableEquiv, Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : I × J => μ (s p))).symm

instance instCountableSpatial3DAxial (b : ℕ) [NeZero b] : Countable (Spatial3D b) :=
  Finite.to_countable

instance instSecondCountableSpatialSlice3D (N b : ℕ) [NeZero b] :
    SecondCountableTopology (SpatialSlice3DConfig N b) := by
  unfold SpatialSlice3DConfig; infer_instance

instance instOpensMeasurableSpatialSlice3D (N b : ℕ) [NeZero b] :
    OpensMeasurableSpace (SpatialSlice3DConfig N b) := by
  unfold SpatialSlice3DConfig; infer_instance

instance instSecondCountableChordInterior (N b m : ℕ) [NeZero b] :
    SecondCountableTopology (ChordInteriorConfig N b m) := by
  unfold ChordInteriorConfig; infer_instance

instance instOpensMeasurableChordInterior (N b m : ℕ) [NeZero b] :
    OpensMeasurableSpace (ChordInteriorConfig N b m) := by
  unfold ChordInteriorConfig; infer_instance

/-- Periodic 4-torus `(k * m, 2b, 2b, 2b)` decomposed into `k` sequential temporal chords of
length `m` separated by `k` spatial 3-torus slices `(ℤ / 2bℤ)³`. For `k = 2` and `b = 2 * m`,
`kChordTorusDim 2 m (2 * m)` is definitionally `halfTorusDim (2 * m)`. -/
abbrev kChordTorusDim (k m b : ℕ) : Fin 4 → ℕ :=
  vec4Dim (k * m) (2 * b) (2 * b) (2 * b)

instance instNeZeroMulNatAxial (k m : ℕ) [NeZero k] [NeZero m] : NeZero (k * m) :=
  ⟨Nat.mul_ne_zero (NeZero.ne k) (NeZero.ne m)⟩

/-- Site constructor on `kChordTorusDim k m b` from `(t₀ : ZMod (k * m), x : Spatial3D b)`. -/
def mkKChordSite (k m : ℕ) {b : ℕ} (t₀ : ZMod (k * m)) (x : Spatial3D b) :
    Site4D (kChordTorusDim k m b)
  | 0 => t₀
  | 1 => x 0
  | 2 => x 1
  | 3 => x 2

/-- Temporal coordinate projection on `kChordTorusDim k m b` typed explicitly in `ZMod (k * m)`. -/
def kChordTimeCoord {k m b : ℕ} (X : Site4D (kChordTorusDim k m b)) : ZMod (k * m) :=
  X 0

/-- Spatial 3-coordinate projection on `kChordTorusDim k m b`. -/
def kChordSpatialProj {k m b : ℕ} (X : Site4D (kChordTorusDim k m b)) : Spatial3D b
  | 0 => X 1
  | 1 => X 2
  | 2 => X 3

@[simp]
lemma kChordTimeCoord_mk (k m : ℕ) {b : ℕ} (t₀ : ZMod (k * m)) (x : Spatial3D b) :
    kChordTimeCoord (mkKChordSite k m t₀ x) = t₀ := rfl

@[simp]
lemma kChordSpatialProj_mk (k m : ℕ) {b : ℕ} (t₀ : ZMod (k * m)) (x : Spatial3D b) :
    kChordSpatialProj (mkKChordSite k m t₀ x) = x := by
  ext j; fin_cases j <;> rfl

@[simp]
lemma mkKChordSite_eta {k m b : ℕ} (X : Site4D (kChordTorusDim k m b)) :
    mkKChordSite k m (kChordTimeCoord X) (kChordSpatialProj X) = X := by
  ext μ; fin_cases μ <;> rfl

lemma shiftSite_mkKChordSite_zero (k m : ℕ) {b : ℕ} (t₀ : ZMod (k * m)) (x : Spatial3D b) :
    shiftSite (mkKChordSite k m t₀ x) 0 = mkKChordSite k m (t₀ + 1) x := by
  ext μ; fin_cases μ <;> rfl

lemma shiftSite_mkKChordSite_succ (k m : ℕ) {b : ℕ} (t₀ : ZMod (k * m)) (x : Spatial3D b)
    (i : Fin 3) :
    shiftSite (mkKChordSite k m t₀ x) i.succ = mkKChordSite k m t₀ (shiftSpatial3D x i) := by
  ext μ; fin_cases μ <;> fin_cases i <;> rfl

/-- Cyclic successor `s ↦ (s + 1) mod k` on `Fin k`. -/
def finCyclicSucc {k : ℕ} [NeZero k] (s : Fin k) : Fin k :=
  ⟨(s.val + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩

/-- Cyclic predecessor `s ↦ (s + k - 1) mod k` on `Fin k`. -/
def finCyclicPred {k : ℕ} [NeZero k] (s : Fin k) : Fin k :=
  ⟨(s.val + k - 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩

/-- Cyclic shift permutation `Fin k ≃ Fin k`. -/
def finCyclicEquiv (k : ℕ) [NeZero k] : Fin k ≃ Fin k where
  toFun := finCyclicSucc
  invFun := finCyclicPred
  left_inv s := by
    apply Fin.ext
    dsimp only [finCyclicSucc, finCyclicPred]
    have hs := s.isLt
    by_cases h : s.val + 1 < k
    · rw [Nat.mod_eq_of_lt h]
      have h1 : s.val + 1 + k - 1 = s.val + k := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    · have hk : s.val + 1 = k := by omega
      have hkm : k - 1 < k := by omega
      rw [hk, Nat.mod_self, zero_add, Nat.mod_eq_of_lt hkm]
      omega
  right_inv s := by
    apply Fin.ext
    dsimp only [finCyclicSucc, finCyclicPred]
    have hs := s.isLt
    have hk_pos : 0 < k := NeZero.pos k
    by_cases h0 : s.val = 0
    · have hkm : k - 1 < k := by omega
      have h1 : k - 1 + 1 = k := by omega
      rw [h0, zero_add, Nat.mod_eq_of_lt hkm, h1, Nat.mod_self]
    · have hsm : s.val - 1 < k := by omega
      have h1 : s.val + k - 1 = (s.val - 1) + k := by omega
      have h2 : s.val - 1 + 1 = s.val := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hsm, h2, Nat.mod_eq_of_lt hs]

lemma finMulAdd_lt {k m : ℕ} (s : Fin k) (r : Fin m) :
    s.val * m + r.val < k * m := by
  have hle : (s.val + 1) * m ≤ k * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt s.isLt)
  rw [Nat.succ_mul] at hle
  have hr := r.isLt
  omega

lemma div_lt_of_lt_mul_right {v k m : ℕ} (hv : v < k * m) : v / m < k := by
  by_contra hge
  have hk : k ≤ v / m := Nat.le_of_not_lt hge
  have h1 : k * m ≤ (v / m) * m := Nat.mul_le_mul_right m hk
  have h2 : (v / m) * m ≤ v := by rw [mul_comm]; exact Nat.mul_div_le v m
  omega

/-- Division-remainder bijection `Fin k × Fin m ≃ ZMod (k * m)` sending `(s, r) ↦ s * m + r`. -/
def finMulEquivZMod (k m : ℕ) [NeZero k] [NeZero m] : Fin k × Fin m ≃ ZMod (k * m) where
  toFun p := ((p.1.val * m + p.2.val : ℕ) : ZMod (k * m))
  invFun t :=
    (⟨@ZMod.val (k * m) t / m, div_lt_of_lt_mul_right (@ZMod.val_lt (k * m) _ t)⟩,
     ⟨@ZMod.val (k * m) t % m, Nat.mod_lt _ (NeZero.pos m)⟩)
  left_inv := fun ⟨s, r⟩ => by
    have hm_pos : 0 < m := NeZero.pos m
    have hval : @ZMod.val (k * m) ((s.val * m + r.val : ℕ) : ZMod (k * m)) =
        s.val * m + r.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (finMulAdd_lt s r)]
    apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> rw [hval]
    · have hrew : s.val * m + r.val = r.val + m * s.val := by ring
      rw [hrew, Nat.add_mul_div_left _ _ hm_pos, Nat.div_eq_of_lt r.isLt, zero_add]
    · have hrew : s.val * m + r.val = r.val + m * s.val := by ring
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt]
  right_inv t := by
    dsimp only
    have hdiv : (@ZMod.val (k * m) t / m) * m + @ZMod.val (k * m) t % m =
        @ZMod.val (k * m) t := by
      rw [mul_comm]; exact Nat.div_add_mod (@ZMod.val (k * m) t) m
    rw [hdiv]
    exact ZMod.natCast_zmod_val t

@[simp]
lemma finMulEquivZMod_apply (k m : ℕ) [NeZero k] [NeZero m] (p : Fin k × Fin m) :
    finMulEquivZMod k m p = ((p.1.val * m + p.2.val : ℕ) : ZMod (k * m)) := rfl

lemma finMulEquivZMod_top (k m : ℕ) [NeZero k] [NeZero m] (s : Fin k) :
    ((s.val * m + m : ℕ) : ZMod (k * m)) =
      finMulEquivZMod k m (finCyclicSucc s, ⟨0, NeZero.pos m⟩) := by
  rw [finMulEquivZMod_apply]
  dsimp only [finCyclicSucc]
  have hs := s.isLt
  have h1 : s.val * m + m = (s.val + 1) * m := by ring
  rw [h1]
  by_cases hlt : s.val + 1 < k
  · rw [Nat.mod_eq_of_lt hlt, add_zero]
  · have hk : s.val + 1 = k := by omega
    rw [hk, Nat.mod_self, zero_mul, add_zero, ZMod.natCast_self, Nat.cast_zero]

/-- Forward map of `kChordLinkEquiv`. -/
def kChordLinkToFun (k m b : ℕ) [NeZero k] [NeZero m] :
    (Fin k × (Spatial3D b × Fin 3)) ⊕ (Fin k × ChordInteriorLink b m) →
      Link4D (kChordTorusDim k m b)
  | Sum.inl (s, (x, i)) =>
      (mkKChordSite k m (finMulEquivZMod k m (s, ⟨0, NeZero.pos m⟩)) x, i.succ)
  | Sum.inr (s, q) =>
      (mkKChordSite k m (finMulEquivZMod k m (s, q.1.1.1)) q.1.1.2, q.1.2)

/-- Inverse map of `kChordLinkEquiv`. -/
def kChordLinkInvFun (k m b : ℕ) [NeZero k] [NeZero m]
    (e : Link4D (kChordTorusDim k m b)) :
    (Fin k × (Spatial3D b × Fin 3)) ⊕ (Fin k × ChordInteriorLink b m) :=
  let t₀ := kChordTimeCoord e.1
  let sr := (finMulEquivZMod k m).symm t₀
  let x := kChordSpatialProj e.1
  if h : sr.2.val = 0 ∧ e.2 ≠ 0 then
    Sum.inl (sr.1, (x, e.2.pred h.2))
  else
    Sum.inr (sr.1, ⟨((sr.2, x), e.2), h⟩)

/-- Exact partition of all 4D links `Link4D (kChordTorusDim k m b)` into `k` cut 3D spatial link
slices `(Fin k × (Spatial3D b × Fin 3))` (`r = 0, μ ≠ 0`) and `k` open-chord link interiors
`(Fin k × ChordInteriorLink b m)` (`¬(r = 0 ∧ μ ≠ 0)`). -/
def kChordLinkEquiv (k m b : ℕ) [NeZero k] [NeZero m] :
    (Fin k × (Spatial3D b × Fin 3)) ⊕ (Fin k × ChordInteriorLink b m) ≃
      Link4D (kChordTorusDim k m b) where
  toFun := kChordLinkToFun k m b
  invFun := kChordLinkInvFun k m b
  left_inv z := by
    rcases z with ⟨s, ⟨x, i⟩⟩ | ⟨s, ⟨⟨⟨r, x⟩, μ⟩, hq⟩⟩
    · have ht : kChordTimeCoord (kChordLinkToFun k m b (Sum.inl (s, (x, i)))).1 =
          finMulEquivZMod k m (s, ⟨0, NeZero.pos m⟩) := rfl
      have hx : kChordSpatialProj (kChordLinkToFun k m b (Sum.inl (s, (x, i)))).1 = x :=
        kChordSpatialProj_mk k m _ x
      have hμ : (kChordLinkToFun k m b (Sum.inl (s, (x, i)))).2 = i.succ := rfl
      unfold kChordLinkInvFun
      dsimp only
      simp only [ht, hx, hμ, (finMulEquivZMod k m).symm_apply_apply, Fin.pred_succ]
      split_ifs with h
      · rfl
      · exact absurd ⟨trivial, Fin.succ_ne_zero i⟩ h
    · have ht : kChordTimeCoord (kChordLinkToFun k m b (Sum.inr (s, ⟨((r, x), μ), hq⟩))).1 =
          finMulEquivZMod k m (s, r) := rfl
      have hx : kChordSpatialProj (kChordLinkToFun k m b (Sum.inr (s, ⟨((r, x), μ), hq⟩))).1 =
          x := kChordSpatialProj_mk k m _ x
      have hμ : (kChordLinkToFun k m b (Sum.inr (s, ⟨((r, x), μ), hq⟩))).2 = μ := rfl
      unfold kChordLinkInvFun
      dsimp only
      simp only [ht, hx, hμ, (finMulEquivZMod k m).symm_apply_apply]
      have hq' : ¬(r.val = 0 ∧ μ ≠ 0) := hq
      simp only [hq', ↓reduceDIte]
  right_inv := fun ⟨X, μ⟩ => by
    unfold kChordLinkInvFun
    dsimp only
    split_ifs with h
    · unfold kChordLinkToFun
      dsimp only
      have hr_pair : (((finMulEquivZMod k m).symm (kChordTimeCoord X)).1,
          (⟨0, NeZero.pos m⟩ : Fin m)) =
          (finMulEquivZMod k m).symm (kChordTimeCoord X) :=
        Prod.ext rfl (Fin.ext h.1.symm)
      rw [hr_pair, (finMulEquivZMod k m).apply_symm_apply, mkKChordSite_eta, Fin.succ_pred]
    · unfold kChordLinkToFun
      dsimp only
      rw [Prod.mk.eta, (finMulEquivZMod k m).apply_symm_apply, mkKChordSite_eta]

@[simp]
lemma kChordLinkEquiv_apply_inl (k m b : ℕ) [NeZero k] [NeZero m]
    (s : Fin k) (x : Spatial3D b) (i : Fin 3) :
    kChordLinkEquiv k m b (Sum.inl (s, (x, i))) =
      (mkKChordSite k m (finMulEquivZMod k m (s, ⟨0, NeZero.pos m⟩)) x, i.succ) := rfl

@[simp]
lemma kChordLinkEquiv_apply_inr (k m b : ℕ) [NeZero k] [NeZero m]
    (s : Fin k) (q : ChordInteriorLink b m) :
    kChordLinkEquiv k m b (Sum.inr (s, q)) =
      (mkKChordSite k m (finMulEquivZMod k m (s, q.1.1.1)) q.1.1.2, q.1.2) := rfl

/-- Measurable equivalence assembling `k` cut 3D spatial slices `u` and `k` chord interiors `w`
into `U : GaugeConfig N (kChordTorusDim k m b)`. -/
noncomputable def assembleKChordMeasurableEquiv (N k m b : ℕ) [NeZero k] [NeZero m] :
    (Fin k → SpatialSlice3DConfig N b) × (Fin k → ChordInteriorConfig N b m) ≃ᵐ
      GaugeConfig N (kChordTorusDim k m b) :=
  ((uncurryPiMeasurableEquiv (Fin k) (Spatial3D b × Fin 3) (SUN N)).prodCongr
      (uncurryPiMeasurableEquiv (Fin k) (ChordInteriorLink b m) (SUN N))).trans
    ((MeasurableEquiv.sumPiEquivProdPi
        (fun _ : (Fin k × (Spatial3D b × Fin 3)) ⊕ (Fin k × ChordInteriorLink b m) =>
          SUN N)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Link4D (kChordTorusDim k m b) => SUN N)
        (kChordLinkEquiv k m b)))

theorem measurePreserving_assembleKChordMeasurableEquiv
    (N k m b : ℕ) [NeZero k] [NeZero m] [NeZero b] :
    MeasurePreserving (assembleKChordMeasurableEquiv N k m b)
      ((Measure.pi fun _ : Fin k => slice3DHaar N b).prod
        (Measure.pi fun _ : Fin k => chordHaar N b m))
      (configHaar N (kChordTorusDim k m b)) := by
  unfold assembleKChordMeasurableEquiv slice3DHaar chordHaar configHaar
  have h1 := (measurePreserving_uncurryPi (I := Fin k) (J := Spatial3D b × Fin 3)
      (sunHaar N)).prod
    (measurePreserving_uncurryPi (I := Fin k) (J := ChordInteriorLink b m) (sunHaar N))
  have h2 := measurePreserving_sumPiEquivProdPi_symm
    (fun _ : (Fin k × (Spatial3D b × Fin 3)) ⊕ (Fin k × ChordInteriorLink b m) => sunHaar N)
  have h3 := measurePreserving_piCongrLeft
    (fun _ : Link4D (kChordTorusDim k m b) => sunHaar N) (kChordLinkEquiv k m b)
  exact h3.comp (h2.comp h1)

lemma assembleKChord_apply_kChordLinkEquiv_inl {N k m b : ℕ} [NeZero k] [NeZero m]
    (u : Fin k → SpatialSlice3DConfig N b) (w : Fin k → ChordInteriorConfig N b m)
    (s : Fin k) (e3 : Spatial3D b × Fin 3) :
    assembleKChordMeasurableEquiv N k m b (u, w) (kChordLinkEquiv k m b (Sum.inl (s, e3))) =
      u s e3 := by
  change (Equiv.piCongrLeft (fun _ : Link4D (kChordTorusDim k m b) => SUN N)
    (kChordLinkEquiv k m b)) _ (kChordLinkEquiv k m b (Sum.inl (s, e3))) = u s e3
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

lemma assembleKChord_apply_kChordLinkEquiv_inr {N k m b : ℕ} [NeZero k] [NeZero m]
    (u : Fin k → SpatialSlice3DConfig N b) (w : Fin k → ChordInteriorConfig N b m)
    (s : Fin k) (q : ChordInteriorLink b m) :
    assembleKChordMeasurableEquiv N k m b (u, w) (kChordLinkEquiv k m b (Sum.inr (s, q))) =
      w s q := by
  change (Equiv.piCongrLeft (fun _ : Link4D (kChordTorusDim k m b) => SUN N)
    (kChordLinkEquiv k m b)) _ (kChordLinkEquiv k m b (Sum.inr (s, q))) = w s q
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

lemma assembleKChord_apply_relTime {N k m b : ℕ} [NeZero k] [NeZero m]
    (u : Fin k → SpatialSlice3DConfig N b) (w : Fin k → ChordInteriorConfig N b m)
    (s : Fin k) (r : ℕ) (hr : r ≤ m) (x : Spatial3D b) (μ : Fin 4)
    (hμ_lt : μ = 0 → r < m) :
    assembleKChordMeasurableEquiv N k m b (u, w)
        (mkKChordSite k m ((s.val * m + r : ℕ) : ZMod (k * m)) x, μ) =
      evalChordLink (u s) (w s) (u (finCyclicSucc s)) r hr x μ hμ_lt := by
  unfold evalChordLink
  by_cases h0 : μ = 0
  · subst h0
    simp only [↓reduceDIte]
    have hr_lt : r < m := hμ_lt rfl
    let q : ChordInteriorLink b m := ⟨((⟨r, hr_lt⟩, x), 0), by simp⟩
    have hlink : (mkKChordSite k m ((s.val * m + r : ℕ) : ZMod (k * m)) x, (0 : Fin 4)) =
        kChordLinkEquiv k m b (Sum.inr (s, q)) := rfl
    rw [hlink, assembleKChord_apply_kChordLinkEquiv_inr]
  · simp only [h0, ↓reduceDIte]
    by_cases hr0 : r = 0
    · subst hr0
      simp only [↓reduceDIte]
      have hlink : (mkKChordSite k m ((s.val * m + 0 : ℕ) : ZMod (k * m)) x, μ) =
          kChordLinkEquiv k m b (Sum.inl (s, (x, μ.pred h0))) := by
        rw [kChordLinkEquiv_apply_inl, finMulEquivZMod_apply, Fin.succ_pred]
      rw [hlink, assembleKChord_apply_kChordLinkEquiv_inl]
    · simp only [hr0, ↓reduceDIte]
      by_cases hrm : r = m
      · simp only [hrm, ↓reduceDIte]
        have hlink : (mkKChordSite k m ((s.val * m + m : ℕ) : ZMod (k * m)) x, μ) =
            kChordLinkEquiv k m b (Sum.inl (finCyclicSucc s, (x, μ.pred h0))) := by
          rw [kChordLinkEquiv_apply_inl, ← finMulEquivZMod_top, Fin.succ_pred]
        rw [hlink, assembleKChord_apply_kChordLinkEquiv_inl]
      · simp only [hrm, ↓reduceDIte]
        have hr_lt : r < m := by omega
        let q : ChordInteriorLink b m := ⟨((⟨r, hr_lt⟩, x), μ), by simp [hr0]⟩
        have hlink : (mkKChordSite k m ((s.val * m + r : ℕ) : ZMod (k * m)) x, μ) =
            kChordLinkEquiv k m b (Sum.inr (s, q)) := rfl
        rw [hlink, assembleKChord_apply_kChordLinkEquiv_inr]

/-- Forward map of `kChordPlaqEquiv`. -/
def kChordPlaqToFun (k m b : ℕ) [NeZero k] [NeZero m] :
    (Fin k × MagPlaq3D b) ⊕ (Fin k × ChordPlaquette b m) →
      Plaquette4D (kChordTorusDim k m b)
  | Sum.inl (s, P) =>
      ⟨(mkKChordSite k m (finMulEquivZMod k m (s, ⟨0, NeZero.pos m⟩)) P.1,
        (P.2.1.1.succ, P.2.1.2.succ)), Fin.succ_lt_succ_iff.mpr P.2.2⟩
  | Sum.inr (s, p) =>
      ⟨(mkKChordSite k m (finMulEquivZMod k m (s, p.1.1.1)) p.1.1.2, p.1.2.1), p.1.2.2⟩

/-- Inverse map of `kChordPlaqEquiv`. -/
def kChordPlaqInvFun (k m b : ℕ) [NeZero k] [NeZero m]
    (p : Plaquette4D (kChordTorusDim k m b)) :
    (Fin k × MagPlaq3D b) ⊕ (Fin k × ChordPlaquette b m) :=
  let t₀ := kChordTimeCoord p.1.1
  let sr := (finMulEquivZMod k m).symm t₀
  let x := kChordSpatialProj p.1.1
  let μ := p.1.2.1
  let ν := p.1.2.2
  if h : sr.2.val = 0 ∧ μ ≠ 0 then
    have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) p.2)
    Sum.inl (sr.1, (x, ⟨(μ.pred h.2, ν.pred hν), by
      rw [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]; exact p.2⟩))
  else
    Sum.inr (sr.1, ⟨((sr.2, x), ⟨(μ, ν), p.2⟩), h⟩)

/-- Exact partition of all 4D plaquettes `Plaquette4D (kChordTorusDim k m b)` into `k` cut-slice
magnetic plaquette sets `(Fin k × MagPlaq3D b)` and `k` open-chord plaquette sets
`(Fin k × ChordPlaquette b m)`. -/
def kChordPlaqEquiv (k m b : ℕ) [NeZero k] [NeZero m] :
    (Fin k × MagPlaq3D b) ⊕ (Fin k × ChordPlaquette b m) ≃
      Plaquette4D (kChordTorusDim k m b) where
  toFun := kChordPlaqToFun k m b
  invFun := kChordPlaqInvFun k m b
  left_inv z := by
    rcases z with ⟨s, ⟨x, ⟨⟨i, j⟩, hij⟩⟩⟩ | ⟨s, ⟨⟨⟨r, x⟩, ⟨⟨μ, ν⟩, hlt⟩⟩, hp⟩⟩
    · have ht : kChordTimeCoord (kChordPlaqToFun k m b (Sum.inl (s, (x, ⟨(i, j), hij⟩)))).1.1 =
          finMulEquivZMod k m (s, ⟨0, NeZero.pos m⟩) := rfl
      have hx : kChordSpatialProj
          (kChordPlaqToFun k m b (Sum.inl (s, (x, ⟨(i, j), hij⟩)))).1.1 = x :=
        kChordSpatialProj_mk k m _ x
      have hμ : (kChordPlaqToFun k m b (Sum.inl (s, (x, ⟨(i, j), hij⟩)))).1.2.1 = i.succ := rfl
      have hν : (kChordPlaqToFun k m b (Sum.inl (s, (x, ⟨(i, j), hij⟩)))).1.2.2 = j.succ := rfl
      unfold kChordPlaqInvFun
      dsimp only
      simp only [ht, hx, hμ, hν, (finMulEquivZMod k m).symm_apply_apply, Fin.pred_succ]
      split_ifs with h
      · rfl
      · exact absurd ⟨trivial, Fin.succ_ne_zero i⟩ h
    · have ht : kChordTimeCoord (kChordPlaqToFun k m b (Sum.inr (s, ⟨((r, x), ⟨(μ, ν), hlt⟩), hp⟩))).1.1 =
          finMulEquivZMod k m (s, r) := rfl
      have hx : kChordSpatialProj
          (kChordPlaqToFun k m b (Sum.inr (s, ⟨((r, x), ⟨(μ, ν), hlt⟩), hp⟩))).1.1 = x :=
        kChordSpatialProj_mk k m _ x
      have hμ : (kChordPlaqToFun k m b (Sum.inr (s, ⟨((r, x), ⟨(μ, ν), hlt⟩), hp⟩))).1.2.1 =
          μ := rfl
      have hν : (kChordPlaqToFun k m b (Sum.inr (s, ⟨((r, x), ⟨(μ, ν), hlt⟩), hp⟩))).1.2.2 =
          ν := rfl
      unfold kChordPlaqInvFun
      dsimp only
      simp only [ht, hx, hμ, hν, (finMulEquivZMod k m).symm_apply_apply]
      have hp' : ¬(r.val = 0 ∧ μ ≠ 0) := hp
      simp only [hp', ↓reduceDIte]
  right_inv := fun ⟨⟨X, ⟨μ, ν⟩⟩, hlt⟩ => by
    unfold kChordPlaqInvFun
    dsimp only
    split_ifs with h
    · unfold kChordPlaqToFun
      apply Subtype.ext
      dsimp only
      have hr_pair : (((finMulEquivZMod k m).symm (kChordTimeCoord X)).1,
          (⟨0, NeZero.pos m⟩ : Fin m)) =
          (finMulEquivZMod k m).symm (kChordTimeCoord X) :=
        Prod.ext rfl (Fin.ext h.1.symm)
      rw [hr_pair, (finMulEquivZMod k m).apply_symm_apply, mkKChordSite_eta,
        Fin.succ_pred, Fin.succ_pred]
    · unfold kChordPlaqToFun
      apply Subtype.ext
      dsimp only
      rw [Prod.mk.eta, (finMulEquivZMod k m).apply_symm_apply, mkKChordSite_eta]

@[simp]
lemma kChordPlaqEquiv_apply_inl (k m b : ℕ) [NeZero k] [NeZero m]
    (s : Fin k) (P : MagPlaq3D b) :
    kChordPlaqEquiv k m b (Sum.inl (s, P)) =
      ⟨(mkKChordSite k m (finMulEquivZMod k m (s, ⟨0, NeZero.pos m⟩)) P.1,
        (P.2.1.1.succ, P.2.1.2.succ)), Fin.succ_lt_succ_iff.mpr P.2.2⟩ := rfl

@[simp]
lemma kChordPlaqEquiv_apply_inr (k m b : ℕ) [NeZero k] [NeZero m]
    (s : Fin k) (p : ChordPlaquette b m) :
    kChordPlaqEquiv k m b (Sum.inr (s, p)) =
      ⟨(mkKChordSite k m (finMulEquivZMod k m (s, p.1.1.1)) p.1.1.2, p.1.2.1), p.1.2.2⟩ := rfl

lemma plaquetteHolonomy_assembleKChord_inl {N k m b : ℕ} [NeZero k] [NeZero m]
    (u : Fin k → SpatialSlice3DConfig N b) (w : Fin k → ChordInteriorConfig N b m)
    (s : Fin k) (P : MagPlaq3D b) :
    plaquetteHolonomy (assembleKChordMeasurableEquiv N k m b (u, w))
        (kChordPlaqEquiv k m b (Sum.inl (s, P))) =
      slice3DPlaqHolonomy (u s) P := by
  rcases P with ⟨x, ⟨⟨i, j⟩, hij⟩⟩
  rw [kChordPlaqEquiv_apply_inl]
  unfold plaquetteHolonomy slice3DPlaqHolonomy
  dsimp only
  rw [finMulEquivZMod_apply]
  dsimp only
  rw [shiftSite_mkKChordSite_succ, shiftSite_mkKChordSite_succ,
    assembleKChord_apply_relTime u w s 0 (Nat.zero_le m) x i.succ
      (fun h => absurd h (Fin.succ_ne_zero i)),
    assembleKChord_apply_relTime u w s 0 (Nat.zero_le m) (shiftSpatial3D x i) j.succ
      (fun h => absurd h (Fin.succ_ne_zero j)),
    assembleKChord_apply_relTime u w s 0 (Nat.zero_le m) (shiftSpatial3D x j) i.succ
      (fun h => absurd h (Fin.succ_ne_zero i)),
    assembleKChord_apply_relTime u w s 0 (Nat.zero_le m) x j.succ
      (fun h => absurd h (Fin.succ_ne_zero j))]
  unfold evalChordLink
  simp [Fin.succ_ne_zero, Fin.pred_succ]

lemma plaquetteHolonomy_assembleKChord_inr {N k m b : ℕ} [NeZero k] [NeZero m]
    (u : Fin k → SpatialSlice3DConfig N b) (w : Fin k → ChordInteriorConfig N b m)
    (s : Fin k) (p : ChordPlaquette b m) :
    plaquetteHolonomy (assembleKChordMeasurableEquiv N k m b (u, w))
        (kChordPlaqEquiv k m b (Sum.inr (s, p))) =
      chordPlaqHolonomy (u s) (w s) (u (finCyclicSucc s)) p := by
  rcases p with ⟨⟨⟨r, x⟩, ⟨⟨μ, ν⟩, hlt⟩⟩, hp⟩
  have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
  have hr_lt : r.val < m := r.isLt
  rw [kChordPlaqEquiv_apply_inr]
  unfold plaquetteHolonomy chordPlaqHolonomy
  dsimp only
  rw [finMulEquivZMod_apply]
  dsimp only
  have hshift_ν : shiftSite (mkKChordSite k m ((s.val * m + r.val : ℕ) : ZMod (k * m)) x) ν =
      mkKChordSite k m ((s.val * m + r.val : ℕ) : ZMod (k * m))
        (shiftSpatial3D x (ν.pred hν)) := by
    have hs1 := shiftSite_mkKChordSite_succ k m ((s.val * m + r.val : ℕ) : ZMod (k * m))
      x (ν.pred hν)
    rwa [Fin.succ_pred ν hν] at hs1
  by_cases hμ : μ = 0
  · subst hμ
    simp only [↓reduceDIte]
    have hshift_0 : shiftSite (mkKChordSite k m ((s.val * m + r.val : ℕ) : ZMod (k * m)) x) 0 =
        mkKChordSite k m ((s.val * m + (r.val + 1) : ℕ) : ZMod (k * m)) x := by
      rw [shiftSite_mkKChordSite_zero]
      congr 1; push_cast; ring
    rw [hshift_0, hshift_ν,
      assembleKChord_apply_relTime u w s r.val (le_of_lt hr_lt) x 0 (fun _ => hr_lt),
      assembleKChord_apply_relTime u w s (r.val + 1) (by omega) x ν (fun h => absurd h hν),
      assembleKChord_apply_relTime u w s r.val (le_of_lt hr_lt)
        (shiftSpatial3D x (ν.pred hν)) 0 (fun _ => hr_lt),
      assembleKChord_apply_relTime u w s r.val (le_of_lt hr_lt) x ν (fun h => absurd h hν)]
  · simp only [hμ, ↓reduceDIte]
    have hshift_μ : shiftSite (mkKChordSite k m ((s.val * m + r.val : ℕ) : ZMod (k * m)) x) μ =
        mkKChordSite k m ((s.val * m + r.val : ℕ) : ZMod (k * m))
          (shiftSpatial3D x (μ.pred hμ)) := by
      have hs1 := shiftSite_mkKChordSite_succ k m ((s.val * m + r.val : ℕ) : ZMod (k * m))
        x (μ.pred hμ)
      rwa [Fin.succ_pred μ hμ] at hs1
    rw [hshift_μ, hshift_ν,
      assembleKChord_apply_relTime u w s r.val (le_of_lt hr_lt) x μ (fun h => absurd h hμ),
      assembleKChord_apply_relTime u w s r.val (le_of_lt hr_lt)
        (shiftSpatial3D x (μ.pred hμ)) ν (fun h => absurd h hν),
      assembleKChord_apply_relTime u w s r.val (le_of_lt hr_lt)
        (shiftSpatial3D x (ν.pred hν)) μ (fun h => absurd h hμ),
      assembleKChord_apply_relTime u w s r.val (le_of_lt hr_lt) x ν (fun h => absurd h hν)]

/-- Exact factorization of the 4D Wilson Boltzmann weight on `(k * m, 2b, 2b, 2b)` into the
product of `k` symmetric boundary-dressed length-`m` chord integrands. -/
theorem boltzmannWeight_assembleKChord {N k m b : ℕ} [NeZero k] [NeZero m] [NeZero b]
    (β : ℝ) (u : Fin k → SpatialSlice3DConfig N b) (w : Fin k → ChordInteriorConfig N b m) :
    boltzmannWeight β (assembleKChordMeasurableEquiv N k m b (u, w)) =
      ∏ s : Fin k, chordIntegrand β (u s) (w s) (u (finCyclicSucc s)) := by
  have hact : wilsonAction β (assembleKChordMeasurableEquiv N k m b (u, w)) =
      (∑ s : Fin k, slice3DMagneticAction β (u s)) +
        (∑ s : Fin k, chordAction β (u s) (w s) (u (finCyclicSucc s))) := by
    unfold wilsonAction
    let fPlaq : Plaquette4D (kChordTorusDim k m b) → ℝ := fun p =>
      1 - ((plaquetteHolonomy (assembleKChordMeasurableEquiv N k m b (u, w)) p).1.trace.re) /
        (N : ℝ)
    have hbij : (∑ z : (Fin k × MagPlaq3D b) ⊕ (Fin k × ChordPlaquette b m),
        fPlaq (kChordPlaqEquiv k m b z)) =
        ∑ p : Plaquette4D (kChordTorusDim k m b), fPlaq p :=
      Fintype.sum_bijective (kChordPlaqEquiv k m b) (kChordPlaqEquiv k m b).bijective
        (fun z => fPlaq (kChordPlaqEquiv k m b z)) fPlaq (fun _ => rfl)
    change β * (∑ p : Plaquette4D (kChordTorusDim k m b), fPlaq p) = _
    rw [← hbij, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type, mul_add,
      Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun s _ => ?_
      unfold slice3DMagneticAction
      refine congrArg (β * ·) (Finset.sum_congr rfl fun P _ => ?_)
      dsimp only [fPlaq]
      rw [plaquetteHolonomy_assembleKChord_inl]
    · refine Finset.sum_congr rfl fun s _ => ?_
      unfold chordAction
      refine congrArg (β * ·) (Finset.sum_congr rfl fun p _ => ?_)
      dsimp only [fPlaq]
      rw [plaquetteHolonomy_assembleKChord_inr]
  have hcyc : ∑ s : Fin k, slice3DMagneticAction β (u (finCyclicSucc s)) =
      ∑ s : Fin k, slice3DMagneticAction β (u s) :=
    Fintype.sum_bijective (finCyclicEquiv k) (finCyclicEquiv k).bijective
      (fun s => slice3DMagneticAction β (u (finCyclicSucc s)))
      (fun s => slice3DMagneticAction β (u s)) (fun _ => rfl)
  unfold boltzmannWeight chordIntegrand
  rw [← Real.exp_sum Finset.univ (fun s : Fin k =>
    -(1 / 2 : ℝ) * slice3DMagneticAction β (u s) -
      chordAction β (u s) (w s) (u (finCyclicSucc s)) -
      (1 / 2 : ℝ) * slice3DMagneticAction β (u (finCyclicSucc s))), hact]
  apply congrArg Real.exp
  have hsplit : ∑ s : Fin k,
      (-(1 / 2 : ℝ) * slice3DMagneticAction β (u s) -
        chordAction β (u s) (w s) (u (finCyclicSucc s)) -
        (1 / 2 : ℝ) * slice3DMagneticAction β (u (finCyclicSucc s))) =
      -(1 / 2 : ℝ) * (∑ s : Fin k, slice3DMagneticAction β (u s)) -
        (∑ s : Fin k, chordAction β (u s) (w s) (u (finCyclicSucc s))) -
        (1 / 2 : ℝ) * (∑ s : Fin k, slice3DMagneticAction β (u (finCyclicSucc s))) := by
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsplit, hcyc]
  set S1 : ℝ := ∑ s : Fin k, slice3DMagneticAction β (u s)
  set S2 : ℝ := ∑ s : Fin k, chordAction β (u s) (w s) (u (finCyclicSucc s))
  ring

/-- Restriction of a 4D gauge configuration `U : GaugeConfig N (kChordTorusDim k m b)` to its `k`
equally spaced spatial 3D link slices `t = s * m` (`s ∈ Fin k`). -/
def restrictToKChordSlices {N k m b : ℕ} [NeZero k] [NeZero m]
    (U : GaugeConfig N (kChordTorusDim k m b)) : Fin k → SpatialSlice3DConfig N b :=
  fun s e3 => U (mkKChordSite k m (finMulEquivZMod k m (s, ⟨0, NeZero.pos m⟩)) e3.1, e3.2.succ)

@[simp]
lemma restrictToKChordSlices_assembleKChord {N k m b : ℕ} [NeZero k] [NeZero m]
    (u : Fin k → SpatialSlice3DConfig N b) (w : Fin k → ChordInteriorConfig N b m) :
    restrictToKChordSlices (assembleKChordMeasurableEquiv N k m b (u, w)) = u := by
  funext s ⟨x, i⟩
  change assembleKChordMeasurableEquiv N k m b (u, w)
    (kChordLinkEquiv k m b (Sum.inl (s, (x, i)))) = u s (x, i)
  exact assembleKChord_apply_kChordLinkEquiv_inl u w s (x, i)

/-- **Exact `k`-Chord Torus Disintegration Master Formula**:
Integrating out all `k` open temporal chords on `kChordTorusDim k m b = (k * m, 2b, 2b, 2b)` reduces
the unnormalized 4D Wilson expectation of any continuous `k`-slice observable `Φ` to the `k`-slice
Haar integral against `∏_{s ∈ Fin k} K_{N, b, m, β}(u_s, u_{s+1})`. -/
theorem integral_kChordTorus_sliceObservable
    (N k m b : ℕ) [NeZero k] [NeZero m] [NeZero b] (β : ℝ)
    {Φ : (Fin k → SpatialSlice3DConfig N b) → ℝ} (hΦ_cont : Continuous Φ) :
    ∫ U : GaugeConfig N (kChordTorusDim k m b),
        Φ (restrictToKChordSlices U) * boltzmannWeight β U
          ∂(configHaar N (kChordTorusDim k m b)) =
      ∫ u : (Fin k → SpatialSlice3DConfig N b),
        Φ u * (∏ s : Fin k, halfTorusSliceKernel N b m β (u s) (u (finCyclicSucc s)))
          ∂(Measure.pi fun _ : Fin k => slice3DHaar N b) := by
  have hcont_assemble : Continuous (assembleKChordMeasurableEquiv N k m b) := by
    refine continuous_pi fun e => ?_
    let z := (kChordLinkEquiv k m b).symm e
    have he : e = kChordLinkEquiv k m b z :=
      ((kChordLinkEquiv k m b).apply_symm_apply e).symm
    rw [he]
    rcases z with ⟨s, e3⟩ | ⟨s, q⟩
    · have hfn : (fun p : (Fin k → SpatialSlice3DConfig N b) ×
          (Fin k → ChordInteriorConfig N b m) =>
          assembleKChordMeasurableEquiv N k m b p (kChordLinkEquiv k m b (Sum.inl (s, e3)))) =
          fun p => p.1 s e3 := by
        funext ⟨u, w⟩; exact assembleKChord_apply_kChordLinkEquiv_inl u w s e3
      rw [hfn]
      exact (continuous_apply e3).comp ((continuous_apply s).comp continuous_fst)
    · have hfn : (fun p : (Fin k → SpatialSlice3DConfig N b) ×
          (Fin k → ChordInteriorConfig N b m) =>
          assembleKChordMeasurableEquiv N k m b p (kChordLinkEquiv k m b (Sum.inr (s, q)))) =
          fun p => p.2 s q := by
        funext ⟨u, w⟩; exact assembleKChord_apply_kChordLinkEquiv_inr u w s q
      rw [hfn]
      exact (continuous_apply q).comp ((continuous_apply s).comp continuous_snd)
  rw [← (measurePreserving_assembleKChordMeasurableEquiv N k m b).integral_comp']
  let Fprod : (Fin k → SpatialSlice3DConfig N b) × (Fin k → ChordInteriorConfig N b m) → ℝ :=
    fun p => Φ p.1 * boltzmannWeight β (assembleKChordMeasurableEquiv N k m b p)
  have hFprod_cont : Continuous Fprod :=
    (hΦ_cont.comp continuous_fst).mul ((continuous_boltzmannWeight β).comp hcont_assemble)
  have hFprod_eq : (fun p : (Fin k → SpatialSlice3DConfig N b) ×
      (Fin k → ChordInteriorConfig N b m) =>
      Φ (restrictToKChordSlices (assembleKChordMeasurableEquiv N k m b p)) *
        boltzmannWeight β (assembleKChordMeasurableEquiv N k m b p)) = Fprod := by
    funext ⟨u, w⟩
    simp [Fprod]
  rw [hFprod_eq, MeasureTheory.integral_prod Fprod
    (hFprod_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only [Fprod]
  simp_rw [boltzmannWeight_assembleKChord]
  rw [integral_const_mul]
  congr 1
  simpa only [halfTorusSliceKernel] using
    (MeasureTheory.integral_fin_nat_prod_eq_prod
      (μ := fun _ : Fin k => chordHaar N b m)
      (fun s (ws : ChordInteriorConfig N b m) =>
        chordIntegrand β (u s) ws (u (finCyclicSucc s))))

lemma partitionFunction_congr_dim (N : ℕ) {L₁ L₂ : Fin 4 → ℕ}
    [h₁ : ∀ μ, NeZero (L₁ μ)] [h₂ : ∀ μ, NeZero (L₂ μ)]
    (hL : L₁ = L₂) (β : ℝ) :
    partitionFunction N L₁ β = partitionFunction N L₂ β := by
  subst hL; rfl

/-- **Exact Two-Chord Fubini Identity `Z_N(2m, (4m)³; β) = ∫∫ K_{N, 2m, m, β}(u₀, u_m)²`** -/
theorem partitionFunction_halfTorus_even_eq_integral_sliceKernel_sq
    (N m : ℕ) [NeZero m] (β : ℝ) :
    partitionFunction N (halfTorusDim (2 * m)) β =
      ∫ u₀ : SpatialSlice3DConfig N (2 * m),
        ∫ u₁ : SpatialSlice3DConfig N (2 * m),
          (halfTorusSliceKernel N (2 * m) m β u₀ u₁) ^ 2
            ∂(slice3DHaar N (2 * m)) ∂(slice3DHaar N (2 * m)) := by
  have h1 := integral_kChordTorus_sliceObservable N 2 m (2 * m) β
    (Φ := fun _ => (1 : ℝ)) continuous_const
  have hlhs : (∫ U : GaugeConfig N (kChordTorusDim 2 m (2 * m)),
      (1 : ℝ) * boltzmannWeight β U ∂(configHaar N (kChordTorusDim 2 m (2 * m)))) =
      partitionFunction N (halfTorusDim (2 * m)) β := by
    simp [partitionFunction]
  rw [← hlhs, h1]
  have hprod2 : ∀ u : Fin 2 → SpatialSlice3DConfig N (2 * m),
      (1 : ℝ) * (∏ s : Fin 2, halfTorusSliceKernel N (2 * m) m β (u s) (u (finCyclicSucc s))) =
        (halfTorusSliceKernel N (2 * m) m β (u 0) (u 1)) ^ 2 := by
    intro u
    rw [one_mul, Fin.prod_univ_two]
    have hc0 : finCyclicSucc (0 : Fin 2) = 1 := rfl
    have hc1 : finCyclicSucc (1 : Fin 2) = 0 := rfl
    rw [hc0, hc1, halfTorusSliceKernel_symm N (2 * m) m β (u 1) (u 0), sq]
  simp_rw [hprod2]
  let g : SpatialSlice3DConfig N (2 * m) × SpatialSlice3DConfig N (2 * m) → ℝ :=
    fun p => (halfTorusSliceKernel N (2 * m) m β p.1 p.2) ^ 2
  have hg_cont : Continuous g := (continuous_halfTorusSliceKernel N (2 * m) m β).pow 2
  have hfin2 := (measurePreserving_finTwoArrow (slice3DHaar N (2 * m))).integral_comp' g
  change (∫ u : Fin 2 → SpatialSlice3DConfig N (2 * m),
      g (MeasurableEquiv.finTwoArrow u) ∂(Measure.pi fun _ => slice3DHaar N (2 * m))) = _
  rw [hfin2, MeasureTheory.integral_prod g
    (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]

/-- **Opposite-Cut Joint Density Theorem on `halfTorusDim (2 * m)`** -/
theorem wilsonExpectation_oppositeSlice_eq_integral_jointDensity
    (N m : ℕ) [NeZero m] (β : ℝ)
    {F : SpatialSlice3DConfig N (2 * m) × SpatialSlice3DConfig N (2 * m) → ℝ}
    (hF_cont : Continuous F) :
    wilsonExpectation N (halfTorusDim (2 * m)) β
        (fun U => F (restrictToSpatialSlice3D 0 U,
          restrictToSpatialSlice3D (m : ZMod (2 * m)) U)) =
      ∫ u₀ : SpatialSlice3DConfig N (2 * m),
        ∫ u₁ : SpatialSlice3DConfig N (2 * m),
          F (u₀, u₁) * ((halfTorusSliceKernel N (2 * m) m β u₀ u₁) ^ 2 /
            partitionFunction N (halfTorusDim (2 * m)) β)
          ∂(slice3DHaar N (2 * m)) ∂(slice3DHaar N (2 * m)) := by
  let Φ : (Fin 2 → SpatialSlice3DConfig N (2 * m)) → ℝ := fun u => F (u 0, u 1)
  have hΦ_cont : Continuous Φ :=
    hF_cont.comp (Continuous.prodMk (continuous_apply 0) (continuous_apply 1))
  have hslice_eq : ∀ U : GaugeConfig N (halfTorusDim (2 * m)),
      Φ (restrictToKChordSlices (k := 2) (m := m) (b := 2 * m) U) =
        F (restrictToSpatialSlice3D 0 U, restrictToSpatialSlice3D (m : ZMod (2 * m)) U) := by
    intro U
    refine congrArg F (Prod.ext ?_ ?_)
    · funext e3
      unfold restrictToKChordSlices restrictToSpatialSlice3D
      apply congrArg U
      refine Prod.ext ?_ rfl
      ext μ; fin_cases μ <;> (simp [mkKChordSite, mkHalfTorusSite, finMulEquivZMod]; rfl)
    · funext e3
      unfold restrictToKChordSlices restrictToSpatialSlice3D
      apply congrArg U
      refine Prod.ext ?_ rfl
      ext μ; fin_cases μ <;> (simp [mkKChordSite, mkHalfTorusSite, finMulEquivZMod]; rfl)
  have hmaster := integral_kChordTorus_sliceObservable N 2 m (2 * m) β hΦ_cont
  have hprod2 : ∀ u : Fin 2 → SpatialSlice3DConfig N (2 * m),
      Φ u * (∏ s : Fin 2, halfTorusSliceKernel N (2 * m) m β (u s) (u (finCyclicSucc s))) =
        F (u 0, u 1) * (halfTorusSliceKernel N (2 * m) m β (u 0) (u 1)) ^ 2 := by
    intro u
    rw [Fin.prod_univ_two]
    have hc0 : finCyclicSucc (0 : Fin 2) = 1 := rfl
    have hc1 : finCyclicSucc (1 : Fin 2) = 0 := rfl
    rw [hc0, hc1, halfTorusSliceKernel_symm N (2 * m) m β (u 1) (u 0), sq]
  simp_rw [hslice_eq, hprod2] at hmaster
  let g : SpatialSlice3DConfig N (2 * m) × SpatialSlice3DConfig N (2 * m) → ℝ :=
    fun p => F p * (halfTorusSliceKernel N (2 * m) m β p.1 p.2) ^ 2
  have hg_cont : Continuous g :=
    hF_cont.mul ((continuous_halfTorusSliceKernel N (2 * m) m β).pow 2)
  have hfin2 := (measurePreserving_finTwoArrow (slice3DHaar N (2 * m))).integral_comp' g
  change _ = ∫ u : Fin 2 → SpatialSlice3DConfig N (2 * m),
      g (MeasurableEquiv.finTwoArrow u) ∂(Measure.pi fun _ => slice3DHaar N (2 * m)) at hmaster
  rw [hfin2, MeasureTheory.integral_prod g
    (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at hmaster
  unfold wilsonExpectation
  rw [hmaster]
  set Z₂ := partitionFunction N (halfTorusDim (2 * m)) β
  rw [← MeasureTheory.integral_div Z₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u₀ => ?_)
  dsimp only [g]
  rw [← MeasureTheory.integral_div Z₂]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u₁ => ?_)
  ring

def fin4EvenOddEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 2
    | Sum.inr 0 => 1
    | Sum.inr 1 => 3
  invFun
    | 0 => Sum.inl 0
    | 1 => Sum.inr 0
    | 2 => Sum.inl 1
    | 3 => Sum.inr 1
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv y := by fin_cases y <;> rfl

noncomputable def quadSliceMeasurableEquiv (S : Type*) [MeasurableSpace S] :
    (S × S) × (S × S) ≃ᵐ (Fin 4 → S) :=
  ((MeasurableEquiv.finTwoArrow (α := S)).symm.prodCongr
      (MeasurableEquiv.finTwoArrow (α := S)).symm).trans
    (((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 => S)).symm).trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => S) fin4EvenOddEquiv))

theorem measurePreserving_quadSlice {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [SigmaFinite μ] :
    MeasurePreserving (quadSliceMeasurableEquiv S)
      ((μ.prod μ).prod (μ.prod μ)) (Measure.pi fun _ : Fin 4 => μ) := by
  unfold quadSliceMeasurableEquiv
  have h1 := ((measurePreserving_finTwoArrow μ).symm).prod
    ((measurePreserving_finTwoArrow μ).symm)
  have h2 := measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin 2 ⊕ Fin 2 => μ)
  have h3 := measurePreserving_piCongrLeft (fun _ : Fin 4 => μ) fin4EvenOddEquiv
  exact h3.comp (h2.comp h1)

lemma quadSliceMeasurableEquiv_apply_zero {S : Type*} [MeasurableSpace S]
    (u₀ u₂ u₁ u₃ : S) :
    quadSliceMeasurableEquiv S ((u₀, u₂), (u₁, u₃)) 0 = u₀ := by
  unfold quadSliceMeasurableEquiv
  simp [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply, fin4EvenOddEquiv, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
    Equiv.sumPiEquivProdPi_symm_apply]
  rfl

lemma quadSliceMeasurableEquiv_apply_one {S : Type*} [MeasurableSpace S]
    (u₀ u₂ u₁ u₃ : S) :
    quadSliceMeasurableEquiv S ((u₀, u₂), (u₁, u₃)) 1 = u₁ := by
  unfold quadSliceMeasurableEquiv
  simp [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply, fin4EvenOddEquiv, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
    Equiv.sumPiEquivProdPi_symm_apply]
  rfl

lemma quadSliceMeasurableEquiv_apply_two {S : Type*} [MeasurableSpace S]
    (u₀ u₂ u₁ u₃ : S) :
    quadSliceMeasurableEquiv S ((u₀, u₂), (u₁, u₃)) 2 = u₂ := by
  unfold quadSliceMeasurableEquiv
  simp [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply, fin4EvenOddEquiv, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
    Equiv.sumPiEquivProdPi_symm_apply]
  rfl

lemma quadSliceMeasurableEquiv_apply_three {S : Type*} [MeasurableSpace S]
    (u₀ u₂ u₁ u₃ : S) :
    quadSliceMeasurableEquiv S ((u₀, u₂), (u₁, u₃)) 3 = u₃ := by
  unfold quadSliceMeasurableEquiv
  simp [MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply, fin4EvenOddEquiv, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
    Equiv.sumPiEquivProdPi_symm_apply]
  rfl

/-- Generic 4-slice cyclic integral identity on any compact second-countable space `(S, μ)`:
`∫_{u : Fin 4 → S} K(u₀, u₁) K(u₁, u₂) K(u₂, u₃) K(u₃, u₀) = ∫ u₀, ∫ u₂, (∫ u₁, K(u₀, u₁) K(u₁, u₂))²`
for any symmetric continuous kernel `K`. -/
theorem integral_fin4_cyclic_eq_integral_kernelTwo_sq
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    (K : S → S → ℝ) (hK_c : Continuous (Function.uncurry K))
    (hK_symm : ∀ x y, K x y = K y x) :
    ∫ u : (Fin 4 → S), (1 : ℝ) * (∏ s : Fin 4, K (u s) (u (finCyclicSucc s)))
        ∂(Measure.pi fun _ : Fin 4 => μ) =
      ∫ u₀ : S, ∫ u₂ : S, (∫ u₁ : S, K u₀ u₁ * K u₁ u₂ ∂μ) ^ 2 ∂μ ∂μ := by
  rw [← (measurePreserving_quadSlice μ).integral_comp']
  let G : (S × S) × (S × S) → ℝ :=
    fun p => (K p.1.1 p.2.1 * K p.2.1 p.1.2) * (K p.1.1 p.2.2 * K p.2.2 p.1.2)
  have hG_cont : Continuous G := by
    have c11 : Continuous (fun p : (S × S) × (S × S) => p.1.1) := continuous_fst.comp continuous_fst
    have c12 : Continuous (fun p : (S × S) × (S × S) => p.1.2) := continuous_snd.comp continuous_fst
    have c21 : Continuous (fun p : (S × S) × (S × S) => p.2.1) := continuous_fst.comp continuous_snd
    have c22 : Continuous (fun p : (S × S) × (S × S) => p.2.2) := continuous_snd.comp continuous_snd
    exact ((hK_c.comp (c11.prodMk c21)).mul (hK_c.comp (c21.prodMk c12))).mul
      ((hK_c.comp (c11.prodMk c22)).mul (hK_c.comp (c22.prodMk c12)))
  have hG_eq : (fun p : (S × S) × (S × S) =>
      (1 : ℝ) * (∏ s : Fin 4, K (quadSliceMeasurableEquiv S p s)
        (quadSliceMeasurableEquiv S p (finCyclicSucc s)))) = G := by
    funext ⟨⟨u₀, u₂⟩, ⟨u₁, u₃⟩⟩
    have hprod4 : ∀ f : Fin 4 → ℝ, (∏ s : Fin 4, f s) = f 0 * f 1 * f 2 * f 3 := by
      intro f
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_two]
      have hi1 : (Fin.succ (0 : Fin 3)) = (1 : Fin 4) := rfl
      have hi2 : (Fin.succ (Fin.succ (0 : Fin 2))) = (2 : Fin 4) := rfl
      have hi3 : (Fin.succ (Fin.succ (1 : Fin 2))) = (3 : Fin 4) := rfl
      rw [hi1, hi2, hi3]; ring
    rw [one_mul, hprod4]
    have hc0 : finCyclicSucc (0 : Fin 4) = 1 := rfl
    have hc1 : finCyclicSucc (1 : Fin 4) = 2 := rfl
    have hc2 : finCyclicSucc (2 : Fin 4) = 3 := rfl
    have hc3 : finCyclicSucc (3 : Fin 4) = 0 := rfl
    rw [hc0, hc1, hc2, hc3,
      quadSliceMeasurableEquiv_apply_zero,
      quadSliceMeasurableEquiv_apply_one,
      quadSliceMeasurableEquiv_apply_two,
      quadSliceMeasurableEquiv_apply_three]
    dsimp only [G]
    rw [hK_symm u₂ u₃, hK_symm u₃ u₀]
    ring
  change (∫ p : (S × S) × (S × S),
      (1 : ℝ) * (∏ s : Fin 4, K (quadSliceMeasurableEquiv S p s)
        (quadSliceMeasurableEquiv S p (finCyclicSucc s)))
      ∂((μ.prod μ).prod (μ.prod μ))) = _
  rw [hG_eq, MeasureTheory.integral_prod G
    (hG_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  let K₂sq : S × S → ℝ := fun p => (∫ u₁ : S, K p.1 u₁ * K u₁ p.2 ∂μ) ^ 2
  have hK₂_c : Continuous (fun p : S × S => ∫ u₁ : S, K p.1 u₁ * K u₁ p.2 ∂μ) := by
    have hunc : Continuous (fun q : (S × S) × S => K q.1.1 q.2 * K q.2 q.1.2) := by
      have c1 : Continuous (fun q : (S × S) × S => q.1.1) := continuous_fst.comp continuous_fst
      have c2 : Continuous (fun q : (S × S) × S => q.1.2) := continuous_snd.comp continuous_fst
      exact (hK_c.comp (c1.prodMk continuous_snd)).mul (hK_c.comp (continuous_snd.prodMk c2))
    have hc := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun (p : S × S) (u₁ : S) => K p.1 u₁ * K u₁ p.2)
      hunc (s := Set.univ) isCompact_univ
    rw [Measure.restrict_univ] at hc
    exact hc.congr fun ⟨_, _⟩ => rfl
  have hinner : ∀ p : S × S, (∫ q : S × S, G (p, q) ∂(μ.prod μ)) = K₂sq p := by
    intro p
    dsimp only [G, K₂sq]
    rw [MeasureTheory.integral_prod_mul (μ := μ) (ν := μ)
      (fun u₁ : S => K p.1 u₁ * K u₁ p.2) (fun u₃ : S => K p.1 u₃ * K u₃ p.2), ← sq]
  simp_rw [hinner]
  exact MeasureTheory.integral_prod K₂sq
    ((hK₂_c.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- **Exact Four-Chord Fubini Identity `Z_N([4m]⁴; β) = ∫∫ (∫ K(u₀, u₁) K(u₁, u₂))²`** -/
theorem partitionFunction_isoDoubleTorus_even_eq_integral_sliceKernelTwo_sq
    (N m : ℕ) [NeZero m] (β : ℝ) :
    partitionFunction N (isoDoubleTorusDim (2 * m)) β =
      ∫ u₀ : SpatialSlice3DConfig N (2 * m),
        ∫ u₂ : SpatialSlice3DConfig N (2 * m),
          (∫ u₁ : SpatialSlice3DConfig N (2 * m),
            halfTorusSliceKernel N (2 * m) m β u₀ u₁ *
              halfTorusSliceKernel N (2 * m) m β u₁ u₂
            ∂(slice3DHaar N (2 * m))) ^ 2
          ∂(slice3DHaar N (2 * m)) ∂(slice3DHaar N (2 * m)) := by
  have hdim : isoDoubleTorusDim (2 * m) = kChordTorusDim 4 m (2 * m) := by
    funext μ
    fin_cases μ
    · change 2 * (2 * m) = 4 * m; omega
    · rfl
    · rfl
    · rfl
  rw [partitionFunction_congr_dim N hdim β]
  have h1 := integral_kChordTorus_sliceObservable N 4 m (2 * m) β
    (Φ := fun _ => (1 : ℝ)) continuous_const
  have hlhs : (∫ U : GaugeConfig N (kChordTorusDim 4 m (2 * m)),
      (1 : ℝ) * boltzmannWeight β U ∂(configHaar N (kChordTorusDim 4 m (2 * m)))) =
      partitionFunction N (kChordTorusDim 4 m (2 * m)) β := by
    simp [partitionFunction]
  rw [← hlhs, h1]
  exact integral_fin4_cyclic_eq_integral_kernelTwo_sq (slice3DHaar N (2 * m))
    (halfTorusSliceKernel N (2 * m) m β)
    (continuous_halfTorusSliceKernel N (2 * m) m β)
    (halfTorusSliceKernel_symm N (2 * m) m β)

/-- **Unconditional Single-Torus Opposite-Slice Mutual-Information Upper Bound**:
`a_N(2m; β) ≤ I_KL(U|_{t=0} ; U|_{t=m})` on `(2m, 4m, 4m, 4m)` for all `N : ℕ`, `m ≥ 1`, `β ∈ ℝ`. -/
theorem singleTorusPartitionDefect_even_le_oppositeSlice_mutualInfo
    (N m : ℕ) [NeZero m] (β : ℝ) :
    let K := halfTorusSliceKernel N (2 * m) m β
    let Z₂ := partitionFunction N (halfTorusDim (2 * m)) β
    let p : SpatialSlice3DConfig N (2 * m) → SpatialSlice3DConfig N (2 * m) → ℝ :=
      fun u₀ u₁ => (K u₀ u₁) ^ 2 / Z₂
    let π : SpatialSlice3DConfig N (2 * m) → ℝ :=
      fun u₀ => ∫ u₁, p u₀ u₁ ∂(slice3DHaar N (2 * m))
    singleTorusPartitionDefect N (2 * m) β ≤
      ∫ u₀, ∫ u₁, p u₀ u₁ * Real.log (p u₀ u₁ / (π u₀ * π u₁))
        ∂(slice3DHaar N (2 * m)) ∂(slice3DHaar N (2 * m)) := by
  intro K Z₂ p π
  have hmi := symmetricKernel_partitionDefect_le_mutualInfo
    (μ := slice3DHaar N (2 * m))
    (K := K)
    (continuous_halfTorusSliceKernel N (2 * m) m β)
    (halfTorusSliceKernel_pos N (2 * m) m β)
    (halfTorusSliceKernel_symm N (2 * m) m β)
  dsimp only at hmi
  unfold singleTorusPartitionDefect
  have hZ2 : Z₂ = ∫ u₀, ∫ u₁, (K u₀ u₁) ^ 2 ∂(slice3DHaar N (2 * m)) ∂(slice3DHaar N (2 * m)) :=
    partitionFunction_halfTorus_even_eq_integral_sliceKernel_sq N m β
  have hZ4 : partitionFunction N (isoDoubleTorusDim (2 * m)) β =
      ∫ u₀, ∫ u₂, (∫ u₁, K u₀ u₁ * K u₁ u₂ ∂(slice3DHaar N (2 * m))) ^ 2
        ∂(slice3DHaar N (2 * m)) ∂(slice3DHaar N (2 * m)) :=
    partitionFunction_isoDoubleTorus_even_eq_integral_sliceKernelTwo_sq N m β
  change Real.log Z₂ - (1 / 2 : ℝ) * Real.log (partitionFunction N (isoDoubleTorusDim (2 * m)) β) ≤ _
  simpa only [← hZ2, ← hZ4] using hmi

/-- **Unconditional Single-Torus Opposite-Slice Total-Variation `< 0.01` Criterion**:
If `(1 / 2) ∫∫ |p(u₀, u_m) - π(u₀) π(u_m)| ≤ 498 / 100000`, then `a_N(2m; β) < 1 / 100`. -/
theorem singleTorusPartitionDefect_even_lt_one_hundredth_of_oppositeSlice_tv_le
    (N m : ℕ) [NeZero m] (β : ℝ)
    (htv :
      let K := halfTorusSliceKernel N (2 * m) m β
      let Z₂ := partitionFunction N (halfTorusDim (2 * m)) β
      let p : SpatialSlice3DConfig N (2 * m) → SpatialSlice3DConfig N (2 * m) → ℝ :=
        fun u₀ u₁ => (K u₀ u₁) ^ 2 / Z₂
      let π : SpatialSlice3DConfig N (2 * m) → ℝ :=
        fun u₀ => ∫ u₁, p u₀ u₁ ∂(slice3DHaar N (2 * m))
      (1 / 2 : ℝ) * (∫ u₀, ∫ u₁, |p u₀ u₁ - π u₀ * π u₁|
        ∂(slice3DHaar N (2 * m)) ∂(slice3DHaar N (2 * m))) ≤ 498 / 100000) :
    singleTorusPartitionDefect N (2 * m) β < 1 / 100 := by
  let K := halfTorusSliceKernel N (2 * m) m β
  have hZ2 : partitionFunction N (halfTorusDim (2 * m)) β =
      ∫ u₀, ∫ u₁, (K u₀ u₁) ^ 2 ∂(slice3DHaar N (2 * m)) ∂(slice3DHaar N (2 * m)) :=
    partitionFunction_halfTorus_even_eq_integral_sliceKernel_sq N m β
  have hZ4 : partitionFunction N (isoDoubleTorusDim (2 * m)) β =
      ∫ u₀, ∫ u₂, (∫ u₁, K u₀ u₁ * K u₁ u₂ ∂(slice3DHaar N (2 * m))) ^ 2
        ∂(slice3DHaar N (2 * m)) ∂(slice3DHaar N (2 * m)) :=
    partitionFunction_isoDoubleTorus_even_eq_integral_sliceKernelTwo_sq N m β
  dsimp only at htv
  rw [hZ2] at htv
  have hlt := symmetricKernel_partitionDefect_lt_one_hundredth_of_tv_le
    (μ := slice3DHaar N (2 * m))
    (K := K)
    (continuous_halfTorusSliceKernel N (2 * m) m β)
    (halfTorusSliceKernel_pos N (2 * m) m β)
    (halfTorusSliceKernel_symm N (2 * m) m β)
    htv
  unfold singleTorusPartitionDefect
  rw [hZ2, hZ4]
  exact hlt

end TruthMines.YangMills4DMassGap
