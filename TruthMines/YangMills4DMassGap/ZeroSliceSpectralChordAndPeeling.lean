module

public import TruthMines.YangMills4DMassGap.JointPatchShellDetectabilityAndBoxFlowContinuumBridge

/-!
# Zero-Slice Shifted-Hankel Spectral Chord, Lag-1-Deficit Continuum `(U)_δ` Bridge, and Same-Circle Factorized-Measurement Peeling

Establishes unconditional machine-checked Zero-Slice `(U)_δ` foundations on 4D `SU(N)` periodic
Wilson tori (`L 0 = 2 * M`), advancing the positive-time non-collapse side of the two-scale
`(J)_{d_blk} + (U)_δ` continuum architecture:

1. **Shifted OS Hankel Positivity, All-Lag Log-Convexity, and Finite-Torus Zero-Slice Spectral
   Chord**:
   - `sliceConnectedCorrelator_shiftedHankel_sampled_complex_nonneg`,
     `sliceConnectedCorrelator_nonneg_all_times`, `sliceConnectedCorrelator_unit_logConvex`, and
     `sliceConnectedCorrelator_unit_antitone` (`0 ≤ β`, `2 ≤ M`);
   - `sliceConnectedCorrelator_pow_le_zero_pow_mul`: exact division-free finite-torus spectral chord
     `C_O(1)^m ≤ C_O(0)^{m - 1} * C_O(m)` for all `1 ≤ m ≤ M`;
   - `osCorrelator_zeroSlice_ge_of_lagOneDeficit` and
     `exists_continuum_osQuotient_twoSidedMassGap_of_overlappingDetectability_and_lagOneDeficit`:
     direct continuum `(U)_δ` bridge reducing macroscopic positive-lag non-collapse at physical step
     `mseq k · a(βseq k) → δ > 0` to `O(1 / mseq k)` lag-1 zero-slice regularity
     `wilsonVariance - osCorrelator … 1 ≤ B / mseq k`.
2. **Same-Circle Reflection Peeling and Multi-Cut Contraction-Product Extraction**:
   - `wilsonCovariance_zeroSlice_halfCircle_sq_le` and
     `wilsonCovariance_zeroSlice_halfCircle_scalar_sq_le`: single-cut reflection peeling across an
     arbitrary half-circle `[r, M + r]` (`r ≤ M`, valid for all `β ∈ ℝ`), bounding
     `(∑ α, Cov(a_α, B_α))² ≤ (∑ α, C_{a_α}(2r)) · (∑ α, Var(B_α))`;
   - `wilsonCovariance_contractionProduct_halfCircle_sq_le`: `k`-cut Euclidean contraction-product
     peeling theorem `(Cov(⟨w, M_{k-1}(X_{u_{k-1}}) ⋯ M_0(X_{u_0}) v⟩, D))² ≤ k · ρ_{2r} · Var(D)`
     with dimension-free constant `k`, requiring zero thermal partition-function or infinite-time
     entropy input.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

/-! ## Section 1: Shifted OS Hankel Positivity, Unit-Step Log-Convexity, & Finite-Torus Spectral Chord -/

private theorem wilsonExpectationC_linkReflect_shifted_eq_correlator {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (β : ℝ) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O) (i j : ℕ) :
    wilsonExpectationC N L β (fun U =>
      (((O (timeShiftConfig (((i + 1 : ℕ) : ZMod (L 0))) (linkReflectConfig U)) -
          wilsonExpectation N L β O : ℝ) : ℂ)) *
      (((O (timeShiftConfig (((j + 1 : ℕ) : ZMod (L 0))) U) -
          wilsonExpectation N L β O : ℝ) : ℂ))) =
    (sliceConnectedCorrelator N L β O (i + j + 1) : ℂ) := by
  set Otilde : GaugeConfig N L → ℝ := fun U => O U - wilsonExpectation N L β O
  have hOtilde : IsZeroSliceSpatialObservable Otilde := hO.sub_const _
  have hrefl : ∀ U : GaugeConfig N L,
      Otilde (timeShiftConfig (((i + 1 : ℕ) : ZMod (L 0))) (linkReflectConfig U)) =
        Otilde (timeShiftConfig (-(i : ZMod (L 0))) U) := by
    intro U
    rw [hOtilde.timeShift_linkReflect_eq heven]
    congr 2
    push_cast
    abel_nf
  have hpt : (fun U : GaugeConfig N L =>
      ((Otilde (timeShiftConfig (((i + 1 : ℕ) : ZMod (L 0))) (linkReflectConfig U)) : ℝ) : ℂ) *
        ((Otilde (timeShiftConfig (((j + 1 : ℕ) : ZMod (L 0))) U) : ℝ) : ℂ)) =
      fun U => (((Otilde (timeShiftConfig (-(i : ZMod (L 0))) U) *
        Otilde (timeShiftConfig (((j + 1 : ℕ) : ZMod (L 0))) U) : ℝ)) : ℂ) := by
    funext U; rw [hrefl U]; push_cast; rfl
  change wilsonExpectationC N L β (fun U =>
    ((Otilde (timeShiftConfig (((i + 1 : ℕ) : ZMod (L 0))) (linkReflectConfig U)) : ℝ) : ℂ) *
      ((Otilde (timeShiftConfig (((j + 1 : ℕ) : ZMod (L 0))) U) : ℝ) : ℂ)) = _
  rw [hpt, wilsonExpectationC_ofReal]
  apply congrArg Complex.ofReal
  rw [← wilsonExpectation_timeShiftConfig β (i : ZMod (L 0))]
  unfold sliceConnectedCorrelator
  apply congrArg (wilsonExpectation N L β)
  funext U
  have h1 : timeShiftConfig (-(i : ZMod (L 0))) (timeShiftConfig (i : ZMod (L 0)) U) = U := by
    rw [timeShiftConfig_add, add_neg_cancel, timeShiftConfig_zero]
  have h2 : timeShiftConfig (((j + 1 : ℕ) : ZMod (L 0))) (timeShiftConfig (i : ZMod (L 0)) U) =
      timeShiftConfig (((i + j + 1 : ℕ) : ZMod (L 0))) U := by
    rw [timeShiftConfig_add]
    congr 2
    push_cast
    ring
  rw [h1, h2]

/-- **All-Order Sampled Shifted OS Hankel Matrix Positivity (`C_O(τ_i + τ_j + 1)`)**:
For every gauge-invariant continuous zero-slice spatial observable `O` on an even-time 4D torus
`L 0 = 2 * M` (`2 ≤ M`), ferromagnetic coupling `0 ≤ β`, order `K : ℕ`, time samples
`τ : Fin (K + 1) → ℕ` with `∀ j, τ j + 1 ≤ M`, and weights `c : Fin (K + 1) → ℂ`,
`0 ≤ (∑ i, ∑ j, star (c i) * c j * (sliceConnectedCorrelator N L β O (τ i + τ j + 1) : ℂ)).re`
and the imaginary part vanishes. -/
theorem sliceConnectedCorrelator_shiftedHankel_sampled_complex_nonneg {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) {K : ℕ} (τ : Fin (K + 1) → ℕ) (hτM : ∀ j, τ j + 1 ≤ M)
    (c : Fin (K + 1) → ℂ) :
    (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        star (c i) * c j * (sliceConnectedCorrelator N L β O (τ i + τ j + 1) : ℂ)).im = 0 ∧
      0 ≤ (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        star (c i) * c j * (sliceConnectedCorrelator N L β O (τ i + τ j + 1) : ℂ)).re := by
  let Otilde : GaugeConfig N L → ℝ := fun U => O U - wilsonExpectation N L β O
  have hOtilde : IsZeroSliceSpatialObservable Otilde := hO.sub_const _
  have hOtilde_cont : Continuous Otilde := hO_cont.sub continuous_const
  let F : GaugeConfig N L → ℂ := fun U =>
    ∑ j : Fin (K + 1), c j *
      ((Otilde (timeShiftConfig (((τ j + 1 : ℕ) : ZMod (L 0))) U) : ℝ) : ℂ)
  have hF_cont : Continuous F := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.mul
      (Complex.continuous_ofReal.comp (hOtilde_cont.comp (continuous_timeShiftConfig _)))
  have hF_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L),
      F (gaugeTransform g U) = F U := by
    intro g U
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [Otilde]
    rw [timeShiftConfig_gaugeTransform, hO_gauge]
  have hF_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsLinkPosHalf M e → U₁ e = U₂ e) → F U₁ = F U₂ := by
    intro U₁ U₂ heq
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hOtilde.shifted_succ_congr_linkPosHalf heven (hτM j) heq]
  have hRP := wilsonExpectationC_linkReflect_pos heven hM2 hβ hF_cont hF_gauge hF_supp
  have hexpand :
      wilsonExpectationC N L β (fun U => star (F (linkReflectConfig U)) * F U) =
        ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          star (c i) * c j * (sliceConnectedCorrelator N L β O (τ i + τ j + 1) : ℂ) := by
    have hpt : (fun U : GaugeConfig N L => star (F (linkReflectConfig U)) * F U) =
        fun U => ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          (star (c i) * c j) *
            (((Otilde (timeShiftConfig (((τ i + 1 : ℕ) : ZMod (L 0))) (linkReflectConfig U)) : ℝ) : ℂ) *
              ((Otilde (timeShiftConfig (((τ j + 1 : ℕ) : ZMod (L 0))) U) : ℝ) : ℂ)) := by
      funext U
      dsimp only [F]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      ring
    rw [hpt, wilsonExpectationC_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [wilsonExpectationC_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [wilsonExpectationC_const_mul,
          wilsonExpectationC_linkReflect_shifted_eq_correlator heven β hO (τ i) (τ j)]
      · intro j _
        exact continuous_const.mul
          ((Complex.continuous_ofReal.comp
              (hOtilde_cont.comp ((continuous_timeShiftConfig _).comp continuous_linkReflectConfig))).mul
            (Complex.continuous_ofReal.comp (hOtilde_cont.comp (continuous_timeShiftConfig _))))
    · intro i _
      refine continuous_finsetSum _ fun j _ => ?_
      exact continuous_const.mul
        ((Complex.continuous_ofReal.comp
            (hOtilde_cont.comp ((continuous_timeShiftConfig _).comp continuous_linkReflectConfig))).mul
          (Complex.continuous_ofReal.comp (hOtilde_cont.comp (continuous_timeShiftConfig _))))
  rwa [hexpand] at hRP

/-- Periodic wrap-around invariance `C_O(τ + L 0) = C_O(τ)` of connected slice correlators. -/
theorem sliceConnectedCorrelator_add_period {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) (O : GaugeConfig N L → ℝ) (τ : ℕ) :
    sliceConnectedCorrelator N L β O (τ + L 0) = sliceConnectedCorrelator N L β O τ := by
  unfold sliceConnectedCorrelator
  have hcast : (((τ + L 0 : ℕ) : ZMod (L 0))) = (τ : ZMod (L 0)) := by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [hcast]

/-- Time-reversal symmetry `C_O(2 * M - τ) = C_O(τ)` (`τ ≤ 2 * M`) on `L 0 = 2 * M`. -/
theorem sliceConnectedCorrelator_reflect_period {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (β : ℝ) {O : GaugeConfig N L → ℝ} (_hO : IsZeroSliceSpatialObservable O)
    {τ : ℕ} (hτ : τ ≤ 2 * M) :
    sliceConnectedCorrelator N L β O (2 * M - τ) = sliceConnectedCorrelator N L β O τ := by
  set Otilde : GaugeConfig N L → ℝ := fun U => O U - wilsonExpectation N L β O
  have hcast : (((2 * M - τ : ℕ) : ZMod (L 0))) = -(τ : ZMod (L 0)) := by
    have hsum : (((2 * M - τ : ℕ) : ZMod (L 0))) + (τ : ZMod (L 0)) = 0 := by
      have hnat : (((2 * M - τ + τ : ℕ) : ZMod (L 0))) = ((L 0 : ℕ) : ZMod (L 0)) :=
        congrArg Nat.cast (by omega)
      simpa [Nat.cast_add, ZMod.natCast_self] using hnat
    exact eq_neg_of_add_eq_zero_left hsum
  unfold sliceConnectedCorrelator
  change wilsonExpectation N L β
    (fun U => Otilde U * Otilde (timeShiftConfig (((2 * M - τ : ℕ) : ZMod (L 0))) U)) =
    wilsonExpectation N L β
      (fun U => Otilde U * Otilde (timeShiftConfig (τ : ZMod (L 0)) U))
  rw [hcast, ← wilsonExpectation_timeShiftConfig β (τ : ZMod (L 0))]
  apply congrArg (wilsonExpectation N L β)
  funext U
  have h1 : timeShiftConfig (-(τ : ZMod (L 0))) (timeShiftConfig (τ : ZMod (L 0)) U) = U := by
    rw [timeShiftConfig_add, add_neg_cancel, timeShiftConfig_zero]
  rw [h1, mul_comm]

/-- **All-Time Non-Negativity of 4D `SU(N)` Gauge-Invariant Connected Slice Correlators**:
`0 ≤ C_O(τ)` for every Euclidean time `τ : ℕ` whenever `0 ≤ β`, `L 0 = 2 * M` (`2 ≤ M`), and
`O` is a gauge-invariant continuous zero-slice spatial observable. -/
theorem sliceConnectedCorrelator_nonneg_all_times {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) (τ : ℕ) :
    0 ≤ sliceConnectedCorrelator N L β O τ := by
  have hhalf : ∀ r : ℕ, r ≤ M → 0 ≤ sliceConnectedCorrelator N L β O r := by
    intro r hr
    rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
    · exact (sliceConnectedCorrelator_even_nonneg heven β hO hO_cont (t := k) (by omega)).1
    · have hkM : k + 1 ≤ M := by omega
      have hsh := (sliceConnectedCorrelator_shiftedHankel_sampled_complex_nonneg
        heven hM2 hβ hO hO_gauge hO_cont (K := 0) (fun _ => k) (fun _ => hkM) (fun _ => 1)).2
      rw [Fin.sum_univ_one, Fin.sum_univ_one] at hsh
      simp only [star_one, one_mul, Complex.ofReal_re] at hsh
      rwa [show k + k + 1 = 2 * k + 1 by omega] at hsh
  have hfull : ∀ r : ℕ, r < 2 * M → 0 ≤ sliceConnectedCorrelator N L β O r := by
    intro r hr
    by_cases hrM : r ≤ M
    · exact hhalf r hrM
    · rw [← sliceConnectedCorrelator_reflect_period heven β hO (τ := r) (by omega)]
      exact hhalf (2 * M - r) (by omega)
  have hmod_eq : ∀ q : ℕ,
      sliceConnectedCorrelator N L β O (τ % (2 * M) + (2 * M) * q) =
        sliceConnectedCorrelator N L β O (τ % (2 * M)) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hstep : τ % (2 * M) + (2 * M) * (q + 1) =
          (τ % (2 * M) + (2 * M) * q) + L 0 := by
        rw [heven]; ring
      rw [hstep, sliceConnectedCorrelator_add_period, ih]
  have hdiv : τ = τ % (2 * M) + (2 * M) * (τ / (2 * M)) :=
    (Nat.mod_add_div τ (2 * M)).symm
  rw [hdiv, hmod_eq]
  exact hfull (τ % (2 * M)) (Nat.mod_lt τ (by omega))

private theorem real_quad2_cauchy_schwarz {a b c : ℝ}
    (ha : 0 ≤ a) (_hc : 0 ≤ c)
    (hquad : ∀ w₀ w₁ : ℝ, 0 ≤ w₀ ^ 2 * a + 2 * w₀ * w₁ * b + w₁ ^ 2 * c) :
    b ^ 2 ≤ a * c := by
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb0 : b = 0
    · simp [hb0]
    · have h3 := hquad (-(c + 1)) (2 * b)
      nlinarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h := hquad (-b) a
    have hrew : (-b) ^ 2 * a + 2 * (-b) * a * b + a ^ 2 * c = a * (a * c - b ^ 2) := by ring
    rw [hrew] at h
    nlinarith

/-- **Shifted Two-Point OS Hankel Cauchy–Schwarz Inequality**:
`C_O(a + b + 1)² ≤ C_O(2a + 1) * C_O(2b + 1)` for all `a + 1 ≤ M, b + 1 ≤ M` (`0 ≤ β`, `2 ≤ M`). -/
theorem sliceConnectedCorrelator_shiftedHankel_cauchy_schwarz {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) {a b : ℕ} (ha : a + 1 ≤ M) (hb : b + 1 ≤ M) :
    (sliceConnectedCorrelator N L β O (a + b + 1)) ^ 2 ≤
      sliceConnectedCorrelator N L β O (2 * a + 1) *
        sliceConnectedCorrelator N L β O (2 * b + 1) := by
  refine real_quad2_cauchy_schwarz
    (sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ hO hO_gauge hO_cont (2 * a + 1))
    (sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ hO hO_gauge hO_cont (2 * b + 1))
    fun w₀ w₁ => ?_
  let τ : Fin 2 → ℕ := ![a, b]
  let c : Fin 2 → ℂ := ![(w₀ : ℂ), (w₁ : ℂ)]
  have hτM : ∀ j : Fin 2, τ j + 1 ≤ M := by
    intro j; fin_cases j <;> simpa [τ]
  have hsh := (sliceConnectedCorrelator_shiftedHankel_sampled_complex_nonneg
    heven hM2 hβ hO hO_gauge hO_cont τ hτM c).2
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hsh
  simp only [τ, c, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.star_def, Complex.conj_ofReal] at hsh
  have hrew :
      (((w₀ : ℂ) * (w₀ : ℂ) * (sliceConnectedCorrelator N L β O (a + a + 1) : ℂ) +
        (w₀ : ℂ) * (w₁ : ℂ) * (sliceConnectedCorrelator N L β O (a + b + 1) : ℂ)) +
       ((w₁ : ℂ) * (w₀ : ℂ) * (sliceConnectedCorrelator N L β O (b + a + 1) : ℂ) +
        (w₁ : ℂ) * (w₁ : ℂ) * (sliceConnectedCorrelator N L β O (b + b + 1) : ℂ))).re =
      w₀ ^ 2 * sliceConnectedCorrelator N L β O (2 * a + 1) +
        2 * w₀ * w₁ * sliceConnectedCorrelator N L β O (a + b + 1) +
        w₁ ^ 2 * sliceConnectedCorrelator N L β O (2 * b + 1) := by
    rw [show a + a + 1 = 2 * a + 1 by omega,
      show b + a + 1 = a + b + 1 by omega,
      show b + b + 1 = 2 * b + 1 by omega]
    norm_cast
    ring
  linarith

/-- **Full Unit-Step Three-Point OS Log-Convexity of 4D `SU(N)` Connected Slice Correlators**:
`C_O(τ)² ≤ C_O(τ - 1) * C_O(τ + 1)` across every integer time `1 ≤ τ ≤ M`
(`0 ≤ β`, `L 0 = 2 * M`, `2 ≤ M`). -/
theorem sliceConnectedCorrelator_unit_logConvex {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτM : τ ≤ M) :
    (sliceConnectedCorrelator N L β O τ) ^ 2 ≤
      sliceConnectedCorrelator N L β O (τ - 1) *
        sliceConnectedCorrelator N L β O (τ + 1) := by
  rcases Nat.even_or_odd' τ with ⟨k, rfl | rfl⟩
  · have hcs := sliceConnectedCorrelator_shiftedHankel_cauchy_schwarz
      heven hM2 hβ hO hO_gauge hO_cont (a := k - 1) (b := k) (by omega) (by omega)
    rwa [show (k - 1) + k + 1 = 2 * k by omega,
      show 2 * (k - 1) + 1 = 2 * k - 1 by omega] at hcs
  · have hcs := sliceConnectedCorrelator_hankel_cauchy_schwarz
      heven β hO hO_cont (a := k) (b := k + 1) (by omega) (by omega)
    rwa [show k + (k + 1) = 2 * k + 1 by omega,
      show 2 * k = (2 * k + 1) - 1 by omega,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega] at hcs

/-- **Full Unit-Step Monotonicity of 4D `SU(N)` Connected Slice Correlators Across the Half-Torus**:
`C_O(τ₂) ≤ C_O(τ₁)` for all `τ₁ ≤ τ₂ ≤ M` (`0 ≤ β`, `L 0 = 2 * M`, `2 ≤ M`). -/
theorem sliceConnectedCorrelator_unit_antitone {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) :
    ∀ {τ₁ τ₂ : ℕ}, τ₁ ≤ τ₂ → τ₂ ≤ M →
      sliceConnectedCorrelator N L β O τ₂ ≤ sliceConnectedCorrelator N L β O τ₁ := by
  let C : ℕ → ℝ := sliceConnectedCorrelator N L β O
  have hC_nn : ∀ t : ℕ, 0 ≤ C t :=
    sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ hO hO_gauge hO_cont
  have hbase_M : C M ≤ C (M - 1) := by
    have hlc := sliceConnectedCorrelator_unit_logConvex heven hM2 hβ hO hO_gauge hO_cont
      (τ := M) (by omega) le_rfl
    have hsym : C (M + 1) = C (M - 1) := by
      have hr := sliceConnectedCorrelator_reflect_period heven β hO (τ := M + 1) (by omega)
      rw [show 2 * M - (M + 1) = M - 1 by omega] at hr
      exact hr.symm
    change (C M) ^ 2 ≤ C (M - 1) * C (M + 1) at hlc
    rw [hsym, ← sq] at hlc
    nlinarith [hC_nn M, hC_nn (M - 1)]
  have hstep_down : ∀ d : ℕ, d < M → C (M - d) ≤ C (M - d - 1) := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using hbase_M
    | succ d ih =>
      intro hd
      have hprev : C (M - d) ≤ C (M - d - 1) := ih (by omega)
      have hidx : M - (d + 1) = M - d - 1 := by omega
      rw [hidx]
      have hlc := sliceConnectedCorrelator_unit_logConvex heven hM2 hβ hO hO_gauge hO_cont
        (τ := M - d - 1) (by omega) (by omega)
      change (C (M - d - 1)) ^ 2 ≤ C (M - d - 1 - 1) * C (M - d - 1 + 1) at hlc
      rw [show M - d - 1 + 1 = M - d by omega] at hlc
      by_cases h0 : C (M - d - 1) = 0
      · rw [h0]; exact hC_nn _
      · have hpos : 0 < C (M - d - 1) := lt_of_le_of_ne (hC_nn _) (Ne.symm h0)
        have hmul : C (M - d - 1) * C (M - d - 1) ≤ C (M - d - 1 - 1) * C (M - d - 1) := by
          rw [← sq]
          exact le_trans hlc (mul_le_mul_of_nonneg_left hprev (hC_nn _))
        exact (mul_le_mul_iff_left₀ hpos).mp hmul
  have hunit : ∀ t : ℕ, t + 1 ≤ M → C (t + 1) ≤ C t := by
    intro t ht
    have h := hstep_down (M - (t + 1)) (by omega)
    rwa [show M - (M - (t + 1)) = t + 1 by omega,
      show t + 1 - 1 = t by omega] at h
  intro τ₁ τ₂ h12 h2M
  induction h12 with
  | refl => exact le_rfl
  | @step b h1b ih =>
    exact le_trans (hunit b h2M) (ih (by omega))

/-- Coincidence identity `C_O(0) = Var_{N, L, β}(O)`. -/
theorem sliceConnectedCorrelator_zero_eq_wilsonVariance {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) (O : GaugeConfig N L → ℝ) :
    sliceConnectedCorrelator N L β O 0 = wilsonVariance N L β O := by
  unfold sliceConnectedCorrelator wilsonVariance
  apply congrArg (wilsonExpectation N L β)
  funext U
  rw [Nat.cast_zero, timeShiftConfig_zero, sq]

private theorem logConvex_first_step_mul_le {C : ℕ → ℝ} {M : ℕ}
    (hnn : ∀ t, 0 ≤ C t)
    (hlc : ∀ τ, 1 ≤ τ → τ ≤ M → (C τ) ^ 2 ≤ C (τ - 1) * C (τ + 1)) :
    ∀ k : ℕ, 1 ≤ k → k + 1 ≤ M → C 1 * C k ≤ C 0 * C (k + 1) := by
  intro k hk1
  induction k with
  | zero => omega
  | succ n ih =>
    intro hnM
    by_cases hn0 : n = 0
    · subst hn0
      have h1 := hlc 1 le_rfl (by omega)
      simpa [sq] using h1
    · have hn1 : 1 ≤ n := by omega
      have hprev : C 1 * C n ≤ C 0 * C (n + 1) := ih hn1 (by omega)
      by_cases hc_zero : C (n + 1) = 0
      · rw [hc_zero, mul_zero]
        exact mul_nonneg (hnn 0) (hnn (n + 2))
      · have hc_pos : 0 < C (n + 1) := lt_of_le_of_ne (hnn (n + 1)) (Ne.symm hc_zero)
        have hlc_n1 := hlc (n + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hlc_n1
        have hCn_pos : 0 < C n := by
          by_contra hnot
          have hCn0 : C n = 0 := le_antisymm (le_of_not_gt hnot) (hnn n)
          rw [hCn0, zero_mul] at hlc_n1
          nlinarith [sq_pos_of_pos hc_pos]
        have hmul : C n * (C 1 * C (n + 1)) ≤ C n * (C 0 * C (n + 2)) := by
          calc
            C n * (C 1 * C (n + 1)) = (C 1 * C n) * C (n + 1) := by ring
            _ ≤ (C 0 * C (n + 1)) * C (n + 1) :=
                  mul_le_mul_of_nonneg_right hprev (le_of_lt hc_pos)
            _ = C 0 * (C (n + 1)) ^ 2 := by ring
            _ ≤ C 0 * (C n * C (n + 2)) :=
                  mul_le_mul_of_nonneg_left hlc_n1 (hnn 0)
            _ = C n * (C 0 * C (n + 2)) := by ring
        exact (mul_le_mul_iff_right₀ hCn_pos).mp hmul

/-- **Exact Division-Free Finite-Torus Zero-Slice Spectral Chord Inequality**:
On every even-time 4D `SU(N)` periodic torus `L 0 = 2 * M` (`2 ≤ M`) with `0 ≤ β`, every
continuous gauge-invariant zero-slice spatial observable `O` satisfies
`C_O(1)^m ≤ C_O(0)^{m - 1} * C_O(m)` for all `1 ≤ m ≤ M`. -/
theorem sliceConnectedCorrelator_pow_le_zero_pow_mul {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) {m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    (sliceConnectedCorrelator N L β O 1) ^ m ≤
      (sliceConnectedCorrelator N L β O 0) ^ (m - 1) *
        sliceConnectedCorrelator N L β O m := by
  let C : ℕ → ℝ := sliceConnectedCorrelator N L β O
  have hnn : ∀ t, 0 ≤ C t :=
    sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ hO hO_gauge hO_cont
  have hlc : ∀ τ, 1 ≤ τ → τ ≤ M → (C τ) ^ 2 ≤ C (τ - 1) * C (τ + 1) := fun τ h1 h2 =>
    sliceConnectedCorrelator_unit_logConvex heven hM2 hβ hO hO_gauge hO_cont h1 h2
  have hratio := logConvex_first_step_mul_le hnn hlc
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hk1 : 1 ≤ k := by omega
      have hprev : C 1 ^ k ≤ C 0 ^ (k - 1) * C k := ih hk1 (by omega)
      have hstep : C 1 * C k ≤ C 0 * C (k + 1) := hratio k hk1 hmM
      have hpow : C 0 ^ (k - 1) * C 0 = C 0 ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel hk1]
      calc
        C 1 ^ (k + 1) = C 1 ^ k * C 1 := pow_succ (C 1) k
        _ ≤ (C 0 ^ (k - 1) * C k) * C 1 :=
              mul_le_mul_of_nonneg_right hprev (hnn 1)
        _ = C 0 ^ (k - 1) * (C 1 * C k) := by ring
        _ ≤ C 0 ^ (k - 1) * (C 0 * C (k + 1)) :=
              mul_le_mul_of_nonneg_left hstep (pow_nonneg (hnn 0) (k - 1))
        _ = (C 0 ^ (k - 1) * C 0) * C (k + 1) := by ring
        _ = C 0 ^ k * C (k + 1) := by rw [hpow]

/-- **Lag-1-Deficit Lower Bound on Positive-Lag `osCorrelator` of Zero-Slice Observables**:
If `0 < v₀ ≤ Var_{N, L, β}(O)` and the 1-step deficit satisfies
`Var_{N, L, β}(O) - osCorrelator N L β O 1 ≤ δ₁` with `0 ≤ δ₁ ≤ v₀`, then for every `1 ≤ m ≤ M`
(`0 ≤ β`, `L 0 = 2 * M`, `2 ≤ M`),
`v₀ * (1 - δ₁ / v₀) ^ m ≤ osCorrelator N L β O m`. -/
theorem osCorrelator_zeroSlice_ge_of_lagOneDeficit {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) {v₀ δ₁ : ℝ} (hv₀ : 0 < v₀)
    (hvar_lb : v₀ ≤ wilsonVariance N L β O)
    (hδ_nn : 0 ≤ δ₁) (hδ_le : δ₁ ≤ v₀)
    (hdef : wilsonVariance N L β O - osCorrelator N L β O 1 ≤ δ₁)
    {m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    v₀ * (1 - δ₁ / v₀) ^ m ≤ osCorrelator N L β O m := by
  rw [osCorrelator_eq_sliceConnectedCorrelator heven β hO hO_cont m]
  rw [osCorrelator_eq_sliceConnectedCorrelator heven β hO hO_cont 1] at hdef
  set V := wilsonVariance N L β O
  have hV_pos : 0 < V := lt_of_lt_of_le hv₀ hvar_lb
  have hC0 : sliceConnectedCorrelator N L β O 0 = V :=
    sliceConnectedCorrelator_zero_eq_wilsonVariance β O
  have hdiv_le : δ₁ / V ≤ δ₁ / v₀ :=
    div_le_div_of_nonneg_left hδ_nn hv₀ hvar_lb
  have hbase_nn : 0 ≤ 1 - δ₁ / v₀ := by
    have : δ₁ / v₀ ≤ 1 := (div_le_one hv₀).mpr hδ_le
    linarith
  have hC1_lb : V * (1 - δ₁ / v₀) ≤ sliceConnectedCorrelator N L β O 1 := by
    have h1 : V * (1 - δ₁ / V) = V - δ₁ := by
      field_simp [ne_of_gt hV_pos]
    calc
      V * (1 - δ₁ / v₀) ≤ V * (1 - δ₁ / V) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hV_pos)
      _ = V - δ₁ := h1
      _ ≤ sliceConnectedCorrelator N L β O 1 := by linarith
  have hchord := sliceConnectedCorrelator_pow_le_zero_pow_mul
    heven hM2 hβ hO hO_gauge hO_cont hm1 hmM
  rw [hC0] at hchord
  have hpow_le : (V * (1 - δ₁ / v₀)) ^ m ≤ V ^ (m - 1) * sliceConnectedCorrelator N L β O m :=
    le_trans (pow_le_pow_left₀ (mul_nonneg (le_of_lt hV_pos) hbase_nn) hC1_lb m) hchord
  have hsplit : (V * (1 - δ₁ / v₀)) ^ m = V ^ (m - 1) * (V * (1 - δ₁ / v₀) ^ m) := by
    rw [mul_pow]
    have hVp : V ^ m = V ^ (m - 1) * V := by
      rw [← pow_succ, Nat.sub_add_cancel hm1]
    rw [hVp]; ring
  rw [hsplit] at hpow_le
  have hV_pow_pos : 0 < V ^ (m - 1) := pow_pos hV_pos (m - 1)
  have hVm_le : V * (1 - δ₁ / v₀) ^ m ≤ sliceConnectedCorrelator N L β O m :=
    (mul_le_mul_iff_right₀ hV_pow_pos).mp hpow_le
  exact le_trans (mul_le_mul_of_nonneg_right hvar_lb (pow_nonneg hbase_nn m)) hVm_le

private theorem exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1 : 1 + 2 * u ≤ Real.exp (2 * u) := by
    have h := Real.add_one_le_exp (2 * u)
    linarith
  have hexp_pos : 0 < Real.exp (-2 * u) := Real.exp_pos (-2 * u)
  have hprod_le : Real.exp (-2 * u) * (1 + 2 * u) ≤ 1 := by
    calc
      Real.exp (-2 * u) * (1 + 2 * u) ≤ Real.exp (-2 * u) * Real.exp (2 * u) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hexp_pos)
      _ = Real.exp (-2 * u + 2 * u) := (Real.exp_add (-2 * u) (2 * u)).symm
      _ = 1 := by simp
  have hpoly : 1 ≤ (1 + 2 * u) * (1 - u) := by nlinarith
  have h1u_nn : 0 ≤ 1 - u := by linarith
  calc
    Real.exp (-2 * u) = Real.exp (-2 * u) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-2 * u) * ((1 + 2 * u) * (1 - u)) :=
          mul_le_mul_of_nonneg_left hpoly (le_of_lt hexp_pos)
    _ = (Real.exp (-2 * u) * (1 + 2 * u)) * (1 - u) := by ring
    _ ≤ 1 * (1 - u) := mul_le_mul_of_nonneg_right hprod_le h1u_nn
    _ = 1 - u := one_mul _

/-- **End-to-End Two-Scale Continuum OS Mass-Gap Bridge from Zero-Slice Lag-1 Deficit
(`(J)_{d_blk}` + `O(1 / m)` Zero-Slice Regularity)**:
Reduces the macroscopic positive-lag `(U)_δ` non-collapse condition in
`exists_continuum_osQuotient_twoSidedMassGap_of_overlappingDetectability_and_unitVarWitness`
directly to a single-step zero-slice regularity estimate
`wilsonVariance N (Lseq k) (βseq k) (Wseq k) - osCorrelator N (Lseq k) (βseq k) (Wseq k) 1 ≤ B / mseq k`
together with `0 < v₀ ≤ wilsonVariance N (Lseq k) (βseq k) (Wseq k) ≤ 1`, producing the explicit
positive continuum correlation floor `c₀ = v₀ * exp(-2 B / v₀) > 0`. -/
theorem exists_continuum_osQuotient_twoSidedMassGap_of_overlappingDetectability_and_lagOneDeficit
    {N : ℕ} (hN : 1 ≤ N) {Λ_L δ d_blk γ v₀ B : ℝ} {Δ : ℕ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hΔ : 1 ≤ Δ) (hγ : 0 < γ) (hv₀_pos : 0 < v₀) (hv₀_le1 : v₀ ≤ 1) (hB_nn : 0 ≤ B)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (hmacro_detect : ∃ D_phys D_time : ℝ, 0 < D_phys ∧ 0 < D_time ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasCenteredGaugeInvariantSlabCovarianceDecay N L' M'
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k)
          (1 / Real.sqrt (1 + γ / ((Δ : ℝ) ^ 2))))
    (Wseq : ∀ k, GaugeConfig N (Lseq k) → ℝ)
    (hW_zero : ∀ k, IsZeroSliceSpatialObservable (Wseq k))
    (hW_cont : ∀ k, Continuous (Wseq k))
    (hW_gauge : ∀ k (g : Site4D (Lseq k) → SUN N) (U : GaugeConfig N (Lseq k)),
      Wseq k (gaugeTransform g U) = Wseq k U)
    (hvar_lb : ∀ᶠ k in atTop, v₀ ≤ wilsonVariance N (Lseq k) (βseq k) (Wseq k))
    (hvar_ub : ∀ᶠ k in atTop, wilsonVariance N (Lseq k) (βseq k) (Wseq k) ≤ 1)
    (hdef : ∀ᶠ k in atTop,
      wilsonVariance N (Lseq k) (βseq k) (Wseq k) -
        osCorrelator N (Lseq k) (βseq k) (Wseq k) 1 ≤ B / (mseq k : ℝ)) :
    let q₀ : ℝ := 1 / Real.sqrt (1 + γ / ((Δ : ℝ) ^ 2))
    let c₀ : ℝ := v₀ * Real.exp (-2 * B / v₀)
    ∃ (φ : ℕ → ℕ) (Γ : Unit → Unit → ℕ → ℝ)
      (hΓ : IsJointMultiChannelOSGramFamily Γ)
      (hbd : ∀ α' γ' : Unit, ∃ B_bd : ℝ, ∀ n : ℕ, |Γ α' γ' n| ≤ B_bd),
      StrictMono φ ∧
      0 < (-Real.log q₀) / d_blk ∧
      (∀ (α' γ' : Unit) (n : ℕ),
        Tendsto
          (fun j =>
            osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
              (Wseq (φ j)) (Wseq (φ j)) (n * mseq (φ j)))
          atTop (nhds (Γ α' γ' n))) ∧
      c₀ ^ 2 ≤ Γ () () 0 ∧
      Γ () () 0 ≤ 1 ∧
      c₀ ≤ Γ () () 1 ∧
      osChannelClass hΓ () ≠ 0 ∧
      Γ () () 0 * Real.exp (-((-Real.log c₀) / δ) * δ) ≤ Γ () () 1 ∧
      (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
          osQuotientNormSq hΓ Ψ *
            Real.exp (-2 * ((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) := by
  let c₀ : ℝ := v₀ * Real.exp (-2 * B / v₀)
  have hc₀_pos : 0 < c₀ := mul_pos hv₀_pos (Real.exp_pos _)
  have hc₀_le1 : c₀ ≤ 1 := by
    have hexp_le1 : Real.exp (-2 * B / v₀) ≤ 1 := by
      rw [← Real.exp_zero]
      refine Real.exp_le_exp.mpr ?_
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hv₀_pos)
    nlinarith [Real.exp_pos (-2 * B / v₀)]
  have ha_zero : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN hΛ).comp hβ_top
  have hβ_pos1 : ∀ᶠ k in atTop, (1 : ℝ) ≤ βseq k :=
    hβ_top.eventually ( eventually_ge_atTop 1 )
  have hm_top : ∀ R_thr : ℝ, ∀ᶠ k in atTop, R_thr ≤ (mseq k : ℝ) := by
    intro R_thr
    let R1 : ℝ := max R_thr 1
    have hR1_pos : 0 < R1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have ha_small : ∀ᶠ k in atTop,
        twoLoopLatticeSpacing N Λ_L (βseq k) < (δ / 2) / R1 :=
      ha_zero.eventually (gt_mem_nhds (div_pos (half_pos hδ) hR1_pos))
    have hm_half : ∀ᶠ k in atTop,
        δ / 2 < (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) :=
      hmesh.eventually (lt_mem_nhds (half_lt_self hδ))
    filter_upwards [hβ_pos1, ha_small, hm_half] with k hβ1 ha_lt hm_gt
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ (lt_of_lt_of_le zero_lt_one hβ1)
    have hmul : R1 * twoLoopLatticeSpacing N Λ_L (βseq k) <
        (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
      have h1 : R1 * twoLoopLatticeSpacing N Λ_L (βseq k) < δ / 2 := by
        have := (lt_div_iff₀ hR1_pos).mp ha_lt
        linarith
      exact lt_trans h1 hm_gt
    have hR1_lt : R1 < (mseq k : ℝ) := (mul_lt_mul_iff_left₀ ha_pos).mp hmul
    exact le_trans (le_max_left R_thr 1) (le_of_lt hR1_lt)
  have hm_le_M : ∀ᶠ k in atTop, 2 ≤ Mseq k ∧ 1 ≤ mseq k ∧ mseq k ≤ Mseq k := by
    have hm1_ev : ∀ᶠ k in atTop, (1 : ℝ) ≤ (mseq k : ℝ) := hm_top 1
    have hm_ub : ∀ᶠ k in atTop,
        (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) < δ + 1 :=
      hmesh.eventually (gt_mem_nhds (by linarith))
    have hL0_lb : ∀ᶠ k in atTop,
        2 * (δ + 1) + 4 < (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) :=
      (hphys_vol 0).eventually (eventually_gt_atTop (2 * (δ + 1) + 4))
    have ha_lt1 : ∀ᶠ k in atTop, twoLoopLatticeSpacing N Λ_L (βseq k) < 1 :=
      ha_zero.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hβ_pos1, hm1_ev, hm_ub, hL0_lb, ha_lt1] with k hβ1 hm1 hm_u hL0 ha1
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ (lt_of_lt_of_le zero_lt_one hβ1)
    have hL0_eq : (Lseq k 0 : ℝ) = 2 * (Mseq k : ℝ) := by
      rw [heven k]; push_cast; ring
    rw [hL0_eq] at hL0
    have hM_mul : 2 * twoLoopLatticeSpacing N Λ_L (βseq k) <
        (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by nlinarith
    have hM2_real : (2 : ℝ) < (Mseq k : ℝ) := (mul_lt_mul_iff_left₀ ha_pos).mp hM_mul
    have hmM_mul : (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) <
        (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by nlinarith
    have hmM_real : (mseq k : ℝ) < (Mseq k : ℝ) := (mul_lt_mul_iff_left₀ ha_pos).mp hmM_mul
    refine ⟨?_, ?_, ?_⟩
    · exact_mod_cast (le_of_lt hM2_real)
    · exact_mod_cast hm1
    · exact_mod_cast (le_of_lt hmM_real)
  have hU_ev : ∀ᶠ k in atTop,
      c₀ ≤ osCorrelator N (Lseq k) (βseq k) (Wseq k) (mseq k) := by
    filter_upwards [hβ_pos1, hm_le_M, hm_top (2 * B / v₀), hvar_lb, hdef] with
      k hβ1 ⟨hM2, hm1, hmM⟩ hm_B hvlb hdef_k
    have hβ_nn : 0 ≤ βseq k := by linarith
    have hm_pos : (0 : ℝ) < (mseq k : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm1)
    let δ₁ : ℝ := B / (mseq k : ℝ)
    have hδ_nn : 0 ≤ δ₁ := div_nonneg hB_nn (le_of_lt hm_pos)
    have hu_half : δ₁ / v₀ ≤ 1 / 2 := by
      dsimp only [δ₁]
      rw [div_div]
      have hmul_le : 2 * B ≤ v₀ * (mseq k : ℝ) := by
        have := (div_le_iff₀ hv₀_pos).mp hm_B
        linarith
      rw [div_le_iff₀ (mul_pos hm_pos hv₀_pos)]
      linarith
    have hδ_le_v₀ : δ₁ ≤ v₀ := by
      have := (div_le_iff₀ hv₀_pos).mp (le_trans hu_half (by norm_num : (1 : ℝ) / 2 ≤ 1))
      linarith
    have hstep_lb := osCorrelator_zeroSlice_ge_of_lagOneDeficit
      (heven k) hM2 hβ_nn (hW_zero k) (hW_gauge k) (hW_cont k) hv₀_pos hvlb
      hδ_nn hδ_le_v₀ hdef_k hm1 hmM
    have hexp_step : Real.exp (-2 * (δ₁ / v₀)) ≤ 1 - δ₁ / v₀ :=
      exp_neg_two_mul_le_one_sub (div_nonneg hδ_nn (le_of_lt hv₀_pos)) hu_half
    have hexp_pow : Real.exp (-2 * B / v₀) ≤ (1 - δ₁ / v₀) ^ (mseq k) := by
      have h1 : (Real.exp (-2 * (δ₁ / v₀))) ^ (mseq k) ≤ (1 - δ₁ / v₀) ^ (mseq k) :=
        pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexp_step (mseq k)
      have h2 : (Real.exp (-2 * (δ₁ / v₀))) ^ (mseq k) = Real.exp (-2 * B / v₀) := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp only [δ₁]
        field_simp [ne_of_gt hm_pos, ne_of_gt hv₀_pos]
      rwa [h2] at h1
    exact le_trans (mul_le_mul_of_nonneg_left hexp_pow (le_of_lt hv₀_pos)) hstep_lb
  have hF_win : ∀ (k : ℕ) (_ : Unit),
      IsMultiTimePosWindowObservable (2 * mseq k) (Wseq k) := fun k _ =>
    (isMultiTimePosWindowObservable_of_zeroSlice (hW_zero k) (hW_cont k) (hW_gauge k)).mono
      (Nat.zero_le _)
  have hvar_unit : ∀ᶠ k in atTop, ∀ _ : Unit,
      wilsonVariance N (Lseq k) (βseq k) (Wseq k) ≤ 1 := by
    filter_upwards [hvar_ub] with k hk _
    exact hk
  exact exists_continuum_osQuotient_twoSidedMassGap_of_overlappingDetectability_and_unitVarWitness
    hN hΛ hδ hd hΔ hγ hc₀_pos hc₀_le1 () Lseq Mseq heven βseq hβ_top hphys_vol mseq hmesh
    hmacro_detect (fun k _ => Wseq k) hF_win hvar_unit hU_ev

/-! ## Section 2: Same-Circle Reflection Peeling & Multi-Cut Contraction-Product Extraction -/

private theorem wilsonExpectation_mono_cont {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ U, f U ≤ g U) :
    wilsonExpectation N L β f ≤ wilsonExpectation N L β g := by
  unfold wilsonExpectation
  have hZ : 0 ≤ partitionFunction N L β := le_of_lt (partitionFunction_pos N L β)
  refine div_le_div_of_nonneg_right ?_ hZ
  have hfi : Integrable (fun U => f U * boltzmannWeight β U) (configHaar N L) :=
    (hf.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgi : Integrable (fun U => g U * boltzmannWeight β U) (configHaar N L) :=
    (hg.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine integral_mono hfi hgi fun U => ?_
  exact mul_le_mul_of_nonneg_right (hfg U) (le_of_lt (Real.exp_pos _))

private theorem wilsonExpectation_finsetSum_real {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {ι : Type*} (s : Finset ι) (f : ι → GaugeConfig N L → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    wilsonExpectation N L β (fun U => ∑ i ∈ s, f i U) =
      ∑ i ∈ s, wilsonExpectation N L β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using wilsonExpectation_const (N := N) (L := L) β 0
  | @insert a s ha ih =>
    have hpt : (fun U => ∑ i ∈ insert a s, f i U) =
        fun U => f a U + ∑ i ∈ s, f i U := by
      funext U; exact Finset.sum_insert ha
    rw [hpt, wilsonExpectation_add β (hf a (Finset.mem_insert_self a s))
        (continuous_finsetSum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- **Single-Cut Same-Circle Reflection Peeling Inequality**:
On any even-time 4D `SU(N)` periodic torus `L 0 = 2 * M` and arbitrary real coupling `β ∈ ℝ`,
let `a₀ : ι → GaugeConfig N L → ℝ` be continuous zero-slice spatial observables placed at slice
`u₀ : ZMod (L 0)` (`fun U => a₀ α (timeShiftConfig u₀ U)`), and let
`B : ι → GaugeConfig N L → ℝ` be continuous observables supported on the opposite closed half-circle
`[u₀ + r, u₀ + M + r]` (`r ≤ M`, formalized by `IsClosedPosHalfLink M` support after shifting by
`-(u₀ + r)`). Then
`(∑ α, Cov_{N, L, β}(a₀ α ∘ timeShiftConfig u₀, B α))² ≤
  (∑ α, C_{a₀ α}(2 * r)) * (∑ α, Var_{N, L, β}(B α))`. -/
theorem wilsonCovariance_zeroSlice_halfCircle_sq_le {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (β : ℝ)
    (u₀ : ZMod (L 0)) {r : ℕ} (hr : r ≤ M)
    {ι : Type*} [Fintype ι]
    (a₀ B : ι → GaugeConfig N L → ℝ)
    (ha₀ : ∀ α, IsZeroSliceSpatialObservable (a₀ α))
    (ha₀_cont : ∀ α, Continuous (a₀ α))
    (hB_cont : ∀ α, Continuous (B α))
    (hB_supp : ∀ α (U₁ U₂ : GaugeConfig N L),
      (∀ e : Link4D L, IsClosedPosHalfLink M e → U₁ e = U₂ e) →
        B α (timeShiftConfig (-(u₀ + (r : ZMod (L 0)))) U₁) =
          B α (timeShiftConfig (-(u₀ + (r : ZMod (L 0)))) U₂)) :
    (∑ α : ι, wilsonCovariance N L β
        (fun U => a₀ α (timeShiftConfig u₀ U)) (B α)) ^ 2 ≤
      (∑ α : ι, sliceConnectedCorrelator N L β (a₀ α) (2 * r)) *
        (∑ α : ι, wilsonVariance N L β (B α)) := by
  let μa : ι → ℝ := fun α => wilsonExpectation N L β (a₀ α)
  let μB : ι → ℝ := fun α => wilsonExpectation N L β (B α)
  let atilde : ι → GaugeConfig N L → ℝ := fun α U => a₀ α U - μa α
  let Btilde : ι → GaugeConfig N L → ℝ := fun α U => B α U - μB α
  let F : ι → GaugeConfig N L → ℂ := fun α U =>
    ((atilde α (timeShiftConfig (r : ZMod (L 0)) U) : ℝ) : ℂ)
  let G : ι → GaugeConfig N L → ℂ := fun α U =>
    ((Btilde α (timeShiftConfig (-(u₀ + (r : ZMod (L 0)))) U) : ℝ) : ℂ)
  have hat_zero : ∀ α, IsZeroSliceSpatialObservable (atilde α) :=
    fun α => (ha₀ α).sub_const _
  have hat_cont : ∀ α, Continuous (atilde α) :=
    fun α => (ha₀_cont α).sub continuous_const
  have hBt_cont : ∀ α, Continuous (Btilde α) :=
    fun α => (hB_cont α).sub continuous_const
  have hF_cont : ∀ α, Continuous (F α) := fun α =>
    Complex.continuous_ofReal.comp ((hat_cont α).comp (continuous_timeShiftConfig _))
  have hG_cont : ∀ α, Continuous (G α) := fun α =>
    Complex.continuous_ofReal.comp ((hBt_cont α).comp (continuous_timeShiftConfig _))
  have hF_supp : ∀ α U₁ U₂,
      (∀ e, IsClosedPosHalfLink M e → U₁ e = U₂ e) → F α U₁ = F α U₂ := by
    intro α U₁ U₂ heq
    dsimp only [F]
    rw [(hat_zero α).shifted_congr_closedPosHalf heven hr heq]
  have hG_supp : ∀ α U₁ U₂,
      (∀ e, IsClosedPosHalfLink M e → U₁ e = U₂ e) → G α U₁ = G α U₂ := by
    intro α U₁ U₂ heq
    dsimp only [G, Btilde]
    rw [hB_supp α U₁ U₂ heq]
  have hcs := wilsonExpectationC_siteReflect_cauchy_schwarz
    heven β F G hF_cont hG_cont hF_supp hG_supp
  have hF_refl : ∀ α U,
      atilde α (timeShiftConfig (r : ZMod (L 0)) (siteReflectConfig U)) =
        atilde α (timeShiftConfig (-(r : ZMod (L 0))) U) := by
    intro α U
    have hcomm := siteReflectConfig_timeShiftConfig (N := N) (L := L) (-(r : ZMod (L 0))) U
    rw [neg_neg] at hcomm
    rw [← hcomm, (hat_zero α).siteReflectConfig_eq heven]
  have hcross : ∀ α,
      wilsonExpectationC N L β (fun U => star (F α (siteReflectConfig U)) * G α U) =
        (wilsonCovariance N L β (fun U => a₀ α (timeShiftConfig u₀ U)) (B α) : ℂ) := by
    intro α
    have hpt : (fun U : GaugeConfig N L => star (F α (siteReflectConfig U)) * G α U) =
        fun U => (((atilde α (timeShiftConfig (-(r : ZMod (L 0))) U) *
          Btilde α (timeShiftConfig (-(u₀ + (r : ZMod (L 0)))) U) : ℝ)) : ℂ) := by
      funext U
      dsimp only [F, G]
      rw [hF_refl α U, Complex.star_def, Complex.conj_ofReal]
      push_cast; rfl
    rw [hpt, wilsonExpectationC_ofReal]
    apply congrArg Complex.ofReal
    have hμa_shift :
        wilsonExpectation N L β (fun U => a₀ α (timeShiftConfig u₀ U)) = μa α :=
      wilsonExpectation_timeShiftConfig β u₀ (a₀ α)
    unfold wilsonCovariance
    rw [hμa_shift, ← wilsonExpectation_timeShiftConfig β (-(u₀ + (r : ZMod (L 0))))
      (fun V => (a₀ α (timeShiftConfig u₀ V) - μa α) * (B α V - μB α))]
    apply congrArg (wilsonExpectation N L β)
    funext U
    dsimp only [atilde, Btilde]
    have hshift :
        timeShiftConfig u₀ (timeShiftConfig (-(u₀ + (r : ZMod (L 0)))) U) =
          timeShiftConfig (-(r : ZMod (L 0))) U := by
      rw [timeShiftConfig_add]
      congr 2
      abel
    rw [hshift]
  have hdiagF : ∀ α,
      (wilsonExpectationC N L β (fun U => star (F α (siteReflectConfig U)) * F α U)).re =
        sliceConnectedCorrelator N L β (a₀ α) (2 * r) := by
    intro α
    have hpt : (fun U : GaugeConfig N L => star (F α (siteReflectConfig U)) * F α U) =
        fun U => (((atilde α (timeShiftConfig (-(r : ZMod (L 0))) U) *
          atilde α (timeShiftConfig (r : ZMod (L 0)) U) : ℝ)) : ℂ) := by
      funext U
      dsimp only [F]
      rw [hF_refl α U, Complex.star_def, Complex.conj_ofReal]
      push_cast; rfl
    rw [hpt, wilsonExpectationC_ofReal, Complex.ofReal_re]
    rw [← wilsonExpectation_timeShiftConfig β (r : ZMod (L 0))]
    unfold sliceConnectedCorrelator
    apply congrArg (wilsonExpectation N L β)
    funext U
    dsimp only [atilde, μa]
    have h1 : timeShiftConfig (-(r : ZMod (L 0))) (timeShiftConfig (r : ZMod (L 0)) U) = U := by
      rw [timeShiftConfig_add, add_neg_cancel, timeShiftConfig_zero]
    have h2 : timeShiftConfig (r : ZMod (L 0)) (timeShiftConfig (r : ZMod (L 0)) U) =
        timeShiftConfig (((2 * r : ℕ) : ZMod (L 0))) U := by
      rw [timeShiftConfig_add]
      congr 2
      push_cast; ring
    rw [h1, h2]
  have hdiagG : ∀ α,
      (wilsonExpectationC N L β (fun U => star (G α (siteReflectConfig U)) * G α U)).re ≤
        wilsonVariance N L β (B α) := by
    intro α
    let gR : GaugeConfig N L → ℝ := fun U =>
      Btilde α (timeShiftConfig (-(u₀ + (r : ZMod (L 0)))) U)
    have hgR_cont : Continuous gR := (hBt_cont α).comp (continuous_timeShiftConfig _)
    have hpt : (fun U : GaugeConfig N L => star (G α (siteReflectConfig U)) * G α U) =
        fun U => (((gR (siteReflectConfig U) * gR U : ℝ)) : ℂ) := by
      funext U
      dsimp only [G, gR]
      rw [Complex.star_def, Complex.conj_ofReal]
      push_cast; rfl
    rw [hpt, wilsonExpectationC_ofReal, Complex.ofReal_re]
    have hmono : wilsonExpectation N L β (fun U => gR (siteReflectConfig U) * gR U) ≤
        wilsonExpectation N L β
          (fun U => (1 / 2 : ℝ) * (gR (siteReflectConfig U)) ^ 2 + (1 / 2 : ℝ) * (gR U) ^ 2) :=
      wilsonExpectation_mono_cont β
        ((hgR_cont.comp continuous_siteReflectConfig).mul hgR_cont)
        ((continuous_const.mul ((hgR_cont.comp continuous_siteReflectConfig).pow 2)).add
          (continuous_const.mul (hgR_cont.pow 2)))
        fun U => by nlinarith [sq_nonneg (gR (siteReflectConfig U) - gR U)]
    have hrhs_eq :
        wilsonExpectation N L β
          (fun U => (1 / 2 : ℝ) * (gR (siteReflectConfig U)) ^ 2 + (1 / 2 : ℝ) * (gR U) ^ 2) =
          wilsonVariance N L β (B α) := by
      rw [wilsonExpectation_add β
          (f := fun U => (1 / 2 : ℝ) * (gR (siteReflectConfig U)) ^ 2)
          (g := fun U => (1 / 2 : ℝ) * (gR U) ^ 2)
          (continuous_const.mul ((hgR_cont.comp continuous_siteReflectConfig).pow 2))
          (continuous_const.mul (hgR_cont.pow 2)),
        wilsonExpectation_const_mul, wilsonExpectation_const_mul]
      have hrefl_sq :
          wilsonExpectation N L β (fun U => (gR (siteReflectConfig U)) ^ 2) =
            wilsonExpectation N L β (fun U => (gR U) ^ 2) :=
        wilsonExpectation_siteReflectConfig β (fun U => (gR U) ^ 2)
      have hshift_sq :
          wilsonExpectation N L β (fun U => (gR U) ^ 2) = wilsonVariance N L β (B α) := by
        dsimp only [gR, Btilde, μB]
        exact wilsonExpectation_timeShiftConfig β (-(u₀ + (r : ZMod (L 0))))
          (fun U => (B α U - wilsonExpectation N L β (B α)) ^ 2)
      rw [hrefl_sq, hshift_sq]
      ring
    rwa [hrhs_eq] at hmono
  have hF_sum_nn : 0 ≤ ∑ α : ι, sliceConnectedCorrelator N L β (a₀ α) (2 * r) := by
    refine Finset.sum_nonneg fun α _ => ?_
    rw [← hdiagF α]
    exact (wilsonExpectationC_siteReflect_pos heven β (hF_cont α) (hF_supp α)).2
  have hG_sum_le :
      (∑ α : ι, (wilsonExpectationC N L β
        (fun U => star (G α (siteReflectConfig U)) * G α U)).re) ≤
        ∑ α : ι, wilsonVariance N L β (B α) :=
    Finset.sum_le_sum fun α _ => hdiagG α
  have hnorm_eq :
      ‖∑ α : ι, wilsonExpectationC N L β
          (fun U => star (F α (siteReflectConfig U)) * G α U)‖ ^ 2 =
        (∑ α : ι, wilsonCovariance N L β
          (fun U => a₀ α (timeShiftConfig u₀ U)) (B α)) ^ 2 := by
    simp_rw [hcross]
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hdiagF] at hcs
  rw [hnorm_eq] at hcs
  exact le_trans hcs (mul_le_mul_of_nonneg_left hG_sum_le hF_sum_nn)

/-- **Scalar Single-Cut Same-Circle Reflection Peeling Corollary**:
For any continuous zero-slice observable `a` at time `0` and any continuous observable `B`
supported on `[r, M + r]` (`r ≤ M`, `L 0 = 2 * M`, arbitrary `β ∈ ℝ`),
`(Cov_{N, L, β}(a, B))² ≤ C_a(2 * r) * Var_{N, L, β}(B)`. -/
theorem wilsonCovariance_zeroSlice_halfCircle_scalar_sq_le {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (β : ℝ)
    {r : ℕ} (hr : r ≤ M)
    (a B : GaugeConfig N L → ℝ)
    (ha : IsZeroSliceSpatialObservable a) (ha_cont : Continuous a) (hB_cont : Continuous B)
    (hB_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsClosedPosHalfLink M e → U₁ e = U₂ e) →
        B (timeShiftConfig (-(r : ZMod (L 0))) U₁) =
          B (timeShiftConfig (-(r : ZMod (L 0))) U₂)) :
    (wilsonCovariance N L β a B) ^ 2 ≤
      sliceConnectedCorrelator N L β a (2 * r) * wilsonVariance N L β B := by
  have h := wilsonCovariance_zeroSlice_halfCircle_sq_le
    heven β (0 : ZMod (L 0)) hr (ι := Unit) (fun _ => a) (fun _ => B)
    (fun _ => ha) (fun _ => ha_cont) (fun _ => hB_cont)
    (fun _ U₁ U₂ heq => by simpa using hB_supp U₁ U₂ heq)
  simpa [timeShiftConfig_zero] using h

/-- Ordered product of `len` slice-evaluated `d × d` real matrices starting at cut index `start`:
`sliceMatrixChain M₀ u start 0 U = 1` and
`sliceMatrixChain M₀ u start (len + 1) U =
  M₀ (start + len) (timeShiftConfig (u (start + len)) U) * sliceMatrixChain M₀ u start len U`. -/
noncomputable def sliceMatrixChain {N d : ℕ} {L : Fin 4 → ℕ}
    (M₀ : ℕ → GaugeConfig N L → Matrix (Fin d) (Fin d) ℝ)
    (u : ℕ → ZMod (L 0)) : ℕ → ℕ → GaugeConfig N L → Matrix (Fin d) (Fin d) ℝ
  | _, 0, _ => 1
  | start, len + 1, U =>
      M₀ (start + len) (timeShiftConfig (u (start + len)) U) *
        sliceMatrixChain M₀ u start len U

private theorem sliceMatrixChain_add {N d : ℕ} {L : Fin 4 → ℕ}
    (M₀ : ℕ → GaugeConfig N L → Matrix (Fin d) (Fin d) ℝ)
    (u : ℕ → ZMod (L 0)) (start a b : ℕ) (U : GaugeConfig N L) :
    sliceMatrixChain M₀ u start (a + b) U =
      sliceMatrixChain M₀ u (start + a) b U * sliceMatrixChain M₀ u start a U := by
  induction b with
  | zero => simp [sliceMatrixChain]
  | succ b ih =>
    change M₀ (start + (a + b)) (timeShiftConfig (u (start + (a + b))) U) *
      sliceMatrixChain M₀ u start (a + b) U =
      (M₀ (start + a + b) (timeShiftConfig (u (start + a + b)) U) *
        sliceMatrixChain M₀ u (start + a) b U) *
        sliceMatrixChain M₀ u start a U
    rw [ih, show start + (a + b) = start + a + b by omega, Matrix.mul_assoc]

private theorem continuous_sliceMatrixChain_entry {N d : ℕ} {L : Fin 4 → ℕ}
    (M₀ : ℕ → GaugeConfig N L → Matrix (Fin d) (Fin d) ℝ)
    (u : ℕ → ZMod (L 0))
    (hcont : ∀ j p q, Continuous (fun U => M₀ j U p q))
    (start len : ℕ) (p q : Fin d) :
    Continuous (fun U => sliceMatrixChain M₀ u start len U p q) := by
  induction len generalizing p q with
  | zero =>
    simp only [sliceMatrixChain]
    exact continuous_const
  | succ len ih =>
    have hpt : (fun U => sliceMatrixChain M₀ u start (len + 1) U p q) =
        fun U => ∑ s : Fin d,
          M₀ (start + len) (timeShiftConfig (u (start + len)) U) p s *
            sliceMatrixChain M₀ u start len U s q := by
      funext U; simp [sliceMatrixChain, Matrix.mul_apply]
    rw [hpt]
    refine continuous_finsetSum _ fun s _ => ?_
    exact ((hcont (start + len) p s).comp (continuous_timeShiftConfig _)).mul (ih s q)

private theorem transpose_contraction_of_contraction {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ z : Fin d → ℝ, ∑ p : Fin d, ((A *ᵥ z) p) ^ 2 ≤ ∑ p : Fin d, (z p) ^ 2) :
    ∀ w : Fin d → ℝ, ∑ q : Fin d, ((Aᵀ *ᵥ w) q) ^ 2 ≤ ∑ p : Fin d, (w p) ^ 2 := by
  intro w
  let z : Fin d → ℝ := Aᵀ *ᵥ w
  have hdot : ∑ q : Fin d, (z q) ^ 2 = ∑ p : Fin d, w p * (A *ᵥ z) p := by
    dsimp only [z]
    simp only [sq, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    calc
      ∑ q : Fin d, (∑ p : Fin d, A p q * w p) * (∑ p' : Fin d, A p' q * w p')
          = ∑ q : Fin d, ∑ p : Fin d, (A p q * w p) * (Aᵀ *ᵥ w) q := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_mul]
            rfl
      _ = ∑ p : Fin d, ∑ q : Fin d, w p * (A p q * (Aᵀ *ᵥ w) q) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ =>
              Finset.sum_congr rfl fun q _ => by ring
      _ = ∑ p : Fin d, w p * ∑ q : Fin d, A p q * (Aᵀ *ᵥ w) q := by
            refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
  have hcs : (∑ p : Fin d, w p * (A *ᵥ z) p) ^ 2 ≤
      (∑ p : Fin d, (w p) ^ 2) * (∑ p : Fin d, ((A *ᵥ z) p) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (A *ᵥ z)
  have hAz : ∑ p : Fin d, ((A *ᵥ z) p) ^ 2 ≤ ∑ q : Fin d, (z q) ^ 2 := hA z
  have hsq : (∑ q : Fin d, (z q) ^ 2) ^ 2 ≤
      (∑ p : Fin d, (w p) ^ 2) * (∑ q : Fin d, (z q) ^ 2) := by
    have hw_nn : 0 ≤ ∑ p : Fin d, (w p) ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg (w p)
    rw [hdot]
    nlinarith [hcs, hAz, hw_nn]
  by_cases hz0 : ∑ q : Fin d, (z q) ^ 2 = 0
  · rw [hz0]; exact Finset.sum_nonneg fun p _ => sq_nonneg (w p)
  · have hz_pos : 0 < ∑ q : Fin d, (z q) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun q _ => sq_nonneg (z q)) (Ne.symm hz0)
    nlinarith

private theorem sliceMatrixChain_transpose_contraction {N d : ℕ} {L : Fin 4 → ℕ}
    (M₀ : ℕ → GaugeConfig N L → Matrix (Fin d) (Fin d) ℝ)
    (u : ℕ → ZMod (L 0))
    (hcontr : ∀ j U (z : Fin d → ℝ),
      ∑ p : Fin d, ((M₀ j U *ᵥ z) p) ^ 2 ≤ ∑ p : Fin d, (z p) ^ 2)
    (start len : ℕ) (U : GaugeConfig N L) (w : Fin d → ℝ) :
    ∑ q : Fin d, (((sliceMatrixChain M₀ u start len U)ᵀ *ᵥ w) q) ^ 2 ≤
      ∑ p : Fin d, (w p) ^ 2 := by
  induction len generalizing w with
  | zero =>
    simp [sliceMatrixChain]
  | succ len ih =>
    have hpt : (sliceMatrixChain M₀ u start (len + 1) U)ᵀ *ᵥ w =
        (sliceMatrixChain M₀ u start len U)ᵀ *ᵥ
          ((M₀ (start + len) (timeShiftConfig (u (start + len)) U))ᵀ *ᵥ w) := by
      simp [sliceMatrixChain, Matrix.transpose_mul, Matrix.mulVec_mulVec]
    rw [hpt]
    exact le_trans
      (ih ((M₀ (start + len) (timeShiftConfig (u (start + len)) U))ᵀ *ᵥ w))
      (transpose_contraction_of_contraction
        (hcontr (start + len) (timeShiftConfig (u (start + len)) U)) w)

private theorem wilsonExpectation_sq_ge_sq_expectation {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    (wilsonExpectation N L β f) ^ 2 ≤ wilsonExpectation N L β (fun U => (f U) ^ 2) := by
  set μ := wilsonExpectation N L β f
  have hvar_nn : 0 ≤ wilsonExpectation N L β (fun U => (f U - μ) ^ 2) :=
    wilsonExpectation_mono_cont β continuous_const ((hf.sub continuous_const).pow 2)
      (fun U => sq_nonneg _)
    |> le_trans (by rw [wilsonExpectation_const])
  have hexp : (fun U : GaugeConfig N L => (f U - μ) ^ 2) =
      fun U => ((f U) ^ 2 + (-2 * μ) * f U) + μ ^ 2 := by
    funext U; ring
  rw [hexp,
    wilsonExpectation_add β
      (f := fun U => (f U) ^ 2 + (-2 * μ) * f U) (g := fun _ => μ ^ 2)
      ((hf.pow 2).add (continuous_const.mul hf)) continuous_const,
    wilsonExpectation_add β
      (f := fun U => (f U) ^ 2) (g := fun U => (-2 * μ) * f U)
      (hf.pow 2) (continuous_const.mul hf),
    wilsonExpectation_const_mul, wilsonExpectation_const] at hvar_nn
  change 0 ≤ (wilsonExpectation N L β (fun U => (f U) ^ 2) + (-2 * μ) * μ) + μ ^ 2 at hvar_nn
  linarith

private theorem matrix_mulVec_apply {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (p : Fin d) :
    (A *ᵥ x) p = ∑ q : Fin d, A p q * x q := rfl

private theorem matrix_sub_mulVec_apply {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (p : Fin d) :
    ((A - B) *ᵥ x) p = (A *ᵥ x) p - (B *ᵥ x) p := by
  change (∑ q : Fin d, (A p q - B p q) * x q) =
    (∑ q : Fin d, A p q * x q) - (∑ q : Fin d, B p q * x q)
  simp_rw [sub_mul]
  exact Finset.sum_sub_distrib _ _

/-- Recursive deterministic mean vectors `v_0 = v`, `v_{j+1} = 𝔼[M₀ j] v_j` for `k`-cut
contraction-product telescoping. -/
noncomputable def sliceMeanChainVec {N d : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (M₀ : ℕ → GaugeConfig N L → Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) : ℕ → (Fin d → ℝ)
  | 0 => v
  | j + 1 =>
      (Matrix.of fun p q => wilsonExpectation N L β (fun U => M₀ j U p q)) *ᵥ
        sliceMeanChainVec β M₀ v j

/-- **Multi-Cut Same-Circle Contraction-Product Peeling Inequality**:
On any even-time 4D `SU(N)` periodic torus `L 0 = 2 * M` (`β ∈ ℝ`), let `M₀ j` (`j < k`) be
continuous zero-slice `d × d` Euclidean contraction matrices evaluated at times `u j : ZMod (L 0)`,
let `v, w ∈ ℝ^d` have Euclidean norm `≤ 1`, and set
`F(U) := w ⬝ᵥ (sliceMatrixChain M₀ u 0 k U *ᵥ v)`. Suppose `r ≤ M`, `0 ≤ ρ` bounds single-slice
lag-`2r` correlations (`∀ O, IsZeroSliceSpatialObservable O → Continuous O → C_O(2r) ≤ ρ Var(O)`),
and for every cut `j < k`, both the scalar observable `D` and every later cut `m` (`j < m < k`) lie
in the opposite closed half-circle `[u j + r, u j + M + r]` (after shifting by `-(u j + r)`). Then
`(Cov_{N, L, β}(F, D))² ≤ k · ρ · Var_{N, L, β}(D)`,
with constant `k` completely independent of the intermediate Hilbert dimension `d`. -/
theorem wilsonCovariance_contractionProduct_halfCircle_sq_le {N d : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (β : ℝ)
    {r : ℕ} (hr : r ≤ M) {ρ : ℝ} (hρ_nn : 0 ≤ ρ)
    (hρ_bound : ∀ O : GaugeConfig N L → ℝ,
      IsZeroSliceSpatialObservable O → Continuous O →
        sliceConnectedCorrelator N L β O (2 * r) ≤ ρ * wilsonVariance N L β O)
    (k : ℕ) (u : ℕ → ZMod (L 0))
    (M₀ : ℕ → GaugeConfig N L → Matrix (Fin d) (Fin d) ℝ)
    (hM_zero : ∀ j p q, IsZeroSliceSpatialObservable (fun U => M₀ j U p q))
    (hM_cont : ∀ j p q, Continuous (fun U => M₀ j U p q))
    (hM_contr : ∀ j U (z : Fin d → ℝ),
      ∑ p : Fin d, ((M₀ j U *ᵥ z) p) ^ 2 ≤ ∑ p : Fin d, (z p) ^ 2)
    (v w : Fin d → ℝ)
    (hv : ∑ p : Fin d, (v p) ^ 2 ≤ 1) (hw : ∑ p : Fin d, (w p) ^ 2 ≤ 1)
    (D : GaugeConfig N L → ℝ) (hD_cont : Continuous D)
    (hD_supp : ∀ j < k, ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsClosedPosHalfLink M e → U₁ e = U₂ e) →
        D (timeShiftConfig (-(u j + (r : ZMod (L 0)))) U₁) =
          D (timeShiftConfig (-(u j + (r : ZMod (L 0)))) U₂))
    (hu_later_supp : ∀ j m : ℕ, j < m → m < k → ∀ (p q : Fin d) (U₁ U₂ : GaugeConfig N L),
      (∀ e : Link4D L, IsClosedPosHalfLink M e → U₁ e = U₂ e) →
        M₀ m (timeShiftConfig (u m) (timeShiftConfig (-(u j + (r : ZMod (L 0)))) U₁)) p q =
          M₀ m (timeShiftConfig (u m) (timeShiftConfig (-(u j + (r : ZMod (L 0)))) U₂)) p q) :
    (wilsonCovariance N L β
        (fun U => w ⬝ᵥ (sliceMatrixChain M₀ u 0 k U *ᵥ v)) D) ^ 2 ≤
      (k : ℝ) * ρ * wilsonVariance N L β D := by
  let vMean : ℕ → (Fin d → ℝ) := sliceMeanChainVec (N := N) (L := L) β M₀ v
  let Mbar : ℕ → Matrix (Fin d) (Fin d) ℝ := fun j =>
    Matrix.of fun p q => wilsonExpectation N L β (fun U => M₀ j U p q)
  let a₀ : ℕ → Fin d → GaugeConfig N L → ℝ := fun j p U =>
    ((M₀ j U - Mbar j) *ᵥ vMean j) p
  have ha₀_zero : ∀ j p, IsZeroSliceSpatialObservable (a₀ j p) := by
    intro j p U₁ U₂ heq
    dsimp only [a₀]
    rw [matrix_sub_mulVec_apply, matrix_sub_mulVec_apply, matrix_mulVec_apply, matrix_mulVec_apply]
    congr 1
    refine Finset.sum_congr rfl fun q _ =>
      congrArg (· * vMean j q) (hM_zero j p q U₁ U₂ heq)
  have ha₀_cont : ∀ j p, Continuous (a₀ j p) := by
    intro j p
    have hpt : a₀ j p = fun U => (∑ q : Fin d, M₀ j U p q * vMean j q) -
        (Mbar j *ᵥ vMean j) p := by
      funext U
      dsimp only [a₀]
      rw [matrix_sub_mulVec_apply, matrix_mulVec_apply]
    rw [hpt]
    exact (continuous_finsetSum _ fun q _ => (hM_cont j p q).mul continuous_const).sub
      continuous_const
  have hM_mulVec_mean : ∀ j p,
      wilsonExpectation N L β (fun U => (M₀ j U *ᵥ vMean j) p) =
        (Mbar j *ᵥ vMean j) p := by
    intro j p
    have hpt : (fun U => (M₀ j U *ᵥ vMean j) p) =
        fun U => ∑ q : Fin d, vMean j q * M₀ j U p q := by
      funext U
      rw [matrix_mulVec_apply]
      exact Finset.sum_congr rfl fun q _ => mul_comm _ _
    rw [hpt, wilsonExpectation_finsetSum_real β Finset.univ
      (fun q U => vMean j q * M₀ j U p q)
      (fun q _ => continuous_const.mul (hM_cont j p q))]
    rw [matrix_mulVec_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [wilsonExpectation_const_mul]
    dsimp only [Mbar, Matrix.of_apply]
    ring
  have ha₀_mean_zero : ∀ j p, wilsonExpectation N L β (a₀ j p) = 0 := by
    intro j p
    have hpt2 : a₀ j p = fun U => (M₀ j U *ᵥ vMean j) p + (-1 : ℝ) * (Mbar j *ᵥ vMean j) p := by
      funext U
      dsimp only [a₀]
      rw [matrix_sub_mulVec_apply]
      ring
    rw [hpt2, wilsonExpectation_add β
        (f := fun U => (M₀ j U *ᵥ vMean j) p)
        (g := fun _ => (-1 : ℝ) * (Mbar j *ᵥ vMean j) p)
        (by
          have hp : (fun U => (M₀ j U *ᵥ vMean j) p) =
              fun U => ∑ q : Fin d, M₀ j U p q * vMean j q := by
            funext U; exact matrix_mulVec_apply _ _ _
          rw [hp]; exact continuous_finsetSum _ fun q _ => (hM_cont j p q).mul continuous_const)
        continuous_const,
      hM_mulVec_mean j p, wilsonExpectation_const]
    ring
  have ha₀_var_step : ∀ j,
      (∑ p : Fin d, wilsonVariance N L β (a₀ j p)) ≤
        (∑ p : Fin d, (vMean j p) ^ 2) - (∑ p : Fin d, (vMean (j + 1) p) ^ 2) := by
    intro j
    have hv_next : vMean (j + 1) = Mbar j *ᵥ vMean j := rfl
    have hvar_eq : ∀ p : Fin d,
        wilsonVariance N L β (a₀ j p) =
          wilsonExpectation N L β (fun U => ((M₀ j U *ᵥ vMean j) p) ^ 2) -
            (vMean (j + 1) p) ^ 2 := by
      intro p
      unfold wilsonVariance
      rw [ha₀_mean_zero j p]
      have h1 : wilsonExpectation N L β (fun U => (M₀ j U *ᵥ vMean j) p) = vMean (j + 1) p := by
        rw [hM_mulVec_mean j p, hv_next]
      have hf_cont : Continuous (fun U => (M₀ j U *ᵥ vMean j) p) := by
        have hp : (fun U => (M₀ j U *ᵥ vMean j) p) =
            fun U => ∑ q : Fin d, M₀ j U p q * vMean j q := by
          funext U; exact matrix_mulVec_apply _ _ _
        rw [hp]; exact continuous_finsetSum _ fun q _ => (hM_cont j p q).mul continuous_const
      have hexp : (fun U : GaugeConfig N L => (a₀ j p U - 0) ^ 2) =
          fun U => (((M₀ j U *ᵥ vMean j) p) ^ 2 +
            (-2 * vMean (j + 1) p) * (M₀ j U *ᵥ vMean j) p) + (vMean (j + 1) p) ^ 2 := by
        funext U
        dsimp only [a₀]
        rw [matrix_sub_mulVec_apply, ← hv_next]
        ring
      rw [hexp,
        wilsonExpectation_add β
          (f := fun U => ((M₀ j U *ᵥ vMean j) p) ^ 2 + (-2 * vMean (j + 1) p) * (M₀ j U *ᵥ vMean j) p)
          (g := fun _ => (vMean (j + 1) p) ^ 2)
          ((hf_cont.pow 2).add (continuous_const.mul hf_cont)) continuous_const,
        wilsonExpectation_add β
          (f := fun U => ((M₀ j U *ᵥ vMean j) p) ^ 2)
          (g := fun U => (-2 * vMean (j + 1) p) * (M₀ j U *ᵥ vMean j) p)
          (hf_cont.pow 2) (continuous_const.mul hf_cont),
        wilsonExpectation_const_mul, wilsonExpectation_const, h1]
      ring
    simp_rw [hvar_eq]
    rw [Finset.sum_sub_distrib]
    have hsum_exp :
        (∑ p : Fin d, wilsonExpectation N L β (fun U => ((M₀ j U *ᵥ vMean j) p) ^ 2)) =
          wilsonExpectation N L β (fun U => ∑ p : Fin d, ((M₀ j U *ᵥ vMean j) p) ^ 2) := by
      refine (wilsonExpectation_finsetSum_real β Finset.univ
        (fun p U => ((M₀ j U *ᵥ vMean j) p) ^ 2) fun p _ => ?_).symm
      have hp : (fun U => ((M₀ j U *ᵥ vMean j) p) ^ 2) =
          fun U => (∑ q : Fin d, M₀ j U p q * vMean j q) ^ 2 := by
        funext U; rw [matrix_mulVec_apply]
      rw [hp]
      exact (continuous_finsetSum _ fun q _ => (hM_cont j p q).mul continuous_const).pow 2
    rw [hsum_exp]
    have hle :
        wilsonExpectation N L β (fun U => ∑ p : Fin d, ((M₀ j U *ᵥ vMean j) p) ^ 2) ≤
          ∑ p : Fin d, (vMean j p) ^ 2 := by
      calc
        wilsonExpectation N L β (fun U => ∑ p : Fin d, ((M₀ j U *ᵥ vMean j) p) ^ 2)
            ≤ wilsonExpectation N L β (fun _ => ∑ p : Fin d, (vMean j p) ^ 2) :=
              wilsonExpectation_mono_cont β
                (continuous_finsetSum _ fun p _ => by
                  have hp : (fun U => ((M₀ j U *ᵥ vMean j) p) ^ 2) =
                      fun U => (∑ q : Fin d, M₀ j U p q * vMean j q) ^ 2 := by
                    funext U; simp [Matrix.mulVec, dotProduct]
                  rw [hp]
                  exact (continuous_finsetSum _ fun q _ =>
                    (hM_cont j p q).mul continuous_const).pow 2)
                continuous_const
                (fun U => hM_contr j U (vMean j))
        _ = ∑ p : Fin d, (vMean j p) ^ 2 := wilsonExpectation_const β _
    linarith
  have ha₀_var_sum_le_one :
      (∑ j ∈ Finset.range k, ∑ p : Fin d, wilsonVariance N L β (a₀ j p)) ≤ 1 := by
    have htel :
        (∑ j ∈ Finset.range k,
          ((∑ p : Fin d, (vMean j p) ^ 2) - (∑ p : Fin d, (vMean (j + 1) p) ^ 2))) =
          (∑ p : Fin d, (vMean 0 p) ^ 2) - (∑ p : Fin d, (vMean k p) ^ 2) :=
      Finset.sum_range_sub' (fun j => ∑ p : Fin d, (vMean j p) ^ 2) k
    have hsum_le := Finset.sum_le_sum (s := Finset.range k) (fun j _ => ha₀_var_step j)
    rw [htel] at hsum_le
    have hvk_nn : 0 ≤ ∑ p : Fin d, (vMean k p) ^ 2 :=
      Finset.sum_nonneg fun p _ => sq_nonneg _
    have hv0 : ∑ p : Fin d, (vMean 0 p) ^ 2 ≤ 1 := hv
    linarith
  -- Define remaining adjoint-product observables `B_j(U) = (D(U) - 𝔼[D]) • (R_j(U)ᵀ *ᵥ w)`
  let μD : ℝ := wilsonExpectation N L β D
  let Dtilde : GaugeConfig N L → ℝ := fun U => D U - μD
  let Rmat : ℕ → GaugeConfig N L → Matrix (Fin d) (Fin d) ℝ := fun j U =>
    sliceMatrixChain M₀ u (j + 1) (k - 1 - j) U
  let B : ℕ → Fin d → GaugeConfig N L → ℝ := fun j p U =>
    Dtilde U * ((Rmat j U)ᵀ *ᵥ w) p
  have hB_cont : ∀ j p, Continuous (B j p) := by
    intro j p
    have hpt : B j p = fun U => (D U - μD) * ∑ q : Fin d, Rmat j U q p * w q := by
      funext U; simp [B, Dtilde, Matrix.mulVec, dotProduct]
    rw [hpt]
    exact (hD_cont.sub continuous_const).mul
      (continuous_finsetSum _ fun q _ =>
        (continuous_sliceMatrixChain_entry M₀ u hM_cont (j + 1) (k - 1 - j) q p).mul
          continuous_const)
  have hR_supp : ∀ j : ℕ, j < k → ∀ (len : ℕ), j + 1 + len ≤ k →
      ∀ (p q : Fin d) (U₁ U₂ : GaugeConfig N L),
        (∀ e : Link4D L, IsClosedPosHalfLink M e → U₁ e = U₂ e) →
          sliceMatrixChain M₀ u (j + 1) len
              (timeShiftConfig (-(u j + (r : ZMod (L 0)))) U₁) p q =
            sliceMatrixChain M₀ u (j + 1) len
              (timeShiftConfig (-(u j + (r : ZMod (L 0)))) U₂) p q := by
    intro j hjk len
    induction len with
    | zero =>
      intro _ p q _ _ _
      simp [sliceMatrixChain]
    | succ len ih =>
      intro hlen p q U₁ U₂ heq
      simp only [sliceMatrixChain, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hm_gt : j < j + 1 + len := by omega
      have hm_lt : j + 1 + len < k := by omega
      rw [hu_later_supp j (j + 1 + len) hm_gt hm_lt p s U₁ U₂ heq,
        ih (by omega) s q U₁ U₂ heq]
  have hB_supp : ∀ j < k, ∀ p (U₁ U₂ : GaugeConfig N L),
      (∀ e : Link4D L, IsClosedPosHalfLink M e → U₁ e = U₂ e) →
        B j p (timeShiftConfig (-(u j + (r : ZMod (L 0)))) U₁) =
          B j p (timeShiftConfig (-(u j + (r : ZMod (L 0)))) U₂) := by
    intro j hjk p U₁ U₂ heq
    dsimp only [B, Dtilde, Rmat]
    rw [hD_supp j hjk U₁ U₂ heq]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hR_supp j hjk (k - 1 - j) (by omega) q p U₁ U₂ heq]
  have hB_var_sum_le : ∀ j,
      (∑ p : Fin d, wilsonVariance N L β (B j p)) ≤ wilsonVariance N L β D := by
    intro j
    have hvar_le_l2 : ∀ p : Fin d,
        wilsonVariance N L β (B j p) ≤
          wilsonExpectation N L β (fun U => (B j p U) ^ 2) := by
      intro p
      set mBp := wilsonExpectation N L β (B j p)
      have hexp : (fun U => (B j p U - mBp) ^ 2) =
          fun U => ((B j p U) ^ 2 + (-2 * mBp) * B j p U) + mBp ^ 2 := by
        funext U; ring
      unfold wilsonVariance
      rw [hexp,
        wilsonExpectation_add β
          (f := fun U => (B j p U) ^ 2 + (-2 * mBp) * B j p U) (g := fun _ => mBp ^ 2)
          (((hB_cont j p).pow 2).add (continuous_const.mul (hB_cont j p))) continuous_const,
        wilsonExpectation_add β
          (f := fun U => (B j p U) ^ 2) (g := fun U => (-2 * mBp) * B j p U)
          ((hB_cont j p).pow 2) (continuous_const.mul (hB_cont j p)),
        wilsonExpectation_const_mul, wilsonExpectation_const]
      change (wilsonExpectation N L β (fun U => (B j p U) ^ 2) + (-2 * mBp) * mBp) + mBp ^ 2 ≤ _
      nlinarith [sq_nonneg mBp]
    calc
      (∑ p : Fin d, wilsonVariance N L β (B j p))
          ≤ ∑ p : Fin d, wilsonExpectation N L β (fun U => (B j p U) ^ 2) :=
            Finset.sum_le_sum fun p _ => hvar_le_l2 p
      _ = wilsonExpectation N L β (fun U => ∑ p : Fin d, (B j p U) ^ 2) :=
            (wilsonExpectation_finsetSum_real β Finset.univ (fun p U => (B j p U) ^ 2)
              fun p _ => (hB_cont j p).pow 2).symm
      _ ≤ wilsonExpectation N L β (fun U => (Dtilde U) ^ 2) := by
            refine wilsonExpectation_mono_cont β
              (continuous_finsetSum _ fun p _ => (hB_cont j p).pow 2)
              ((hD_cont.sub continuous_const).pow 2) fun U => ?_
            have hpt : (∑ p : Fin d, (B j p U) ^ 2) =
                (Dtilde U) ^ 2 * ∑ p : Fin d, (((Rmat j U)ᵀ *ᵥ w) p) ^ 2 := by
              dsimp only [B]
              simp_rw [mul_pow]
              exact (Finset.mul_sum _ _ _).symm
            rw [hpt]
            have hnorm_w : ∑ p : Fin d, (((Rmat j U)ᵀ *ᵥ w) p) ^ 2 ≤ 1 :=
              le_trans
                (sliceMatrixChain_transpose_contraction M₀ u hM_contr (j + 1) (k - 1 - j) U w) hw
            nlinarith [sq_nonneg (Dtilde U)]
      _ = wilsonVariance N L β D := rfl
  -- Telescoping identity for `Cov(F, D)` across `j ∈ Finset.range k`
  let F : GaugeConfig N L → ℝ := fun U => w ⬝ᵥ (sliceMatrixChain M₀ u 0 k U *ᵥ v)
  have hF_cont : Continuous F := by
    have hpt : F = fun U => ∑ p : Fin d, w p *
        ∑ q : Fin d, sliceMatrixChain M₀ u 0 k U p q * v q := by
      funext U; simp [F, Matrix.mulVec, dotProduct]
    rw [hpt]
    refine continuous_finsetSum _ fun p _ => continuous_const.mul ?_
    exact continuous_finsetSum _ fun q _ =>
      (continuous_sliceMatrixChain_entry M₀ u hM_cont 0 k p q).mul continuous_const
  have hcov_tel :
      wilsonCovariance N L β F D =
        ∑ j ∈ Finset.range k, ∑ p : Fin d,
          wilsonCovariance N L β (fun U => a₀ j p (timeShiftConfig (u j) U)) (B j p) := by
    have hDtilde_mean : wilsonExpectation N L β Dtilde = 0 := by
      have hpt : Dtilde = fun U => D U + (-1 : ℝ) * μD := by
        funext U; dsimp only [Dtilde]; ring
      rw [hpt, wilsonExpectation_add β hD_cont continuous_const, wilsonExpectation_const]
      dsimp only [μD]; ring
    have hcov_FD :
        wilsonCovariance N L β F D =
          wilsonExpectation N L β (fun U => (F U - (w ⬝ᵥ vMean k)) * Dtilde U) := by
      unfold wilsonCovariance
      set μF := wilsonExpectation N L β F
      have hexp : (fun U => (F U - μF) * (D U - μD)) =
          fun U => (F U - (w ⬝ᵥ vMean k)) * Dtilde U + ((w ⬝ᵥ vMean k) - μF) * Dtilde U := by
        funext U; dsimp only [Dtilde]; ring
      rw [hexp, wilsonExpectation_add β
          (f := fun U => (F U - (w ⬝ᵥ vMean k)) * Dtilde U)
          (g := fun U => ((w ⬝ᵥ vMean k) - μF) * Dtilde U)
          ((hF_cont.sub continuous_const).mul (hD_cont.sub continuous_const))
          (continuous_const.mul (hD_cont.sub continuous_const)),
        wilsonExpectation_const_mul, hDtilde_mean]
      ring
    have hpt_tel : ∀ U : GaugeConfig N L,
        (F U - (w ⬝ᵥ vMean k)) * Dtilde U =
          ∑ j ∈ Finset.range k, ∑ p : Fin d,
            a₀ j p (timeShiftConfig (u j) U) * B j p U := by
      intro U
      let g : ℕ → ℝ := fun j => w ⬝ᵥ (sliceMatrixChain M₀ u j (k - j) U *ᵥ vMean j)
      have hg0 : g 0 = F U := by simp [g, F, vMean, sliceMeanChainVec]
      have hgk : g k = w ⬝ᵥ vMean k := by simp [g, sliceMatrixChain]
      have hstep : ∀ j < k,
          (g j - g (j + 1)) * Dtilde U =
            ∑ p : Fin d, a₀ j p (timeShiftConfig (u j) U) * B j p U := by
        intro j hjk
        have hlen : k - j = 1 + (k - 1 - j) := by omega
        have hchain : sliceMatrixChain M₀ u j (k - j) U =
            Rmat j U * M₀ j (timeShiftConfig (u j) U) := by
          rw [hlen, sliceMatrixChain_add M₀ u j 1 (k - 1 - j) U]
          simp [Rmat, sliceMatrixChain]
        have hvec :
            sliceMatrixChain M₀ u j (k - j) U *ᵥ vMean j -
              sliceMatrixChain M₀ u (j + 1) (k - (j + 1)) U *ᵥ vMean (j + 1) =
              Rmat j U *ᵥ (fun p => a₀ j p (timeShiftConfig (u j) U)) := by
          have hk1 : k - (j + 1) = k - 1 - j := by omega
          have hv_next : vMean (j + 1) = Mbar j *ᵥ vMean j := rfl
          have hR_eq : sliceMatrixChain M₀ u (j + 1) (k - 1 - j) U = Rmat j U := rfl
          rw [hchain, hk1, hR_eq, hv_next, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]
          congr 1
          funext p
          dsimp only [a₀]
          exact (matrix_sub_mulVec_apply _ _ _ _).symm
        have hsub : g j - g (j + 1) =
            w ⬝ᵥ (Rmat j U *ᵥ (fun p => a₀ j p (timeShiftConfig (u j) U))) := by
          dsimp only [g]
          rw [← dotProduct_sub, hvec]
        rw [hsub]
        simp only [B, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        calc
          (∑ q : Fin d, w q * ∑ p : Fin d, Rmat j U q p * a₀ j p (timeShiftConfig (u j) U)) *
              Dtilde U
              = ∑ q : Fin d, ∑ p : Fin d,
                  (w q * Rmat j U q p * a₀ j p (timeShiftConfig (u j) U)) * Dtilde U := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun q _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun p _ => by ring
          _ = ∑ p : Fin d, ∑ q : Fin d,
                a₀ j p (timeShiftConfig (u j) U) * (Dtilde U * (Rmat j U q p * w q)) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun p _ =>
                  Finset.sum_congr rfl fun q _ => by ring
          _ = ∑ p : Fin d, a₀ j p (timeShiftConfig (u j) U) *
                (Dtilde U * ∑ q : Fin d, Rmat j U q p * w q) := by
                refine Finset.sum_congr rfl fun p _ => ?_
                rw [← Finset.mul_sum, ← Finset.mul_sum]
      have htel_g : (∑ j ∈ Finset.range k, (g j - g (j + 1))) = g 0 - g k :=
        Finset.sum_range_sub' g k
      rw [← hg0, ← hgk, ← htel_g, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj => hstep j (Finset.mem_range.mp hj)
    rw [hcov_FD]
    simp_rw [hpt_tel]
    rw [wilsonExpectation_finsetSum_real β (Finset.range k)
      (fun j U => ∑ p : Fin d, a₀ j p (timeShiftConfig (u j) U) * B j p U) fun j _ =>
      continuous_finsetSum _ fun p _ =>
        ((ha₀_cont j p).comp (continuous_timeShiftConfig _)).mul (hB_cont j p)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [wilsonExpectation_finsetSum_real β Finset.univ
      (fun p U => a₀ j p (timeShiftConfig (u j) U) * B j p U) fun p _ =>
      ((ha₀_cont j p).comp (continuous_timeShiftConfig _)).mul (hB_cont j p)]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold wilsonCovariance
    have hma_zero : wilsonExpectation N L β (fun U => a₀ j p (timeShiftConfig (u j) U)) = 0 := by
      rw [wilsonExpectation_timeShiftConfig, ha₀_mean_zero]
    rw [hma_zero]
    have hexp_ab :
        (fun U => (a₀ j p (timeShiftConfig (u j) U) - 0) *
          (B j p U - wilsonExpectation N L β (B j p))) =
        fun U => a₀ j p (timeShiftConfig (u j) U) * B j p U +
          (-wilsonExpectation N L β (B j p)) * a₀ j p (timeShiftConfig (u j) U) := by
      funext U; ring
    rw [hexp_ab, wilsonExpectation_add β
        (f := fun U => a₀ j p (timeShiftConfig (u j) U) * B j p U)
        (g := fun U => (-wilsonExpectation N L β (B j p)) * a₀ j p (timeShiftConfig (u j) U))
        (((ha₀_cont j p).comp (continuous_timeShiftConfig _)).mul (hB_cont j p))
        (continuous_const.mul ((ha₀_cont j p).comp (continuous_timeShiftConfig _))),
      wilsonExpectation_const_mul, hma_zero]
    ring
  rw [hcov_tel]
  -- Apply Cauchy–Schwarz over `j ∈ Finset.range k` and single-cut reflection peeling on each `j`
  let S_j : ℕ → ℝ := fun j => ∑ p : Fin d,
    wilsonCovariance N L β (fun U => a₀ j p (timeShiftConfig (u j) U)) (B j p)
  have hcs_k :
      (∑ j ∈ Finset.range k, S_j j) ^ 2 ≤
        (k : ℝ) * ∑ j ∈ Finset.range k, (S_j j) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun _ => (1 : ℝ)) S_j
    simpa using h
  have hvarD_nn : 0 ≤ wilsonVariance N L β D :=
    wilsonExpectation_mono_cont β continuous_const ((hD_cont.sub continuous_const).pow 2)
      (fun _ => sq_nonneg _)
    |> le_trans (by rw [wilsonExpectation_const])
  have hSj_sq : ∀ j ∈ Finset.range k,
      (S_j j) ^ 2 ≤
        (ρ * wilsonVariance N L β D) * ∑ p : Fin d, wilsonVariance N L β (a₀ j p) := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hpeel := wilsonCovariance_zeroSlice_halfCircle_sq_le
      heven β (u j) hr (a₀ j) (B j) (ha₀_zero j) (ha₀_cont j) (hB_cont j) (hB_supp j hjk)
    have hcorr_le :
        (∑ p : Fin d, sliceConnectedCorrelator N L β (a₀ j p) (2 * r)) ≤
          ρ * ∑ p : Fin d, wilsonVariance N L β (a₀ j p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p _ => hρ_bound (a₀ j p) (ha₀_zero j p) (ha₀_cont j p)
    have hvara_nn : 0 ≤ ∑ p : Fin d, wilsonVariance N L β (a₀ j p) := by
      refine Finset.sum_nonneg fun p _ => ?_
      exact wilsonExpectation_mono_cont β continuous_const
        (((ha₀_cont j p).sub continuous_const).pow 2) (fun _ => sq_nonneg _)
        |> le_trans (by rw [wilsonExpectation_const])
    have hvarB_nn : 0 ≤ ∑ p : Fin d, wilsonVariance N L β (B j p) := by
      refine Finset.sum_nonneg fun p _ => ?_
      exact wilsonExpectation_mono_cont β continuous_const
        (((hB_cont j p).sub continuous_const).pow 2) (fun _ => sq_nonneg _)
        |> le_trans (by rw [wilsonExpectation_const])
    calc
      (S_j j) ^ 2
          ≤ (∑ p : Fin d, sliceConnectedCorrelator N L β (a₀ j p) (2 * r)) *
              (∑ p : Fin d, wilsonVariance N L β (B j p)) := hpeel
      _ ≤ (ρ * ∑ p : Fin d, wilsonVariance N L β (a₀ j p)) *
            (∑ p : Fin d, wilsonVariance N L β (B j p)) :=
            mul_le_mul_of_nonneg_right hcorr_le hvarB_nn
      _ ≤ (ρ * ∑ p : Fin d, wilsonVariance N L β (a₀ j p)) * wilsonVariance N L β D :=
            mul_le_mul_of_nonneg_left (hB_var_sum_le j) (mul_nonneg hρ_nn hvara_nn)
      _ = (ρ * wilsonVariance N L β D) * ∑ p : Fin d, wilsonVariance N L β (a₀ j p) := by ring
  calc
    (∑ j ∈ Finset.range k, S_j j) ^ 2
        ≤ (k : ℝ) * ∑ j ∈ Finset.range k, (S_j j) ^ 2 := hcs_k
    _ ≤ (k : ℝ) * ∑ j ∈ Finset.range k,
          (ρ * wilsonVariance N L β D) * ∑ p : Fin d, wilsonVariance N L β (a₀ j p) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hSj_sq) (Nat.cast_nonneg k)
    _ = ((k : ℝ) * ρ * wilsonVariance N L β D) *
          (∑ j ∈ Finset.range k, ∑ p : Fin d, wilsonVariance N L β (a₀ j p)) := by
          rw [← Finset.mul_sum]; ring
    _ ≤ ((k : ℝ) * ρ * wilsonVariance N L β D) * 1 :=
          mul_le_mul_of_nonneg_left ha₀_var_sum_le_one
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hρ_nn) hvarD_nn)
    _ = (k : ℝ) * ρ * wilsonVariance N L β D := mul_one _

/-! ## 5. Constructive Single-Slice Witness Extraction from `k`-Cut Contraction-Product Peeling -/

/-- **Constructive Single-Slice Positive-Variance Witness Extraction**:
Whenever a `k`-cut zero-slice matrix contraction product `F` (`1 ≤ k`) has non-zero covariance
`Cov(F, D) ≠ 0` with an opposite-arc observable `D` (`0 < Var(D)`), there exists a continuous
zero-slice spatial observable `O` with strictly positive variance `0 < Var(O)` satisfying
`((Cov(F, D)² / (k * Var(D))) / 2) * Var(O) ≤ C_O(2 * r)`, and in fact for every `ρ' ≥ 0` with
`ρ' < Cov(F, D)² / (k * Var(D))` there exists a continuous zero-slice spatial observable `O`
with `0 < Var(O)` and `ρ' * Var(O) < C_O(2 * r)`. -/
theorem exists_zeroSlice_witness_lt_of_contractionProduct_cov {N d : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (β : ℝ)
    {r : ℕ} (hr : r ≤ M)
    {k : ℕ} (hk : 1 ≤ k) (u : ℕ → ZMod (L 0))
    (M₀ : ℕ → GaugeConfig N L → Matrix (Fin d) (Fin d) ℝ)
    (hM_zero : ∀ j p q, IsZeroSliceSpatialObservable (fun U => M₀ j U p q))
    (hM_cont : ∀ j p q, Continuous (fun U => M₀ j U p q))
    (hM_contr : ∀ j U (z : Fin d → ℝ),
      ∑ p : Fin d, ((M₀ j U *ᵥ z) p) ^ 2 ≤ ∑ p : Fin d, (z p) ^ 2)
    (v w : Fin d → ℝ)
    (hv : ∑ p : Fin d, (v p) ^ 2 ≤ 1)
    (hw : ∑ p : Fin d, (w p) ^ 2 ≤ 1)
    (D : GaugeConfig N L → ℝ) (hD_cont : Continuous D)
    (hD_supp : ∀ j < k, ∀ (U₁ U₂ : GaugeConfig N L),
      (∀ e : Link4D L, IsClosedPosHalfLink M e → U₁ e = U₂ e) →
        D (timeShiftConfig (-(u j + (r : ZMod (L 0)))) U₁) =
          D (timeShiftConfig (-(u j + (r : ZMod (L 0)))) U₂))
    (hu_later_supp : ∀ j m, j < m → m < k → ∀ p q (U₁ U₂ : GaugeConfig N L),
      (∀ e : Link4D L, IsClosedPosHalfLink M e → U₁ e = U₂ e) →
        M₀ m (timeShiftConfig (u m) (timeShiftConfig (-(u j + (r : ZMod (L 0)))) U₁)) p q =
          M₀ m (timeShiftConfig (u m) (timeShiftConfig (-(u j + (r : ZMod (L 0)))) U₂)) p q)
    (hvarD_pos : 0 < wilsonVariance N L β D)
    {ρ' : ℝ} (hρ'_nn : 0 ≤ ρ')
    (hρ'_lt : ρ' < (wilsonCovariance N L β
        (fun U => w ⬝ᵥ (sliceMatrixChain M₀ u 0 k U *ᵥ v)) D) ^ 2 /
      ((k : ℝ) * wilsonVariance N L β D)) :
    ∃ O : GaugeConfig N L → ℝ,
      IsZeroSliceSpatialObservable O ∧ Continuous O ∧
        0 < wilsonVariance N L β O ∧
        ρ' * wilsonVariance N L β O < sliceConnectedCorrelator N L β O (2 * r) := by
  by_contra hnone
  push Not at hnone
  have hbound : ∀ (O : GaugeConfig N L → ℝ),
      IsZeroSliceSpatialObservable O → Continuous O →
        sliceConnectedCorrelator N L β O (2 * r) ≤ ρ' * wilsonVariance N L β O := by
    intro O hO hO_cont
    have hvar_nn : 0 ≤ wilsonVariance N L β O :=
      wilsonExpectation_mono_cont β continuous_const
        ((hO_cont.sub continuous_const).pow 2) (fun _ => sq_nonneg _)
      |> le_trans (by rw [wilsonExpectation_const])
    by_cases hvpos : 0 < wilsonVariance N L β O
    · exact hnone O hO hO_cont hvpos
    · have hv0 : wilsonVariance N L β O = 0 := le_antisymm (not_lt.mp hvpos) hvar_nn
      let Ot : GaugeConfig N L → ℝ := fun U => O U - wilsonExpectation N L β O
      have hOt : Continuous Ot := hO_cont.sub continuous_const
      have hmono := wilsonExpectation_mono_cont β
        (f := fun U => Ot U * Ot (timeShiftConfig (((2 * r : ℕ) : ZMod (L 0))) U))
        (g := fun U => (1 / 2 : ℝ) * (Ot U) ^ 2 +
          (1 / 2 : ℝ) * (Ot (timeShiftConfig (((2 * r : ℕ) : ZMod (L 0))) U)) ^ 2)
        (hOt.mul (hOt.comp (continuous_timeShiftConfig _)))
        ((continuous_const.mul (hOt.pow 2)).add
          (continuous_const.mul ((hOt.comp (continuous_timeShiftConfig _)).pow 2)))
        fun U => by
          nlinarith [sq_nonneg (Ot U - Ot (timeShiftConfig (((2 * r : ℕ) : ZMod (L 0))) U))]
      rw [wilsonExpectation_add β
          (f := fun U => (1 / 2 : ℝ) * (Ot U) ^ 2)
          (g := fun U => (1 / 2 : ℝ) * (Ot (timeShiftConfig (((2 * r : ℕ) : ZMod (L 0))) U)) ^ 2)
          (continuous_const.mul (hOt.pow 2))
          (continuous_const.mul ((hOt.comp (continuous_timeShiftConfig _)).pow 2)),
        wilsonExpectation_const_mul, wilsonExpectation_const_mul,
        wilsonExpectation_timeShiftConfig β (((2 * r : ℕ) : ZMod (L 0))) (fun U => (Ot U) ^ 2)]
        at hmono
      unfold sliceConnectedCorrelator
      unfold wilsonVariance at hv0 ⊢
      dsimp only [Ot] at hmono
      rw [hv0] at hmono ⊢
      linarith
  have hpeel := wilsonCovariance_contractionProduct_halfCircle_sq_le
    heven β hr hρ'_nn hbound k u M₀ hM_zero hM_cont hM_contr v w hv hw D hD_cont hD_supp
    hu_later_supp
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdenom_pos : 0 < (k : ℝ) * wilsonVariance N L β D := mul_pos hk_pos hvarD_pos
  have hstrict : (k : ℝ) * ρ' * wilsonVariance N L β D <
      (wilsonCovariance N L β
        (fun U => w ⬝ᵥ (sliceMatrixChain M₀ u 0 k U *ᵥ v)) D) ^ 2 := by
    have := (lt_div_iff₀ hdenom_pos).mp hρ'_lt
    linarith
  linarith

/-! ## 6. Adjacent-Slice `L²`-Difference Identity & Unitary-Cap Reflection Doubling -/

/-- Exact adjacent-slice `L²`-difference identity
`𝔼[(O(T¹ U) - O(U))²] = 2 * (Var(O) - C_O(1))` (`1 - C_O(1)/Var(O) = 𝔼|O(X₁) - O(X₀)|² / (2 Var(O))`),
connecting 1-slice transfer variance estimates directly to the lag-1 deficit. -/
theorem wilsonExpectation_timeShift_one_sub_sq_eq_two_mul_deficit {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {O : GaugeConfig N L → ℝ} (hO_cont : Continuous O) :
    wilsonExpectation N L β
        (fun U => (O (timeShiftConfig (1 : ZMod (L 0)) U) - O U) ^ 2) =
      2 * (wilsonVariance N L β O - sliceConnectedCorrelator N L β O 1) := by
  let μ : ℝ := wilsonExpectation N L β O
  let Ot : GaugeConfig N L → ℝ := fun U => O U - μ
  have hOt_cont : Continuous Ot := hO_cont.sub continuous_const
  have hOt1_cont : Continuous (fun U => Ot (timeShiftConfig (1 : ZMod (L 0)) U)) :=
    hOt_cont.comp (continuous_timeShiftConfig _)
  have hexp :
      (fun U => (O (timeShiftConfig (1 : ZMod (L 0)) U) - O U) ^ 2) =
      fun U => ((Ot (timeShiftConfig (1 : ZMod (L 0)) U)) ^ 2 + (Ot U) ^ 2) +
        (-2 : ℝ) * (Ot U * Ot (timeShiftConfig (1 : ZMod (L 0)) U)) := by
    funext U; dsimp only [Ot]; ring
  rw [hexp,
    wilsonExpectation_add β
      (f := fun U => (Ot (timeShiftConfig (1 : ZMod (L 0)) U)) ^ 2 + (Ot U) ^ 2)
      (g := fun U => (-2 : ℝ) * (Ot U * Ot (timeShiftConfig (1 : ZMod (L 0)) U)))
      ((hOt1_cont.pow 2).add (hOt_cont.pow 2))
      (continuous_const.mul (hOt_cont.mul hOt1_cont)),
    wilsonExpectation_add β
      (f := fun U => (Ot (timeShiftConfig (1 : ZMod (L 0)) U)) ^ 2)
      (g := fun U => (Ot U) ^ 2)
      (hOt1_cont.pow 2) (hOt_cont.pow 2),
    wilsonExpectation_const_mul,
    wilsonExpectation_timeShiftConfig β (1 : ZMod (L 0)) (fun U => (Ot U) ^ 2)]
  unfold wilsonVariance sliceConnectedCorrelator
  dsimp only [Ot, μ]
  have hcast1 : (((1 : ℕ) : ZMod (L 0))) = (1 : ZMod (L 0)) := Nat.cast_one
  rw [hcast1]
  ring

/-- 1-slice adjacent `L²`-difference ratio window theorem:
if `𝔼[(O(T¹ U) - O(U))²] ≤ η * Var(O)` with `0 ≤ η ≤ 2` and `0 < Var(O)`,
then `osCorrelator N L β O m ≥ Var(O) * (1 - η / 2)^m` for all `1 ≤ m ≤ M`. -/
theorem osCorrelator_zeroSlice_ge_of_adjDiffSq {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O)
    (hvar_pos : 0 < wilsonVariance N L β O)
    {η : ℝ} (hη_nn : 0 ≤ η) (hη_le2 : η ≤ 2)
    (hadj : wilsonExpectation N L β
        (fun U => (O (timeShiftConfig (1 : ZMod (L 0)) U) - O U) ^ 2) ≤
      η * wilsonVariance N L β O)
    {m : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    wilsonVariance N L β O * (1 - η / 2) ^ m ≤ osCorrelator N L β O m := by
  set v := wilsonVariance N L β O
  have hid := wilsonExpectation_timeShift_one_sub_sq_eq_two_mul_deficit β hO_cont
  have hcorr_eq : sliceConnectedCorrelator N L β O 1 = osCorrelator N L β O 1 :=
    (osCorrelator_eq_sliceConnectedCorrelator heven β hO hO_cont 1).symm
  have hdef : v - osCorrelator N L β O 1 ≤ (η / 2) * v := by
    rw [hid, hcorr_eq] at hadj
    linarith
  have hδ_nn : 0 ≤ (η / 2) * v := mul_nonneg (by linarith) (le_of_lt hvar_pos)
  have hδ_lev : (η / 2) * v ≤ v := by nlinarith
  have h := osCorrelator_zeroSlice_ge_of_lagOneDeficit
    heven hM2 hβ hO hO_gauge hO_cont hvar_pos (le_refl v) hδ_nn hδ_lev hdef hm1 hmM
  have hratio : ((η / 2) * v) / v = η / 2 := mul_div_cancel_right₀ (η / 2) (ne_of_gt hvar_pos)
  rwa [hratio] at h

private theorem wilsonExpectationC_re_eq {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {f : GaugeConfig N L → ℂ} (hf : Continuous f) :
    (wilsonExpectationC N L β f).re = wilsonExpectation N L β (fun U => (f U).re) := by
  have hdecomp : f = fun U => (((f U).re : ℝ) : ℂ) + Complex.I * (((f U).im : ℝ) : ℂ) := by
    funext U
    exact (Complex.re_add_im (f U)).symm.trans (by ring)
  have hre_cont : Continuous (fun U => (((f U).re : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp hf)
  have him_cont : Continuous (fun U => Complex.I * (((f U).im : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (Complex.continuous_im.comp hf))
  conv_lhs => rw [hdecomp]
  rw [wilsonExpectationC_add β hre_cont him_cont, wilsonExpectationC_const_mul,
    wilsonExpectationC_ofReal, wilsonExpectationC_ofReal]
  simp

/-- **General Unitary-Cap Reflection Doubling Inequality (`w(r, s)² ≤ w(2r, s)`)**:
For `1 ≤ N`, let `Γ_pos : GaugeConfig N L → Matrix (Fin N) (Fin N) ℂ` be any continuous matrix
functional supported in the closed positive half-circle `IsClosedPosHalfLink M`, and let
`S₀ : GaugeConfig N L → Matrix (Fin N) (Fin N) ℂ` be any continuous unitary-valued zero-slice
spatial cap (`∀ U, (S₀ U)ᴴ * S₀ U = 1`, e.g., a straight spatial segment or a 3D stout-flowed
spatial transporter on slice `t = 0`). Then
`0 ≤ 𝔼[(1/N) Re Tr((Γ_pos (Θ U))ᴴ * Γ_pos U)]` and
`(𝔼[(1/N) Re Tr(Γ_pos U * (S₀ U)ᴴ)])² ≤ 𝔼[(1/N) Re Tr((Γ_pos (Θ U))ᴴ * Γ_pos U)]`. -/
theorem wilsonExpectation_unitaryCap_reflection_doubling {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (β : ℝ)
    (Γ_pos S₀ : GaugeConfig N L → Matrix (Fin N) (Fin N) ℂ)
    (hΓ_cont : ∀ p q, Continuous (fun U => Γ_pos U p q))
    (hS_cont : ∀ p q, Continuous (fun U => S₀ U p q))
    (hΓ_supp : ∀ p q (U₁ U₂ : GaugeConfig N L),
      (∀ e : Link4D L, IsClosedPosHalfLink M e → U₁ e = U₂ e) →
        Γ_pos U₁ p q = Γ_pos U₂ p q)
    (hS_zero_re : ∀ p q, IsZeroSliceSpatialObservable (fun U => (S₀ U p q).re))
    (hS_zero_im : ∀ p q, IsZeroSliceSpatialObservable (fun U => (S₀ U p q).im))
    (hS_unitary : ∀ U, (S₀ U)ᴴ * S₀ U = 1) :
    0 ≤ wilsonExpectation N L β
          (fun U => ((Matrix.trace ((Γ_pos (siteReflectConfig U))ᴴ * Γ_pos U)).re) / (N : ℝ)) ∧
      (wilsonExpectation N L β
          (fun U => ((Matrix.trace (Γ_pos U * (S₀ U)ᴴ)).re) / (N : ℝ))) ^ 2 ≤
        wilsonExpectation N L β
          (fun U => ((Matrix.trace ((Γ_pos (siteReflectConfig U))ᴴ * Γ_pos U)).re) / (N : ℝ)) := by
  let F : Fin N × Fin N → GaugeConfig N L → ℂ :=
    fun pq U => (Γ_pos U * (S₀ U)ᴴ) pq.1 pq.2
  let G : Fin N × Fin N → GaugeConfig N L → ℂ :=
    fun pq _ => (1 : Matrix (Fin N) (Fin N) ℂ) pq.1 pq.2
  have hF_cont : ∀ pq, Continuous (F pq) := by
    intro pq
    have hpt : F pq = fun U => ∑ k : Fin N, Γ_pos U pq.1 k * star (S₀ U pq.2 k) := by
      funext U; simp [F, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hpt]
    exact continuous_finsetSum _ fun k _ =>
      (hΓ_cont pq.1 k).mul (continuous_star.comp (hS_cont pq.2 k))
  have hG_cont : ∀ pq, Continuous (G pq) := fun _ => continuous_const
  have hS_closed : ∀ p q (U₁ U₂ : GaugeConfig N L),
      (∀ e : Link4D L, IsClosedPosHalfLink M e → U₁ e = U₂ e) →
        S₀ U₁ p q = S₀ U₂ p q := by
    intro p q U₁ U₂ heq
    have hre := (hS_zero_re p q).shifted_congr_closedPosHalf heven (Nat.zero_le M) heq
    have him := (hS_zero_im p q).shifted_congr_closedPosHalf heven (Nat.zero_le M) heq
    simp only [Nat.cast_zero, timeShiftConfig_zero] at hre him
    exact Complex.ext hre him
  have hF_supp : ∀ pq U₁ U₂,
      (∀ e, IsClosedPosHalfLink M e → U₁ e = U₂ e) → F pq U₁ = F pq U₂ := by
    intro pq U₁ U₂ heq
    simp only [F, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hΓ_supp pq.1 k U₁ U₂ heq, hS_closed pq.2 k U₁ U₂ heq]
  have hG_supp : ∀ pq U₁ U₂,
      (∀ e, IsClosedPosHalfLink M e → U₁ e = U₂ e) → G pq U₁ = G pq U₂ :=
    fun _ _ _ _ => rfl
  have hcs := wilsonExpectationC_siteReflect_cauchy_schwarz
    heven β F G hF_cont hG_cont hF_supp hG_supp
  have hS_refl : ∀ U, S₀ (siteReflectConfig U) = S₀ U := by
    intro U
    ext p q
    exact Complex.ext
      ((hS_zero_re p q).siteReflectConfig_eq heven U)
      ((hS_zero_im p q).siteReflectConfig_eq heven U)
  have hsum_F_diag_pt : ∀ U,
      (∑ pq : Fin N × Fin N, star (F pq (siteReflectConfig U)) * F pq U) =
        Matrix.trace ((Γ_pos (siteReflectConfig U))ᴴ * Γ_pos U) := by
    intro U
    have h1 :
        (∑ pq : Fin N × Fin N, star (F pq (siteReflectConfig U)) * F pq U) =
          Matrix.trace ((Γ_pos (siteReflectConfig U) * (S₀ (siteReflectConfig U))ᴴ)ᴴ *
            (Γ_pos U * (S₀ U)ᴴ)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [F, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [h1, hS_refl U]
    have hmul :
        (Γ_pos (siteReflectConfig U) * (S₀ U)ᴴ)ᴴ * (Γ_pos U * (S₀ U)ᴴ) =
          (S₀ U * ((Γ_pos (siteReflectConfig U))ᴴ * Γ_pos U)) * (S₀ U)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hS_unitary U, Matrix.one_mul]
  have hsum_G_diag_pt : ∀ U : GaugeConfig N L,
      (∑ pq : Fin N × Fin N, star (G pq (siteReflectConfig U)) * G pq U) = (N : ℂ) := by
    intro U
    rw [Fintype.sum_prod_type]
    have hrow : ∀ p : Fin N,
        (∑ q : Fin N, star (G (p, q) (siteReflectConfig U)) * G (p, q) U) = 1 := by
      intro p
      rw [Finset.sum_eq_single p]
      · simp [G]
      · intro q _ hqp; simp [G, Matrix.one_apply, Ne.symm hqp]
      · intro hp; exact False.elim (hp (Finset.mem_univ p))
    simp_rw [hrow]
    simp
  have hsum_cross_pt : ∀ U : GaugeConfig N L,
      (∑ pq : Fin N × Fin N, star (F pq (siteReflectConfig U)) * G pq U) =
        star (Matrix.trace (Γ_pos (siteReflectConfig U) * (S₀ U)ᴴ)) := by
    intro U
    rw [Fintype.sum_prod_type]
    have hrow : ∀ p : Fin N,
        (∑ q : Fin N, star (F (p, q) (siteReflectConfig U)) * G (p, q) U) =
          star (F (p, p) (siteReflectConfig U)) := by
      intro p
      rw [Finset.sum_eq_single p]
      · simp [G]
      · intro q _ hqp; simp [G, Matrix.one_apply, Ne.symm hqp]
      · intro hp; exact False.elim (hp (Finset.mem_univ p))
    simp_rw [hrow]
    simp only [F, hS_refl U, Matrix.trace, Matrix.diag_apply, star_sum]
  have htr_F_cont : Continuous (fun U => Matrix.trace ((Γ_pos (siteReflectConfig U))ᴴ * Γ_pos U)) := by
    have hpt : (fun U => Matrix.trace ((Γ_pos (siteReflectConfig U))ᴴ * Γ_pos U)) =
        fun U => ∑ p : Fin N, ∑ q : Fin N,
          star (Γ_pos (siteReflectConfig U) q p) * Γ_pos U q p := by
      funext U; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hpt]
    exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
      (continuous_star.comp ((hΓ_cont q p).comp continuous_siteReflectConfig)).mul (hΓ_cont q p)
  have htr_cross_cont :
      Continuous (fun U => star (Matrix.trace (Γ_pos (siteReflectConfig U) * (S₀ U)ᴴ))) := by
    have hpt : (fun U => star (Matrix.trace (Γ_pos (siteReflectConfig U) * (S₀ U)ᴴ))) =
        fun U => star (∑ p : Fin N, ∑ q : Fin N,
          Γ_pos (siteReflectConfig U) p q * star (S₀ U p q)) := by
      funext U; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hpt]
    exact continuous_star.comp (continuous_finsetSum _ fun p _ =>
      continuous_finsetSum _ fun q _ =>
        ((hΓ_cont p q).comp continuous_siteReflectConfig).mul (continuous_star.comp (hS_cont p q)))
  have hF_diag_eq :
      (∑ pq : Fin N × Fin N,
          (wilsonExpectationC N L β (fun U => star (F pq (siteReflectConfig U)) * F pq U)).re) =
        wilsonExpectation N L β
          (fun U => (Matrix.trace ((Γ_pos (siteReflectConfig U))ᴴ * Γ_pos U)).re) := by
    have hsumC :
        (∑ pq : Fin N × Fin N,
            wilsonExpectationC N L β (fun U => star (F pq (siteReflectConfig U)) * F pq U)) =
          wilsonExpectationC N L β
            (fun U => Matrix.trace ((Γ_pos (siteReflectConfig U))ᴴ * Γ_pos U)) := by
      rw [← wilsonExpectationC_finsetSum Finset.univ β
        (fun pq U => star (F pq (siteReflectConfig U)) * F pq U) fun pq _ =>
        (continuous_star.comp ((hF_cont pq).comp continuous_siteReflectConfig)).mul (hF_cont pq)]
      congr 1; funext U; exact hsum_F_diag_pt U
    have hre := congrArg Complex.re hsumC
    rw [Complex.re_sum] at hre
    rw [hre, wilsonExpectationC_re_eq β htr_F_cont]
  have hG_diag_eq :
      (∑ pq : Fin N × Fin N,
          (wilsonExpectationC N L β (fun U => star (G pq (siteReflectConfig U)) * G pq U)).re) =
        (N : ℝ) := by
    have hsumC :
        (∑ pq : Fin N × Fin N,
            wilsonExpectationC N L β (fun U => star (G pq (siteReflectConfig U)) * G pq U)) =
          (N : ℂ) := by
      rw [← wilsonExpectationC_finsetSum Finset.univ β
        (fun pq U => star (G pq (siteReflectConfig U)) * G pq U) fun pq _ =>
        (continuous_star.comp ((hG_cont pq).comp continuous_siteReflectConfig)).mul (hG_cont pq)]
      have hpt : (fun U => ∑ pq : Fin N × Fin N, star (G pq (siteReflectConfig U)) * G pq U) =
          fun _ => (((N : ℝ) : ℂ)) := by funext U; simpa using hsum_G_diag_pt U
      rw [hpt, wilsonExpectationC_ofReal, wilsonExpectation_const]
      simp
    have hre := congrArg Complex.re hsumC
    rw [Complex.re_sum] at hre
    simpa using hre
  have hcross_re :
      (∑ pq : Fin N × Fin N,
          wilsonExpectationC N L β (fun U => star (F pq (siteReflectConfig U)) * G pq U)).re =
        wilsonExpectation N L β
          (fun U => (Matrix.trace (Γ_pos U * (S₀ U)ᴴ)).re) := by
    have hsumC :
        (∑ pq : Fin N × Fin N,
            wilsonExpectationC N L β (fun U => star (F pq (siteReflectConfig U)) * G pq U)) =
          wilsonExpectationC N L β
            (fun U => star (Matrix.trace (Γ_pos (siteReflectConfig U) * (S₀ U)ᴴ))) := by
      rw [← wilsonExpectationC_finsetSum Finset.univ β
        (fun pq U => star (F pq (siteReflectConfig U)) * G pq U) fun pq _ =>
        (continuous_star.comp ((hF_cont pq).comp continuous_siteReflectConfig)).mul continuous_const]
      congr 1; funext U; exact hsum_cross_pt U
    have hre := congrArg Complex.re hsumC
    rw [hre, wilsonExpectationC_re_eq β htr_cross_cont]
    have hpt_re :
        (fun U => (star (Matrix.trace (Γ_pos (siteReflectConfig U) * (S₀ U)ᴴ))).re) =
          fun U => (Matrix.trace (Γ_pos (siteReflectConfig U) * (S₀ (siteReflectConfig U))ᴴ)).re := by
      funext U; rw [hS_refl U, Complex.star_def, Complex.conj_re]
    rw [hpt_re]
    exact wilsonExpectation_siteReflectConfig β
      (fun U => (Matrix.trace (Γ_pos U * (S₀ U)ᴴ)).re)
  have hF_diag_nn :
      0 ≤ ∑ pq : Fin N × Fin N,
          (wilsonExpectationC N L β (fun U => star (F pq (siteReflectConfig U)) * F pq U)).re :=
    Finset.sum_nonneg fun pq _ =>
      (wilsonExpectationC_siteReflect_pos heven β (hF_cont pq) (hF_supp pq)).2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2r_nn :
      0 ≤ wilsonExpectation N L β
          (fun U => ((Matrix.trace ((Γ_pos (siteReflectConfig U))ᴴ * Γ_pos U)).re) / (N : ℝ)) := by
    have hpt :
        (fun U => ((Matrix.trace ((Γ_pos (siteReflectConfig U))ᴴ * Γ_pos U)).re) / (N : ℝ)) =
          fun U => (1 / (N : ℝ)) * (Matrix.trace ((Γ_pos (siteReflectConfig U))ᴴ * Γ_pos U)).re := by
      funext U; ring
    rw [hpt, wilsonExpectation_const_mul, ← hF_diag_eq]
    exact mul_nonneg (by positivity) hF_diag_nn
  refine ⟨h2r_nn, ?_⟩
  have hre_sq_le_norm :
      (wilsonExpectation N L β (fun U => (Matrix.trace (Γ_pos U * (S₀ U)ᴴ)).re)) ^ 2 ≤
        ‖∑ pq : Fin N × Fin N,
          wilsonExpectationC N L β (fun U => star (F pq (siteReflectConfig U)) * G pq U)‖ ^ 2 := by
    rw [← hcross_re, Complex.sq_norm, Complex.normSq_apply]
    set z := ∑ pq : Fin N × Fin N,
      wilsonExpectationC N L β (fun U => star (F pq (siteReflectConfig U)) * G pq U)
    nlinarith [sq_nonneg z.im]
  have hraw :
      (wilsonExpectation N L β (fun U => (Matrix.trace (Γ_pos U * (S₀ U)ᴴ)).re)) ^ 2 ≤
        wilsonExpectation N L β
          (fun U => (Matrix.trace ((Γ_pos (siteReflectConfig U))ᴴ * Γ_pos U)).re) * (N : ℝ) := by
    calc
      (wilsonExpectation N L β (fun U => (Matrix.trace (Γ_pos U * (S₀ U)ᴴ)).re)) ^ 2
          ≤ ‖∑ pq : Fin N × Fin N,
              wilsonExpectationC N L β (fun U => star (F pq (siteReflectConfig U)) * G pq U)‖ ^ 2 :=
            hre_sq_le_norm
      _ ≤ (∑ pq : Fin N × Fin N,
            (wilsonExpectationC N L β (fun U => star (F pq (siteReflectConfig U)) * F pq U)).re) *
          (∑ pq : Fin N × Fin N,
            (wilsonExpectationC N L β (fun U => star (G pq (siteReflectConfig U)) * G pq U)).re) :=
            hcs
      _ = wilsonExpectation N L β
            (fun U => (Matrix.trace ((Γ_pos (siteReflectConfig U))ᴴ * Γ_pos U)).re) * (N : ℝ) := by
            rw [hF_diag_eq, hG_diag_eq]
  have hdiv1 :
      wilsonExpectation N L β (fun U => ((Matrix.trace (Γ_pos U * (S₀ U)ᴴ)).re) / (N : ℝ)) =
        (1 / (N : ℝ)) * wilsonExpectation N L β (fun U => (Matrix.trace (Γ_pos U * (S₀ U)ᴴ)).re) := by
    have hpt :
        (fun U => ((Matrix.trace (Γ_pos U * (S₀ U)ᴴ)).re) / (N : ℝ)) =
          fun U => (1 / (N : ℝ)) * (Matrix.trace (Γ_pos U * (S₀ U)ᴴ)).re := by
      funext U; ring
    rw [hpt, wilsonExpectation_const_mul]
  have hdiv2 :
      wilsonExpectation N L β
          (fun U => ((Matrix.trace ((Γ_pos (siteReflectConfig U))ᴴ * Γ_pos U)).re) / (N : ℝ)) =
        (1 / (N : ℝ)) * wilsonExpectation N L β
          (fun U => (Matrix.trace ((Γ_pos (siteReflectConfig U))ᴴ * Γ_pos U)).re) := by
    have hpt :
        (fun U => ((Matrix.trace ((Γ_pos (siteReflectConfig U))ᴴ * Γ_pos U)).re) / (N : ℝ)) =
          fun U => (1 / (N : ℝ)) * (Matrix.trace ((Γ_pos (siteReflectConfig U))ᴴ * Γ_pos U)).re := by
      funext U; ring
    rw [hpt, wilsonExpectation_const_mul]
  rw [hdiv1, hdiv2]
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hN2_pos : 0 < (N : ℝ) ^ 2 := sq_pos_of_pos hN_pos
  calc
    ((1 / (N : ℝ)) * wilsonExpectation N L β (fun U => (Matrix.trace (Γ_pos U * (S₀ U)ᴴ)).re)) ^ 2
        = (wilsonExpectation N L β (fun U => (Matrix.trace (Γ_pos U * (S₀ U)ᴴ)).re)) ^ 2 /
            (N : ℝ) ^ 2 := by ring
    _ ≤ (wilsonExpectation N L β
          (fun U => (Matrix.trace ((Γ_pos (siteReflectConfig U))ᴴ * Γ_pos U)).re) * (N : ℝ)) /
          (N : ℝ) ^ 2 := div_le_div_of_nonneg_right hraw (le_of_lt hN2_pos)
    _ = (1 / (N : ℝ)) * wilsonExpectation N L β
          (fun U => (Matrix.trace ((Γ_pos (siteReflectConfig U))ᴴ * Γ_pos U)).re) := by
          field_simp [hN_ne]

end TruthMines.YangMills4DMassGap
