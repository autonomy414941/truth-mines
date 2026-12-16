module

public import TruthMines.YangMills4DMassGap.PlaquetteIncidence
public import TruthMines.YangMills4DMassGap.TimeShiftAndZeroSlice

/-!
# All-`β` 4D `SU(N)` Connected Slice-Correlator OS Hankel Positivity, Variance Ceiling & Log-Convexity

Establishes across **all couplings `β ∈ ℝ`** and all `N` on even-time 4D periodic tori `L 0 = 2 * M`:
- **Connected Slice-Correlator OS Hankel Matrix Positivity**
  (`sliceConnectedCorrelator_hankel_sampled_complex_nonneg`,
  `sliceConnectedCorrelator_hankel_complex_nonneg`, `sliceConnectedCorrelator_hankel_real_nonneg`):
  `0 ≤ (∑ i, ∑ j, star (c i) * c j * (C_O(τ i + τ j) : ℂ)).re` for all `K : ℕ`, time samples
  `τ : Fin (K + 1) → ℕ` with `∀ j, τ j ≤ M`, and `c : Fin (K + 1) → ℂ`;
- **Uniform Zero-Time Gibbs Variance Ceiling & Even-Time Spectral Positivity**
  (`abs_sliceConnectedCorrelator_le_zero`, `sliceConnectedCorrelator_even_nonneg`):
  `|C_O(τ)| ≤ C_O(0)` for all `τ : ℕ`, and `0 ≤ C_O(2t) ≤ C_O(0)` for all `t ≤ M`;
- **Two-Point Hankel Cauchy–Schwarz & Three-Point Log-Convexity**
  (`sliceConnectedCorrelator_hankel_cauchy_schwarz`, `sliceConnectedCorrelator_even_logConvex`):
  `C_O(a + b)² ≤ C_O(2a) * C_O(2b)` (`a, b ≤ M`) and `C_O(2t)² ≤ C_O(2(t - 1)) * C_O(2(t + 1))`;
- **Gauge-Invariant Single-Plane and Cubic-Rotation-Symmetric Zero-Slice Spatial Plaquette Witnesses**
  (`zeroSliceSpatialPlaquette`, `zeroSliceCubicScalarPlaquette`,
  `zeroSliceCubicScalarPlaquette_pullSpatialPerm`,
  `sliceConnectedCorrelator_zeroSliceCubicScalarPlaquette_spatialPerm`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 3: All-`β` OS Hankel Matrix Positivity, Variance Ceiling & 3-Point Log-Convexity -/

/-- Cross-reflection identity equating `⟨(Õ ∘ shift_i ∘ Θ) * (Õ ∘ shift_j)⟩` to `C_O(i + j)`. -/
private theorem wilsonExpectationC_reflect_shifted_eq_correlator {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (β : ℝ) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O) (i j : ℕ) :
    wilsonExpectationC N L β (fun U =>
      (((O (timeShiftConfig (i : ZMod (L 0)) (siteReflectConfig U)) -
          wilsonExpectation N L β O : ℝ) : ℂ)) *
      (((O (timeShiftConfig (j : ZMod (L 0)) U) -
          wilsonExpectation N L β O : ℝ) : ℂ))) =
    (sliceConnectedCorrelator N L β O (i + j) : ℂ) := by
  set Otilde : GaugeConfig N L → ℝ := fun U => O U - wilsonExpectation N L β O
  have hOtilde : IsZeroSliceSpatialObservable Otilde := hO.sub_const _
  have hrefl : ∀ U : GaugeConfig N L,
      Otilde (timeShiftConfig (i : ZMod (L 0)) (siteReflectConfig U)) =
        Otilde (timeShiftConfig (-(i : ZMod (L 0))) U) := by
    intro U
    have hcomm := siteReflectConfig_timeShiftConfig (-(i : ZMod (L 0))) U
    rw [neg_neg] at hcomm
    rw [← hcomm]
    exact hOtilde.siteReflectConfig_eq heven _
  have hpt : (fun U : GaugeConfig N L =>
      ((Otilde (timeShiftConfig (i : ZMod (L 0)) (siteReflectConfig U)) : ℝ) : ℂ) *
        ((Otilde (timeShiftConfig (j : ZMod (L 0)) U) : ℝ) : ℂ)) =
      fun U => (((Otilde (timeShiftConfig (-(i : ZMod (L 0))) U) *
        Otilde (timeShiftConfig (j : ZMod (L 0)) U) : ℝ)) : ℂ) := by
    funext U
    rw [hrefl U]
    push_cast
    rfl
  change wilsonExpectationC N L β (fun U =>
    ((Otilde (timeShiftConfig (i : ZMod (L 0)) (siteReflectConfig U)) : ℝ) : ℂ) *
      ((Otilde (timeShiftConfig (j : ZMod (L 0)) U) : ℝ) : ℂ)) = _
  rw [hpt, wilsonExpectationC_ofReal]
  congr 1
  rw [← wilsonExpectation_timeShiftConfig β (i : ZMod (L 0))]
  unfold sliceConnectedCorrelator
  congr 1
  funext U
  have h1 : timeShiftConfig (-(i : ZMod (L 0))) (timeShiftConfig (i : ZMod (L 0)) U) = U := by
    rw [timeShiftConfig_add, add_neg_cancel, timeShiftConfig_zero]
  have h2 : timeShiftConfig (j : ZMod (L 0)) (timeShiftConfig (i : ZMod (L 0)) U) =
      timeShiftConfig (((i + j : ℕ) : ZMod (L 0))) U := by
    rw [timeShiftConfig_add, Nat.cast_add]
  rw [h1, h2]

/-- **All-`β` Sampled Connected Slice-Correlator OS Hankel Matrix Positivity (Complex Form)**:
For every continuous zero-slice spatial observable `O` on an even-time 4D torus `L 0 = 2 * M`,
every order `K : ℕ`, every time-sample family `τ : Fin (K + 1) → ℕ` with `∀ j, τ j ≤ M`, and every
weight vector `c : Fin (K + 1) → ℂ`,
`0 ≤ (∑ i, ∑ j, star (c i) * c j * (sliceConnectedCorrelator N L β O (τ i + τ j) : ℂ)).re`
and the imaginary part vanishes. -/
theorem sliceConnectedCorrelator_hankel_sampled_complex_nonneg {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (β : ℝ) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_cont : Continuous O) {K : ℕ} (τ : Fin (K + 1) → ℕ) (hτM : ∀ j, τ j ≤ M)
    (c : Fin (K + 1) → ℂ) :
    (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        star (c i) * c j * (sliceConnectedCorrelator N L β O (τ i + τ j) : ℂ)).im = 0 ∧
      0 ≤ (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        star (c i) * c j * (sliceConnectedCorrelator N L β O (τ i + τ j) : ℂ)).re := by
  let Otilde : GaugeConfig N L → ℝ := fun U => O U - wilsonExpectation N L β O
  have hOtilde : IsZeroSliceSpatialObservable Otilde := hO.sub_const _
  have hOtilde_cont : Continuous Otilde := hO_cont.sub continuous_const
  let F : GaugeConfig N L → ℂ := fun U =>
    ∑ j : Fin (K + 1), c j * ((Otilde (timeShiftConfig (τ j : ZMod (L 0)) U) : ℝ) : ℂ)
  have hF_cont : Continuous F := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.mul
      (Complex.continuous_ofReal.comp (hOtilde_cont.comp (continuous_timeShiftConfig _)))
  have hF_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsClosedPosHalfLink M e → U₁ e = U₂ e) → F U₁ = F U₂ := by
    intro U₁ U₂ heq
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hOtilde.shifted_congr_closedPosHalf heven (hτM j) heq]
  have hRP := wilsonExpectationC_siteReflect_pos heven β hF_cont hF_supp
  have hexpand :
      wilsonExpectationC N L β (fun U => star (F (siteReflectConfig U)) * F U) =
        ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          star (c i) * c j * (sliceConnectedCorrelator N L β O (τ i + τ j) : ℂ) := by
    have hpt : (fun U : GaugeConfig N L => star (F (siteReflectConfig U)) * F U) =
        fun U => ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          (star (c i) * c j) *
            (((Otilde (timeShiftConfig (τ i : ZMod (L 0)) (siteReflectConfig U)) : ℝ) : ℂ) *
              ((Otilde (timeShiftConfig (τ j : ZMod (L 0)) U) : ℝ) : ℂ)) := by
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
          wilsonExpectationC_reflect_shifted_eq_correlator heven β hO (τ i) (τ j)]
      · intro j _
        exact continuous_const.mul
          ((Complex.continuous_ofReal.comp
              (hOtilde_cont.comp ((continuous_timeShiftConfig _).comp continuous_siteReflectConfig))).mul
            (Complex.continuous_ofReal.comp (hOtilde_cont.comp (continuous_timeShiftConfig _))))
    · intro i _
      refine continuous_finsetSum _ fun j _ => ?_
      exact continuous_const.mul
        ((Complex.continuous_ofReal.comp
            (hOtilde_cont.comp ((continuous_timeShiftConfig _).comp continuous_siteReflectConfig))).mul
          (Complex.continuous_ofReal.comp (hOtilde_cont.comp (continuous_timeShiftConfig _))))
  rwa [hexpand] at hRP

/-- **All-`β` Connected Slice-Correlator OS Hankel Matrix Positivity (Complex Form)**:
For every continuous zero-slice spatial observable `O` on an even-time 4D torus `L 0 = 2 * M`,
every horizon `K ≤ M`, and every `c : Fin (K + 1) → ℂ`,
`0 ≤ (∑ i, ∑ j, star (c i) * c j * (sliceConnectedCorrelator N L β O (i + j) : ℂ)).re`
and the imaginary part vanishes. -/
theorem sliceConnectedCorrelator_hankel_complex_nonneg {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (β : ℝ) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_cont : Continuous O) {K : ℕ} (hKM : K ≤ M) (c : Fin (K + 1) → ℂ) :
    (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        star (c i) * c j * (sliceConnectedCorrelator N L β O (i.1 + j.1) : ℂ)).im = 0 ∧
      0 ≤ (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        star (c i) * c j * (sliceConnectedCorrelator N L β O (i.1 + j.1) : ℂ)).re :=
  sliceConnectedCorrelator_hankel_sampled_complex_nonneg heven β hO hO_cont
    (fun j => j.1) (fun j => le_trans (Nat.le_of_lt_succ j.2) hKM) c

/-- **All-`β` Connected Slice-Correlator OS Hankel Matrix Positivity (Real Form)**:
`0 ≤ ∑ i, ∑ j, w i * w j * sliceConnectedCorrelator N L β O (i + j)` for all `w : Fin (K + 1) → ℝ`. -/
theorem sliceConnectedCorrelator_hankel_real_nonneg {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (β : ℝ) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_cont : Continuous O) {K : ℕ} (hKM : K ≤ M) (w : Fin (K + 1) → ℝ) :
    0 ≤ ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
      w i * w j * sliceConnectedCorrelator N L β O (i.1 + j.1) := by
  have hC := (sliceConnectedCorrelator_hankel_complex_nonneg heven β hO hO_cont hKM
    (fun i => (w i : ℂ))).2
  have hcast :
      (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        star ((w i : ℂ)) * (w j : ℂ) *
          (sliceConnectedCorrelator N L β O (i.1 + j.1) : ℂ)).re =
      ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        w i * w j * sliceConnectedCorrelator N L β O (i.1 + j.1) := by
    simp only [Complex.star_def, Complex.conj_ofReal]
    norm_cast
  rwa [hcast] at hC

/-- **Uniform Zero-Time Gibbs Variance Ceiling**:
On **every** finite 4D periodic torus `L` and at **every** coupling `β ∈ ℝ` and lag `τ : ℕ`,
`|sliceConnectedCorrelator N L β O τ| ≤ sliceConnectedCorrelator N L β O 0`. -/
theorem abs_sliceConnectedCorrelator_le_zero {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {O : GaugeConfig N L → ℝ} (hO_cont : Continuous O) (τ : ℕ) :
    |sliceConnectedCorrelator N L β O τ| ≤ sliceConnectedCorrelator N L β O 0 := by
  let Otilde : GaugeConfig N L → ℝ := fun U => O U - wilsonExpectation N L β O
  have hOt_cont : Continuous Otilde := hO_cont.sub continuous_const
  have hOt_shift_cont : Continuous (fun U => Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) :=
    hOt_cont.comp (continuous_timeShiftConfig _)
  have hexp_nonneg : ∀ g : GaugeConfig N L → ℝ, (∀ U, 0 ≤ g U) →
      0 ≤ wilsonExpectation N L β g := by
    intro g hg
    unfold wilsonExpectation
    refine div_nonneg (integral_nonneg fun U => ?_) (le_of_lt (partitionFunction_pos N L β))
    exact mul_nonneg (hg U) (le_of_lt (boltzmannWeight_pos β U))
  have h0_eq : wilsonExpectation N L β (fun U => Otilde U * Otilde U) =
      sliceConnectedCorrelator N L β O 0 := by
    unfold sliceConnectedCorrelator
    simp [Otilde, timeShiftConfig_zero]
  have hτ_sq_eq :
      wilsonExpectation N L β
        (fun U => Otilde (timeShiftConfig (τ : ZMod (L 0)) U) *
          Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) =
      sliceConnectedCorrelator N L β O 0 := by
    rw [wilsonExpectation_timeShiftConfig β (τ : ZMod (L 0)) (fun U => Otilde U * Otilde U), h0_eq]
  have hminus : 0 ≤ wilsonExpectation N L β
      (fun U => (Otilde U - Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) ^ 2) :=
    hexp_nonneg _ fun U => sq_nonneg _
  have hminus_exp :
      wilsonExpectation N L β
        (fun U => (Otilde U - Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) ^ 2) =
      2 * sliceConnectedCorrelator N L β O 0 - 2 * sliceConnectedCorrelator N L β O τ := by
    have hpt : (fun U => (Otilde U - Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) ^ 2) =
        fun U => (Otilde U * Otilde U +
            Otilde (timeShiftConfig (τ : ZMod (L 0)) U) *
              Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) +
          (-2) * (Otilde U * Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) := by
      funext U; ring
    rw [hpt,
      wilsonExpectation_add β
        (f := fun U => Otilde U * Otilde U +
          Otilde (timeShiftConfig (τ : ZMod (L 0)) U) *
            Otilde (timeShiftConfig (τ : ZMod (L 0)) U))
        (g := fun U => (-2) * (Otilde U * Otilde (timeShiftConfig (τ : ZMod (L 0)) U)))
        ((hOt_cont.mul hOt_cont).add (hOt_shift_cont.mul hOt_shift_cont))
        (continuous_const.mul (hOt_cont.mul hOt_shift_cont)),
      wilsonExpectation_add β
        (f := fun U => Otilde U * Otilde U)
        (g := fun U => Otilde (timeShiftConfig (τ : ZMod (L 0)) U) *
          Otilde (timeShiftConfig (τ : ZMod (L 0)) U))
        (hOt_cont.mul hOt_cont) (hOt_shift_cont.mul hOt_shift_cont),
      wilsonExpectation_const_mul, h0_eq, hτ_sq_eq]
    change (sliceConnectedCorrelator N L β O 0 + sliceConnectedCorrelator N L β O 0) +
      (-2) * sliceConnectedCorrelator N L β O τ = _
    ring
  have hplus : 0 ≤ wilsonExpectation N L β
      (fun U => (Otilde U + Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) ^ 2) :=
    hexp_nonneg _ fun U => sq_nonneg _
  have hplus_exp :
      wilsonExpectation N L β
        (fun U => (Otilde U + Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) ^ 2) =
      2 * sliceConnectedCorrelator N L β O 0 + 2 * sliceConnectedCorrelator N L β O τ := by
    have hpt : (fun U => (Otilde U + Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) ^ 2) =
        fun U => (Otilde U * Otilde U +
            Otilde (timeShiftConfig (τ : ZMod (L 0)) U) *
              Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) +
          2 * (Otilde U * Otilde (timeShiftConfig (τ : ZMod (L 0)) U)) := by
      funext U; ring
    rw [hpt,
      wilsonExpectation_add β
        (f := fun U => Otilde U * Otilde U +
          Otilde (timeShiftConfig (τ : ZMod (L 0)) U) *
            Otilde (timeShiftConfig (τ : ZMod (L 0)) U))
        (g := fun U => 2 * (Otilde U * Otilde (timeShiftConfig (τ : ZMod (L 0)) U)))
        ((hOt_cont.mul hOt_cont).add (hOt_shift_cont.mul hOt_shift_cont))
        (continuous_const.mul (hOt_cont.mul hOt_shift_cont)),
      wilsonExpectation_add β
        (f := fun U => Otilde U * Otilde U)
        (g := fun U => Otilde (timeShiftConfig (τ : ZMod (L 0)) U) *
          Otilde (timeShiftConfig (τ : ZMod (L 0)) U))
        (hOt_cont.mul hOt_cont) (hOt_shift_cont.mul hOt_shift_cont),
      wilsonExpectation_const_mul, h0_eq, hτ_sq_eq]
    change (sliceConnectedCorrelator N L β O 0 + sliceConnectedCorrelator N L β O 0) +
      2 * sliceConnectedCorrelator N L β O τ = _
    ring
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Two-Point OS Hankel Cauchy–Schwarz Inequality for 4D `SU(N)` Slice Correlators**:
`C_O(a + b)² ≤ C_O(2a) * C_O(2b)` for all `a, b ≤ M` when `L 0 = 2 * M`. -/
theorem sliceConnectedCorrelator_hankel_cauchy_schwarz {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (β : ℝ) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_cont : Continuous O) {a b : ℕ} (ha : a ≤ M) (hb : b ≤ M) :
    (sliceConnectedCorrelator N L β O (a + b)) ^ 2 ≤
      sliceConnectedCorrelator N L β O (2 * a) *
        sliceConnectedCorrelator N L β O (2 * b) := by
  let Otilde : GaugeConfig N L → ℝ := fun U => O U - wilsonExpectation N L β O
  have hOtilde : IsZeroSliceSpatialObservable Otilde := hO.sub_const _
  have hOtilde_cont : Continuous Otilde := hO_cont.sub continuous_const
  let Fa : GaugeConfig N L → ℂ := fun U =>
    ((Otilde (timeShiftConfig (a : ZMod (L 0)) U) : ℝ) : ℂ)
  let Fb : GaugeConfig N L → ℂ := fun U =>
    ((Otilde (timeShiftConfig (b : ZMod (L 0)) U) : ℝ) : ℂ)
  have hFa_cont : Continuous Fa :=
    Complex.continuous_ofReal.comp (hOtilde_cont.comp (continuous_timeShiftConfig _))
  have hFb_cont : Continuous Fb :=
    Complex.continuous_ofReal.comp (hOtilde_cont.comp (continuous_timeShiftConfig _))
  have hFa_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsClosedPosHalfLink M e → U₁ e = U₂ e) → Fa U₁ = Fa U₂ := by
    intro U₁ U₂ heq
    dsimp only [Fa]
    rw [hOtilde.shifted_congr_closedPosHalf heven ha heq]
  have hFb_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsClosedPosHalfLink M e → U₁ e = U₂ e) → Fb U₁ = Fb U₂ := by
    intro U₁ U₂ heq
    dsimp only [Fb]
    rw [hOtilde.shifted_congr_closedPosHalf heven hb heq]
  have hcs := wilsonExpectationC_siteReflect_cauchy_schwarz heven β
    (fun _ : Unit => Fa) (fun _ : Unit => Fb)
    (fun _ => hFa_cont) (fun _ => hFb_cont)
    (fun _ => hFa_supp) (fun _ => hFb_supp)
  simp only [Fintype.univ_punit, Finset.sum_singleton] at hcs
  have hstar_Fa : ∀ U : GaugeConfig N L, star (Fa (siteReflectConfig U)) = Fa (siteReflectConfig U) := by
    intro U; simp [Fa, Complex.conj_ofReal]
  have hstar_Fb : ∀ U : GaugeConfig N L, star (Fb (siteReflectConfig U)) = Fb (siteReflectConfig U) := by
    intro U; simp [Fb, Complex.conj_ofReal]
  simp_rw [hstar_Fa, hstar_Fb] at hcs
  rw [wilsonExpectationC_reflect_shifted_eq_correlator heven β hO a b,
    wilsonExpectationC_reflect_shifted_eq_correlator heven β hO a a,
    wilsonExpectationC_reflect_shifted_eq_correlator heven β hO b b,
    show a + a = 2 * a by omega, show b + b = 2 * b by omega,
    Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Complex.ofReal_re, Complex.ofReal_re] at hcs
  exact hcs

/-- **Even-Time OS Spectral Positivity & Variance Bracket**:
`0 ≤ C_O(2t) ≤ C_O(0)` for all `t ≤ M` on an even-time 4D torus `L 0 = 2 * M`. -/
theorem sliceConnectedCorrelator_even_nonneg {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (β : ℝ) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_cont : Continuous O) {t : ℕ} (ht : t ≤ M) :
    0 ≤ sliceConnectedCorrelator N L β O (2 * t) ∧
      sliceConnectedCorrelator N L β O (2 * t) ≤ sliceConnectedCorrelator N L β O 0 := by
  let Otilde : GaugeConfig N L → ℝ := fun U => O U - wilsonExpectation N L β O
  have hOtilde : IsZeroSliceSpatialObservable Otilde := hO.sub_const _
  have hOtilde_cont : Continuous Otilde := hO_cont.sub continuous_const
  let Ft : GaugeConfig N L → ℂ := fun U =>
    ((Otilde (timeShiftConfig (t : ZMod (L 0)) U) : ℝ) : ℂ)
  have hFt_cont : Continuous Ft :=
    Complex.continuous_ofReal.comp (hOtilde_cont.comp (continuous_timeShiftConfig _))
  have hFt_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsClosedPosHalfLink M e → U₁ e = U₂ e) → Ft U₁ = Ft U₂ := by
    intro U₁ U₂ heq
    dsimp only [Ft]
    rw [hOtilde.shifted_congr_closedPosHalf heven ht heq]
  have hRP := (wilsonExpectationC_siteReflect_pos heven β hFt_cont hFt_supp).2
  have hstar : ∀ U : GaugeConfig N L, star (Ft (siteReflectConfig U)) = Ft (siteReflectConfig U) := by
    intro U; simp [Ft, Complex.conj_ofReal]
  simp_rw [hstar] at hRP
  rw [wilsonExpectationC_reflect_shifted_eq_correlator heven β hO t t,
    show t + t = 2 * t by omega, Complex.ofReal_re] at hRP
  exact ⟨hRP, le_trans (le_abs_self _) (abs_sliceConnectedCorrelator_le_zero β hO_cont (2 * t))⟩

/-- **Three-Point OS Log-Convexity of 4D `SU(N)` Connected Slice Correlators**:
`C_O(2t)² ≤ C_O(2(t - 1)) * C_O(2(t + 1))` for all `1 ≤ t` with `t + 1 ≤ M` when `L 0 = 2 * M`. -/
theorem sliceConnectedCorrelator_even_logConvex {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (β : ℝ) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_cont : Continuous O) {t : ℕ} (ht1 : 1 ≤ t) (htM : t + 1 ≤ M) :
    (sliceConnectedCorrelator N L β O (2 * t)) ^ 2 ≤
      sliceConnectedCorrelator N L β O (2 * (t - 1)) *
        sliceConnectedCorrelator N L β O (2 * (t + 1)) := by
  have hcs := sliceConnectedCorrelator_hankel_cauchy_schwarz heven β hO hO_cont
    (a := t - 1) (b := t + 1) (by omega) htM
  rwa [show (t - 1) + (t + 1) = 2 * t by omega] at hcs

/-! ## Section 4: Concrete Gauge-Invariant Non-Constant Zero-Slice Spatial Plaquette Witness -/

/-- Oriented `(1, 2)`-plane spatial plaquette anchored at `(0, x_1, x_2, x_3)` in the `x_0 = 0` slice. -/
def zeroSlicePlaquette12 {L : Fin 4 → ℕ} (x : Site4D L) : Plaquette4D L :=
  ⟨(Function.update x 0 0, ((1 : Fin 4), (2 : Fin 4))),
    show (1 : Fin 4) < 2 by decide⟩

/-- Normalized real trace of the `(1, 2)`-plane spatial plaquette in the `x_0 = 0` time slice. -/
noncomputable def zeroSliceSpatialPlaquette {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (U : GaugeConfig N L) : ℝ :=
  (plaquetteHolonomy U (zeroSlicePlaquette12 x)).1.trace.re / (N : ℝ)

theorem continuous_zeroSliceSpatialPlaquette {N : ℕ} {L : Fin 4 → ℕ} (x : Site4D L) :
    Continuous (zeroSliceSpatialPlaquette (N := N) x) := by
  unfold zeroSliceSpatialPlaquette
  exact (Complex.continuous_re.comp
    ((continuous_plaquetteHolonomy _).subtype_val.matrix_trace)).div_const _

theorem zeroSliceSpatialPlaquette_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    zeroSliceSpatialPlaquette x (gaugeTransform g U) = zeroSliceSpatialPlaquette x U := by
  unfold zeroSliceSpatialPlaquette
  rw [trace_plaquetteHolonomy_gaugeTransform]

theorem isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) :
    IsZeroSliceSpatialObservable (zeroSliceSpatialPlaquette (N := N) x) := by
  intro U₁ U₂ heq
  unfold zeroSliceSpatialPlaquette zeroSlicePlaquette12 plaquetteHolonomy
  have h1 : U₁ (Function.update x 0 0, 1) = U₂ (Function.update x 0 0, 1) :=
    heq _ (show (1 : Fin 4) ≠ 0 by decide) (by simp)
  have h2 : U₁ (shiftSite (Function.update x 0 0) 1, 2) =
      U₂ (shiftSite (Function.update x 0 0) 1, 2) :=
    heq _ (show (2 : Fin 4) ≠ 0 by decide) (by simp [shiftSite])
  have h3 : U₁ (shiftSite (Function.update x 0 0) 2, 1) =
      U₂ (shiftSite (Function.update x 0 0) 2, 1) :=
    heq _ (show (1 : Fin 4) ≠ 0 by decide) (by simp [shiftSite])
  have h4 : U₁ (Function.update x 0 0, 2) = U₂ (Function.update x 0 0, 2) :=
    heq _ (show (2 : Fin 4) ≠ 0 by decide) (by simp)
  dsimp only
  rw [h1, h2, h3, h4]

/-- Certifies non-triviality (`zeroSliceSpatialPlaquette x` is strictly non-constant on
`GaugeConfig N L` whenever `N ≥ 2` and `∀ μ, 2 ≤ L μ`). -/
theorem zeroSliceSpatialPlaquette_nonconstant {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ) (x : Site4D L) :
    ∃ U₁ U₂ : GaugeConfig N L,
      zeroSliceSpatialPlaquette x U₁ ≠ zeroSliceSpatialPlaquette x U₂ := by
  have : NeZero N := ⟨by omega⟩
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let p : Plaquette4D L := zeroSlicePlaquette12 x
  let U₁ : GaugeConfig N L := fun _ => 1
  have hU₁ : zeroSliceSpatialPlaquette x U₁ = 1 := by
    change (plaquetteHolonomy U₁ p).1.trace.re / (N : ℝ) = 1
    have hp1 : plaquetteHolonomy U₁ p = 1 := by unfold plaquetteHolonomy; simp [U₁]
    rw [hp1]
    change ((1 : Matrix (Fin N) (Fin N) ℂ).trace).re / (N : ℝ) = 1
    simp [Matrix.trace_one, hNr]
  let e₀ : Link4D L := plaquetteBoundaryLinks p 0
  let U₂ : GaugeConfig N L := fun e => if e = e₀ then centerPhase N 1 else 1
  have hinj := plaquetteBoundaryLinks_injective hL p
  have hne01 : plaquetteBoundaryLinks p 1 ≠ e₀ := fun h =>
    absurd (hinj h) (show (1 : Fin 4) ≠ 0 by decide)
  have hne02 : plaquetteBoundaryLinks p 2 ≠ e₀ := fun h =>
    absurd (hinj h) (show (2 : Fin 4) ≠ 0 by decide)
  have hne03 : plaquetteBoundaryLinks p 3 ≠ e₀ := fun h =>
    absurd (hinj h) (show (3 : Fin 4) ≠ 0 by decide)
  have hU₂_hol : plaquetteHolonomy U₂ p = centerPhase N 1 := by
    change U₂ (plaquetteBoundaryLinks p 0) * U₂ (plaquetteBoundaryLinks p 1) *
        (U₂ (plaquetteBoundaryLinks p 2))⁻¹ * (U₂ (plaquetteBoundaryLinks p 3))⁻¹ =
      centerPhase N 1
    simp only [U₂, e₀, ↓reduceIte, hne01, hne02, hne03, mul_one, inv_one]
  have hU₂ : zeroSliceSpatialPlaquette x U₂ = (centerScalar N 1).re := by
    change (plaquetteHolonomy U₂ p).1.trace.re / (N : ℝ) = _
    rw [hU₂_hol]
    change ((centerScalar N 1 • (1 : Matrix (Fin N) (Fin N) ℂ)).trace).re / (N : ℝ) = _
    simp [Matrix.trace_smul, Matrix.trace_one, mul_div_cancel_right₀ _ hNr]
  refine ⟨U₁, U₂, ?_⟩
  rw [hU₁, hU₂]
  intro heq
  have hnorm := norm_centerScalar N 1
  have hsq : (centerScalar N 1).re ^ 2 + (centerScalar N 1).im ^ 2 = 1 := by
    have hns : Complex.normSq (centerScalar N 1) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    rwa [Complex.normSq_apply, ← sq, ← sq] at hns
  have him : (centerScalar N 1).im = 0 := by
    rw [← heq] at hsq
    have : (centerScalar N 1).im ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp this
  have hc1 : centerScalar N 1 = 1 := by
    apply Complex.ext
    · exact heq.symm
    · simp [him]
  unfold centerScalar at hc1
  rw [Complex.exp_eq_one_iff] at hc1
  rcases hc1 with ⟨m, hm⟩
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
  have hval : ((1 : ZMod N).val : ℂ) = (1 : ℂ) := by
    have hv : ((1 : ℕ) : ZMod N).val = 1 := ZMod.val_natCast_of_lt (by omega : 1 < N)
    simpa using congrArg (Nat.cast (R := ℂ)) hv
  rw [hval] at hm
  have hN_neC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (2 * (Real.pi : ℂ) * Complex.I) = (m : ℂ) * (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have h1 : (2 * (Real.pi : ℂ) * Complex.I * 1 / (N : ℂ)) * (N : ℂ) =
        ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (N : ℂ) :=
      congrArg (· * (N : ℂ)) hm
    rw [div_mul_cancel₀ _ hN_neC] at h1
    linear_combination h1
  have h2piI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) hI_ne
  have h1_eq : (1 : ℂ) = (m : ℂ) * (N : ℂ) :=
    mul_right_cancel₀ h2piI_ne (by simpa using hmul)
  have h1_int : (1 : ℤ) = m * (N : ℤ) := by exact_mod_cast h1_eq
  have hdvd : (N : ℤ) ∣ 1 := ⟨m, by linarith⟩
  have hle : (N : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
  omega

/-- **Strict Positivity of Zero-Time Connected Gibbs Variance for Non-Constant Observables**:
For every continuous observable `O : GaugeConfig N L → ℝ` taking at least two distinct values on
`GaugeConfig N L` and every inverse coupling `β ∈ ℝ`, `0 < sliceConnectedCorrelator N L β O 0`. -/
theorem sliceConnectedCorrelator_zero_pos_of_nonconstant {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) {O : GaugeConfig N L → ℝ}
    (hO_cont : Continuous O) (hO_nonconst : ∃ U₁ U₂ : GaugeConfig N L, O U₁ ≠ O U₂) :
    0 < sliceConnectedCorrelator N L β O 0 := by
  rcases hO_nonconst with ⟨U₁, U₂, hne⟩
  set μO : ℝ := wilsonExpectation N L β O
  have hex : ∃ U₀ : GaugeConfig N L, O U₀ - μO ≠ 0 := by
    by_cases h1 : O U₁ = μO
    · refine ⟨U₂, fun h2 => hne ?_⟩
      linarith
    · exact ⟨U₁, sub_ne_zero.mpr h1⟩
  rcases hex with ⟨U₀, hU₀⟩
  unfold sliceConnectedCorrelator wilsonExpectation
  refine div_pos ?_ (partitionFunction_pos N L β)
  have hcast : ((0 : ℕ) : ZMod (L 0)) = 0 := Nat.cast_zero
  simp_rw [hcast, timeShiftConfig_zero]
  let g : GaugeConfig N L → ℝ :=
    fun U => ((O U - μO) * (O U - μO)) * boltzmannWeight β U
  have hg_cont : Continuous g :=
    ((hO_cont.sub continuous_const).mul (hO_cont.sub continuous_const)).mul
      (continuous_boltzmannWeight β)
  have hg_nn : 0 ≤ g := fun U =>
    mul_nonneg (mul_self_nonneg _) (le_of_lt (boltzmannWeight_pos β U))
  have hg_ne : g U₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero hU₀ hU₀) (ne_of_gt (boltzmannWeight_pos β U₀))
  exact hg_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) hg_nn hg_ne

/-- **Non-Degenerate All-`β` 4D `SU(N)` Spatial-Plaquette Variance (`C_{P_{12}}(0) > 0`)**:
For every `N ≥ 2`, 4D periodic torus with `∀ μ, 2 ≤ L μ`, `β ∈ ℝ`, and spatial site `x`,
the connected zero-slice `(1, 2)`-plane spatial-plaquette correlator has strictly positive zero-time
variance `0 < sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0`. -/
theorem zeroSliceSpatialPlaquette_correlator_zero_pos {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ) (β : ℝ) (x : Site4D L) :
    0 < sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0 :=
  sliceConnectedCorrelator_zero_pos_of_nonconstant β
    (continuous_zeroSliceSpatialPlaquette x)
    (zeroSliceSpatialPlaquette_nonconstant hN hL x)

/-! ## Section 5: Cubic-Axis-Symmetric Zero-Slice Spatial Scalar Plaquette Observable -/

/-- Oriented `(i.succ, j.succ)`-plane spatial plaquette (`0 ≤ i < j < 3`) anchored at
`(0, x_1, x_2, x_3)` in the `x_0 = 0` Euclidean time slice. -/
def zeroSliceSpatialPlanePlaquette {L : Fin 4 → ℕ} (x : Site4D L)
    (q : { q : Fin 3 × Fin 3 // q.1 < q.2 }) : Plaquette4D L :=
  ⟨(Function.update x 0 0, (q.1.1.succ, q.1.2.succ)), Fin.succ_lt_succ_iff.mpr q.2⟩

/-- **Cubic-Axis-Symmetric Zero-Slice Spatial Scalar Plaquette Observable**:
Normalized real trace averaged equally across all three oriented spatial planes
`{(1, 2), (1, 3), (2, 3)}` at `(0, x_1, x_2, x_3)`. Invariant under local `SU(N)` gauge
transformations, temporal `ℤ_N` center twists, OS site reflection, and all `3! = 6` permutations of
the spatial axes `{1, 2, 3}`. -/
noncomputable def zeroSliceCubicScalarPlaquette {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (U : GaugeConfig N L) : ℝ :=
  (∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
    (plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette x q)).1.trace.re) / (3 * (N : ℝ))

theorem continuous_zeroSliceCubicScalarPlaquette {N : ℕ} {L : Fin 4 → ℕ} (x : Site4D L) :
    Continuous (zeroSliceCubicScalarPlaquette (N := N) x) := by
  unfold zeroSliceCubicScalarPlaquette
  refine (continuous_finsetSum _ fun q _ => ?_).div_const _
  exact Complex.continuous_re.comp
    ((continuous_plaquetteHolonomy _).subtype_val.matrix_trace)

theorem zeroSliceCubicScalarPlaquette_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    zeroSliceCubicScalarPlaquette x (gaugeTransform g U) = zeroSliceCubicScalarPlaquette x U := by
  unfold zeroSliceCubicScalarPlaquette
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [trace_plaquetteHolonomy_gaugeTransform]

theorem isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) :
    IsZeroSliceSpatialObservable (zeroSliceCubicScalarPlaquette (N := N) x) := by
  intro U₁ U₂ heq
  unfold zeroSliceCubicScalarPlaquette
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold zeroSliceSpatialPlanePlaquette plaquetteHolonomy
  have hμ : q.1.1.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero _
  have hν : q.1.2.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero _
  have h1 : U₁ (Function.update x 0 0, q.1.1.succ) = U₂ (Function.update x 0 0, q.1.1.succ) :=
    heq _ hμ (by simp)
  have h2 : U₁ (shiftSite (Function.update x 0 0) q.1.1.succ, q.1.2.succ) =
      U₂ (shiftSite (Function.update x 0 0) q.1.1.succ, q.1.2.succ) :=
    heq _ hν (by simp [shiftSite, hμ.symm])
  have h3 : U₁ (shiftSite (Function.update x 0 0) q.1.2.succ, q.1.1.succ) =
      U₂ (shiftSite (Function.update x 0 0) q.1.2.succ, q.1.1.succ) :=
    heq _ hμ (by simp [shiftSite, hν.symm])
  have h4 : U₁ (Function.update x 0 0, q.1.2.succ) = U₂ (Function.update x 0 0, q.1.2.succ) :=
    heq _ hν (by simp)
  dsimp only
  rw [h1, h2, h3, h4]

/-- Embeds a 3D spatial axis permutation `π : Equiv.Perm (Fin 3)` into `Equiv.Perm (Fin 4)`
fixing Euclidean time axis `0` and permuting spatial axes `{1, 2, 3}` via `i.succ ↦ (π i).succ`. -/
def spatialAxisPerm (π : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 4) where
  toFun := Fin.cases 0 (fun i => (π i).succ)
  invFun := Fin.cases 0 (fun i => (π.symm i).succ)
  left_inv μ := by refine Fin.cases rfl (fun i => ?_) μ; simp
  right_inv μ := by refine Fin.cases rfl (fun i => ?_) μ; simp

/-- Torus side-length tuple after permuting the three spatial axes `{1, 2, 3}` by `π`. -/
abbrev spatialPermDim (π : Equiv.Perm (Fin 3)) (L : Fin 4 → ℕ) : Fin 4 → ℕ :=
  fun μ => L ((spatialAxisPerm π).symm μ)

instance instNeZeroSpatialPermDim (π : Equiv.Perm (Fin 3))
    {L : Fin 4 → ℕ} [h : ∀ μ, NeZero (L μ)] (μ : Fin 4) :
    NeZero (spatialPermDim π L μ) :=
  h ((spatialAxisPerm π).symm μ)

/-- Coordinate equivalence `Site4D L ≃ Site4D (spatialPermDim π L)` permuting spatial axes by `π`. -/
def spatialPermSiteEquiv (π : Equiv.Perm (Fin 3)) (L : Fin 4 → ℕ) :
    Site4D L ≃ Site4D (spatialPermDim π L) :=
  Equiv.piCongrLeft' (fun μ : Fin 4 => ZMod (L μ)) (spatialAxisPerm π)

/-- Link equivalence `Link4D L ≃ Link4D (spatialPermDim π L)` permuting spatial axes by `π`. -/
def spatialPermLinkEquiv (π : Equiv.Perm (Fin 3)) (L : Fin 4 → ℕ) :
    Link4D L ≃ Link4D (spatialPermDim π L) :=
  Equiv.prodCongr (spatialPermSiteEquiv π L) (spatialAxisPerm π)

/-- Pullback measurable equivalence `GaugeConfig N (spatialPermDim π L) ≃ᵐ GaugeConfig N L`
under spatial axis permutation `π : Equiv.Perm (Fin 3)`. -/
noncomputable def pullSpatialPerm (N : ℕ) (π : Equiv.Perm (Fin 3)) (L : Fin 4 → ℕ) :
    GaugeConfig N (spatialPermDim π L) ≃ᵐ GaugeConfig N L :=
  MeasurableEquiv.piCongrLeft (fun _ : Link4D L => SUN N) (spatialPermLinkEquiv π L).symm

private theorem pullSpatialPerm_apply {N : ℕ} (π : Equiv.Perm (Fin 3)) {L : Fin 4 → ℕ}
    (U' : GaugeConfig N (spatialPermDim π L)) (x : Site4D L) (μ : Fin 4) :
    pullSpatialPerm N π L U' (x, μ) =
      U' (spatialPermSiteEquiv π L x, spatialAxisPerm π μ) := by
  simp only [pullSpatialPerm, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    Equiv.symm_symm, spatialPermLinkEquiv, Equiv.prodCongr_apply, Prod.map_apply, eqRec_eq_cast,
    cast_eq]

private theorem spatialPermSiteEquiv_apply (π : Equiv.Perm (Fin 3)) {L : Fin 4 → ℕ}
    (x : Site4D L) (ρ : Fin 4) :
    spatialPermSiteEquiv π L x ρ = x ((spatialAxisPerm π).symm ρ) := rfl

private theorem spatialPermSiteEquiv_shiftSite (π : Equiv.Perm (Fin 3)) {L : Fin 4 → ℕ}
    (x : Site4D L) (μ : Fin 4) :
    spatialPermSiteEquiv π L (shiftSite x μ) =
      shiftSite (spatialPermSiteEquiv π L x) (spatialAxisPerm π μ) := by
  ext ρ
  rw [spatialPermSiteEquiv_apply]
  unfold shiftSite
  by_cases h : (spatialAxisPerm π).symm ρ = μ
  · subst h
    rw [Equiv.apply_symm_apply, Function.update_self, Function.update_self,
      spatialPermSiteEquiv_apply]
  · have h' : ρ ≠ spatialAxisPerm π μ := fun heq =>
      h ((Equiv.symm_apply_eq (spatialAxisPerm π)).mpr heq)
    rw [Function.update_of_ne h, Function.update_of_ne h', spatialPermSiteEquiv_apply]

private theorem spatialPermSiteEquiv_update_zero (π : Equiv.Perm (Fin 3)) {L : Fin 4 → ℕ}
    (x : Site4D L) :
    spatialPermSiteEquiv π L (Function.update x 0 0) =
      Function.update (spatialPermSiteEquiv π L x) 0 0 := by
  ext ρ
  rw [spatialPermSiteEquiv_apply]
  refine Fin.cases ?_ (fun i => ?_) ρ
  · rw [Function.update_self]
    exact Function.update_self 0 0 x
  · have hne : (spatialAxisPerm π).symm i.succ ≠ 0 := by
      change (π.symm i).succ ≠ 0
      exact Fin.succ_ne_zero _
    rw [Function.update_of_ne hne, Function.update_of_ne (Fin.succ_ne_zero _),
      spatialPermSiteEquiv_apply]

private def permOrientedPair {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    { q : Fin k × Fin k // q.1 < q.2 } ≃ { q : Fin k × Fin k // q.1 < q.2 } where
  toFun q :=
    ⟨(min (σ q.1.1) (σ q.1.2), max (σ q.1.1) (σ q.1.2)),
      min_lt_max.mpr (σ.injective.ne (ne_of_lt q.2))⟩
  invFun q' :=
    ⟨(min (σ.symm q'.1.1) (σ.symm q'.1.2), max (σ.symm q'.1.1) (σ.symm q'.1.2)),
      min_lt_max.mpr (σ.symm.injective.ne (ne_of_lt q'.2))⟩
  left_inv q := by
    rcases q with ⟨⟨a, b⟩, hab⟩
    ext1
    dsimp only
    rcases lt_trichotomy (σ a) (σ b) with hlt | heq | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt),
        σ.symm_apply_apply, σ.symm_apply_apply,
        min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)]
    · exact absurd (σ.injective heq) (ne_of_lt hab)
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt),
        σ.symm_apply_apply, σ.symm_apply_apply,
        min_eq_right (le_of_lt hab), max_eq_left (le_of_lt hab)]
  right_inv q' := by
    rcases q' with ⟨⟨a, b⟩, hab⟩
    ext1
    dsimp only
    rcases lt_trichotomy (σ.symm a) (σ.symm b) with hlt | heq | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt),
        σ.apply_symm_apply, σ.apply_symm_apply,
        min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)]
    · exact absurd (σ.symm.injective heq) (ne_of_lt hab)
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt),
        σ.apply_symm_apply, σ.apply_symm_apply,
        min_eq_right (le_of_lt hab), max_eq_left (le_of_lt hab)]

private theorem mul_four_inv_orient {G : Type*} [Group G] (a b c d : G) :
    a * b * c⁻¹ * d⁻¹ = (d * c * b⁻¹ * a⁻¹)⁻¹ := by
  group

/-- **Exact 3D Spatial Axis-Permutation Invariance (`S₃`) of `zeroSliceCubicScalarPlaquette`**:
For every `π : Equiv.Perm (Fin 3)`, pulling back a configuration by `pullSpatialPerm N π L` maps
`zeroSliceCubicScalarPlaquette x` identically to
`zeroSliceCubicScalarPlaquette (spatialPermSiteEquiv π L x)`. -/
theorem zeroSliceCubicScalarPlaquette_pullSpatialPerm {N : ℕ}
    (π : Equiv.Perm (Fin 3)) {L : Fin 4 → ℕ} (x : Site4D L)
    (U' : GaugeConfig N (spatialPermDim π L)) :
    zeroSliceCubicScalarPlaquette x (pullSpatialPerm N π L U') =
      zeroSliceCubicScalarPlaquette (spatialPermSiteEquiv π L x) U' := by
  have hinv_re : ∀ W : SUN N, (W⁻¹).1.trace.re = W.1.trace.re := fun W => by
    rw [coe_inv_sun, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  unfold zeroSliceCubicScalarPlaquette
  apply congrArg (· / (3 * (N : ℝ)))
  have hterm : ∀ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
      (plaquetteHolonomy (pullSpatialPerm N π L U') (zeroSliceSpatialPlanePlaquette x q)).1.trace.re =
        (plaquetteHolonomy U'
          (zeroSliceSpatialPlanePlaquette (spatialPermSiteEquiv π L x)
            (permOrientedPair π q))).1.trace.re := by
    intro q
    rcases q with ⟨⟨i, j⟩, hij⟩
    have hy0 := spatialPermSiteEquiv_update_zero π x
    rcases lt_trichotomy (π i) (π j) with hlt | heq | hgt
    · have hhol :
          plaquetteHolonomy (pullSpatialPerm N π L U')
              (zeroSliceSpatialPlanePlaquette x ⟨(i, j), hij⟩) =
            plaquetteHolonomy U'
              (zeroSliceSpatialPlanePlaquette (spatialPermSiteEquiv π L x)
                (permOrientedPair π ⟨(i, j), hij⟩)) := by
        unfold zeroSliceSpatialPlanePlaquette plaquetteHolonomy
        rw [pullSpatialPerm_apply, pullSpatialPerm_apply,
          pullSpatialPerm_apply, pullSpatialPerm_apply,
          spatialPermSiteEquiv_shiftSite, spatialPermSiteEquiv_shiftSite, hy0]
        have h1 : ((permOrientedPair π ⟨(i, j), hij⟩).1.1).succ = (π i).succ :=
          congrArg Fin.succ (min_eq_left (le_of_lt hlt))
        have h2 : ((permOrientedPair π ⟨(i, j), hij⟩).1.2).succ = (π j).succ :=
          congrArg Fin.succ (max_eq_right (le_of_lt hlt))
        dsimp only
        rw [h1, h2]
        rfl
      rw [hhol]
    · exact absurd (π.injective heq) (ne_of_lt hij)
    · have hhol :
          plaquetteHolonomy (pullSpatialPerm N π L U')
              (zeroSliceSpatialPlanePlaquette x ⟨(i, j), hij⟩) =
            (plaquetteHolonomy U'
              (zeroSliceSpatialPlanePlaquette (spatialPermSiteEquiv π L x)
                (permOrientedPair π ⟨(i, j), hij⟩)))⁻¹ := by
        unfold zeroSliceSpatialPlanePlaquette plaquetteHolonomy
        rw [pullSpatialPerm_apply, pullSpatialPerm_apply,
          pullSpatialPerm_apply, pullSpatialPerm_apply,
          spatialPermSiteEquiv_shiftSite, spatialPermSiteEquiv_shiftSite, hy0]
        have h1 : ((permOrientedPair π ⟨(i, j), hij⟩).1.1).succ = (π j).succ :=
          congrArg Fin.succ (min_eq_right (le_of_lt hgt))
        have h2 : ((permOrientedPair π ⟨(i, j), hij⟩).1.2).succ = (π i).succ :=
          congrArg Fin.succ (max_eq_left (le_of_lt hgt))
        dsimp only
        rw [h1, h2]
        exact mul_four_inv_orient _ _ _ _
      rw [hhol, hinv_re]
  simp_rw [hterm]
  exact Fintype.sum_equiv (permOrientedPair π) _ _ (fun _ => rfl)

private def spatialPlaquetteEquiv (π : Equiv.Perm (Fin 3)) (L : Fin 4 → ℕ) :
    Plaquette4D L ≃ Plaquette4D (spatialPermDim π L) where
  toFun p :=
    let q' := permOrientedPair (spatialAxisPerm π) ⟨p.1.2, p.2⟩
    ⟨(spatialPermSiteEquiv π L p.1.1, q'.1), q'.2⟩
  invFun p' :=
    let q := (permOrientedPair (spatialAxisPerm π)).symm ⟨p'.1.2, p'.2⟩
    ⟨((spatialPermSiteEquiv π L).symm p'.1.1, q.1), q.2⟩
  left_inv p := by
    rcases p with ⟨⟨x, pair⟩, h⟩
    ext1
    simp only [Prod.mk.injEq, Equiv.symm_apply_apply, true_and]
    exact congrArg Subtype.val ((permOrientedPair (spatialAxisPerm π)).left_inv ⟨pair, h⟩)
  right_inv p' := by
    rcases p' with ⟨⟨x', pair'⟩, h'⟩
    ext1
    simp only [Prod.mk.injEq, Equiv.apply_symm_apply, true_and]
    exact congrArg Subtype.val ((permOrientedPair (spatialAxisPerm π)).right_inv ⟨pair', h'⟩)

private theorem wilsonAction_pullSpatialPerm {N : ℕ} (π : Equiv.Perm (Fin 3))
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    (U' : GaugeConfig N (spatialPermDim π L)) :
    wilsonAction β (pullSpatialPerm N π L U') = wilsonAction β U' := by
  have hinv_re : ∀ W : SUN N, (W⁻¹).1.trace.re = W.1.trace.re := fun W => by
    rw [coe_inv_sun, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  unfold wilsonAction
  apply congrArg (β * ·)
  have htr : ∀ p : Plaquette4D L,
      (plaquetteHolonomy (pullSpatialPerm N π L U') p).1.trace.re =
        (plaquetteHolonomy U' (spatialPlaquetteEquiv π L p)).1.trace.re := by
    intro p
    rcases p with ⟨⟨x, ⟨μ, ν⟩⟩, hμν⟩
    rcases lt_trichotomy (spatialAxisPerm π μ) (spatialAxisPerm π ν) with hlt | heq | hgt
    · have hhol : plaquetteHolonomy (pullSpatialPerm N π L U') ⟨(x, (μ, ν)), hμν⟩ =
          plaquetteHolonomy U' (spatialPlaquetteEquiv π L ⟨(x, (μ, ν)), hμν⟩) := by
        unfold plaquetteHolonomy
        rw [pullSpatialPerm_apply, pullSpatialPerm_apply,
          pullSpatialPerm_apply, pullSpatialPerm_apply,
          spatialPermSiteEquiv_shiftSite, spatialPermSiteEquiv_shiftSite]
        have hp1 : (spatialPlaquetteEquiv π L ⟨(x, (μ, ν)), hμν⟩).1.1 =
            spatialPermSiteEquiv π L x := rfl
        have hp2 : (spatialPlaquetteEquiv π L ⟨(x, (μ, ν)), hμν⟩).1.2.1 =
            spatialAxisPerm π μ := min_eq_left (le_of_lt hlt)
        have hp3 : (spatialPlaquetteEquiv π L ⟨(x, (μ, ν)), hμν⟩).1.2.2 =
            spatialAxisPerm π ν := max_eq_right (le_of_lt hlt)
        rw [hp1, hp2, hp3]
      rw [hhol]
    · exact absurd ((spatialAxisPerm π).injective heq) (ne_of_lt hμν)
    · have hhol : plaquetteHolonomy (pullSpatialPerm N π L U') ⟨(x, (μ, ν)), hμν⟩ =
          (plaquetteHolonomy U' (spatialPlaquetteEquiv π L ⟨(x, (μ, ν)), hμν⟩))⁻¹ := by
        unfold plaquetteHolonomy
        rw [pullSpatialPerm_apply, pullSpatialPerm_apply,
          pullSpatialPerm_apply, pullSpatialPerm_apply,
          spatialPermSiteEquiv_shiftSite, spatialPermSiteEquiv_shiftSite]
        have hp1 : (spatialPlaquetteEquiv π L ⟨(x, (μ, ν)), hμν⟩).1.1 =
            spatialPermSiteEquiv π L x := rfl
        have hp2 : (spatialPlaquetteEquiv π L ⟨(x, (μ, ν)), hμν⟩).1.2.1 =
            spatialAxisPerm π ν := min_eq_right (le_of_lt hgt)
        have hp3 : (spatialPlaquetteEquiv π L ⟨(x, (μ, ν)), hμν⟩).1.2.2 =
            spatialAxisPerm π μ := max_eq_left (le_of_lt hgt)
        rw [hp1, hp2, hp3]
        exact mul_four_inv_orient _ _ _ _
      rw [hhol, hinv_re]
  simp_rw [htr]
  exact Fintype.sum_equiv (spatialPlaquetteEquiv π L) _ _ (fun _ => rfl)

private theorem wilsonExpectation_pullSpatialPerm {N : ℕ} (π : Equiv.Perm (Fin 3))
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) (f : GaugeConfig N L → ℝ) :
    wilsonExpectation N L β f =
      wilsonExpectation N (spatialPermDim π L) β (fun U' => f (pullSpatialPerm N π L U')) := by
  have hmp : MeasurePreserving (pullSpatialPerm N π L)
      (configHaar N (spatialPermDim π L)) (configHaar N L) :=
    measurePreserving_piCongrLeft (fun _ : Link4D L => sunHaar N)
      (spatialPermLinkEquiv π L).symm
  have hZ : partitionFunction N L β = partitionFunction N (spatialPermDim π L) β := by
    unfold partitionFunction
    rw [← hmp.integral_comp' (boltzmannWeight β)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U' => ?_)
    dsimp only; unfold boltzmannWeight; rw [wilsonAction_pullSpatialPerm]
  unfold wilsonExpectation
  rw [hZ, ← hmp.integral_comp' (fun U => f U * boltzmannWeight β U)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U' => ?_)
  dsimp only; unfold boltzmannWeight; rw [wilsonAction_pullSpatialPerm]

/-- **3D Cubic Spatial-Permutation Invariance of the Connected Correlator of
`zeroSliceCubicScalarPlaquette`**:
At every coupling `β ∈ ℝ` and Euclidean time lag `τ : ℕ`, permuting the spatial axes `{1, 2, 3}`
by any `π : Equiv.Perm (Fin 3)` leaves the connected two-point correlator of
`zeroSliceCubicScalarPlaquette` invariant. -/
theorem sliceConnectedCorrelator_zeroSliceCubicScalarPlaquette_spatialPerm {N : ℕ}
    (π : Equiv.Perm (Fin 3)) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (x : Site4D L) (τ : ℕ) :
    sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) τ =
      sliceConnectedCorrelator N (spatialPermDim π L) β
        (zeroSliceCubicScalarPlaquette (spatialPermSiteEquiv π L x)) τ := by
  have hshift : ∀ (U' : GaugeConfig N (spatialPermDim π L)),
      timeShiftConfig (τ : ZMod (L 0)) (pullSpatialPerm N π L U') =
        pullSpatialPerm N π L (timeShiftConfig (τ : ZMod (spatialPermDim π L 0)) U') := by
    intro U'
    funext ⟨y, μ⟩
    rw [timeShiftConfig_apply, pullSpatialPerm_apply, pullSpatialPerm_apply, timeShiftConfig_apply]
    apply congrArg (fun z => U' (z, spatialAxisPerm π μ))
    ext ρ
    rw [spatialPermSiteEquiv_apply]
    unfold timeShiftSite
    refine Fin.cases ?_ (fun i => ?_) ρ
    · rw [Function.update_self]
      exact Function.update_self 0 (y 0 + (τ : ZMod (L 0))) y
    · have hne : (spatialAxisPerm π).symm i.succ ≠ 0 := by
        change (π.symm i).succ ≠ 0
        exact Fin.succ_ne_zero _
      rw [Function.update_of_ne hne, Function.update_of_ne (Fin.succ_ne_zero _),
        spatialPermSiteEquiv_apply]
  have hmean :
      wilsonExpectation N L β (zeroSliceCubicScalarPlaquette x) =
        wilsonExpectation N (spatialPermDim π L) β
          (zeroSliceCubicScalarPlaquette (spatialPermSiteEquiv π L x)) := by
    rw [wilsonExpectation_pullSpatialPerm π β]
    have hfn : (fun U' => zeroSliceCubicScalarPlaquette x (pullSpatialPerm N π L U')) =
        zeroSliceCubicScalarPlaquette (spatialPermSiteEquiv π L x) := by
      funext U'; exact zeroSliceCubicScalarPlaquette_pullSpatialPerm π x U'
    rw [hfn]
  unfold sliceConnectedCorrelator
  rw [wilsonExpectation_pullSpatialPerm π β, hmean]
  apply congrArg (wilsonExpectation N (spatialPermDim π L) β)
  funext U'
  rw [hshift U', zeroSliceCubicScalarPlaquette_pullSpatialPerm π x U',
    zeroSliceCubicScalarPlaquette_pullSpatialPerm π x _]

/-- Non-constancy of `zeroSliceCubicScalarPlaquette x` (`N ≥ 2`, `∀ μ, 2 ≤ L μ`). -/
theorem zeroSliceCubicScalarPlaquette_nonconstant {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ) (x : Site4D L) :
    ∃ U₁ U₂ : GaugeConfig N L,
      zeroSliceCubicScalarPlaquette x U₁ ≠ zeroSliceCubicScalarPlaquette x U₂ := by
  have : NeZero N := ⟨by omega⟩
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  let U₁ : GaugeConfig N L := fun _ => 1
  have hU₁ : zeroSliceCubicScalarPlaquette x U₁ = 1 := by
    unfold zeroSliceCubicScalarPlaquette
    have h1 : ∀ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
        (plaquetteHolonomy U₁ (zeroSliceSpatialPlanePlaquette x q)).1.trace.re = (N : ℝ) := by
      intro q
      have hp1 : plaquetteHolonomy U₁ (zeroSliceSpatialPlanePlaquette x q) = 1 := by
        unfold plaquetteHolonomy; simp [U₁]
      rw [hp1]
      change ((1 : Matrix (Fin N) (Fin N) ℂ).trace).re = (N : ℝ)
      simp [Matrix.trace_one]
    simp_rw [h1]
    have hcard : Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } = 3 := by decide
    simp [Finset.sum_const, Finset.card_univ, hcard, hNr]
  let e₀ : Link4D L := (Function.update x 0 0, 1)
  let U₂ : GaugeConfig N L := fun e => if e = e₀ then centerPhase N 1 else 1
  have hre_lt1 : (centerScalar N 1).re < 1 := by
    by_contra hge
    have hnorm := norm_centerScalar N 1
    have hle1 : (centerScalar N 1).re ≤ 1 := by
      calc (centerScalar N 1).re ≤ ‖centerScalar N 1‖ := Complex.re_le_norm _
        _ = 1 := hnorm
    have heq1 : (centerScalar N 1).re = 1 := le_antisymm hle1 (not_lt.mp hge)
    have hsq : (centerScalar N 1).re ^ 2 + (centerScalar N 1).im ^ 2 = 1 := by
      have hns : Complex.normSq (centerScalar N 1) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
      rwa [Complex.normSq_apply, ← sq, ← sq] at hns
    have him : (centerScalar N 1).im = 0 :=
      sq_eq_zero_iff.mp (by rw [heq1] at hsq; linarith)
    have hc1 : centerScalar N 1 = 1 := Complex.ext heq1 (by simp [him])
    unfold centerScalar at hc1
    rw [Complex.exp_eq_one_iff] at hc1
    rcases hc1 with ⟨m, hm⟩
    have hval : ((1 : ZMod N).val : ℂ) = (1 : ℂ) := by
      have hv : ((1 : ℕ) : ZMod N).val = 1 := ZMod.val_natCast_of_lt (by omega : 1 < N)
      simpa using congrArg (Nat.cast (R := ℂ)) hv
    rw [hval] at hm
    have hN_neC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul : (2 * (Real.pi : ℂ) * Complex.I) =
        (m : ℂ) * (N : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      have h1 : (2 * (Real.pi : ℂ) * Complex.I * 1 / (N : ℂ)) * (N : ℂ) =
          ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (N : ℂ) :=
        congrArg (· * (N : ℂ)) hm
      rw [div_mul_cancel₀ _ hN_neC] at h1
      linear_combination h1
    have h2piI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have h1_eq : (1 : ℂ) = (m : ℂ) * (N : ℂ) :=
      mul_right_cancel₀ h2piI_ne (by simpa using hmul)
    have h1_int : (1 : ℤ) = m * (N : ℤ) := by exact_mod_cast h1_eq
    have hle : (N : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨m, by linarith⟩
    omega
  have hU₂_lt1 : zeroSliceCubicScalarPlaquette x U₂ < 1 := by
    unfold zeroSliceCubicScalarPlaquette
    rw [div_lt_one (by positivity : (0 : ℝ) < 3 * (N : ℝ))]
    let q12 : { q : Fin 3 × Fin 3 // q.1 < q.2 } := ⟨(0, 1), by decide⟩
    have hle_N : ∀ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
        (plaquetteHolonomy U₂ (zeroSliceSpatialPlanePlaquette x q)).1.trace.re ≤ (N : ℝ) := by
      intro q
      have habs := abs_re_trace_le_dim_of_mem_unitaryGroup
        ((Matrix.mem_specialUnitaryGroup_iff.mp
          (plaquetteHolonomy U₂ (zeroSliceSpatialPlanePlaquette x q)).2).1)
      exact le_trans (le_abs_self _) habs
    have hlt_q12 :
        (plaquetteHolonomy U₂ (zeroSliceSpatialPlanePlaquette x q12)).1.trace.re < (N : ℝ) := by
      have hpl_eq : zeroSliceSpatialPlanePlaquette x q12 = zeroSlicePlaquette12 x := rfl
      rw [hpl_eq]
      have hinj := plaquetteBoundaryLinks_injective hL (zeroSlicePlaquette12 x)
      have h0_eq : plaquetteBoundaryLinks (zeroSlicePlaquette12 x) 0 = e₀ := rfl
      have hne01 : plaquetteBoundaryLinks (zeroSlicePlaquette12 x) 1 ≠ e₀ := fun h =>
        absurd (hinj (h.trans h0_eq.symm)) (by decide)
      have hne02 : plaquetteBoundaryLinks (zeroSlicePlaquette12 x) 2 ≠ e₀ := fun h =>
        absurd (hinj (h.trans h0_eq.symm)) (by decide)
      have hne03 : plaquetteBoundaryLinks (zeroSlicePlaquette12 x) 3 ≠ e₀ := fun h =>
        absurd (hinj (h.trans h0_eq.symm)) (by decide)
      have hhol : plaquetteHolonomy U₂ (zeroSlicePlaquette12 x) = centerPhase N 1 := by
        change U₂ (plaquetteBoundaryLinks (zeroSlicePlaquette12 x) 0) *
            U₂ (plaquetteBoundaryLinks (zeroSlicePlaquette12 x) 1) *
            (U₂ (plaquetteBoundaryLinks (zeroSlicePlaquette12 x) 2))⁻¹ *
            (U₂ (plaquetteBoundaryLinks (zeroSlicePlaquette12 x) 3))⁻¹ = centerPhase N 1
        rw [h0_eq]
        simp only [U₂, ↓reduceIte, hne01, hne02, hne03, mul_one, inv_one]
      rw [hhol]
      change ((centerScalar N 1 • (1 : Matrix (Fin N) (Fin N) ℂ)).trace).re < (N : ℝ)
      simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
        Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
      nlinarith
    have hsum_lt :
        (∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
          (plaquetteHolonomy U₂ (zeroSliceSpatialPlanePlaquette x q)).1.trace.re) <
        ∑ _q : { q : Fin 3 × Fin 3 // q.1 < q.2 }, (N : ℝ) :=
      Finset.sum_lt_sum (fun q _ => hle_N q) ⟨q12, Finset.mem_univ _, hlt_q12⟩
    have hcard : Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } = 3 := by decide
    have hrhs : (∑ _q : { q : Fin 3 × Fin 3 // q.1 < q.2 }, (N : ℝ)) = 3 * (N : ℝ) := by
      simp [Finset.sum_const, Finset.card_univ, hcard]
    rwa [hrhs] at hsum_lt
  exact ⟨U₁, U₂, by linarith⟩

/-- **Non-Degenerate All-`β` Variance of the Cubic-Symmetric Spatial Scalar Plaquette
(`0 < C_{P_{\mathrm{cubic}}}(0)`)**:
For every `N ≥ 2`, 4D periodic torus with `∀ μ, 2 ≤ L μ`, `β ∈ ℝ`, and spatial site `x`,
`0 < sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) 0`. -/
theorem zeroSliceCubicScalarPlaquette_correlator_zero_pos {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ) (β : ℝ) (x : Site4D L) :
    0 < sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) 0 :=
  sliceConnectedCorrelator_zero_pos_of_nonconstant β
    (continuous_zeroSliceCubicScalarPlaquette x)
    (zeroSliceCubicScalarPlaquette_nonconstant hN hL x)

end TruthMines.YangMills4DMassGap
