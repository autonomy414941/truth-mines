module

public import TruthMines.YangMills4DMassGap.PlaquetteIncidence
public import TruthMines.YangMills4DMassGap.TimeShiftAndZeroSlice

/-!
# All-`β` 4D `SU(N)` Connected Slice-Correlator OS Hankel Positivity, Variance Ceiling & Log-Convexity

Establishes across **all couplings `β ∈ ℝ`** and all `N` on even-time 4D periodic tori `L 0 = 2 * M`:
- **Connected Slice-Correlator OS Hankel Matrix Positivity**
  (`sliceConnectedCorrelator_hankel_complex_nonneg`, `sliceConnectedCorrelator_hankel_real_nonneg`):
  `0 ≤ (∑ i, ∑ j, star (c i) * c j * (C_O(i + j) : ℂ)).re` for all `K ≤ M` and `c : Fin (K + 1) → ℂ`;
- **Uniform Zero-Time Gibbs Variance Ceiling & Even-Time Spectral Positivity**
  (`abs_sliceConnectedCorrelator_le_zero`, `sliceConnectedCorrelator_even_nonneg`):
  `|C_O(τ)| ≤ C_O(0)` for all `τ : ℕ`, and `0 ≤ C_O(2t) ≤ C_O(0)` for all `t ≤ M`;
- **Two-Point Hankel Cauchy–Schwarz & Three-Point Log-Convexity**
  (`sliceConnectedCorrelator_hankel_cauchy_schwarz`, `sliceConnectedCorrelator_even_logConvex`):
  `C_O(a + b)² ≤ C_O(2a) * C_O(2b)` (`a, b ≤ M`) and `C_O(2t)² ≤ C_O(2(t - 1)) * C_O(2(t + 1))`;
- **Non-Vacuous Gauge-Invariant Zero-Slice Spatial Plaquette Witness**
  (`zeroSliceSpatialPlaquette`, `zeroSliceSpatialPlaquette_gaugeTransform`,
  `isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette`, `zeroSliceSpatialPlaquette_nonconstant`).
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
        star (c i) * c j * (sliceConnectedCorrelator N L β O (i.1 + j.1) : ℂ)).re := by
  let Otilde : GaugeConfig N L → ℝ := fun U => O U - wilsonExpectation N L β O
  have hOtilde : IsZeroSliceSpatialObservable Otilde := hO.sub_const _
  have hOtilde_cont : Continuous Otilde := hO_cont.sub continuous_const
  let F : GaugeConfig N L → ℂ := fun U =>
    ∑ j : Fin (K + 1), c j * ((Otilde (timeShiftConfig (j.1 : ZMod (L 0)) U) : ℝ) : ℂ)
  have hF_cont : Continuous F := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.mul
      (Complex.continuous_ofReal.comp (hOtilde_cont.comp (continuous_timeShiftConfig _)))
  have hF_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsClosedPosHalfLink M e → U₁ e = U₂ e) → F U₁ = F U₂ := by
    intro U₁ U₂ heq
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hOtilde.shifted_congr_closedPosHalf heven (by omega : j.1 ≤ M) heq]
  have hRP := wilsonExpectationC_siteReflect_pos heven β hF_cont hF_supp
  have hexpand :
      wilsonExpectationC N L β (fun U => star (F (siteReflectConfig U)) * F U) =
        ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          star (c i) * c j * (sliceConnectedCorrelator N L β O (i.1 + j.1) : ℂ) := by
    have hpt : (fun U : GaugeConfig N L => star (F (siteReflectConfig U)) * F U) =
        fun U => ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          (star (c i) * c j) *
            (((Otilde (timeShiftConfig (i.1 : ZMod (L 0)) (siteReflectConfig U)) : ℝ) : ℂ) *
              ((Otilde (timeShiftConfig (j.1 : ZMod (L 0)) U) : ℝ) : ℂ)) := by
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
          wilsonExpectationC_reflect_shifted_eq_correlator heven β hO i.1 j.1]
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

/-- **Non-Degenerate All-`β` 4D `SU(N)` Spatial-Plaquette Glueball Variance (`C_{P_{12}}(0) > 0`)**:
For every `N ≥ 2`, 4D periodic torus with `∀ μ, 2 ≤ L μ`, `β ∈ ℝ`, and spatial site `x`,
the connected zero-slice `0^{++}` spatial-plaquette correlator has strictly positive zero-time
variance `0 < sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0`. -/
theorem zeroSliceSpatialPlaquette_correlator_zero_pos {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ) (β : ℝ) (x : Site4D L) :
    0 < sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0 :=
  sliceConnectedCorrelator_zero_pos_of_nonconstant β
    (continuous_zeroSliceSpatialPlaquette x)
    (zeroSliceSpatialPlaquette_nonconstant hN hL x)

end TruthMines.YangMills4DMassGap
