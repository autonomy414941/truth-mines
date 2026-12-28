module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.TimeShiftAndZeroSlice

/-!
# All-`β` 4D `SU(N)` Connected Slice-Correlator OS Positivity, Variance Ceiling & Two-Point Cauchy–Schwarz

Establishes across **all couplings `β ∈ ℝ`** and all `N` on even-time 4D periodic tori `L 0 = 2 * M`:
- **Uniform Zero-Time Gibbs Variance Ceiling & Even-Time Spectral Positivity**
  (`abs_sliceConnectedCorrelator_le_zero`, `sliceConnectedCorrelator_even_nonneg`):
  `|C_O(τ)| ≤ C_O(0)` for every continuous `O` and `τ : ℕ`, and `0 ≤ C_O(2t) ≤ C_O(0)` for every
  continuous zero-slice spatial observable `O` and `t ≤ M`;
- **Two-Point Site-Reflection Hankel Cauchy–Schwarz**
  (`sliceConnectedCorrelator_hankel_cauchy_schwarz`):
  `C_O(a + b)² ≤ C_O(2a) * C_O(2b)` for every continuous zero-slice spatial observable `O` and
  `a, b ≤ M`;
- **Gauge-Invariant Zero-Slice Spatial `(1, 2)`-Plaquette Observable**
  (`zeroSliceSpatialPlaquette`, `continuous_zeroSliceSpatialPlaquette`,
  `zeroSliceSpatialPlaquette_gaugeTransform`,
  `isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.MeasureTheory.GaugeTheory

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

/-! ## Section 4: Gauge-Invariant Zero-Slice Spatial `(1, 2)`-Plaquette Observable -/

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

end TruthMines.YangMills4DPlaquetteCorrelationLength
