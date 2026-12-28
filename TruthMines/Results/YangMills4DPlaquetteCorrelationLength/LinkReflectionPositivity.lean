module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionPositivity
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.SliceCorrelatorHankel

/-!
# Shifted-Hankel and correlation consequences of link reflection positivity

The link reflection geometry and positivity theorem are imported from Core.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.MeasureTheory.GaugeTheory

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

/-- Dihedral reflection identity for shifted zero-slice spatial observables under `linkReflectConfig`:
`O (timeShiftConfig k (linkReflectConfig U)) = O (timeShiftConfig (1 - k) U)`. -/
theorem IsZeroSliceSpatialObservable.timeShift_linkReflect_eq {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (k : ZMod (L 0)) (U : GaugeConfig N L) :
    O (timeShiftConfig k (linkReflectConfig U)) =
      O (timeShiftConfig (1 - k) U) := by
  unfold linkReflectConfig
  have hcomm := siteReflectConfig_timeShiftConfig (-k) (timeShiftConfig 1 U)
  rw [neg_neg] at hcomm
  rw [← hcomm, hO.siteReflectConfig_eq heven, timeShiftConfig_add]
  ring_nf

/-- Shifting a zero-slice spatial observable forward by `j + 1` with `j + 1 ≤ M` (`L 0 = 2 * M`)
produces an observable supported strictly on `IsLinkPosHalf M`. -/
theorem IsZeroSliceSpatialObservable.shifted_succ_congr_linkPosHalf {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    {j : ℕ} (hj : j + 1 ≤ M)
    {U₁ U₂ : GaugeConfig N L}
    (h_eq : ∀ e : Link4D L, IsLinkPosHalf M e → U₁ e = U₂ e) :
    O (timeShiftConfig (((j + 1 : ℕ) : ZMod (L 0))) U₁) =
      O (timeShiftConfig (((j + 1 : ℕ) : ZMod (L 0))) U₂) := by
  refine hO _ _ fun e hμ hx0 => ?_
  rcases e with ⟨x, μ⟩
  dsimp only at hμ hx0
  rw [timeShiftConfig_apply, timeShiftConfig_apply]
  refine h_eq (timeShiftSite (((j + 1 : ℕ) : ZMod (L 0))) x, μ) ?_
  unfold IsLinkPosHalf
  simp only [hμ, ↓reduceIte, timeShiftSite, Function.update_self, hx0, zero_add]
  have hlt : j + 1 < L 0 := by omega
  rw [ZMod.val_natCast_of_lt hlt]
  omega

/-! ## Section 3: Shifted OS Hankel Positivity, All-Time Non-Negativity, Unit-Step Log-Convexity & Monotonicity -/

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
    (β : ℝ) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    {τ : ℕ} (hτ : τ ≤ 2 * M) :
    sliceConnectedCorrelator N L β O (2 * M - τ) = sliceConnectedCorrelator N L β O τ := by
  set Otilde : GaugeConfig N L → ℝ := fun U => O U - wilsonExpectation N L β O
  have hOtilde : IsZeroSliceSpatialObservable Otilde := hO.sub_const _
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
`0 ≤ C_O(τ)` for **every** Euclidean time `τ : ℕ` (both odd and even!) whenever `0 ≤ β`,
`L 0 = 2 * M` (`2 ≤ M`), and `O` is a gauge-invariant continuous zero-slice spatial observable. -/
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

/-- Real `2 × 2` Cauchy–Schwarz determinant inequality from a positive-semidefinite real symmetric
`2 × 2` quadratic form `∀ w₀ w₁ : ℝ, 0 ≤ w₀² a + 2 w₀ w₁ b + w₁² c` with `0 ≤ a, 0 ≤ c`. -/
private theorem real_quad2_cauchy_schwarz {a b c : ℝ}
    (ha : 0 ≤ a) (_hc : 0 ≤ c)
    (hquad : ∀ w₀ w₁ : ℝ, 0 ≤ w₀ ^ 2 * a + 2 * w₀ * w₁ * b + w₁ ^ 2 * c) :
    b ^ 2 ≤ a * c := by
  by_cases ha0 : a = 0
  · subst ha0
    have h1 := hquad (-b) 1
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
`C_O(τ)² ≤ C_O(τ - 1) * C_O(τ + 1)` across **every** integer time `1 ≤ τ` with `τ ≤ M`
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
  · have hk1 : 1 ≤ k := by omega
    have hcs := sliceConnectedCorrelator_shiftedHankel_cauchy_schwarz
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
  | @step m h1m ih =>
    exact le_trans (hunit m h2M) (ih (by omega))


end TruthMines.YangMills4DPlaquetteCorrelationLength
