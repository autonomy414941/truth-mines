module

public import TruthMines.YangMills4DMassGap.ContinuumMassGapBridge

/-!
# Multi-Time Osterwalder–Schrader Positive-Window Hilbert Space (`OSQuotientSpace`) and OS-Norm-Bounded Continuum Semigroup Contraction

Constructs the multi-time globally `SU(N)` gauge-invariant positive-window observable calculus
(`IsMultiTimePosWindowObservable`, `osCrossCorrelator`, `osCorrelator`), proves all-order unshifted
and shifted complex block-Hankel reflection positivity (`IsJointMultiChannelOSGramFamily`), builds
the complexified null-space quotient pre-Hilbert space `OSQuotientSpace hΓ` with self-adjoint
time-shift semigroup `osQuotientShift`, and establishes the renormalization-compatible
OS-norm-bounded common-subsequence continuum semigroup contraction theorem
`exists_subseq_continuum_jointMultiChannel_osQuotient_contraction_of_osNormBound`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

/-! ## Section 1: Bounded Stieltjes Double-Hankel Monotonicity & Null-Vector Annihilation -/

private theorem hankelPos_diag_nonneg {H : ℕ → ℝ} (hH : IsHankelPositiveCorrelator H) (m : ℕ) :
    0 ≤ H (2 * m) := by
  let i0 : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  let c : Fin (m + 1) → ℂ := fun i => if i = i0 then 1 else 0
  have hre := (hH m c).2
  have huniv :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), star (c i) * c j * (H (i.1 + j.1) : ℂ)) =
        (H (2 * m) : ℂ) := by
    have h1 :
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), star (c i) * c j * (H (i.1 + j.1) : ℂ)) =
          ∑ j : Fin (m + 1), star (c i0) * c j * (H (i0.1 + j.1) : ℂ) := by
      refine Finset.sum_eq_single i0 (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ i0) h)
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [c, hi]
    rw [h1]
    rw [Finset.sum_eq_single i0 (fun j _ hj => by simp [c, hj])
      (fun h => absurd (Finset.mem_univ i0) h)]
    have h2m : i0.1 + i0.1 = 2 * m := by dsimp [i0]; omega
    simp [c, h2m]
  rw [huniv, Complex.ofReal_re] at hre
  exact hre

private theorem hankelPos_two_by_two_cs {H : ℕ → ℝ} (hH : IsHankelPositiveCorrelator H) (m : ℕ) :
    (H (2 * m + 1)) ^ 2 ≤ H (2 * m) * H (2 * m + 2) := by
  have ha_nn : 0 ≤ H (2 * m) := hankelPos_diag_nonneg hH m
  let i0 : Fin (m + 2) := ⟨m, by omega⟩
  let i1 : Fin (m + 2) := ⟨m + 1, by omega⟩
  have hi_ne : i0 ≠ i1 := by intro h; have hv := congrArg Fin.val h; dsimp [i0, i1] at hv; omega
  have hquad : ∀ x y : ℝ,
      0 ≤ x ^ 2 * H (2 * m) + 2 * x * y * H (2 * m + 1) + y ^ 2 * H (2 * m + 2) := by
    intro x y
    let c : Fin (m + 2) → ℂ := fun i => if i = i0 then (x : ℂ) else if i = i1 then (y : ℂ) else 0
    have hre := (hH (m + 1) c).2
    have hpair : ({i0, i1} : Finset (Fin (m + 2))).sum
        (fun i => ({i0, i1} : Finset (Fin (m + 2))).sum
          (fun j => star (c i) * c j * (H (i.1 + j.1) : ℂ))) =
        ((x ^ 2 * H (2 * m) + 2 * x * y * H (2 * m + 1) + y ^ 2 * H (2 * m + 2) : ℝ) : ℂ) := by
      rw [Finset.sum_pair hi_ne, Finset.sum_pair hi_ne, Finset.sum_pair hi_ne]
      simp only [c, ↓reduceIte, hi_ne.symm, Complex.star_def, Complex.conj_ofReal]
      have h00 : i0.1 + i0.1 = 2 * m := by dsimp [i0]; omega
      have h01 : i0.1 + i1.1 = 2 * m + 1 := by dsimp [i0, i1]; omega
      have h10 : i1.1 + i0.1 = 2 * m + 1 := by dsimp [i0, i1]; omega
      have h11 : i1.1 + i1.1 = 2 * m + 2 := by dsimp [i1]; omega
      rw [h00, h01, h10, h11]
      push_cast; ring
    have huniv2 :
        ({i0, i1} : Finset (Fin (m + 2))).sum
          (fun i => ∑ j : Fin (m + 2), star (c i) * c j * (H (i.1 + j.1) : ℂ)) =
        ({i0, i1} : Finset (Fin (m + 2))).sum
          (fun i => ({i0, i1} : Finset (Fin (m + 2))).sum
            (fun j => star (c i) * c j * (H (i.1 + j.1) : ℂ))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine (Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin (m + 2))))
        fun j _ hj => ?_).symm
      have hj0 : j ≠ i0 := fun h => hj (by simp [h])
      have hj1 : j ≠ i1 := fun h => hj (by simp [h])
      simp [c, hj0, hj1]
    have htot :
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), star (c i) * c j * (H (i.1 + j.1) : ℂ)) =
          ((x ^ 2 * H (2 * m) + 2 * x * y * H (2 * m + 1) + y ^ 2 * H (2 * m + 2) : ℝ) : ℂ) := by
      have h1 :
          (∑ i : Fin (m + 2), ∑ j : Fin (m + 2), star (c i) * c j * (H (i.1 + j.1) : ℂ)) =
            ({i0, i1} : Finset (Fin (m + 2))).sum
              (fun i => ∑ j : Fin (m + 2), star (c i) * c j * (H (i.1 + j.1) : ℂ)) := by
        refine (Finset.sum_subset (Finset.subset_univ ({i0, i1} : Finset (Fin (m + 2))))
          fun i _ hi => ?_).symm
        have hi0 : i ≠ i0 := fun h => hi (by simp [h])
        have hi1 : i ≠ i1 := fun h => hi (by simp [h])
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [c, hi0, hi1]
      rw [h1, huniv2, hpair]
    rw [htot, Complex.ofReal_re] at hre
    exact hre
  by_cases ha0 : H (2 * m) = 0
  · by_cases hc0 : H (2 * m + 1) = 0
    · simp [ha0, hc0]
    · have hq2 := hquad (-((H (2 * m + 2) + 1) / (2 * H (2 * m + 1)))) 1
      rw [ha0] at hq2
      have hlin : 2 * (-((H (2 * m + 2) + 1) / (2 * H (2 * m + 1)))) * 1 * H (2 * m + 1) =
          -(H (2 * m + 2) + 1) := by field_simp [hc0]
      linarith
  · have ha_pos : 0 < H (2 * m) := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    have hq := hquad (-H (2 * m + 1)) (H (2 * m))
    have hfac : (-H (2 * m + 1)) ^ 2 * H (2 * m) +
        2 * (-H (2 * m + 1)) * H (2 * m) * H (2 * m + 1) +
        (H (2 * m)) ^ 2 * H (2 * m + 2) =
        H (2 * m) * (H (2 * m) * H (2 * m + 2) - (H (2 * m + 1)) ^ 2) := by ring
    rw [hfac] at hq
    have hsub : 0 ≤ H (2 * m) * H (2 * m + 2) - (H (2 * m + 1)) ^ 2 :=
      nonneg_of_mul_nonneg_right hq ha_pos
    linarith

/-- **Bounded Stieltjes Double-Hankel Monotonicity Theorem**:
Every real sequence `G : ℕ → ℝ` that is bounded above (`∃ B, ∀ n, G n ≤ B`) and satisfies
`IsStieltjesHankelPositiveCorrelator G` automatically satisfies `IsContinuumOSCorrelator G` and
`Antitone G` (hence `∀ n, G n ≤ G 0`, without requiring finite-torus periodic-mirror symmetry). -/
theorem IsStieltjesHankelPositiveCorrelator.isContinuumOSCorrelator_of_bddAbove
    {G : ℕ → ℝ} (hG : IsStieltjesHankelPositiveCorrelator G)
    (hbdd : ∃ B : ℝ, ∀ n : ℕ, G n ≤ B) :
    IsContinuumOSCorrelator G ∧ Antitone G := by
  rcases hbdd with ⟨B, hB⟩
  have hnn : ∀ n : ℕ, 0 ≤ G n := fun n => by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · exact hankelPos_diag_nonneg hG.1 m
    · exact hankelPos_diag_nonneg hG.2 m
  have hlc : ∀ n : ℕ, 1 ≤ n → (G n) ^ 2 ≤ G (n - 1) * G (n + 1) := fun n hn => by
    rcases Nat.even_or_odd' (n - 1) with ⟨m, hm | hm⟩
    · have hn_eq : n = 2 * m + 1 := by omega
      subst hn_eq
      simpa using hankelPos_two_by_two_cs hG.1 m
    · have hn_eq : n = 2 * m + 2 := by omega
      subst hn_eq
      have hcs := hankelPos_two_by_two_cs hG.2 m
      simpa [Nat.add_assoc] using hcs
  have hstep : ∀ m : ℕ, G (m + 1) ≤ G m := by
    intro m
    by_contra hnot
    push Not at hnot
    have hGm1_pos : 0 < G (m + 1) := lt_of_le_of_lt (hnn m) hnot
    have hGm_pos : 0 < G m := by
      rcases eq_or_lt_of_le (hnn m) with hm0 | hpos
      · have hsq := hlc (m + 1) (by omega)
        simp only [Nat.add_sub_cancel, ← hm0, zero_mul] at hsq
        nlinarith [sq_pos_of_pos hGm1_pos]
      · exact hpos
    set r : ℝ := G (m + 1) / G m
    have hr_gt1 : 1 < r := (one_lt_div hGm_pos).mpr hnot
    have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt1
    have hgrow : ∀ k : ℕ,
        0 < G (m + k) ∧ G m * r ^ k ≤ G (m + k) ∧ r * G (m + k) ≤ G (m + k + 1) := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.add_zero, pow_zero, mul_one]
        refine ⟨hGm_pos, le_rfl, ?_⟩
        dsimp only [r]
        rw [div_mul_cancel₀ _ (ne_of_gt hGm_pos)]
      | succ k ih =>
        rcases ih with ⟨hpos_k, hpow_k, hstep_k⟩
        have hpos_k1 : 0 < G (m + (k + 1)) := by
          have : m + (k + 1) = m + k + 1 := by omega
          rw [this]
          exact lt_of_lt_of_le (mul_pos hr_pos hpos_k) hstep_k
        have hpow_k1 : G m * r ^ (k + 1) ≤ G (m + (k + 1)) := by
          have : m + (k + 1) = m + k + 1 := by omega
          rw [this, pow_succ]
          calc G m * (r ^ k * r)
              = r * (G m * r ^ k) := by ring
            _ ≤ r * G (m + k) := mul_le_mul_of_nonneg_left hpow_k (le_of_lt hr_pos)
            _ ≤ G (m + k + 1) := hstep_k
        have hstep_k1 : r * G (m + (k + 1)) ≤ G (m + (k + 1) + 1) := by
          have hidx1 : m + (k + 1) = m + k + 1 := by omega
          rw [hidx1]
          have hsq := hlc (m + k + 1) (by omega)
          simp only [Nat.add_sub_cancel] at hsq
          have hmul : G (m + k) * (r * G (m + k + 1)) ≤ G (m + k) * G (m + k + 1 + 1) := by
            calc G (m + k) * (r * G (m + k + 1))
                = (r * G (m + k)) * G (m + k + 1) := by ring
              _ ≤ G (m + k + 1) * G (m + k + 1) :=
                  mul_le_mul_of_nonneg_right hstep_k (le_of_lt (by rwa [← hidx1]))
              _ = (G (m + k + 1)) ^ 2 := (sq _).symm
              _ ≤ G (m + k) * G (m + k + 1 + 1) := hsq
          exact le_of_mul_le_mul_left hmul hpos_k
        exact ⟨hpos_k1, hpow_k1, hstep_k1⟩
    have hpow_top : Tendsto (fun k : ℕ => G m * r ^ k) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hr_gt1).const_mul_atTop hGm_pos
    rcases (hpow_top.eventually_gt_atTop B).exists with ⟨k, hk_gt⟩
    have hk_le : G m * r ^ k ≤ B := le_trans (hgrow k).2.1 (hB (m + k))
    linarith
  have hanti : Antitone G := antitone_nat_of_succ_le hstep
  exact hG.isContinuumOSCorrelator fun n => hanti (Nat.zero_le n)

/-! ## Section 2: Multi-Time Osterwalder–Schrader Positive-Window Observables, Double-Hankel Positivity, and Parity-Free Cauchy–Schwarz -/

/-- **Continuous Globally `SU(N)` Gauge-Invariant Multi-Time Positive-Window Observable (`[0, r]`)**:
Generalizes `IsZeroSliceSpatialObservable` (`r = 0`) to arbitrary multi-time positive-window
observables supported on `IsClosedPosHalfLink r` (`if e.2 = 0 then (e.1 0).val < r else (e.1 0).val ≤ r`),
allowing arbitrary spatial links on slices `0, …, r` and temporal links on `0 → 1, …, r - 1 → r`. -/
structure IsMultiTimePosWindowObservable {N : ℕ} {L : Fin 4 → ℕ}
    (r : ℕ) (F : GaugeConfig N L → ℝ) : Prop where
  continuous : Continuous F
  gaugeInvariant : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L),
    F (gaugeTransform g U) = F U
  posWindow : ∀ U₁ U₂ : GaugeConfig N L,
    (∀ e : Link4D L, IsClosedPosHalfLink r e → U₁ e = U₂ e) → F U₁ = F U₂

theorem IsMultiTimePosWindowObservable.mono {N : ℕ} {L : Fin 4 → ℕ}
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {F : GaugeConfig N L → ℝ}
    (hF : IsMultiTimePosWindowObservable r₁ F) :
    IsMultiTimePosWindowObservable r₂ F where
  continuous := hF.continuous
  gaugeInvariant := hF.gaugeInvariant
  posWindow U₁ U₂ h := hF.posWindow U₁ U₂ fun e he => by
    refine h e ?_
    unfold IsClosedPosHalfLink at he ⊢
    split_ifs at he ⊢ <;> omega

theorem IsMultiTimePosWindowObservable.add {N : ℕ} {L : Fin 4 → ℕ} {r : ℕ}
    {F G : GaugeConfig N L → ℝ}
    (hF : IsMultiTimePosWindowObservable r F) (hG : IsMultiTimePosWindowObservable r G) :
    IsMultiTimePosWindowObservable r (fun U => F U + G U) where
  continuous := hF.continuous.add hG.continuous
  gaugeInvariant g U := by rw [hF.gaugeInvariant g U, hG.gaugeInvariant g U]
  posWindow U₁ U₂ h := by rw [hF.posWindow U₁ U₂ h, hG.posWindow U₁ U₂ h]

theorem IsMultiTimePosWindowObservable.sub {N : ℕ} {L : Fin 4 → ℕ} {r : ℕ}
    {F G : GaugeConfig N L → ℝ}
    (hF : IsMultiTimePosWindowObservable r F) (hG : IsMultiTimePosWindowObservable r G) :
    IsMultiTimePosWindowObservable r (fun U => F U - G U) where
  continuous := hF.continuous.sub hG.continuous
  gaugeInvariant g U := by rw [hF.gaugeInvariant g U, hG.gaugeInvariant g U]
  posWindow U₁ U₂ h := by rw [hF.posWindow U₁ U₂ h, hG.posWindow U₁ U₂ h]

theorem IsMultiTimePosWindowObservable.const_mul {N : ℕ} {L : Fin 4 → ℕ} {r : ℕ}
    (c : ℝ) {F : GaugeConfig N L → ℝ} (hF : IsMultiTimePosWindowObservable r F) :
    IsMultiTimePosWindowObservable r (fun U => c * F U) where
  continuous := continuous_const.mul hF.continuous
  gaugeInvariant g U := by rw [hF.gaugeInvariant g U]
  posWindow U₁ U₂ h := by rw [hF.posWindow U₁ U₂ h]

theorem isMultiTimePosWindowObservable_of_zeroSlice {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_cont : Continuous O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U) :
    IsMultiTimePosWindowObservable 0 O where
  continuous := hO_cont
  gaugeInvariant := hO_gauge
  posWindow U₁ U₂ h := hO U₁ U₂ fun e hμ hx0 => by
    refine h e ?_
    unfold IsClosedPosHalfLink
    simp [hμ, hx0]

/-- **Vacuum-Subtracted Osterwalder–Schrader Sesquilinear Matrix Element
`⟨P_{Ω^⊥} F, T^τ P_{Ω^⊥} G⟩_{ℋ_OS}`**:
Defined for arbitrary observables `F, G : GaugeConfig N L → ℝ` as
`Cov_{N, L, β}(F ∘ siteReflectConfig, G ∘ timeShiftConfig τ)`. -/
noncomputable def osCrossCorrelator (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (F G : GaugeConfig N L → ℝ) (τ : ℕ) : ℝ :=
  wilsonCovariance N L β
    (fun U => F (siteReflectConfig U))
    (fun U => G (timeShiftConfig (τ : ZMod (L 0)) U))

/-- **Diagonal Vacuum-Subtracted Osterwalder–Schrader Semigroup Matrix Element
`⟨P_{Ω^⊥} F, T^τ P_{Ω^⊥} F⟩_{ℋ_OS}`** (with `osCorrelator N L β F 0 = ‖P_{Ω^⊥} F‖_{ℋ_OS}²`). -/
noncomputable def osCorrelator (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (F : GaugeConfig N L → ℝ) (τ : ℕ) : ℝ :=
  osCrossCorrelator N L β F F τ

theorem wilsonExpectation_siteReflectConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (F : GaugeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => F (siteReflectConfig U)) = wilsonExpectation N L β F := by
  symm
  unfold wilsonExpectation
  rw [← (measurePreserving_siteReflectConfig N L).integral_comp'
    (fun U => F U * boltzmannWeight β U)]
  have hpt : ∀ U : GaugeConfig N L,
      F (siteReflectMeasurableEquiv N L U) *
          boltzmannWeight β (siteReflectMeasurableEquiv N L U) =
        F (siteReflectConfig U) * boltzmannWeight β U := by
    intro U
    have heq : siteReflectMeasurableEquiv N L U = siteReflectConfig U := rfl
    rw [heq]
    unfold boltzmannWeight
    rw [wilsonAction_siteReflectConfig]
  simp_rw [hpt]

theorem wilsonVariance_siteReflectConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (F : GaugeConfig N L → ℝ) :
    wilsonVariance N L β (fun U => F (siteReflectConfig U)) = wilsonVariance N L β F := by
  unfold wilsonVariance
  rw [wilsonExpectation_siteReflectConfig β F]
  exact wilsonExpectation_siteReflectConfig β (fun U => (F U - wilsonExpectation N L β F) ^ 2)

theorem wilsonVariance_timeShiftConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (τ : ZMod (L 0)) (F : GaugeConfig N L → ℝ) :
    wilsonVariance N L β (fun U => F (timeShiftConfig τ U)) = wilsonVariance N L β F := by
  unfold wilsonVariance
  rw [wilsonExpectation_timeShiftConfig β τ F]
  exact wilsonExpectation_timeShiftConfig β τ (fun U => (F U - wilsonExpectation N L β F) ^ 2)

theorem osCrossCorrelator_eq_sub_mul {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {F G : GaugeConfig N L → ℝ} (hF : Continuous F) (hG : Continuous G) (τ : ℕ) :
    osCrossCorrelator N L β F G τ =
      wilsonExpectation N L β
        (fun U => F (siteReflectConfig U) * G (timeShiftConfig (τ : ZMod (L 0)) U)) -
        wilsonExpectation N L β F * wilsonExpectation N L β G := by
  set μF := wilsonExpectation N L β F
  set μG := wilsonExpectation N L β G
  have hFr : Continuous (fun U : GaugeConfig N L => F (siteReflectConfig U)) :=
    hF.comp continuous_siteReflectConfig
  have hGt : Continuous (fun U : GaugeConfig N L => G (timeShiftConfig (τ : ZMod (L 0)) U)) :=
    hG.comp (continuous_timeShiftConfig _)
  unfold osCrossCorrelator wilsonCovariance
  rw [wilsonExpectation_siteReflectConfig β F, wilsonExpectation_timeShiftConfig β _ G]
  have hexp :
      (fun U : GaugeConfig N L =>
        (F (siteReflectConfig U) - μF) * (G (timeShiftConfig (τ : ZMod (L 0)) U) - μG)) =
      fun U =>
        (F (siteReflectConfig U) * G (timeShiftConfig (τ : ZMod (L 0)) U) +
          (-μG) * F (siteReflectConfig U)) +
          ((-μF) * G (timeShiftConfig (τ : ZMod (L 0)) U) + μF * μG) := by
    funext U; ring
  rw [hexp,
    wilsonExpectation_add β
      (f := fun U => F (siteReflectConfig U) * G (timeShiftConfig (τ : ZMod (L 0)) U) +
        (-μG) * F (siteReflectConfig U))
      (g := fun U => (-μF) * G (timeShiftConfig (τ : ZMod (L 0)) U) + μF * μG)
      ((hFr.mul hGt).add (continuous_const.mul hFr))
      ((continuous_const.mul hGt).add continuous_const),
    wilsonExpectation_add β
      (f := fun U => F (siteReflectConfig U) * G (timeShiftConfig (τ : ZMod (L 0)) U))
      (g := fun U => (-μG) * F (siteReflectConfig U))
      (hFr.mul hGt) (continuous_const.mul hFr),
    wilsonExpectation_add β
      (f := fun U => (-μF) * G (timeShiftConfig (τ : ZMod (L 0)) U))
      (g := fun _ => μF * μG)
      (continuous_const.mul hGt) continuous_const,
    wilsonExpectation_const_mul, wilsonExpectation_const_mul,
    wilsonExpectation_const, wilsonExpectation_siteReflectConfig,
    wilsonExpectation_timeShiftConfig]
  ring

/-- Exact reduction of `osCorrelator` to `sliceConnectedCorrelator` on zero-slice spatial observables. -/
theorem osCorrelator_eq_sliceConnectedCorrelator {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (β : ℝ)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O) (hO_cont : Continuous O)
    (τ : ℕ) :
    osCorrelator N L β O τ = sliceConnectedCorrelator N L β O τ := by
  rw [osCorrelator, osCrossCorrelator_eq_sub_mul β hO_cont hO_cont τ,
    sliceConnectedCorrelator_eq_sub_sq β hO_cont τ, sq]
  have hpt : (fun U : GaugeConfig N L =>
      O (siteReflectConfig U) * O (timeShiftConfig (τ : ZMod (L 0)) U)) =
      fun U => O U * O (timeShiftConfig (τ : ZMod (L 0)) U) := by
    funext U; rw [hO.siteReflectConfig_eq heven U]
  rw [hpt]

private theorem IsMultiTimePosWindowObservable.shifted_congr_closedPosHalf {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M r : ℕ} (heven : L 0 = 2 * M)
    {F : GaugeConfig N L → ℝ} (hF : IsMultiTimePosWindowObservable r F)
    {j : ℕ} (hj : j + r ≤ M)
    {U₁ U₂ : GaugeConfig N L}
    (heq : ∀ e : Link4D L, IsClosedPosHalfLink M e → U₁ e = U₂ e) :
    F (timeShiftConfig (j : ZMod (L 0)) U₁) = F (timeShiftConfig (j : ZMod (L 0)) U₂) := by
  refine hF.posWindow _ _ fun ⟨x, μ⟩ he => ?_
  rw [timeShiftConfig_apply, timeShiftConfig_apply]
  refine heq (timeShiftSite (j : ZMod (L 0)) x, μ) ?_
  have hx_lt : (x 0).val < L 0 := ZMod.val_lt (x 0)
  unfold IsClosedPosHalfLink at he ⊢
  by_cases hμ : μ = 0
  · simp only [hμ, ↓reduceIte] at he ⊢
    have hval : (timeShiftSite (j : ZMod (L 0)) x 0).val = (x 0).val + j := by
      simp only [timeShiftSite, Function.update_self]
      have hcast : x 0 + (j : ZMod (L 0)) = (((x 0).val + j : ℕ) : ZMod (L 0)) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [hcast]
      exact ZMod.val_natCast_of_lt (by omega)
    rw [hval]; omega
  · simp only [hμ, ↓reduceIte] at he ⊢
    have hval : (timeShiftSite (j : ZMod (L 0)) x 0).val = (x 0).val + j := by
      simp only [timeShiftSite, Function.update_self]
      have hcast : x 0 + (j : ZMod (L 0)) = (((x 0).val + j : ℕ) : ZMod (L 0)) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [hcast]
      exact ZMod.val_natCast_of_lt (by omega)
    rw [hval]; omega

private theorem IsMultiTimePosWindowObservable.shifted_succ_congr_linkPosHalf {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M r : ℕ} (heven : L 0 = 2 * M)
    {F : GaugeConfig N L → ℝ} (hF : IsMultiTimePosWindowObservable r F)
    {j : ℕ} (hj : j + 1 + r ≤ M)
    {U₁ U₂ : GaugeConfig N L}
    (heq : ∀ e : Link4D L, IsLinkPosHalf M e → U₁ e = U₂ e) :
    F (timeShiftConfig ((j + 1 : ℕ) : ZMod (L 0)) U₁) =
      F (timeShiftConfig ((j + 1 : ℕ) : ZMod (L 0)) U₂) := by
  refine hF.posWindow _ _ fun ⟨x, μ⟩ he => ?_
  rw [timeShiftConfig_apply, timeShiftConfig_apply]
  refine heq (timeShiftSite ((j + 1 : ℕ) : ZMod (L 0)) x, μ) ?_
  unfold IsClosedPosHalfLink at he
  unfold IsLinkPosHalf
  by_cases hμ : μ = 0
  · simp only [hμ, ↓reduceIte] at he ⊢
    have hval : (timeShiftSite ((j + 1 : ℕ) : ZMod (L 0)) x 0).val = (x 0).val + (j + 1) := by
      simp only [timeShiftSite, Function.update_self]
      have hcast : x 0 + (((j + 1 : ℕ) : ZMod (L 0))) =
          (((x 0).val + (j + 1) : ℕ) : ZMod (L 0)) := by
        rw [Nat.cast_add ((x 0).val) (j + 1), ZMod.natCast_zmod_val]
      rw [hcast]
      exact ZMod.val_natCast_of_lt (by omega)
    rw [hval]; omega
  · simp only [hμ, ↓reduceIte] at he ⊢
    have hval : (timeShiftSite ((j + 1 : ℕ) : ZMod (L 0)) x 0).val = (x 0).val + (j + 1) := by
      simp only [timeShiftSite, Function.update_self]
      have hcast : x 0 + (((j + 1 : ℕ) : ZMod (L 0))) =
          (((x 0).val + (j + 1) : ℕ) : ZMod (L 0)) := by
        rw [Nat.cast_add ((x 0).val) (j + 1), ZMod.natCast_zmod_val]
      rw [hcast]
      exact ZMod.val_natCast_of_lt (by omega)
    rw [hval]; omega

private theorem siteReflect_cross_shift_expectation {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    (F G : GaugeConfig N L → ℝ) (a b : ℕ) :
    wilsonExpectation N L β
      (fun U =>
        (F (timeShiftConfig (a : ZMod (L 0)) (siteReflectConfig U)) - wilsonExpectation N L β F) *
          (G (timeShiftConfig (b : ZMod (L 0)) U) - wilsonExpectation N L β G)) =
      osCrossCorrelator N L β F G (a + b) := by
  set μF := wilsonExpectation N L β F
  set μG := wilsonExpectation N L β G
  have hpt :
      (fun U : GaugeConfig N L =>
        (F (timeShiftConfig (a : ZMod (L 0)) (siteReflectConfig U)) - μF) *
          (G (timeShiftConfig (b : ZMod (L 0)) U) - μG)) =
      fun U =>
        (F (siteReflectConfig (timeShiftConfig (-(a : ZMod (L 0))) U)) - μF) *
          (G (timeShiftConfig (b : ZMod (L 0)) U) - μG) := by
    funext U
    have hcomm :
        timeShiftConfig (a : ZMod (L 0)) (siteReflectConfig U) =
          siteReflectConfig (timeShiftConfig (-(a : ZMod (L 0))) U) := by
      have h := siteReflectConfig_timeShiftConfig (-(a : ZMod (L 0))) U
      rw [neg_neg] at h
      exact h.symm
    rw [hcomm]
  rw [hpt,
    ← wilsonExpectation_timeShiftConfig β (a : ZMod (L 0))
      (fun U =>
        (F (siteReflectConfig (timeShiftConfig (-(a : ZMod (L 0))) U)) - μF) *
          (G (timeShiftConfig (b : ZMod (L 0)) U) - μG))]
  unfold osCrossCorrelator wilsonCovariance
  rw [wilsonExpectation_siteReflectConfig β F, wilsonExpectation_timeShiftConfig β _ G]
  congr 1
  funext U
  rw [timeShiftConfig_add, add_neg_cancel, timeShiftConfig_zero, timeShiftConfig_add]
  have hcast : ((a : ZMod (L 0)) + (b : ZMod (L 0))) = ((a + b : ℕ) : ZMod (L 0)) := by
    push_cast; ring
  rw [hcast]

private theorem linkReflect_cross_shift_expectation {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    (F G : GaugeConfig N L → ℝ) (a b : ℕ) :
    wilsonExpectation N L β
      (fun U =>
        (F (timeShiftConfig ((a + 1 : ℕ) : ZMod (L 0)) (linkReflectConfig U)) -
            wilsonExpectation N L β F) *
          (G (timeShiftConfig ((b + 1 : ℕ) : ZMod (L 0)) U) - wilsonExpectation N L β G)) =
      osCrossCorrelator N L β F G (a + b + 1) := by
  set μF := wilsonExpectation N L β F
  set μG := wilsonExpectation N L β G
  have hpt :
      (fun U : GaugeConfig N L =>
        (F (timeShiftConfig ((a + 1 : ℕ) : ZMod (L 0)) (linkReflectConfig U)) - μF) *
          (G (timeShiftConfig ((b + 1 : ℕ) : ZMod (L 0)) U) - μG)) =
      fun U =>
        (F (siteReflectConfig (timeShiftConfig (-(a : ZMod (L 0))) U)) - μF) *
          (G (timeShiftConfig ((b + 1 : ℕ) : ZMod (L 0)) U) - μG) := by
    funext U
    have hcomm :
        timeShiftConfig ((a + 1 : ℕ) : ZMod (L 0)) (linkReflectConfig U) =
          siteReflectConfig (timeShiftConfig (-(a : ZMod (L 0))) U) := by
      unfold linkReflectConfig
      have h := siteReflectConfig_timeShiftConfig (-(((a + 1 : ℕ) : ZMod (L 0))))
        (timeShiftConfig 1 U)
      rw [neg_neg, timeShiftConfig_add] at h
      have harg : (1 : ZMod (L 0)) + -(((a + 1 : ℕ) : ZMod (L 0))) = -(a : ZMod (L 0)) := by
        push_cast; ring
      rw [harg] at h
      exact h.symm
    rw [hcomm]
  rw [hpt,
    ← wilsonExpectation_timeShiftConfig β (a : ZMod (L 0))
      (fun U =>
        (F (siteReflectConfig (timeShiftConfig (-(a : ZMod (L 0))) U)) - μF) *
          (G (timeShiftConfig ((b + 1 : ℕ) : ZMod (L 0)) U) - μG))]
  unfold osCrossCorrelator wilsonCovariance
  rw [wilsonExpectation_siteReflectConfig β F, wilsonExpectation_timeShiftConfig β _ G]
  congr 1
  funext U
  rw [timeShiftConfig_add, add_neg_cancel, timeShiftConfig_zero, timeShiftConfig_add]
  have hcast : ((a : ZMod (L 0)) + ((b + 1 : ℕ) : ZMod (L 0))) =
      ((a + b + 1 : ℕ) : ZMod (L 0)) := by
    push_cast; ring
  rw [hcast]

/-- **All-Order Unshifted OS Hankel Reflection Positivity for Multi-Time Positive-Window Observables**:
For every continuous `F` supported on `IsClosedPosHalfLink r` (`L 0 = 2 * M`), every sample
`τ : Fin (K + 1) → ℕ` with `∀ j, τ j + r ≤ M`, and every `c : Fin (K + 1) → ℂ`,
`0 ≤ (∑ i, ∑ j, star (c i) * c j * (osCorrelator N L β F (τ i + τ j) : ℂ)).re`. -/
theorem osCorrelator_hankel_sampled_complex_nonneg {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M r : ℕ} (heven : L 0 = 2 * M)
    (β : ℝ) {F : GaugeConfig N L → ℝ} (hF : IsMultiTimePosWindowObservable r F)
    {K : ℕ} (τ : Fin (K + 1) → ℕ) (hτ : ∀ j : Fin (K + 1), τ j + r ≤ M)
    (c : Fin (K + 1) → ℂ) :
    (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
      star (c i) * c j * (osCorrelator N L β F (τ i + τ j) : ℂ)).im = 0 ∧
    0 ≤ (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
      star (c i) * c j * (osCorrelator N L β F (τ i + τ j) : ℂ)).re := by
  set μF := wilsonExpectation N L β F
  let Φ : GaugeConfig N L → ℂ := fun U =>
    ∑ j : Fin (K + 1), c j *
      ((F (timeShiftConfig (τ j : ZMod (L 0)) U) - μF : ℝ) : ℂ)
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum _ fun j _ =>
      continuous_const.mul
        (Complex.continuous_ofReal.comp
          ((hF.continuous.comp (continuous_timeShiftConfig _)).sub continuous_const))
  have hΦ_pos : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsClosedPosHalfLink M e → U₁ e = U₂ e) → Φ U₁ = Φ U₂ := by
    intro U₁ U₂ heq
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hF.shifted_congr_closedPosHalf heven (hτ j) heq]
  have hRP := wilsonExpectationC_siteReflect_pos heven β hΦ_cont hΦ_pos
  have hexpand :
      wilsonExpectationC N L β (fun U => star (Φ (siteReflectConfig U)) * Φ U) =
        ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          star (c i) * c j * (osCorrelator N L β F (τ i + τ j) : ℂ) := by
    have hpt :
        (fun U : GaugeConfig N L => star (Φ (siteReflectConfig U)) * Φ U) =
        fun U => ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          (star (c i) * c j) *
            (((F (timeShiftConfig (τ i : ZMod (L 0)) (siteReflectConfig U)) - μF) *
              (F (timeShiftConfig (τ j : ZMod (L 0)) U) - μF) : ℝ) : ℂ) := by
      funext U
      dsimp only [Φ]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, Complex.ofReal_mul]
      ring
    rw [hpt, wilsonExpectationC_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [wilsonExpectationC_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [wilsonExpectationC_const_mul, wilsonExpectationC_ofReal]
        dsimp only [osCorrelator]
        rw [siteReflect_cross_shift_expectation β F F (τ i) (τ j)]
      · intro j _
        exact continuous_const.mul
          (Complex.continuous_ofReal.comp
            (((hF.continuous.comp (continuous_timeShiftConfig _)).comp
              continuous_siteReflectConfig).sub continuous_const |>.mul
              ((hF.continuous.comp (continuous_timeShiftConfig _)).sub continuous_const)))
    · intro i _
      refine continuous_finsetSum _ fun j _ => ?_
      exact continuous_const.mul
        (Complex.continuous_ofReal.comp
          (((hF.continuous.comp (continuous_timeShiftConfig _)).comp
            continuous_siteReflectConfig).sub continuous_const |>.mul
            ((hF.continuous.comp (continuous_timeShiftConfig _)).sub continuous_const)))
  rwa [hexpand] at hRP

/-- **All-Order Shifted OS Hankel Reflection Positivity for Multi-Time Positive-Window Observables**:
For every continuous globally `SU(N)` gauge-invariant `F` supported on `IsClosedPosHalfLink r`
(`L 0 = 2 * M`, `2 ≤ M`, `0 ≤ β`), every sample `τ : Fin (K + 1) → ℕ` with `∀ j, τ j + 1 + r ≤ M`,
and every `c : Fin (K + 1) → ℂ`,
`0 ≤ (∑ i, ∑ j, star (c i) * c j * (osCorrelator N L β F (τ i + τ j + 1) : ℂ)).re`. -/
theorem osCorrelator_shiftedHankel_sampled_complex_nonneg {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M r : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {F : GaugeConfig N L → ℝ} (hF : IsMultiTimePosWindowObservable r F)
    {K : ℕ} (τ : Fin (K + 1) → ℕ) (hτ : ∀ j : Fin (K + 1), τ j + 1 + r ≤ M)
    (c : Fin (K + 1) → ℂ) :
    (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
      star (c i) * c j * (osCorrelator N L β F (τ i + τ j + 1) : ℂ)).im = 0 ∧
    0 ≤ (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
      star (c i) * c j * (osCorrelator N L β F (τ i + τ j + 1) : ℂ)).re := by
  set μF := wilsonExpectation N L β F
  let Φ : GaugeConfig N L → ℂ := fun U =>
    ∑ j : Fin (K + 1), c j *
      ((F (timeShiftConfig ((τ j + 1 : ℕ) : ZMod (L 0)) U) - μF : ℝ) : ℂ)
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum _ fun j _ =>
      continuous_const.mul
        (Complex.continuous_ofReal.comp
          ((hF.continuous.comp (continuous_timeShiftConfig _)).sub continuous_const))
  have hΦ_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L),
      Φ (gaugeTransform g U) = Φ U := by
    intro g U
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [timeShiftConfig_gaugeTransform, hF.gaugeInvariant]
  have hΦ_pos : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsLinkPosHalf M e → U₁ e = U₂ e) → Φ U₁ = Φ U₂ := by
    intro U₁ U₂ heq
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hF.shifted_succ_congr_linkPosHalf heven (hτ j) heq]
  have hRP := wilsonExpectationC_linkReflect_pos heven hM2 hβ hΦ_cont hΦ_gauge hΦ_pos
  have hexpand :
      wilsonExpectationC N L β (fun U => star (Φ (linkReflectConfig U)) * Φ U) =
        ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          star (c i) * c j * (osCorrelator N L β F (τ i + τ j + 1) : ℂ) := by
    have hpt :
        (fun U : GaugeConfig N L => star (Φ (linkReflectConfig U)) * Φ U) =
        fun U => ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          (star (c i) * c j) *
            (((F (timeShiftConfig ((τ i + 1 : ℕ) : ZMod (L 0)) (linkReflectConfig U)) - μF) *
              (F (timeShiftConfig ((τ j + 1 : ℕ) : ZMod (L 0)) U) - μF) : ℝ) : ℂ) := by
      funext U
      dsimp only [Φ]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, Complex.ofReal_mul]
      ring
    rw [hpt, wilsonExpectationC_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [wilsonExpectationC_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [wilsonExpectationC_const_mul, wilsonExpectationC_ofReal]
        dsimp only [osCorrelator]
        rw [linkReflect_cross_shift_expectation β F F (τ i) (τ j)]
      · intro j _
        exact continuous_const.mul
          (Complex.continuous_ofReal.comp
            (((hF.continuous.comp (continuous_timeShiftConfig _)).comp
              continuous_linkReflectConfig).sub continuous_const |>.mul
              ((hF.continuous.comp (continuous_timeShiftConfig _)).sub continuous_const)))
    · intro i _
      refine continuous_finsetSum _ fun j _ => ?_
      exact continuous_const.mul
        (Complex.continuous_ofReal.comp
          (((hF.continuous.comp (continuous_timeShiftConfig _)).comp
            continuous_linkReflectConfig).sub continuous_const |>.mul
            ((hF.continuous.comp (continuous_timeShiftConfig _)).sub continuous_const)))
  rwa [hexpand] at hRP

/-- **Non-Negativity of Multi-Time OS Matrix Elements (`0 ≤ osCorrelator N L β F τ`)** across all
`τ ≤ 2 * (M - r)` (in particular `0 ≤ osCorrelator N L β F 0 = ‖P_{Ω^⊥} F‖_{ℋ_OS}²` when `r ≤ M`). -/
theorem osCorrelator_nonneg {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M r : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {F : GaugeConfig N L → ℝ} (hF : IsMultiTimePosWindowObservable r F)
    (hrM : r ≤ M) {τ : ℕ} (hτ : τ ≤ 2 * (M - r)) :
    0 ≤ osCorrelator N L β F τ := by
  rcases Nat.even_or_odd' τ with ⟨a, rfl | rfl⟩
  · have ha : a + r ≤ M := by omega
    have h := (osCorrelator_hankel_sampled_complex_nonneg heven β hF
      (K := 0) (fun _ => a) (fun _ => ha) (fun _ => 1)).2
    have h2a : a + a = 2 * a := by omega
    simpa [h2a] using h
  · have ha : a + 1 + r ≤ M := by omega
    have h := (osCorrelator_shiftedHankel_sampled_complex_nonneg heven hM2 hβ hF
      (K := 0) (fun _ => a) (fun _ => ha) (fun _ => 1)).2
    have h2a1 : a + a + 1 = 2 * a + 1 := by omega
    simpa [h2a1] using h

private theorem two_point_psd_cs {a b c : ℝ}
    (ha : 0 ≤ a) (hquad : ∀ x y : ℝ, 0 ≤ x ^ 2 * a + 2 * x * y * b + y ^ 2 * c) :
    b ^ 2 ≤ a * c := by
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · simp [ha0, hb0]
    · have hq := hquad (-((c + 1) / (2 * b))) 1
      rw [ha0] at hq
      have hlin : 2 * (-((c + 1) / (2 * b))) * 1 * b = -(c + 1) := by field_simp [hb0]
      linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hq := hquad (-b) a
    have hfac : (-b) ^ 2 * a + 2 * (-b) * a * b + a ^ 2 * c = a * (a * c - b ^ 2) := by ring
    rw [hfac] at hq
    linarith [nonneg_of_mul_nonneg_right hq ha_pos]

/-- **Unit-Step Three-Point OS Log-Convexity for Multi-Time Positive-Window Observables**:
For every `IsMultiTimePosWindowObservable r F` (`L 0 = 2 * M`, `2 ≤ M`, `0 ≤ β`) and every `1 ≤ τ`
with `τ + r ≤ M`, `(osCorrelator N L β F τ)² ≤ osCorrelator N L β F (τ - 1) * osCorrelator N L β F (τ + 1)`. -/
theorem osCorrelator_unit_logConvex {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M r : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {F : GaugeConfig N L → ℝ} (hF : IsMultiTimePosWindowObservable r F)
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτM : τ + r ≤ M) :
    (osCorrelator N L β F τ) ^ 2 ≤
      osCorrelator N L β F (τ - 1) * osCorrelator N L β F (τ + 1) := by
  have hrM : r ≤ M := by omega
  have hnn_prev : 0 ≤ osCorrelator N L β F (τ - 1) :=
    osCorrelator_nonneg heven hM2 hβ hF hrM (by omega)
  rcases Nat.even_or_odd' (τ - 1) with ⟨a, ha | ha⟩
  · have hτ_eq : τ = 2 * a + 1 := by omega
    subst hτ_eq
    refine two_point_psd_cs hnn_prev fun x y => ?_
    let τs : Fin 2 → ℕ := ![a, a + 1]
    let cs : Fin 2 → ℂ := ![(x : ℂ), (y : ℂ)]
    have hre := (osCorrelator_hankel_sampled_complex_nonneg heven β hF τs
      (fun j => by fin_cases j <;> (dsimp [τs]; omega)) cs).2
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hre
    simp only [τs, cs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, Complex.conj_ofReal] at hre
    have h00 : a + a = 2 * a + 1 - 1 := by omega
    have h01 : a + (a + 1) = 2 * a + 1 := by omega
    have h10 : a + 1 + a = 2 * a + 1 := by omega
    have h11 : a + 1 + (a + 1) = 2 * a + 1 + 1 := by omega
    rw [h00, h01, h10, h11] at hre
    exact (by convert hre using 1; simp [Complex.add_re, Complex.mul_re]; ring)
  · have hτ_eq : τ = 2 * a + 2 := by omega
    subst hτ_eq
    refine two_point_psd_cs hnn_prev fun x y => ?_
    let τs : Fin 2 → ℕ := ![a, a + 1]
    let cs : Fin 2 → ℂ := ![(x : ℂ), (y : ℂ)]
    have hre := (osCorrelator_shiftedHankel_sampled_complex_nonneg heven hM2 hβ hF τs
      (fun j => by fin_cases j <;> (dsimp [τs]; omega)) cs).2
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hre
    simp only [τs, cs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, Complex.conj_ofReal] at hre
    have h00 : a + a + 1 = 2 * a + 2 - 1 := by omega
    have h01 : a + (a + 1) + 1 = 2 * a + 2 := by omega
    have h10 : a + 1 + a + 1 = 2 * a + 2 := by omega
    have h11 : a + 1 + (a + 1) + 1 = 2 * a + 2 + 1 := by omega
    rw [h00, h01, h10, h11] at hre
    exact (by convert hre using 1; simp [Complex.add_re, Complex.mul_re]; ring)

/-- **Parity-Free All-Sector OS Sesquilinear Cauchy–Schwarz Across Multi-Time Channels**:
For any `IsMultiTimePosWindowObservable r₁ F`, `IsMultiTimePosWindowObservable r₂ G`
(`L 0 = 2 * M`, `2 ≤ M`, `0 ≤ β`), and any `τ : ℕ` (even or odd!) satisfying
`(τ + 1) / 2 + max r₁ r₂ ≤ M` (in particular whenever `τ + max r₁ r₂ ≤ M`),
`(osCrossCorrelator N L β F G τ)² ≤ osCorrelator N L β F τ * osCorrelator N L β G τ`. -/
theorem osCrossCorrelator_sq_le_mul {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M r₁ r₂ : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β)
    {F G : GaugeConfig N L → ℝ}
    (hF : IsMultiTimePosWindowObservable r₁ F) (hG : IsMultiTimePosWindowObservable r₂ G)
    {τ : ℕ} (hτ : (τ + 1) / 2 + max r₁ r₂ ≤ M) :
    (osCrossCorrelator N L β F G τ) ^ 2 ≤
      osCorrelator N L β F τ * osCorrelator N L β G τ := by
  have hr1 : r₁ ≤ max r₁ r₂ := le_max_left _ _
  have hr2 : r₂ ≤ max r₁ r₂ := le_max_right _ _
  have hF_nn : 0 ≤ osCorrelator N L β F τ :=
    osCorrelator_nonneg heven hM2 hβ hF (by omega) (by omega)
  refine two_point_psd_cs hF_nn fun x y => ?_
  let H : GaugeConfig N L → ℝ := fun U => x * F U + y * G U
  have hH : IsMultiTimePosWindowObservable (max r₁ r₂) H :=
    ((hF.mono hr1).const_mul x).add ((hG.mono hr2).const_mul y)
  have hH_nn : 0 ≤ osCorrelator N L β H τ :=
    osCorrelator_nonneg heven hM2 hβ hH (by omega) (by omega)
  have hH_eq : osCorrelator N L β H τ =
      x ^ 2 * osCorrelator N L β F τ +
        2 * x * y * osCrossCorrelator N L β F G τ +
        y ^ 2 * osCorrelator N L β G τ := by
    -- Expand `wilsonCovariance (H ∘ Θ) (H ∘ T_τ)` using symmetry `osCrossCorrelator G F τ = osCrossCorrelator F G τ`
    have hsymm : osCrossCorrelator N L β G F τ = osCrossCorrelator N L β F G τ := by
      rcases Nat.even_or_odd' τ with ⟨a, rfl | rfl⟩
      · rw [show 2 * a = a + a by omega,
          ← siteReflect_cross_shift_expectation β G F a a,
          ← siteReflect_cross_shift_expectation β F G a a]
        set μF := wilsonExpectation N L β F
        set μG := wilsonExpectation N L β G
        rw [← wilsonExpectation_siteReflectConfig β
          (fun U =>
            (G (timeShiftConfig (a : ZMod (L 0)) (siteReflectConfig U)) - μG) *
              (F (timeShiftConfig (a : ZMod (L 0)) U) - μF))]
        congr 1; funext U
        rw [siteReflectConfig_involutive, mul_comm]
      · rw [show 2 * a + 1 = a + a + 1 by omega,
          ← linkReflect_cross_shift_expectation β G F a a,
          ← linkReflect_cross_shift_expectation β F G a a]
        set μF := wilsonExpectation N L β F
        set μG := wilsonExpectation N L β G
        have hrefl_link : ∀ f : GaugeConfig N L → ℝ,
            wilsonExpectation N L β (fun U => f (linkReflectConfig U)) =
              wilsonExpectation N L β f := by
          intro f
          unfold linkReflectConfig
          rw [wilsonExpectation_timeShiftConfig β 1 (fun U => f (siteReflectConfig U)),
            wilsonExpectation_siteReflectConfig β f]
        rw [← hrefl_link
          (fun U =>
            (G (timeShiftConfig ((a + 1 : ℕ) : ZMod (L 0)) (linkReflectConfig U)) - μG) *
              (F (timeShiftConfig ((a + 1 : ℕ) : ZMod (L 0)) U) - μF))]
        congr 1; funext U
        rw [linkReflectConfig_involutive, mul_comm]
    set μF := wilsonExpectation N L β F
    set μG := wilsonExpectation N L β G
    have hμH : wilsonExpectation N L β H = x * μF + y * μG := by
      dsimp only [H]
      rw [wilsonExpectation_add β (f := fun U => x * F U) (g := fun U => y * G U)
        (continuous_const.mul hF.continuous)
        (continuous_const.mul hG.continuous),
        wilsonExpectation_const_mul, wilsonExpectation_const_mul]
    unfold osCorrelator osCrossCorrelator wilsonCovariance
    rw [wilsonExpectation_siteReflectConfig β H, wilsonExpectation_timeShiftConfig β _ H,
      wilsonExpectation_siteReflectConfig β F, wilsonExpectation_timeShiftConfig β _ F,
      wilsonExpectation_siteReflectConfig β G, wilsonExpectation_timeShiftConfig β _ G, hμH]
    let f₁ : GaugeConfig N L → ℝ := fun U => F (siteReflectConfig U) - μF
    let f₂ : GaugeConfig N L → ℝ := fun U => F (timeShiftConfig (τ : ZMod (L 0)) U) - μF
    let g₁ : GaugeConfig N L → ℝ := fun U => G (siteReflectConfig U) - μG
    let g₂ : GaugeConfig N L → ℝ := fun U => G (timeShiftConfig (τ : ZMod (L 0)) U) - μG
    have hf₁ : Continuous f₁ := (hF.continuous.comp continuous_siteReflectConfig).sub continuous_const
    have hf₂ : Continuous f₂ := (hF.continuous.comp (continuous_timeShiftConfig _)).sub continuous_const
    have hg₁ : Continuous g₁ := (hG.continuous.comp continuous_siteReflectConfig).sub continuous_const
    have hg₂ : Continuous g₂ := (hG.continuous.comp (continuous_timeShiftConfig _)).sub continuous_const
    have hlin :
        (fun U : GaugeConfig N L =>
          (H (siteReflectConfig U) - (x * μF + y * μG)) *
            (H (timeShiftConfig (τ : ZMod (L 0)) U) - (x * μF + y * μG))) =
        fun U =>
          ((x ^ 2) * (f₁ U * f₂ U) + (x * y) * (f₁ U * g₂ U)) +
            ((x * y) * (g₁ U * f₂ U) + (y ^ 2) * (g₁ U * g₂ U)) := by
      funext U; dsimp only [H, f₁, f₂, g₁, g₂]; ring
    rw [hlin,
      wilsonExpectation_add β
        (f := fun U => (x ^ 2) * (f₁ U * f₂ U) + (x * y) * (f₁ U * g₂ U))
        (g := fun U => (x * y) * (g₁ U * f₂ U) + (y ^ 2) * (g₁ U * g₂ U))
        ((continuous_const.mul (hf₁.mul hf₂)).add (continuous_const.mul (hf₁.mul hg₂)))
        ((continuous_const.mul (hg₁.mul hf₂)).add (continuous_const.mul (hg₁.mul hg₂))),
      wilsonExpectation_add β
        (f := fun U => (x ^ 2) * (f₁ U * f₂ U))
        (g := fun U => (x * y) * (f₁ U * g₂ U))
        (continuous_const.mul (hf₁.mul hf₂)) (continuous_const.mul (hf₁.mul hg₂)),
      wilsonExpectation_add β
        (f := fun U => (x * y) * (g₁ U * f₂ U))
        (g := fun U => (y ^ 2) * (g₁ U * g₂ U))
        (continuous_const.mul (hg₁.mul hf₂)) (continuous_const.mul (hg₁.mul hg₂)),
      wilsonExpectation_const_mul, wilsonExpectation_const_mul,
      wilsonExpectation_const_mul, wilsonExpectation_const_mul]
    have hgf_eq : wilsonExpectation N L β (fun U => g₁ U * f₂ U) =
        wilsonExpectation N L β (fun U => f₁ U * g₂ U) := by
      simpa only [osCrossCorrelator, wilsonCovariance,
        wilsonExpectation_siteReflectConfig β F, wilsonExpectation_timeShiftConfig β _ F,
        wilsonExpectation_siteReflectConfig β G, wilsonExpectation_timeShiftConfig β _ G,
        f₁, f₂, g₁, g₂] using hsymm
    rw [hgf_eq]
    ring
  rwa [hH_eq] at hH_nn

theorem abs_osCrossCorrelator_le_sqrt {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M r₁ r₂ : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β)
    {F G : GaugeConfig N L → ℝ}
    (hF : IsMultiTimePosWindowObservable r₁ F) (hG : IsMultiTimePosWindowObservable r₂ G)
    {τ : ℕ} (hτ : (τ + 1) / 2 + max r₁ r₂ ≤ M) :
    |osCrossCorrelator N L β F G τ| ≤
      Real.sqrt (osCorrelator N L β F τ * osCorrelator N L β G τ) := by
  have hsq := osCrossCorrelator_sq_le_mul heven hM2 hβ hF hG hτ
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs] at h

/-! ### Non-Zero-Slice Multi-Time Witnesses: Electric Temporal-Spatial Plaquette & Odd-Parity Difference -/

/-- `(0, 1)` temporal-spatial electric plaquette anchored on slice `x_0 = 0`. -/
def temporalPlaquette01Obj {L : Fin 4 → ℕ} (x : Site4D L) : Plaquette4D L :=
  ⟨(Function.update x 0 0, ((0 : Fin 4), (1 : Fin 4))),
    show (0 : Fin 4) < 1 by decide⟩

/-- Normalized real trace `(1 / N) Re Tr U_{p_{01}}` of the `(0, 1)` temporal-spatial electric
plaquette anchored at `(0, x₁, x₂, x₃)` (`r = 1` multi-time positive-window observable). -/
noncomputable def temporalPlaquette01 {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (U : GaugeConfig N L) : ℝ :=
  (plaquetteHolonomy U (temporalPlaquette01Obj x)).1.trace.re / (N : ℝ)

theorem isMultiTimePosWindowObservable_temporalPlaquette01 {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL0 : 2 ≤ L 0) (x : Site4D L) :
    IsMultiTimePosWindowObservable 1 (temporalPlaquette01 (N := N) x) where
  continuous :=
    (Complex.continuous_re.comp
      ((continuous_plaquetteHolonomy _).subtype_val.matrix_trace)).div_const _
  gaugeInvariant g U := by
    unfold temporalPlaquette01
    rw [trace_plaquetteHolonomy_gaugeTransform]
  posWindow U₁ U₂ h := by
    unfold temporalPlaquette01 temporalPlaquette01Obj plaquetteHolonomy
    dsimp only
    let x₀ : Site4D L := Function.update x 0 0
    have hx₀0 : (x₀ 0).val = 0 := by simp [x₀]
    have hs1_0 : (shiftSite x₀ 1 0).val = 0 := by simp [shiftSite, x₀]
    have hs0_0 : (shiftSite x₀ 0 0).val = 1 := by
      simp only [shiftSite, x₀, Function.update_self, zero_add]
      exact ZMod.val_one_eq_one_mod (L 0) ▸ Nat.mod_eq_of_lt hL0
    have hl1 : U₁ (x₀, 0) = U₂ (x₀, 0) :=
      h (x₀, 0) (by unfold IsClosedPosHalfLink; simp [hx₀0])
    have hl2 : U₁ (shiftSite x₀ 0, 1) = U₂ (shiftSite x₀ 0, 1) :=
      h (shiftSite x₀ 0, 1) (by unfold IsClosedPosHalfLink; simp [hs0_0])
    have hl3 : U₁ (shiftSite x₀ 1, 0) = U₂ (shiftSite x₀ 1, 0) :=
      h (shiftSite x₀ 1, 0) (by unfold IsClosedPosHalfLink; simp [hs1_0])
    have hl4 : U₁ (x₀, 1) = U₂ (x₀, 1) :=
      h (x₀, 1) (by unfold IsClosedPosHalfLink; simp [hx₀0])
    change (U₁ (x₀, 0) * U₁ (shiftSite x₀ 0, 1) *
        (U₁ (shiftSite x₀ 1, 0))⁻¹ * (U₁ (x₀, 1))⁻¹).1.trace.re / (N : ℝ) =
      (U₂ (x₀, 0) * U₂ (shiftSite x₀ 0, 1) *
        (U₂ (shiftSite x₀ 1, 0))⁻¹ * (U₂ (x₀, 1))⁻¹).1.trace.re / (N : ℝ)
    rw [hl1, hl2, hl3, hl4]

/-- Certifies that `temporalPlaquette01` is genuinely outside `IsZeroSliceSpatialObservable`
(it depends non-trivially on temporal links `e.2 = 0`). -/
theorem not_isZeroSliceSpatialObservable_temporalPlaquette01 {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL : ∀ μ, 2 ≤ L μ) (x : Site4D L) :
    ¬IsZeroSliceSpatialObservable (temporalPlaquette01 (N := N) x) := by
  intro hzero
  have : NeZero N := ⟨by omega⟩
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let p : Plaquette4D L := temporalPlaquette01Obj x
  let e₀ : Link4D L := plaquetteBoundaryLinks p 0
  have he₀_dir : e₀.2 = 0 := rfl
  let U₁ : GaugeConfig N L := fun _ => 1
  let U₂ : GaugeConfig N L := fun e => if e = e₀ then centerPhase N 1 else 1
  have heq_val : temporalPlaquette01 x U₁ = temporalPlaquette01 x U₂ :=
    hzero U₁ U₂ fun e hμ _ => by
      have hne : e ≠ e₀ := fun h => hμ (h ▸ he₀_dir)
      simp [U₁, U₂, hne]
  have hU₁ : temporalPlaquette01 x U₁ = 1 := by
    change (plaquetteHolonomy U₁ p).1.trace.re / (N : ℝ) = 1
    have hp1 : plaquetteHolonomy U₁ p = 1 := by unfold plaquetteHolonomy; simp [U₁]
    rw [hp1]
    change ((1 : Matrix (Fin N) (Fin N) ℂ).trace).re / (N : ℝ) = 1
    simp [Matrix.trace_one, hNr]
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
  have hU₂ : temporalPlaquette01 x U₂ = (centerScalar N 1).re := by
    change (plaquetteHolonomy U₂ p).1.trace.re / (N : ℝ) = _
    rw [hU₂_hol]
    change ((centerScalar N 1 • (1 : Matrix (Fin N) (Fin N) ℂ)).trace).re / (N : ℝ) = _
    simp [Matrix.trace_smul, Matrix.trace_one, mul_div_cancel_right₀ _ hNr]
  rw [hU₁, hU₂] at heq_val
  have hnorm := norm_centerScalar N 1
  have hsq : (centerScalar N 1).re ^ 2 + (centerScalar N 1).im ^ 2 = 1 := by
    have hns : Complex.normSq (centerScalar N 1) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    rwa [Complex.normSq_apply, ← sq, ← sq] at hns
  have him : (centerScalar N 1).im = 0 := by
    rw [← heq_val] at hsq
    exact sq_eq_zero_iff.mp (by linarith)
  have hc1 : centerScalar N 1 = 1 := Complex.ext heq_val.symm (by simp [him])
  unfold centerScalar at hc1
  rw [Complex.exp_eq_one_iff] at hc1
  rcases hc1 with ⟨m, hm⟩
  have hval : ((1 : ZMod N).val : ℂ) = (1 : ℂ) := by
    have hv : ((1 : ℕ) : ZMod N).val = 1 := ZMod.val_natCast_of_lt (by omega : 1 < N)
    simpa using congrArg (Nat.cast (R := ℂ)) hv
  rw [hval] at hm
  have hN_neC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2piI_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hmul : (2 * (Real.pi : ℂ) * Complex.I) * 1 =
      (2 * (Real.pi : ℂ) * Complex.I) * ((m : ℂ) * (N : ℂ)) := by
    have h1 := congrArg (· * (N : ℂ)) hm
    rw [div_mul_cancel₀ _ hN_neC] at h1
    linear_combination h1
  have hmn1 : (m : ℂ) * (N : ℂ) = 1 := (mul_left_cancel₀ h2piI_ne hmul).symm
  have hmnZ : m * (N : ℤ) = 1 := by exact_mod_cast hmn1
  have hN_dvd : (N : ℤ) ∣ 1 := ⟨m, by linarith⟩
  have hN_le1 : (N : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hN_dvd
  omega

/-- **Odd-Parity Multi-Time Two-Slice Spatial-Plaquette Difference (`r = 1`)**:
`D_P(U) = P_{12}(1, x)(U) - P_{12}(0, x)(U)`, antisymmetric under mid-plane reflection
`linkReflectConfig` (`D_P ∘ linkReflectConfig = - D_P`). -/
noncomputable def twoSlicePlaquetteDiff {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (U : GaugeConfig N L) : ℝ :=
  zeroSliceSpatialPlaquette x (timeShiftConfig 1 U) - zeroSliceSpatialPlaquette x U

theorem isMultiTimePosWindowObservable_twoSlicePlaquetteDiff {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hL0 : 2 ≤ L 0) (x : Site4D L) :
    IsMultiTimePosWindowObservable 1 (twoSlicePlaquetteDiff (N := N) x) := by
  have h1 : IsMultiTimePosWindowObservable 1
      (fun U : GaugeConfig N L => zeroSliceSpatialPlaquette x (timeShiftConfig 1 U)) :=
    { continuous := (continuous_zeroSliceSpatialPlaquette x).comp (continuous_timeShiftConfig 1)
      gaugeInvariant := fun g U => by
        rw [timeShiftConfig_gaugeTransform, zeroSliceSpatialPlaquette_gaugeTransform]
      posWindow := fun U₁ U₂ h =>
        isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette x _ _ fun ⟨y, μ⟩ hμ hy0 => by
          dsimp only at hμ hy0
          rw [timeShiftConfig_apply, timeShiftConfig_apply]
          refine h (timeShiftSite 1 y, μ) ?_
          unfold IsClosedPosHalfLink
          simp only [hμ, ↓reduceIte, timeShiftSite, Function.update_self, hy0, zero_add]
          have hv1 : (1 : ZMod (L 0)).val = 1 :=
            ZMod.val_one_eq_one_mod (L 0) ▸ Nat.mod_eq_of_lt hL0
          rw [hv1] }
  have h0 : IsMultiTimePosWindowObservable 1 (zeroSliceSpatialPlaquette (N := N) x) :=
    (isMultiTimePosWindowObservable_of_zeroSlice
      (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette x)
      (continuous_zeroSliceSpatialPlaquette x)
      (zeroSliceSpatialPlaquette_gaugeTransform x)).mono (Nat.zero_le 1)
  exact h1.sub h0

theorem twoSlicePlaquetteDiff_linkReflectConfig {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (x : Site4D L) (U : GaugeConfig N L) :
    twoSlicePlaquetteDiff x (linkReflectConfig U) = -twoSlicePlaquetteDiff x U := by
  unfold twoSlicePlaquetteDiff
  have hO := isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette (N := N) x
  have h1 := hO.timeShift_linkReflect_eq heven 1 U
  have h0 := hO.timeShift_linkReflect_eq heven 0 U
  simp only [sub_self, sub_zero, timeShiftConfig_zero] at h1 h0
  rw [h1, h0]
  ring

private theorem osCorrelator_twoSliceDiff_zero_of_zeroSlice {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (β : ℝ) {P : GaugeConfig N L → ℝ}
    (hP_zero : IsZeroSliceSpatialObservable P) (hP_cont : Continuous P) :
    osCorrelator N L β (fun U => P (timeShiftConfig 1 U) - P U) 0 =
      sliceConnectedCorrelator N L β P 0 -
        2 * sliceConnectedCorrelator N L β P 1 +
        sliceConnectedCorrelator N L β P 2 := by
  let D : GaugeConfig N L → ℝ := fun U => P (timeShiftConfig 1 U) - P U
  have hD_cont : Continuous D := (hP_cont.comp (continuous_timeShiftConfig 1)).sub hP_cont
  have hμD : wilsonExpectation N L β D = 0 := by
    have hsub : D = fun U => P (timeShiftConfig 1 U) + (-1 : ℝ) * P U := by
      funext U; dsimp only [D]; ring
    rw [hsub,
      wilsonExpectation_add β
        (f := fun U => P (timeShiftConfig 1 U))
        (g := fun U => (-1 : ℝ) * P U)
        (hP_cont.comp (continuous_timeShiftConfig 1))
        (continuous_const.mul hP_cont),
      wilsonExpectation_timeShiftConfig β 1 P,
      wilsonExpectation_const_mul]
    ring
  change osCorrelator N L β D 0 = _
  rw [osCorrelator, osCrossCorrelator_eq_sub_mul β hD_cont hD_cont 0, hμD, mul_zero, sub_zero]
  have h0cast : ((0 : ℕ) : ZMod (L 0)) = 0 := Nat.cast_zero
  have h1cast : ((1 : ℕ) : ZMod (L 0)) = 1 := Nat.cast_one
  rw [h0cast]
  have hrefl1 : ∀ U : GaugeConfig N L,
      P (timeShiftConfig 1 (siteReflectConfig U)) = P (timeShiftConfig (-1 : ZMod (L 0)) U) := by
    intro U
    have h := siteReflectConfig_timeShiftConfig (-1 : ZMod (L 0)) U
    rw [neg_neg] at h
    rw [← h, hP_zero.siteReflectConfig_eq heven]
  have hrefl0 : ∀ U : GaugeConfig N L, P (siteReflectConfig U) = P U :=
    hP_zero.siteReflectConfig_eq heven
  have hprod :
      (fun U : GaugeConfig N L => D (siteReflectConfig U) * D (timeShiftConfig 0 U)) =
      fun U =>
        (P (timeShiftConfig (-1 : ZMod (L 0)) U) * P (timeShiftConfig 1 U) +
          (-1 : ℝ) * (P (timeShiftConfig (-1 : ZMod (L 0)) U) * P U)) +
        ((-1 : ℝ) * (P U * P (timeShiftConfig 1 U)) + P U * P U) := by
    funext U
    rw [timeShiftConfig_zero]
    dsimp only [D]
    rw [hrefl1 U, hrefl0 U]
    ring
  have hc_m1 : Continuous (fun U => P (timeShiftConfig (-1 : ZMod (L 0)) U)) :=
    hP_cont.comp (continuous_timeShiftConfig _)
  have hc_p1 : Continuous (fun U => P (timeShiftConfig 1 U)) :=
    hP_cont.comp (continuous_timeShiftConfig _)
  rw [hprod,
    wilsonExpectation_add β
      (f := fun U => P (timeShiftConfig (-1 : ZMod (L 0)) U) * P (timeShiftConfig 1 U) +
        (-1 : ℝ) * (P (timeShiftConfig (-1 : ZMod (L 0)) U) * P U))
      (g := fun U => (-1 : ℝ) * (P U * P (timeShiftConfig 1 U)) + P U * P U)
      ((hc_m1.mul hc_p1).add (continuous_const.mul (hc_m1.mul hP_cont)))
      ((continuous_const.mul (hP_cont.mul hc_p1)).add (hP_cont.mul hP_cont)),
    wilsonExpectation_add β
      (f := fun U => P (timeShiftConfig (-1 : ZMod (L 0)) U) * P (timeShiftConfig 1 U))
      (g := fun U => (-1 : ℝ) * (P (timeShiftConfig (-1 : ZMod (L 0)) U) * P U))
      (hc_m1.mul hc_p1) (continuous_const.mul (hc_m1.mul hP_cont)),
    wilsonExpectation_add β
      (f := fun U => (-1 : ℝ) * (P U * P (timeShiftConfig 1 U)))
      (g := fun U => P U * P U)
      (continuous_const.mul (hP_cont.mul hc_p1)) (hP_cont.mul hP_cont),
    wilsonExpectation_const_mul, wilsonExpectation_const_mul]
  have ht2 :
      wilsonExpectation N L β
          (fun U => P (timeShiftConfig (-1 : ZMod (L 0)) U) * P (timeShiftConfig 1 U)) =
        wilsonExpectation N L β
          (fun U => P U * P (timeShiftConfig ((2 : ℕ) : ZMod (L 0)) U)) := by
    rw [← wilsonExpectation_timeShiftConfig β (1 : ZMod (L 0))
      (fun U => P (timeShiftConfig (-1 : ZMod (L 0)) U) * P (timeShiftConfig 1 U))]
    congr 1; funext U
    rw [timeShiftConfig_add, add_neg_cancel, timeShiftConfig_zero, timeShiftConfig_add]
    have h12 : (1 : ZMod (L 0)) + 1 = ((2 : ℕ) : ZMod (L 0)) := by push_cast; ring
    rw [h12]
  have ht1 :
      wilsonExpectation N L β (fun U => P (timeShiftConfig (-1 : ZMod (L 0)) U) * P U) =
        wilsonExpectation N L β (fun U => P U * P (timeShiftConfig 1 U)) := by
    rw [← wilsonExpectation_timeShiftConfig β (1 : ZMod (L 0))
      (fun U => P (timeShiftConfig (-1 : ZMod (L 0)) U) * P U)]
    congr 1; funext U
    rw [timeShiftConfig_add, add_neg_cancel, timeShiftConfig_zero]
  rw [ht2, ht1,
    sliceConnectedCorrelator_eq_sub_sq β hP_cont 0,
    sliceConnectedCorrelator_eq_sub_sq β hP_cont 1,
    sliceConnectedCorrelator_eq_sub_sq β hP_cont 2,
    h0cast, h1cast]
  have ht0 :
      (fun U : GaugeConfig N L => P U * P (timeShiftConfig 0 U)) = fun U => P U * P U := by
    funext U; rw [timeShiftConfig_zero]
  rw [ht0]
  ring

/-- Exact second-difference identity for the vacuum-subtracted OS Hilbert norm squared of
`twoSlicePlaquetteDiff`:
`‖P_{Ω^⊥} D_P‖_{ℋ_OS}² = osCorrelator N L β D_P 0 = C_P(0) - 2 C_P(1) + C_P(2)`. -/
theorem osCorrelator_twoSlicePlaquetteDiff_zero_eq {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (β : ℝ) (x : Site4D L) :
    osCorrelator N L β (twoSlicePlaquetteDiff x) 0 =
      sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0 -
        2 * sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 1 +
        sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 2 :=
  osCorrelator_twoSliceDiff_zero_of_zeroSlice heven β
    (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette x)
    (continuous_zeroSliceSpatialPlaquette x)

/-! ## Section 3: All-Sector `Ω^⊥` OS Hilbert-Norm Semigroup Contraction from Centered Two-Region Slab Covariance -/

/-- Forward Euclidean time translation `U ↦ F (timeShiftConfig a U)` maps a positive-window
observable of temporal depth `r` to a positive-window observable of temporal depth `a + r` whenever
`a + r < L 0`, representing the UV-regularized OS Hilbert-space state `T^a P_{Ω^⊥} F ∈ ℋ_OS`. -/
theorem IsMultiTimePosWindowObservable.timeShift {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {r : ℕ} (a : ℕ) (haL : a + r < L 0)
    {F : GaugeConfig N L → ℝ} (hF : IsMultiTimePosWindowObservable r F) :
    IsMultiTimePosWindowObservable (a + r)
      (fun U : GaugeConfig N L => F (timeShiftConfig (a : ZMod (L 0)) U)) where
  continuous := hF.continuous.comp (continuous_timeShiftConfig _)
  gaugeInvariant g U := by
    rw [timeShiftConfig_gaugeTransform, hF.gaugeInvariant]
  posWindow U₁ U₂ h := by
    refine hF.posWindow _ _ fun ⟨x, μ⟩ he => ?_
    rw [timeShiftConfig_apply, timeShiftConfig_apply]
    refine h (timeShiftSite (a : ZMod (L 0)) x, μ) ?_
    unfold IsClosedPosHalfLink at he ⊢
    by_cases hμ : μ = 0
    · simp only [hμ, ↓reduceIte] at he ⊢
      have hval : (timeShiftSite (a : ZMod (L 0)) x 0).val = (x 0).val + a := by
        simp only [timeShiftSite, Function.update_self]
        have hcast : x 0 + (a : ZMod (L 0)) = (((x 0).val + a : ℕ) : ZMod (L 0)) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val]
        rw [hcast]
        exact ZMod.val_natCast_of_lt (by omega)
      rw [hval]; omega
    · simp only [hμ, ↓reduceIte] at he ⊢
      have hval : (timeShiftSite (a : ZMod (L 0)) x 0).val = (x 0).val + a := by
        simp only [timeShiftSite, Function.update_self]
        have hcast : x 0 + (a : ZMod (L 0)) = (((x 0).val + a : ℕ) : ZMod (L 0)) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val]
        rw [hcast]
        exact ZMod.val_natCast_of_lt (by omega)
      rw [hval]; omega

/-- Semigroup self-adjointness identity for forward-shifted OS states `T^a P_{Ω^⊥} F` and
`T^b P_{Ω^⊥} G`:
`osCrossCorrelator N L β (F ∘ T_a) (G ∘ T_b) τ = osCrossCorrelator N L β F G (a + b + τ)`
(and at `a = b`, `τ = 0`: `‖T^a P_{Ω^⊥} F‖_{ℋ_OS}² = osCorrelator N L β F (2 * a)`). -/
theorem osCrossCorrelator_timeShift {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    (F G : GaugeConfig N L → ℝ) (a b τ : ℕ) :
    osCrossCorrelator N L β
        (fun U => F (timeShiftConfig (a : ZMod (L 0)) U))
        (fun U => G (timeShiftConfig (b : ZMod (L 0)) U)) τ =
      osCrossCorrelator N L β F G (a + b + τ) := by
  unfold osCrossCorrelator wilsonCovariance
  rw [wilsonExpectation_siteReflectConfig β (fun U => F (timeShiftConfig (a : ZMod (L 0)) U)),
    wilsonExpectation_timeShiftConfig β (a : ZMod (L 0)) F,
    wilsonExpectation_timeShiftConfig β (τ : ZMod (L 0))
      (fun U => G (timeShiftConfig (b : ZMod (L 0)) U)),
    wilsonExpectation_timeShiftConfig β (b : ZMod (L 0)) G]
  have hpt :
      (fun U : GaugeConfig N L =>
        (F (timeShiftConfig (a : ZMod (L 0)) (siteReflectConfig U)) - wilsonExpectation N L β F) *
          (G (timeShiftConfig (b : ZMod (L 0)) (timeShiftConfig (τ : ZMod (L 0)) U)) -
            wilsonExpectation N L β G)) =
      fun U =>
        (F (timeShiftConfig (a : ZMod (L 0)) (siteReflectConfig U)) - wilsonExpectation N L β F) *
          (G (timeShiftConfig ((b + τ : ℕ) : ZMod (L 0)) U) - wilsonExpectation N L β G) := by
    funext U
    rw [timeShiftConfig_add]
    have hbt : (τ : ZMod (L 0)) + (b : ZMod (L 0)) = ((b + τ : ℕ) : ZMod (L 0)) := by
      push_cast; ring
    rw [hbt]
  rw [hpt, siteReflect_cross_shift_expectation β F G a (b + τ), ← Nat.add_assoc]
  unfold osCrossCorrelator wilsonCovariance
  rw [wilsonExpectation_siteReflectConfig β F, wilsonExpectation_timeShiftConfig β _ G]

private theorem wilsonExpectation_nonneg_of_nonneg {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {f : GaugeConfig N L → ℝ} (hf : ∀ U, 0 ≤ f U) :
    0 ≤ wilsonExpectation N L β f := by
  unfold wilsonExpectation
  exact div_nonneg
    (integral_nonneg fun U => mul_nonneg (hf U) (le_of_lt (boltzmannWeight_pos β U)))
    (le_of_lt (partitionFunction_pos N L β))

private theorem wilsonExpectation_mul_sq_le_l2 {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (wilsonExpectation N L β (fun U => f U * g U)) ^ 2 ≤
      wilsonExpectation N L β (fun U => (f U) ^ 2) *
        wilsonExpectation N L β (fun U => (g U) ^ 2) := by
  refine two_point_psd_cs (wilsonExpectation_nonneg_of_nonneg β (fun _ => sq_nonneg _))
    fun x y => ?_
  have hnn := wilsonExpectation_nonneg_of_nonneg β
    (f := fun U => (x * f U + y * g U) ^ 2) (fun _ => sq_nonneg _)
  have hpt :
      (fun U : GaugeConfig N L => (x * f U + y * g U) ^ 2) =
        fun U => (x ^ 2 * (f U) ^ 2 + (2 * x * y) * (f U * g U)) + y ^ 2 * (g U) ^ 2 := by
    funext U; ring
  rw [hpt,
    wilsonExpectation_add β
      (f := fun U => x ^ 2 * (f U) ^ 2 + (2 * x * y) * (f U * g U))
      (g := fun U => y ^ 2 * (g U) ^ 2)
      ((continuous_const.mul (hf.pow 2)).add (continuous_const.mul (hf.mul hg)))
      (continuous_const.mul (hg.pow 2)),
    wilsonExpectation_add β
      (f := fun U => x ^ 2 * (f U) ^ 2)
      (g := fun U => (2 * x * y) * (f U * g U))
      (continuous_const.mul (hf.pow 2))
      (continuous_const.mul (hf.mul hg)),
    wilsonExpectation_const_mul, wilsonExpectation_const_mul,
    wilsonExpectation_const_mul] at hnn
  linarith

private theorem wilsonVariance_nonneg {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) (f : GaugeConfig N L → ℝ) :
    0 ≤ wilsonVariance N L β f :=
  wilsonExpectation_nonneg_of_nonneg β fun _ => sq_nonneg _

private theorem wilsonVariance_le_four_mul_sq {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ U, |f U| ≤ B) :
    wilsonVariance N L β f ≤ 4 * B ^ 2 := by
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (hB (fun _ => 1))
  have hμ_le : |wilsonExpectation N L β f| ≤ B := by
    have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
    have h1 : wilsonExpectation N L β f ≤ B := by
      have hle : wilsonExpectation N L β f ≤ wilsonExpectation N L β (fun _ => B) := by
        unfold wilsonExpectation
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
        exact integral_mono
          ((hf.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          fun U => mul_le_mul_of_nonneg_right (le_of_max_le_left (hB U))
            (le_of_lt (boltzmannWeight_pos β U))
      rwa [wilsonExpectation_const] at hle
    have h2 : -B ≤ wilsonExpectation N L β f := by
      have hle : wilsonExpectation N L β (fun _ => -B) ≤ wilsonExpectation N L β f := by
        unfold wilsonExpectation
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
        exact integral_mono
          ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((hf.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          fun U => mul_le_mul_of_nonneg_right (neg_le_of_abs_le (hB U))
            (le_of_lt (boltzmannWeight_pos β U))
      rwa [wilsonExpectation_const] at hle
    exact abs_le.mpr ⟨h2, h1⟩
  have hpt : ∀ U : GaugeConfig N L, (f U - wilsonExpectation N L β f) ^ 2 ≤ 4 * B ^ 2 := by
    intro U
    have habs : |f U - wilsonExpectation N L β f| ≤ 2 * B := by
      calc |f U - wilsonExpectation N L β f|
          ≤ |f U| + |wilsonExpectation N L β f| := abs_sub _ _
        _ ≤ B + B := add_le_add (hB U) hμ_le
        _ = 2 * B := by ring
    have hsq : |f U - wilsonExpectation N L β f| ^ 2 ≤ (2 * B) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    linarith
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hle : wilsonVariance N L β f ≤ wilsonExpectation N L β (fun _ => 4 * B ^ 2) := by
    unfold wilsonVariance wilsonExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
    exact integral_mono
      ((((hf.sub continuous_const).pow 2).mul
        (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun U => mul_le_mul_of_nonneg_right (hpt U) (le_of_lt (boltzmannWeight_pos β U))
  rwa [wilsonExpectation_const] at hle

private theorem IsMultiTimePosWindowObservable.siteReflect_congr_isPastFoldedLink {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M r : ℕ} (heven : L 0 = 2 * M)
    {F : GaugeConfig N L → ℝ} (hF : IsMultiTimePosWindowObservable r F)
    {U₁ U₂ : GaugeConfig N L}
    (heq : ∀ e : Link4D L, IsPastFoldedLink M r e → U₁ e = U₂ e) :
    F (siteReflectConfig U₁) = F (siteReflectConfig U₂) := by
  refine hF.posWindow _ _ fun ⟨x, μ⟩ he => ?_
  unfold siteReflectConfig
  have hx_lt : (x 0).val < L 0 := ZMod.val_lt (x 0)
  by_cases hμ : μ = 0
  · subst hμ
    simp only [↓reduceIte]
    apply congrArg Inv.inv
    refine heq (reflectPartnerLink (x, 0)) ?_
    unfold IsClosedPosHalfLink at he
    simp only [↓reduceIte] at he
    unfold reflectPartnerLink IsPastFoldedLink siteReflectShift
    simp only [↓reduceIte, Function.update_self]
    rw [zmod_val_neg_sub_one (x 0)]
    omega
  · simp only [hμ, ↓reduceIte]
    refine heq (reflectPartnerLink (x, μ)) ?_
    unfold IsClosedPosHalfLink at he
    simp only [hμ, ↓reduceIte] at he
    unfold reflectPartnerLink IsPastFoldedLink siteReflect
    simp only [hμ, ↓reduceIte, Function.update_self]
    rcases Nat.eq_zero_or_pos (x 0).val with hx0 | hx_pos
    · have hzero : x 0 = 0 := by
        rw [← ZMod.natCast_zmod_val (x 0), hx0, Nat.cast_zero]
      simp [hzero]
    · rw [zmod_val_neg_of_pos hx_pos]
      omega

private theorem IsMultiTimePosWindowObservable.timeShift_congr_not_isPastFoldedLink {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M r : ℕ} (heven : L 0 = 2 * M)
    {F : GaugeConfig N L → ℝ} (hF : IsMultiTimePosWindowObservable r F)
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτM : τ + r ≤ M)
    {U₁ U₂ : GaugeConfig N L}
    (heq : ∀ e : Link4D L, ¬IsPastFoldedLink M (τ - 1) e → U₁ e = U₂ e) :
    F (timeShiftConfig (τ : ZMod (L 0)) U₁) = F (timeShiftConfig (τ : ZMod (L 0)) U₂) := by
  refine hF.posWindow _ _ fun ⟨x, μ⟩ he => ?_
  rw [timeShiftConfig_apply, timeShiftConfig_apply]
  refine heq (timeShiftSite (τ : ZMod (L 0)) x, μ) ?_
  unfold IsClosedPosHalfLink at he
  unfold IsPastFoldedLink
  by_cases hμ : μ = 0
  · simp only [hμ, ↓reduceIte] at he ⊢
    have hval : (timeShiftSite (τ : ZMod (L 0)) x 0).val = (x 0).val + τ := by
      simp only [timeShiftSite, Function.update_self]
      have hcast : x 0 + (τ : ZMod (L 0)) = (((x 0).val + τ : ℕ) : ZMod (L 0)) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [hcast]
      exact ZMod.val_natCast_of_lt (by omega)
    rw [hval]; omega
  · simp only [hμ, ↓reduceIte] at he ⊢
    have hval : (timeShiftSite (τ : ZMod (L 0)) x 0).val = (x 0).val + τ := by
      simp only [timeShiftSite, Function.update_self]
      have hcast : x 0 + (τ : ZMod (L 0)) = (((x 0).val + τ : ℕ) : ZMod (L 0)) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [hcast]
      exact ZMod.val_natCast_of_lt (by omega)
    rw [hval]; omega

private theorem blockFoldedTransfer_add_steps {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) (a b : ℕ) (h : GaugeConfig N L → ℝ) :
    blockFoldedTransfer M k β (a + b) h =
      blockFoldedTransfer M (k + a) β b (blockFoldedTransfer M k β a h) := by
  induction b with
  | zero => rfl
  | succ j ih =>
    change foldedTransfer M (k + (a + j)) β (blockFoldedTransfer M k β (a + j) h) =
      foldedTransfer M ((k + a) + j) β
        (blockFoldedTransfer M (k + a) β j (blockFoldedTransfer M k β a h))
    rw [Nat.add_assoc k a j, ih]

/-- **Multi-Time Finite-Torus OS Cross-Correlator Decay from Block-Transfer Contraction**:
For any `IsMultiTimePosWindowObservable r₁ F` and `IsMultiTimePosWindowObservable r₂ G` on an
even-time 4D `SU(N)` torus `L 0 = 2 * M` satisfying `HasBlockTransferContraction N L M ℓ β q`
(`1 ≤ ℓ`, `0 ≤ q`), every separation `1 ≤ τ` with `τ + r₂ ≤ M` obeys
`|osCrossCorrelator N L β F G τ| ≤ √(wilsonVariance N L β F * wilsonVariance N L β G) *
  q ^ (τ / ℓ - (r₁ + ℓ - 1) / ℓ)`. -/
theorem abs_osCrossCorrelator_le_of_blockTransferContraction {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ r₁ r₂ : ℕ}
    (heven : L 0 = 2 * M) (hℓ : 1 ≤ ℓ)
    {β q : ℝ} (hq_nn : 0 ≤ q)
    (hblk : HasBlockTransferContraction N L M ℓ β q)
    {F G : GaugeConfig N L → ℝ}
    (hF : IsMultiTimePosWindowObservable r₁ F)
    (hG : IsMultiTimePosWindowObservable r₂ G)
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτM : τ + r₂ ≤ M) :
    |osCrossCorrelator N L β F G τ| ≤
      Real.sqrt (wilsonVariance N L β F * wilsonVariance N L β G) *
        q ^ (τ / ℓ - (r₁ + ℓ - 1) / ℓ) := by
  set s₀ : ℕ := (r₁ + ℓ - 1) / ℓ
  set μF : ℝ := wilsonExpectation N L β F
  set μG : ℝ := wilsonExpectation N L β G
  let Ftilde : GaugeConfig N L → ℝ := fun U => F (siteReflectConfig U) - μF
  let Gtilde : GaugeConfig N L → ℝ := fun U => G (timeShiftConfig (τ : ZMod (L 0)) U) - μG
  have hFt_cont : Continuous Ftilde :=
    (hF.continuous.comp continuous_siteReflectConfig).sub continuous_const
  have hGt_cont : Continuous Gtilde :=
    (hG.continuous.comp (continuous_timeShiftConfig _)).sub continuous_const
  have hFt_var : wilsonExpectation N L β (fun U => (Ftilde U) ^ 2) = wilsonVariance N L β F := by
    have h := wilsonVariance_siteReflectConfig β F
    unfold wilsonVariance at h
    rw [wilsonExpectation_siteReflectConfig β F] at h
    exact h
  have hGt_var : wilsonExpectation N L β (fun U => (Gtilde U) ^ 2) = wilsonVariance N L β G := by
    have h := wilsonVariance_timeShiftConfig β (τ : ZMod (L 0)) G
    unfold wilsonVariance at h
    rw [wilsonExpectation_timeShiftConfig β (τ : ZMod (L 0)) G] at h
    exact h
  have hcorr_eq :
      osCrossCorrelator N L β F G τ =
        wilsonExpectation N L β (fun U => Ftilde U * Gtilde U) := by
    unfold osCrossCorrelator wilsonCovariance
    rw [wilsonExpectation_siteReflectConfig β F, wilsonExpectation_timeShiftConfig β _ G]
  have hvarF_nn : 0 ≤ wilsonVariance N L β F := wilsonVariance_nonneg β F
  have hvarG_nn : 0 ≤ wilsonVariance N L β G := wilsonVariance_nonneg β G
  by_cases hcmp : τ < s₀ * ℓ
  · have hdiv_lt : τ / ℓ < s₀ := by
      have hle := Nat.div_mul_le_self τ ℓ
      by_contra hge
      have hsle : s₀ * ℓ ≤ (τ / ℓ) * ℓ := Nat.mul_le_mul_right ℓ (by omega)
      omega
    have hsub0 : τ / ℓ - s₀ = 0 := Nat.sub_eq_zero_of_le (le_of_lt hdiv_lt)
    rw [hsub0, pow_zero, mul_one, hcorr_eq]
    have hcs := wilsonExpectation_mul_sq_le_l2 β hFt_cont hGt_cont
    rw [hFt_var, hGt_var] at hcs
    have h := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq_eq_abs] at h
  · have hs₀_le_τ : s₀ * ℓ ≤ τ := le_of_not_gt hcmp
    have hr₁_le_s₀ : r₁ ≤ s₀ * ℓ := by
      have hdiv_eq : ℓ * s₀ + (r₁ + ℓ - 1) % ℓ = r₁ + ℓ - 1 := Nat.div_add_mod (r₁ + ℓ - 1) ℓ
      have hmod_lt : (r₁ + ℓ - 1) % ℓ < ℓ := Nat.mod_lt (r₁ + ℓ - 1) (by omega)
      have hmul_comm : ℓ * s₀ = s₀ * ℓ := Nat.mul_comm ℓ s₀
      omega
    have hFt_mean : wilsonExpectation N L β Ftilde = 0 := by
      have hsub : Ftilde = fun U => F (siteReflectConfig U) + (-1 : ℝ) * μF := by
        funext U; dsimp only [Ftilde]; ring
      rw [hsub,
        wilsonExpectation_add β
          (f := fun U => F (siteReflectConfig U))
          (g := fun _ => (-1 : ℝ) * μF)
          (hF.continuous.comp continuous_siteReflectConfig) continuous_const,
        wilsonExpectation_siteReflectConfig β F,
        wilsonExpectation_const]
      dsimp only [μF]; ring
    have hFt_supp : ∀ U₁ U₂ : GaugeConfig N L,
        (∀ e : Link4D L, IsPastFoldedLink M (s₀ * ℓ) e → U₁ e = U₂ e) →
          Ftilde U₁ = Ftilde U₂ := by
      intro U₁ U₂ heq
      dsimp only [Ftilde]
      rw [hF.siteReflect_congr_isPastFoldedLink heven fun e he =>
        heq e (IsPastFoldedLink.mono hr₁_le_s₀ he)]
    have hstruct : ∀ j : ℕ, s₀ * ℓ + j ≤ τ →
        Continuous (blockFoldedTransfer M (s₀ * ℓ) β j Ftilde) ∧
        wilsonExpectation N L β (blockFoldedTransfer M (s₀ * ℓ) β j Ftilde) = 0 ∧
        (∀ U₁ U₂ : GaugeConfig N L,
          (∀ e : Link4D L, IsPastFoldedLink M (s₀ * ℓ + j) e → U₁ e = U₂ e) →
            blockFoldedTransfer M (s₀ * ℓ) β j Ftilde U₁ =
              blockFoldedTransfer M (s₀ * ℓ) β j Ftilde U₂) ∧
        wilsonExpectation N L β
            (fun U => blockFoldedTransfer M (s₀ * ℓ) β j Ftilde U * Gtilde U) =
          osCrossCorrelator N L β F G τ := by
      intro j
      induction j with
      | zero =>
        intro _
        dsimp only [blockFoldedTransfer, Nat.add_zero]
        exact ⟨hFt_cont, hFt_mean, hFt_supp, hcorr_eq.symm⟩
      | succ k ih =>
        intro hk1
        have hkM : s₀ * ℓ + k < M := by omega
        rcases ih (by omega) with ⟨hc_k, hm_k, hsupp_k, hcov_k⟩
        have hGt_supp : ∀ U₁ U₂ : GaugeConfig N L,
            (∀ e : Link4D L, ¬IsPastFoldedLink M (s₀ * ℓ + k) e → U₁ e = U₂ e) →
              Gtilde U₁ = Gtilde U₂ := by
          intro U₁ U₂ heq
          dsimp only [Gtilde]
          rw [hG.timeShift_congr_not_isPastFoldedLink heven hτ1 hτM fun e hnot =>
            heq e fun hin => hnot (IsPastFoldedLink.mono (by omega : s₀ * ℓ + k ≤ τ - 1) hin)]
        refine ⟨continuous_foldedTransfer M (s₀ * ℓ + k) β hc_k, ?_, ?_, ?_⟩
        · change wilsonExpectation N L β
            (foldedTransfer M (s₀ * ℓ + k) β (blockFoldedTransfer M (s₀ * ℓ) β k Ftilde)) = 0
          rw [wilsonExpectation_foldedTransfer heven hkM β hc_k hsupp_k, hm_k]
        · intro U₁ U₂ heq
          exact foldedTransfer_congr_succ heven hkM β _
            (by simpa only [Nat.add_assoc] using heq)
        · change wilsonExpectation N L β
            (fun U => foldedTransfer M (s₀ * ℓ + k) β
              (blockFoldedTransfer M (s₀ * ℓ) β k Ftilde) U * Gtilde U) = _
          rw [wilsonExpectation_foldedTransfer_mul heven hkM β hc_k hGt_cont hsupp_k hGt_supp,
            hcov_k]
    set d : ℕ := τ / ℓ - s₀
    have hs₀_le_div : s₀ ≤ τ / ℓ := by
      have hdiv_eq : ℓ * (τ / ℓ) + τ % ℓ = τ := Nat.div_add_mod τ ℓ
      have hmod_lt : τ % ℓ < ℓ := Nat.mod_lt τ (by omega)
      by_contra hlt
      have h1 : ℓ * (τ / ℓ) + ℓ ≤ s₀ * ℓ := by
        calc ℓ * (τ / ℓ) + ℓ = (τ / ℓ + 1) * ℓ := by ring
          _ ≤ s₀ * ℓ := Nat.mul_le_mul_right ℓ (by omega)
      omega
    have hd_τ : s₀ * ℓ + d * ℓ ≤ τ := by
      have hadd : s₀ + d = τ / ℓ := by omega
      have h1 : s₀ * ℓ + d * ℓ = (s₀ + d) * ℓ := (Nat.add_mul s₀ d ℓ).symm
      rw [h1, hadd]
      exact Nat.div_mul_le_self τ ℓ
    have hvar_d : ∀ m : ℕ, m ≤ d →
        wilsonExpectation N L β
            (fun U => (blockFoldedTransfer M (s₀ * ℓ) β (m * ℓ) Ftilde U) ^ 2) ≤
          (q ^ m) ^ 2 * wilsonVariance N L β F := by
      intro m
      induction m with
      | zero =>
        intro _
        simpa [blockFoldedTransfer] using le_of_eq hFt_var
      | succ j ih =>
        intro hj1
        have hsj_τ : s₀ * ℓ + j * ℓ ≤ τ := by
          have : j * ℓ ≤ d * ℓ := Nat.mul_le_mul_right ℓ (by omega)
          omega
        rcases hstruct (j * ℓ) hsj_τ with ⟨hc_j, hm_j, hsupp_j, _⟩
        have hsj1_M : (s₀ + j + 1) * ℓ ≤ M := by
          have h1 : (s₀ + j + 1) * ℓ = s₀ * ℓ + (j + 1) * ℓ := by ring
          have h2 : (j + 1) * ℓ ≤ d * ℓ := Nat.mul_le_mul_right ℓ hj1
          omega
        have hsupp_j' : ∀ U₁ U₂ : GaugeConfig N L,
            (∀ e : Link4D L, IsPastFoldedLink M ((s₀ + j) * ℓ) e → U₁ e = U₂ e) →
              blockFoldedTransfer M (s₀ * ℓ) β (j * ℓ) Ftilde U₁ =
                blockFoldedTransfer M (s₀ * ℓ) β (j * ℓ) Ftilde U₂ := by
          intro U₁ U₂ heq
          refine hsupp_j U₁ U₂ fun e he => heq e ?_
          rwa [Nat.add_mul]
        have hstep := hblk (s₀ + j) hsj1_M _ hc_j hsupp_j' hm_j
        have hcomp :
            blockFoldedTransfer M (s₀ * ℓ) β ((j + 1) * ℓ) Ftilde =
              blockFoldedTransfer M ((s₀ + j) * ℓ) β ℓ
                (blockFoldedTransfer M (s₀ * ℓ) β (j * ℓ) Ftilde) := by
          rw [Nat.succ_mul, blockFoldedTransfer_add_steps, Nat.add_mul]
        rw [← hcomp] at hstep
        calc
          wilsonExpectation N L β
              (fun U => (blockFoldedTransfer M (s₀ * ℓ) β ((j + 1) * ℓ) Ftilde U) ^ 2)
              ≤ q ^ 2 * wilsonExpectation N L β
                  (fun U => (blockFoldedTransfer M (s₀ * ℓ) β (j * ℓ) Ftilde U) ^ 2) := hstep
          _ ≤ q ^ 2 * ((q ^ j) ^ 2 * wilsonVariance N L β F) :=
              mul_le_mul_of_nonneg_left (ih (by omega)) (sq_nonneg q)
          _ = (q ^ (j + 1)) ^ 2 * wilsonVariance N L β F := by rw [pow_succ']; ring
    rcases hstruct (d * ℓ) hd_τ with ⟨hc_d, _, _, hcov_d⟩
    have hcs := wilsonExpectation_mul_sq_le_l2 β hc_d hGt_cont
    rw [hcov_d, hGt_var] at hcs
    have hsq_le :
        (osCrossCorrelator N L β F G τ) ^ 2 ≤
          (Real.sqrt (wilsonVariance N L β F * wilsonVariance N L β G) * q ^ d) ^ 2 := by
      calc
        (osCrossCorrelator N L β F G τ) ^ 2
            ≤ wilsonExpectation N L β
                (fun U => (blockFoldedTransfer M (s₀ * ℓ) β (d * ℓ) Ftilde U) ^ 2) *
              wilsonVariance N L β G := hcs
        _ ≤ ((q ^ d) ^ 2 * wilsonVariance N L β F) * wilsonVariance N L β G :=
            mul_le_mul_of_nonneg_right (hvar_d d le_rfl) hvarG_nn
        _ = (wilsonVariance N L β F * wilsonVariance N L β G) * (q ^ d) ^ 2 := by ring
        _ = (Real.sqrt (wilsonVariance N L β F * wilsonVariance N L β G) * q ^ d) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hvarF_nn hvarG_nn)]
    have h := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq_eq_abs,
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq_nn d))] at h

/-- **All-Sector Zero-Temperature (`M_j → ∞`) OS Hilbert-Norm Semigroup Contraction from Centered
Two-Region Gauge-Invariant Slab Covariance (`2 ≤ ℓ`, `0 < q₀ < 1`)**:
When `M_j → ∞` (`Lseq j 0 = 2 * Mseq j`, `0 ≤ β`), centered two-region gauge-invariant buffer-slab
covariance decay `HasCenteredGaugeInvariantSlabCovarianceDecay N (Lseq j) (Mseq j) ℓ β q₀` implies
that **every** pair of uniformly bounded multi-time positive-window observable sequences `(F_j, G_j)`
of arbitrary finite temporal depths `(r₁, r₂)`—with no zero-slice or time-reflection parity
restriction—whose OS matrix elements converge to `(C_F, C_G, C_{FG})` satisfies:
1. `IsStieltjesHankelPositiveCorrelator C_F`, `IsContinuumOSCorrelator C_F`, `Antitone C_F`
   (and the same for `C_G`);
2. **Exact unit-prefactor diagonal OS Hilbert-norm contraction** (eliminating `Var_β(F) / C_F 0`):
   `∀ τ : ℕ, 0 ≤ C_F τ ∧ C_F τ ≤ C_F 0 * exp(-((-ln q₀) / ℓ) * τ)` (and the same for `C_G`);
3. **Exact unit-prefactor off-diagonal OS Hilbert-norm contraction across all odd & even `τ : ℕ`**:
   `∀ τ : ℕ, |C_{FG} τ| ≤ √(C_F 0 * C_G 0) * exp(-((-ln q₀) / ℓ) * τ)`;
4. **Exact OS null-vector annihilation**: `C_F 0 = 0 → ∀ τ : ℕ, C_F τ = 0 ∧ C_{FG} τ = 0`. -/
theorem zeroTemp_allSector_osHilbert_contraction_of_centeredSlabCovariance
    (N : ℕ) {ℓ r₁ r₂ : ℕ} (hℓ2 : 2 ≤ ℓ)
    {β q₀ B_F B_G : ℝ} (hβ : 0 ≤ β) (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ j μ, NeZero (Lseq j μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ j, Lseq j 0 = 2 * Mseq j)
    (hM_top : Tendsto Mseq atTop atTop)
    (hslab : ∀ᶠ j in atTop,
      HasCenteredGaugeInvariantSlabCovarianceDecay N (Lseq j) (Mseq j) ℓ β q₀)
    (Fseq Gseq : ∀ j, GaugeConfig N (Lseq j) → ℝ)
    (hF : ∀ j, IsMultiTimePosWindowObservable r₁ (Fseq j))
    (hG : ∀ j, IsMultiTimePosWindowObservable r₂ (Gseq j))
    (hBF : ∀ j U, |Fseq j U| ≤ B_F)
    (hBG : ∀ j U, |Gseq j U| ≤ B_G)
    {C_F C_G C_FG : ℕ → ℝ}
    (hlimF : ∀ τ : ℕ, Tendsto (fun j => osCorrelator N (Lseq j) β (Fseq j) τ) atTop (nhds (C_F τ)))
    (hlimG : ∀ τ : ℕ, Tendsto (fun j => osCorrelator N (Lseq j) β (Gseq j) τ) atTop (nhds (C_G τ)))
    (hlimFG : ∀ τ : ℕ,
      Tendsto (fun j => osCrossCorrelator N (Lseq j) β (Fseq j) (Gseq j) τ)
        atTop (nhds (C_FG τ))) :
    0 < (-Real.log q₀) / (ℓ : ℝ) ∧
      IsStieltjesHankelPositiveCorrelator C_F ∧
      IsContinuumOSCorrelator C_F ∧
      Antitone C_F ∧
      IsStieltjesHankelPositiveCorrelator C_G ∧
      IsContinuumOSCorrelator C_G ∧
      Antitone C_G ∧
      (∀ τ : ℕ,
        0 ≤ C_F τ ∧
          C_F τ ≤ C_F 0 * Real.exp (-((-Real.log q₀) / (ℓ : ℝ)) * (τ : ℝ))) ∧
      (∀ τ : ℕ,
        0 ≤ C_G τ ∧
          C_G τ ≤ C_G 0 * Real.exp (-((-Real.log q₀) / (ℓ : ℝ)) * (τ : ℝ))) ∧
      (∀ τ : ℕ,
        |C_FG τ| ≤
          Real.sqrt (C_F 0 * C_G 0) * Real.exp (-((-Real.log q₀) / (ℓ : ℝ)) * (τ : ℝ))) ∧
      (C_F 0 = 0 → ∀ τ : ℕ, C_F τ = 0 ∧ C_FG τ = 0) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hℓr_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ1
  have hlog_neg : Real.log q₀ < 0 := Real.log_neg hq_pos hq_lt1
  set γ_lat : ℝ := (-Real.log q₀) / (ℓ : ℝ)
  have hγ_pos : 0 < γ_lat := div_pos (by linarith) hℓr_pos
  have hM2_ev : ∀ᶠ j in atTop, 2 ≤ Mseq j := hM_top.eventually_ge_atTop 2
  have hblk_ev : ∀ᶠ j in atTop,
      HasBlockTransferContraction N (Lseq j) (Mseq j) ℓ β q₀ := by
    filter_upwards [hslab] with j hj
    exact (hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance
      (heven j) hℓ2 β q₀).mpr hj
  -- Uniform helper proving Stieltjes double-Hankel, monotonicity, and unit-prefactor OS decay
  have hdiag : ∀ {r : ℕ} {B : ℝ} (Hseq : ∀ j, GaugeConfig N (Lseq j) → ℝ)
      (_hH : ∀ j, IsMultiTimePosWindowObservable r (Hseq j))
      (_hBH : ∀ j U, |Hseq j U| ≤ B)
      {C_H : ℕ → ℝ}
      (_hlimH : ∀ τ : ℕ,
        Tendsto (fun j => osCorrelator N (Lseq j) β (Hseq j) τ) atTop (nhds (C_H τ))),
      IsStieltjesHankelPositiveCorrelator C_H ∧
        IsContinuumOSCorrelator C_H ∧
        Antitone C_H ∧
        (∀ τ : ℕ, 0 ≤ C_H τ ∧ C_H τ ≤ C_H 0 * Real.exp (-γ_lat * (τ : ℝ))) := by
    intro r B Hseq hH hBH C_H hlimH
    have hst : IsStieltjesHankelPositiveCorrelator C_H := by
      constructor
      · intro K c
        have hsum_lim :
            Tendsto
              (fun j => ∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
                star (c a) * c b *
                  (osCorrelator N (Lseq j) β (Hseq j) (a.1 + b.1) : ℂ))
              atTop
              (nhds (∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
                star (c a) * c b * (C_H (a.1 + b.1) : ℂ))) :=
          tendsto_finsetSum _ fun a _ =>
            tendsto_finsetSum _ fun b _ =>
              tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
                (hlimH (a.1 + b.1)))
        have hev_M : ∀ᶠ j in atTop, K + r ≤ Mseq j := hM_top.eventually_ge_atTop (K + r)
        have him_ev : ∀ᶠ j in atTop,
            (∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
              star (c a) * c b *
                (osCorrelator N (Lseq j) β (Hseq j) (a.1 + b.1) : ℂ)).im = 0 := by
          filter_upwards [hev_M] with j hj
          exact (osCorrelator_hankel_sampled_complex_nonneg (heven j) β (hH j)
            (fun a : Fin (K + 1) => a.1) (fun a => by omega) c).1
        have hre_ev : ∀ᶠ j in atTop,
            0 ≤ (∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
              star (c a) * c b *
                (osCorrelator N (Lseq j) β (Hseq j) (a.1 + b.1) : ℂ)).re := by
          filter_upwards [hev_M] with j hj
          exact (osCorrelator_hankel_sampled_complex_nonneg (heven j) β (hH j)
            (fun a : Fin (K + 1) => a.1) (fun a => by omega) c).2
        have him_lim := Complex.continuous_im.continuousAt.tendsto.comp hsum_lim
        have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hsum_lim
        exact ⟨tendsto_nhds_unique him_lim
            (tendsto_const_nhds.congr' (him_ev.mono fun _ h => h.symm)),
          ge_of_tendsto hre_lim hre_ev⟩
      · intro K c
        have hsum_lim :
            Tendsto
              (fun j => ∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
                star (c a) * c b *
                  (osCorrelator N (Lseq j) β (Hseq j) (a.1 + b.1 + 1) : ℂ))
              atTop
              (nhds (∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
                star (c a) * c b * (C_H (a.1 + b.1 + 1) : ℂ))) :=
          tendsto_finsetSum _ fun a _ =>
            tendsto_finsetSum _ fun b _ =>
              tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
                (hlimH (a.1 + b.1 + 1)))
        have hev_M : ∀ᶠ j in atTop, K + 1 + r ≤ Mseq j := hM_top.eventually_ge_atTop (K + 1 + r)
        have him_ev : ∀ᶠ j in atTop,
            (∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
              star (c a) * c b *
                (osCorrelator N (Lseq j) β (Hseq j) (a.1 + b.1 + 1) : ℂ)).im = 0 := by
          filter_upwards [hM2_ev, hev_M] with j hjM2 hj
          exact (osCorrelator_shiftedHankel_sampled_complex_nonneg (heven j) hjM2 hβ (hH j)
            (fun a : Fin (K + 1) => a.1) (fun a => by omega) c).1
        have hre_ev : ∀ᶠ j in atTop,
            0 ≤ (∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
              star (c a) * c b *
                (osCorrelator N (Lseq j) β (Hseq j) (a.1 + b.1 + 1) : ℂ)).re := by
          filter_upwards [hM2_ev, hev_M] with j hjM2 hj
          exact (osCorrelator_shiftedHankel_sampled_complex_nonneg (heven j) hjM2 hβ (hH j)
            (fun a : Fin (K + 1) => a.1) (fun a => by omega) c).2
        have him_lim := Complex.continuous_im.continuousAt.tendsto.comp hsum_lim
        have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hsum_lim
        exact ⟨tendsto_nhds_unique him_lim
            (tendsto_const_nhds.congr' (him_ev.mono fun _ h => h.symm)),
          ge_of_tendsto hre_lim hre_ev⟩
    -- Boundedness `C_H τ ≤ 4 * B ^ 2`
    have hbdd : ∃ B₀ : ℝ, ∀ τ : ℕ, C_H τ ≤ B₀ := by
      refine ⟨4 * B ^ 2, fun τ => ?_⟩
      refine le_of_tendsto (hlimH τ) (Filter.Eventually.of_forall fun j => ?_)
      have h1 : osCorrelator N (Lseq j) β (Hseq j) τ ≤
          |osCorrelator N (Lseq j) β (Hseq j) τ| := le_abs_self _
      refine le_trans h1 ?_
      unfold osCorrelator osCrossCorrelator wilsonCovariance
      have hcs := wilsonExpectation_mul_sq_le_l2 β
        (f := fun U : GaugeConfig N (Lseq j) =>
          Hseq j (siteReflectConfig U) -
            wilsonExpectation N (Lseq j) β (fun U => Hseq j (siteReflectConfig U)))
        (g := fun U : GaugeConfig N (Lseq j) =>
          Hseq j (timeShiftConfig (τ : ZMod (Lseq j 0)) U) -
            wilsonExpectation N (Lseq j) β
              (fun U => Hseq j (timeShiftConfig (τ : ZMod (Lseq j 0)) U)))
        (((hH j).continuous.comp continuous_siteReflectConfig).sub continuous_const)
        (((hH j).continuous.comp (continuous_timeShiftConfig (τ : ZMod (Lseq j 0)))).sub
          continuous_const)
      have hv1 :
          wilsonExpectation N (Lseq j) β
              (fun U =>
                (Hseq j (siteReflectConfig U) -
                  wilsonExpectation N (Lseq j) β (fun U => Hseq j (siteReflectConfig U))) ^ 2) =
            wilsonVariance N (Lseq j) β (Hseq j) :=
        wilsonVariance_siteReflectConfig β (Hseq j)
      have hv2 :
          wilsonExpectation N (Lseq j) β
              (fun U =>
                (Hseq j (timeShiftConfig (τ : ZMod (Lseq j 0)) U) -
                  wilsonExpectation N (Lseq j) β
                    (fun U => Hseq j (timeShiftConfig (τ : ZMod (Lseq j 0)) U))) ^ 2) =
            wilsonVariance N (Lseq j) β (Hseq j) :=
        wilsonVariance_timeShiftConfig β _ (Hseq j)
      rw [hv1, hv2] at hcs
      have hv_bd := wilsonVariance_le_four_mul_sq β (hH j).continuous (hBH j)
      have hsq :
          (wilsonExpectation N (Lseq j) β
            (fun U =>
              (Hseq j (siteReflectConfig U) -
                wilsonExpectation N (Lseq j) β (fun U => Hseq j (siteReflectConfig U))) *
                (Hseq j (timeShiftConfig (τ : ZMod (Lseq j 0)) U) -
                  wilsonExpectation N (Lseq j) β
                    (fun U => Hseq j (timeShiftConfig (τ : ZMod (Lseq j 0)) U))))) ^ 2 ≤
            (4 * B ^ 2) ^ 2 := by
        have hB2_nn : 0 ≤ 4 * B ^ 2 := by positivity
        have hv_nn : 0 ≤ wilsonVariance N (Lseq j) β (Hseq j) := wilsonVariance_nonneg β _
        calc _ ≤ wilsonVariance N (Lseq j) β (Hseq j) * wilsonVariance N (Lseq j) β (Hseq j) := hcs
          _ ≤ (4 * B ^ 2) * (4 * B ^ 2) := mul_le_mul hv_bd hv_bd hv_nn hB2_nn
          _ = (4 * B ^ 2) ^ 2 := (sq _).symm
      have hs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hs
    rcases hst.isContinuumOSCorrelator_of_bddAbove hbdd with ⟨hOS, hanti⟩
    -- Eventual exponential upper bound from `abs_osCrossCorrelator_le_of_blockTransferContraction`
    set s₀ : ℕ := (r + ℓ - 1) / ℓ
    let C_pre : ℝ := (4 * B ^ 2) * Real.exp ((-Real.log q₀) * ((s₀ + 1 : ℕ) : ℝ))
    have hev_exp : ∀ᶠ K : ℕ in atTop, C_H K ≤ C_pre * Real.exp (-γ_lat * (K : ℝ)) := by
      filter_upwards [eventually_ge_atTop ((s₀ + 1) * ℓ)] with K hK
      have hK1 : 1 ≤ K := by
        have h1 : ℓ ≤ (s₀ + 1) * ℓ := Nat.le_mul_of_pos_left ℓ (Nat.succ_pos s₀)
        omega
      have hCK_q : C_H K ≤ (4 * B ^ 2) * q₀ ^ (K / ℓ - s₀) := by
        refine le_of_tendsto (hlimH K) ?_
        filter_upwards [hblk_ev, hM_top.eventually_ge_atTop (K + r)] with j hj_blk hj_M
        have hbd := abs_osCrossCorrelator_le_of_blockTransferContraction
          (heven j) hℓ1 (le_of_lt hq_pos) hj_blk (hH j) (hH j) hK1 hj_M
        have hv_bd := wilsonVariance_le_four_mul_sq β (hH j).continuous (hBH j)
        have hsqrt_le :
            Real.sqrt (wilsonVariance N (Lseq j) β (Hseq j) *
              wilsonVariance N (Lseq j) β (Hseq j)) ≤ 4 * B ^ 2 := by
          rw [← sq, Real.sqrt_sq (wilsonVariance_nonneg β _)]
          exact hv_bd
        calc osCorrelator N (Lseq j) β (Hseq j) K
            ≤ |osCrossCorrelator N (Lseq j) β (Hseq j) (Hseq j) K| := le_abs_self _
          _ ≤ Real.sqrt (wilsonVariance N (Lseq j) β (Hseq j) *
                wilsonVariance N (Lseq j) β (Hseq j)) * q₀ ^ (K / ℓ - s₀) := hbd
          _ ≤ (4 * B ^ 2) * q₀ ^ (K / ℓ - s₀) :=
              mul_le_mul_of_nonneg_right hsqrt_le (pow_nonneg (le_of_lt hq_pos) _)
      have hs₀_le : s₀ ≤ K / ℓ := by
        have hdiv_eq : ℓ * (K / ℓ) + K % ℓ = K := Nat.div_add_mod K ℓ
        have hmod_lt : K % ℓ < ℓ := Nat.mod_lt K (by omega)
        by_contra hlt
        have h1 : ℓ * (K / ℓ) + ℓ ≤ (s₀ + 1) * ℓ := by
          calc ℓ * (K / ℓ) + ℓ = (K / ℓ + 1) * ℓ := by ring
            _ ≤ (s₀ + 1) * ℓ := Nat.mul_le_mul_right ℓ (by omega)
        omega
      have hdiv_ge : (K : ℝ) / (ℓ : ℝ) - ((s₀ + 1 : ℕ) : ℝ) ≤ ((K / ℓ - s₀ : ℕ) : ℝ) := by
        have hdiv_eq := Nat.div_add_mod K ℓ
        have hmod_lt : ((K % ℓ : ℕ) : ℝ) < (ℓ : ℝ) :=
          Nat.cast_lt.mpr (Nat.mod_lt K (by omega))
        have hKr : (K : ℝ) = (ℓ : ℝ) * ((K / ℓ : ℕ) : ℝ) + ((K % ℓ : ℕ) : ℝ) := by
          exact_mod_cast hdiv_eq.symm
        have hsub_cast : ((K / ℓ - s₀ : ℕ) : ℝ) = ((K / ℓ : ℕ) : ℝ) - (s₀ : ℝ) :=
          Nat.cast_sub hs₀_le
        rw [hsub_cast]
        push_cast
        have h1 : (K : ℝ) / (ℓ : ℝ) < ((K / ℓ : ℕ) : ℝ) + 1 := by
          rw [div_lt_iff₀ hℓr_pos, hKr]
          linarith
        linarith
      have hpow_le :
          q₀ ^ (K / ℓ - s₀) ≤
            Real.exp ((-Real.log q₀) * ((s₀ + 1 : ℕ) : ℝ)) * Real.exp (-γ_lat * (K : ℝ)) := by
        have hq_exp : q₀ ^ (K / ℓ - s₀) = Real.exp (Real.log q₀ * ((K / ℓ - s₀ : ℕ) : ℝ)) := by
          rw [← Real.exp_log hq_pos, ← Real.exp_nat_mul, Real.log_exp]
          ring_nf
        rw [hq_exp, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hmul_le :
            Real.log q₀ * ((K / ℓ - s₀ : ℕ) : ℝ) ≤
              Real.log q₀ * ((K : ℝ) / (ℓ : ℝ) - ((s₀ + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonpos_left hdiv_ge (le_of_lt hlog_neg)
        have hrhs_eq :
            Real.log q₀ * ((K : ℝ) / (ℓ : ℝ) - ((s₀ + 1 : ℕ) : ℝ)) =
              (-Real.log q₀) * ((s₀ + 1 : ℕ) : ℝ) + (-γ_lat * (K : ℝ)) := by
          dsimp only [γ_lat]; ring
        linarith
      calc C_H K ≤ (4 * B ^ 2) * q₀ ^ (K / ℓ - s₀) := hCK_q
        _ ≤ (4 * B ^ 2) *
              (Real.exp ((-Real.log q₀) * ((s₀ + 1 : ℕ) : ℝ)) * Real.exp (-γ_lat * (K : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = C_pre * Real.exp (-γ_lat * (K : ℝ)) := by dsimp only [C_pre]; ring
    exact ⟨hst, hOS, hanti, fun τ =>
      ⟨hOS.nonneg τ, hOS.le_mul_exp_of_eventually_le hev_exp τ⟩⟩
  rcases hdiag Fseq hF hBF hlimF with ⟨hstF, hOSF, hantiF, hbdF⟩
  rcases hdiag Gseq hG hBG hlimG with ⟨hstG, hOSG, hantiG, hbdG⟩
  have hbdFG : ∀ τ : ℕ,
      |C_FG τ| ≤ Real.sqrt (C_F 0 * C_G 0) * Real.exp (-γ_lat * (τ : ℝ)) := by
    intro τ
    have hcs_lim : (C_FG τ) ^ 2 ≤ C_F τ * C_G τ := by
      refine le_of_tendsto_of_tendsto ((hlimFG τ).pow 2) ((hlimF τ).mul (hlimG τ)) ?_
      filter_upwards [hM2_ev, hM_top.eventually_ge_atTop ((τ + 1) / 2 + max r₁ r₂)] with j hjM2 hjM
      exact osCrossCorrelator_sq_le_mul (heven j) hjM2 hβ (hF j) (hG j) hjM
    have hprod_le :
        C_F τ * C_G τ ≤
          (Real.sqrt (C_F 0 * C_G 0) * Real.exp (-γ_lat * (τ : ℝ))) ^ 2 := by
      calc C_F τ * C_G τ
          ≤ (C_F 0 * Real.exp (-γ_lat * (τ : ℝ))) *
              (C_G 0 * Real.exp (-γ_lat * (τ : ℝ))) :=
            mul_le_mul (hbdF τ).2 (hbdG τ).2 (hbdG τ).1
              (mul_nonneg (hbdF 0).1 (le_of_lt (Real.exp_pos _)))
        _ = (C_F 0 * C_G 0) * (Real.exp (-γ_lat * (τ : ℝ))) ^ 2 := by ring
        _ = (Real.sqrt (C_F 0 * C_G 0) * Real.exp (-γ_lat * (τ : ℝ))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (mul_nonneg (hbdF 0).1 (hbdG 0).1)]
    have h := Real.sqrt_le_sqrt (le_trans hcs_lim hprod_le)
    rwa [Real.sqrt_sq_eq_abs,
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt (Real.exp_pos _)))] at h
  refine ⟨hγ_pos, hstF, hOSF, hantiF, hstG, hOSG, hantiG, hbdF, hbdG, hbdFG, ?_⟩
  intro hCF0 τ
  have hF0 : C_F τ = 0 := by
    have h1 := (hbdF τ).1
    have h2 := (hbdF τ).2
    rw [hCF0, zero_mul] at h2
    linarith
  have hFG0 : C_FG τ = 0 := by
    have h := hbdFG τ
    rw [hCF0, zero_mul, Real.sqrt_zero, zero_mul] at h
    exact abs_nonpos_iff.mp h
  exact ⟨hF0, hFG0⟩

/-- **All-Sector Continuum `Ω^⊥` OS Hilbert-Norm Semigroup Contraction at Universal Physical Mass Gap
`m_phys = (-ln q₀) / d_blk > 0`**:
Along any weak-coupling continuum scaling sequence `β_k → ∞` (`N ≥ 1`, `Λ_L > 0`, `δ > 0`,
`d_blk > 0`, `0 < q₀ < 1`, `m_k * a(N, Λ_L, β_k) → δ`, fixed physical block thickness
`ℓ_k = ⌈d_blk / a(N, Λ_L, β_k)⌉`), any zero-temperature multi-time OS Hilbert matrix elements
`(C_{F, k}, C_{G, k}, C_{FG, k})` satisfying the zero-temperature contraction conclusion at block
thickness `ℓ_k` (with arbitrary non-negative operator/wavefunction renormalization weights
`Z_{F, k}, Z_{G, k} ≥ 0`, including positive-time UV-regularized states `T^{a_k} P_{Ω^⊥} F_k` via
`osCrossCorrelator_timeShift`) converge to continuum OS matrix elements `(Γ_F, Γ_G, Γ_{FG})` obeying
the **channel-independent operator-norm spectral gap `m_phys = (-ln q₀) / d_blk > 0` on `Ω^⊥`**:
`∀ n : ℕ, |Γ_{FG} n| ≤ √(Γ_F 0 * Γ_G 0) * exp(-((-ln q₀) / d_blk) * (n * δ))`
together with `IsStieltjesHankelPositiveCorrelator`, `IsContinuumOSCorrelator`, `Antitone`, and
OS null-vector annihilation `Γ_F 0 = 0 → ∀ n, Γ_F n = 0 ∧ Γ_{FG} n = 0`. -/
theorem continuum_allSector_osHilbert_contraction_of_physicalSlabRate
    {N : ℕ} (hN : 1 ≤ N) {Λ_L δ d_blk q₀ : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (ZF ZG : ℕ → ℝ) (hZF : ∀ k, 0 ≤ ZF k) (hZG : ∀ k, 0 ≤ ZG k)
    (CF CG CFG : ℕ → ℕ → ℝ)
    (hCF_st : ∀ᶠ k in atTop, IsStieltjesHankelPositiveCorrelator (CF k))
    (hCG_st : ∀ᶠ k in atTop, IsStieltjesHankelPositiveCorrelator (CG k))
    (hCF_dec : ∀ᶠ k in atTop, ∀ τ : ℕ,
      0 ≤ CF k τ ∧
        CF k τ ≤ CF k 0 *
          Real.exp
            (-((-Real.log q₀) /
              (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) : ℝ)) * (τ : ℝ)))
    (hCG_dec : ∀ᶠ k in atTop, ∀ τ : ℕ,
      0 ≤ CG k τ ∧
        CG k τ ≤ CG k 0 *
          Real.exp
            (-((-Real.log q₀) /
              (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) : ℝ)) * (τ : ℝ)))
    (hCFG_cs : ∀ᶠ k in atTop, ∀ τ : ℕ,
      |CFG k τ| ≤
        Real.sqrt (CF k 0 * CG k 0) *
          Real.exp
            (-((-Real.log q₀) /
              (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k)) : ℝ)) * (τ : ℝ)))
    {ΓF ΓG ΓFG : ℕ → ℝ}
    (hlimF : ∀ n : ℕ,
      Tendsto (fun k => (ZF k) ^ 2 * CF k (n * mseq k)) atTop (nhds (ΓF n)))
    (hlimG : ∀ n : ℕ,
      Tendsto (fun k => (ZG k) ^ 2 * CG k (n * mseq k)) atTop (nhds (ΓG n)))
    (hlimFG : ∀ n : ℕ,
      Tendsto (fun k => (ZF k * ZG k) * CFG k (n * mseq k)) atTop (nhds (ΓFG n))) :
    0 < (-Real.log q₀) / d_blk ∧
      IsStieltjesHankelPositiveCorrelator ΓF ∧
      IsContinuumOSCorrelator ΓF ∧
      Antitone ΓF ∧
      IsStieltjesHankelPositiveCorrelator ΓG ∧
      IsContinuumOSCorrelator ΓG ∧
      Antitone ΓG ∧
      (∀ n : ℕ,
        0 ≤ ΓF n ∧
          ΓF n ≤ ΓF 0 * Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) ∧
      (∀ n : ℕ,
        0 ≤ ΓG n ∧
          ΓG n ≤ ΓG 0 * Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) ∧
      (∀ n : ℕ,
        |ΓFG n| ≤
          Real.sqrt (ΓF 0 * ΓG 0) *
            Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) ∧
      (ΓF 0 = 0 → ∀ n : ℕ, ΓF n = 0 ∧ ΓFG n = 0) := by
  let ℓseq : ℕ → ℕ := fun k => Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))
  rcases tendsto_ceil_div_twoLoopLatticeSpacing_mul hN hΛ hd βseq hβ_top with ⟨hℓ2_ev, hℓ_phys⟩
  set m_phys : ℝ := (-Real.log q₀) / d_blk
  have hm_pos : 0 < m_phys := div_pos (neg_pos.mpr (Real.log_neg hq_pos hq_lt1)) hd
  have hexp_lim : ∀ n : ℕ,
      Tendsto
        (fun k =>
          Real.exp (-((-Real.log q₀) / (ℓseq k : ℝ)) * ((n * mseq k : ℕ) : ℝ)))
        atTop
        (nhds (Real.exp (-m_phys * ((n : ℝ) * δ)))) := by
    intro n
    have hquot :
        Tendsto
          (fun k =>
            -(-Real.log q₀) *
              (((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) /
                ((ℓseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))) * (n : ℝ))
          atTop
          (nhds (-(-Real.log q₀) * (δ / d_blk) * (n : ℝ))) :=
      ((hmesh.div hℓ_phys (ne_of_gt hd)).const_mul (-(-Real.log q₀))).mul_const (n : ℝ)
    have harg_eq : -(-Real.log q₀) * (δ / d_blk) * (n : ℝ) = -m_phys * ((n : ℝ) * δ) := by
      dsimp only [m_phys]; ring
    rw [harg_eq] at hquot
    have hquot' :
        Tendsto
          (fun k => -((-Real.log q₀) / (ℓseq k : ℝ)) * ((n * mseq k : ℕ) : ℝ))
          atTop
          (nhds (-m_phys * ((n : ℝ) * δ))) := by
      refine hquot.congr' ?_
      filter_upwards [hβ_top.eventually_gt_atTop 0, hℓ2_ev] with k hβk hkℓ2
      have hkℓ2' : 2 ≤ ℓseq k := hkℓ2
      have ha_ne : twoLoopLatticeSpacing N Λ_L (βseq k) ≠ 0 :=
        ne_of_gt (twoLoopLatticeSpacing_pos hN hΛ hβk)
      have hℓ_ne : (ℓseq k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [ha_ne, hℓ_ne]
    exact Real.continuous_exp.continuousAt.tendsto.comp hquot'
  -- Helper proving Stieltjes double-Hankel + exponential decay for rescaled sampled sequences
  have hsampled : ∀ (Z : ℕ → ℝ) (C : ℕ → ℕ → ℝ) {Γ : ℕ → ℝ},
      (∀ᶠ k in atTop, IsStieltjesHankelPositiveCorrelator (C k)) →
      (∀ᶠ k in atTop, ∀ τ : ℕ,
        0 ≤ C k τ ∧
          C k τ ≤ C k 0 * Real.exp (-((-Real.log q₀) / (ℓseq k : ℝ)) * (τ : ℝ))) →
      (∀ n : ℕ, Tendsto (fun k => (Z k) ^ 2 * C k (n * mseq k)) atTop (nhds (Γ n))) →
      IsStieltjesHankelPositiveCorrelator Γ ∧
        IsContinuumOSCorrelator Γ ∧
        Antitone Γ ∧
        (∀ n : ℕ, 0 ≤ Γ n ∧ Γ n ≤ Γ 0 * Real.exp (-m_phys * ((n : ℝ) * δ))) := by
    intro Z C Γ hst_ev hdec_ev hlim
    have hdec : ∀ n : ℕ, 0 ≤ Γ n ∧ Γ n ≤ Γ 0 * Real.exp (-m_phys * ((n : ℝ) * δ)) := by
      intro n
      have h0 : Tendsto (fun k => (Z k) ^ 2 * C k 0) atTop (nhds (Γ 0)) := by
        simpa using hlim 0
      refine ⟨?_, ?_⟩
      · refine ge_of_tendsto (hlim n) ?_
        filter_upwards [hdec_ev] with k hk
        exact mul_nonneg (sq_nonneg _) (hk (n * mseq k)).1
      · refine le_of_tendsto_of_tendsto (hlim n) (h0.mul (hexp_lim n)) ?_
        filter_upwards [hdec_ev] with k hk
        have hmul := mul_le_mul_of_nonneg_left (hk (n * mseq k)).2 (sq_nonneg (Z k))
        linarith
    have hst : IsStieltjesHankelPositiveCorrelator Γ := by
      have hm1_ev : ∀ᶠ k in atTop, 1 ≤ mseq k := by
        filter_upwards [Metric.tendsto_nhds.mp hmesh (δ / 2) (half_pos hδ)] with k hk
        rw [Real.dist_eq] at hk
        have hgt : 0 < (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
          have := abs_lt.mp hk; linarith
        by_contra h0
        have hm0 : mseq k = 0 := by omega
        simp [hm0] at hgt
      have hsub_form : ∀ (K m q : ℕ) (_hm : 1 ≤ m) (z : ℝ) (c : Fin (K + 1) → ℂ) (H : ℕ → ℝ),
          let Nbig : ℕ := (K + 1) * m + q
          let d : Fin (Nbig + 1) → ℂ := fun idx =>
            ∑ a : Fin (K + 1), if idx.1 = a.1 * m + q then (z : ℂ) * c a else 0
          (∑ p : Fin (Nbig + 1), ∑ r : Fin (Nbig + 1),
            star (d p) * d r * (H (p.1 + r.1) : ℂ)) =
          ∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
            star (c a) * c b * ((z ^ 2 * H ((a.1 + b.1) * m + 2 * q) : ℝ) : ℂ) := by
        intro K m q hm z c H Nbig d
        have hterm : ∀ p r : Fin (Nbig + 1),
            star (d p) * d r * (H (p.1 + r.1) : ℂ) =
              ∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
                (if p.1 = a.1 * m + q then (z : ℂ) * star (c a) else 0) *
                  (if r.1 = b.1 * m + q then (z : ℂ) * c b else 0) *
                  (H (p.1 + r.1) : ℂ) := by
          intro p r
          dsimp only [d]
          rw [star_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> simp [star_mul', Complex.conj_ofReal]
        simp_rw [hterm]
        have hcomm1 : ∀ p : Fin (Nbig + 1),
            (∑ r : Fin (Nbig + 1), ∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
              (if p.1 = a.1 * m + q then (z : ℂ) * star (c a) else 0) *
                (if r.1 = b.1 * m + q then (z : ℂ) * c b else 0) *
                (H (p.1 + r.1) : ℂ)) =
            ∑ a : Fin (K + 1), ∑ r : Fin (Nbig + 1), ∑ b : Fin (K + 1),
              (if p.1 = a.1 * m + q then (z : ℂ) * star (c a) else 0) *
                (if r.1 = b.1 * m + q then (z : ℂ) * c b else 0) *
                (H (p.1 + r.1) : ℂ) := fun _ => Finset.sum_comm
        simp_rw [hcomm1]
        rw [Finset.sum_comm]
        have hcomm2 :
            (∑ a : Fin (K + 1), ∑ p : Fin (Nbig + 1), ∑ r : Fin (Nbig + 1), ∑ b : Fin (K + 1),
              (if p.1 = a.1 * m + q then (z : ℂ) * star (c a) else 0) *
                (if r.1 = b.1 * m + q then (z : ℂ) * c b else 0) *
                (H (p.1 + r.1) : ℂ)) =
            ∑ a : Fin (K + 1), ∑ p : Fin (Nbig + 1), ∑ b : Fin (K + 1), ∑ r : Fin (Nbig + 1),
              (if p.1 = a.1 * m + q then (z : ℂ) * star (c a) else 0) *
                (if r.1 = b.1 * m + q then (z : ℂ) * c b else 0) *
                (H (p.1 + r.1) : ℂ) :=
          Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
        rw [hcomm2]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hK1 : (K + 1) * m = K * m + m := Nat.succ_mul K m
        have ha_lt : a.1 * m + q < Nbig + 1 := by
          have haK : a.1 ≤ K := Nat.lt_succ_iff.mp a.2
          have ham : a.1 * m ≤ K * m := Nat.mul_le_mul_right m haK
          dsimp [Nbig]; omega
        have hb_lt : b.1 * m + q < Nbig + 1 := by
          have hbK : b.1 ≤ K := Nat.lt_succ_iff.mp b.2
          have hbm : b.1 * m ≤ K * m := Nat.mul_le_mul_right m hbK
          dsimp [Nbig]; omega
        let pa : Fin (Nbig + 1) := ⟨a.1 * m + q, ha_lt⟩
        let qb : Fin (Nbig + 1) := ⟨b.1 * m + q, hb_lt⟩
        rw [Finset.sum_eq_single pa]
        · rw [Finset.sum_eq_single qb]
          · have hpa : pa.1 = a.1 * m + q := rfl
            have hqb : qb.1 = b.1 * m + q := rfl
            simp only [hpa, hqb, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_pow]
            have hidx : (a.1 * m + q) + (b.1 * m + q) = (a.1 + b.1) * m + 2 * q := by ring
            rw [hidx]; ring
          · intro r _ hr_ne
            have hval_ne : r.1 ≠ b.1 * m + q := fun h => hr_ne (Fin.ext h)
            simp [hval_ne]
          · intro hnot; exact absurd (Finset.mem_univ qb) hnot
        · intro p _ hp_ne
          have hval_ne : p.1 ≠ a.1 * m + q := fun h => hp_ne (Fin.ext h)
          simp [hval_ne]
        · intro hnot; exact absurd (Finset.mem_univ pa) hnot
      have hsub_hankel : ∀ {s : ℕ} (hs : s = 0 ∨ s = 1) (K : ℕ) (c : Fin (K + 1) → ℂ),
          (∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
            star (c a) * c b * (Γ ((a.1 + b.1) + s) : ℂ)).im = 0 ∧
          0 ≤ (∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
            star (c a) * c b * (Γ ((a.1 + b.1) + s) : ℂ)).re := by
        intro s hs K c
        have hsum_lim :
            Tendsto
              (fun k => ∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
                star (c a) * c b *
                  (((Z k) ^ 2 * C k (((a.1 + b.1) + s) * mseq k) : ℝ) : ℂ))
              atTop
              (nhds (∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
                star (c a) * c b * (Γ ((a.1 + b.1) + s) : ℂ))) :=
          tendsto_finsetSum _ fun a _ =>
            tendsto_finsetSum _ fun b _ =>
              tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
                (hlim ((a.1 + b.1) + s)))
        have hev_psd : ∀ᶠ k in atTop,
            (∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
              star (c a) * c b *
                (((Z k) ^ 2 * C k (((a.1 + b.1) + s) * mseq k) : ℝ) : ℂ)).im = 0 ∧
            0 ≤ (∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
              star (c a) * c b *
                (((Z k) ^ 2 * C k (((a.1 + b.1) + s) * mseq k) : ℝ) : ℂ)).re := by
          filter_upwards [hst_ev, hm1_ev] with k hk_st hmk1
          rcases hs with rfl | rfl
          · have h0 := hk_st.1 ((K + 1) * mseq k + 0)
              (fun idx => ∑ a : Fin (K + 1),
                if idx.1 = a.1 * mseq k + 0 then (Z k : ℂ) * c a else 0)
            rw [hsub_form K (mseq k) 0 hmk1 (Z k) c (C k)] at h0
            simpa using h0
          · rcases Nat.even_or_odd' (mseq k) with ⟨q, hmq | hmq⟩
            · have h2 := hk_st.1 ((K + 1) * mseq k + q)
                (fun idx => ∑ a : Fin (K + 1),
                  if idx.1 = a.1 * mseq k + q then (Z k : ℂ) * c a else 0)
              rw [hsub_form K (mseq k) q hmk1 (Z k) c (C k)] at h2
              have hidx : ∀ a b : Fin (K + 1),
                  (a.1 + b.1) * mseq k + 2 * q = ((a.1 + b.1) + 1) * mseq k := fun a b => by
                rw [hmq]; ring
              simpa only [hidx] using h2
            · have h2 := hk_st.2 ((K + 1) * mseq k + q)
                (fun idx => ∑ a : Fin (K + 1),
                  if idx.1 = a.1 * mseq k + q then (Z k : ℂ) * c a else 0)
              rw [hsub_form K (mseq k) q hmk1 (Z k) c (fun n => C k (n + 1))] at h2
              have hidx : ∀ a b : Fin (K + 1),
                  (a.1 + b.1) * mseq k + 2 * q + 1 = ((a.1 + b.1) + 1) * mseq k := fun a b => by
                rw [hmq]; ring
              simpa only [hidx] using h2
        have him_lim := Complex.continuous_im.continuousAt.tendsto.comp hsum_lim
        have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hsum_lim
        exact ⟨tendsto_nhds_unique him_lim
            (tendsto_const_nhds.congr' (hev_psd.mono fun _ h => h.1.symm)),
          ge_of_tendsto hre_lim (hev_psd.mono fun _ h => h.2)⟩
      exact ⟨fun K c => by simpa using hsub_hankel (Or.inl rfl) K c,
        fun K c => hsub_hankel (Or.inr rfl) K c⟩
    have hbdd_Γ : ∃ B₀ : ℝ, ∀ n : ℕ, Γ n ≤ B₀ :=
      ⟨Γ 0, fun n => le_trans (hdec n).2
        (mul_le_of_le_one_right (hdec 0).1
          (Real.exp_le_one_iff.mpr (by
            have : 0 ≤ m_phys * ((n : ℝ) * δ) := by positivity
            linarith)))⟩
    rcases hst.isContinuumOSCorrelator_of_bddAbove hbdd_Γ with ⟨hOS, hanti⟩
    exact ⟨hst, hOS, hanti, hdec⟩
  rcases hsampled ZF CF hCF_st hCF_dec hlimF with ⟨hstF, hOSF, hantiF, hdecF⟩
  rcases hsampled ZG CG hCG_st hCG_dec hlimG with ⟨hstG, hOSG, hantiG, hdecG⟩
  have hdecFG : ∀ n : ℕ,
      |ΓFG n| ≤ Real.sqrt (ΓF 0 * ΓG 0) * Real.exp (-m_phys * ((n : ℝ) * δ)) := by
    intro n
    have h0F : Tendsto (fun k => (ZF k) ^ 2 * CF k 0) atTop (nhds (ΓF 0)) := by
      simpa using hlimF 0
    have h0G : Tendsto (fun k => (ZG k) ^ 2 * CG k 0) atTop (nhds (ΓG 0)) := by
      simpa using hlimG 0
    have hsqrt_lim :
        Tendsto
          (fun k => Real.sqrt (((ZF k) ^ 2 * CF k 0) * ((ZG k) ^ 2 * CG k 0)))
          atTop
          (nhds (Real.sqrt (ΓF 0 * ΓG 0))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp (h0F.mul h0G)
    refine le_of_tendsto_of_tendsto (hlimFG n).abs (hsqrt_lim.mul (hexp_lim n)) ?_
    filter_upwards [hCF_dec, hCG_dec, hCFG_cs] with k hkF hkG hkFG
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hZF k) (hZG k))]
    have hmul := mul_le_mul_of_nonneg_left (hkFG (n * mseq k)) (mul_nonneg (hZF k) (hZG k))
    have hsqrt_eq :
        (ZF k * ZG k) * Real.sqrt (CF k 0 * CG k 0) =
          Real.sqrt (((ZF k) ^ 2 * CF k 0) * ((ZG k) ^ 2 * CG k 0)) := by
      have harg :
          ((ZF k) ^ 2 * CF k 0) * ((ZG k) ^ 2 * CG k 0) =
            (ZF k * ZG k) ^ 2 * (CF k 0 * CG k 0) := by ring
      rw [harg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (hZF k) (hZG k))]
    calc (ZF k * ZG k) * |CFG k (n * mseq k)|
        ≤ (ZF k * ZG k) *
            (Real.sqrt (CF k 0 * CG k 0) *
              Real.exp (-((-Real.log q₀) / (ℓseq k : ℝ)) * ((n * mseq k : ℕ) : ℝ))) := hmul
      _ = Real.sqrt (((ZF k) ^ 2 * CF k 0) * ((ZG k) ^ 2 * CG k 0)) *
            Real.exp (-((-Real.log q₀) / (ℓseq k : ℝ)) * ((n * mseq k : ℕ) : ℝ)) := by
          rw [← mul_assoc, hsqrt_eq]
  refine ⟨hm_pos, hstF, hOSF, hantiF, hstG, hOSG, hantiG, hdecF, hdecG, hdecFG, ?_⟩
  intro hΓF0 n
  have hFn : ΓF n = 0 := by
    have h1 := (hdecF n).1
    have h2 := (hdecF n).2
    rw [hΓF0, zero_mul] at h2
    linarith
  have hFGn : ΓFG n = 0 := by
    have h := hdecFG n
    rw [hΓF0, zero_mul, Real.sqrt_zero, zero_mul] at h
    exact abs_nonpos_iff.mp h
  exact ⟨hFn, hFGn⟩


/-!
## Section 5: Joint Multi-Channel OS Block-Hankel Gram Space, Complexified Null-Space Quotient `OSQuotientSpace`, and Common-Subsequence 4D `SU(N)` Continuum Semigroup Contraction
-/

/-- **Joint Multi-Channel Osterwalder–Schrader Block-Hankel Gram Family**:
A multi-channel two-point matrix-element family `Γ : ι → ι → ℕ → ℝ` (`[Fintype ι]`) satisfies
channel symmetry `Γ α γ n = Γ γ α n` together with all-order unshifted and shifted complex
block-Hankel reflection positivity across arbitrary finite complex linear combinations of
time-shifted channels `c : Fin (K + 1) × ι → ℂ`. -/
structure IsJointMultiChannelOSGramFamily {ι : Type*} [Fintype ι]
    (Γ : ι → ι → ℕ → ℝ) : Prop where
  symm : ∀ (α γ : ι) (n : ℕ), Γ α γ n = Γ γ α n
  hankel_pos : ∀ (K : ℕ) (c : Fin (K + 1) × ι → ℂ),
    (∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
      star (c p) * c q * (Γ p.2 q.2 (p.1.1 + q.1.1) : ℂ)).im = 0 ∧
    0 ≤ (∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
      star (c p) * c q * (Γ p.2 q.2 (p.1.1 + q.1.1) : ℂ)).re
  shifted_hankel_pos : ∀ (K : ℕ) (c : Fin (K + 1) × ι → ℂ),
    (∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
      star (c p) * c q * (Γ p.2 q.2 (p.1.1 + q.1.1 + 1) : ℂ)).im = 0 ∧
    0 ≤ (∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
      star (c p) * c q * (Γ p.2 q.2 (p.1.1 + q.1.1 + 1) : ℂ)).re

/-- **Explicit Multi-Channel Exponential-Decay Satisfiability Witness for
`IsJointMultiChannelOSGramFamily`**:
For any finite channel type `ι`, channel amplitude vector `v : ι → ℝ`, and decay factor `0 ≤ r`
(in particular `r = exp(-m)` with `m > 0`), `Γ α γ n = v α * v γ * r ^ n` satisfies
`IsJointMultiChannelOSGramFamily`. -/
theorem isJointMultiChannelOSGramFamily_expDecay_witness {ι : Type*} [Fintype ι]
    (v : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    IsJointMultiChannelOSGramFamily (fun α γ n => v α * v γ * r ^ n) where
  symm α γ n := by ring
  hankel_pos K c := by
    let S : ℂ := ∑ q : Fin (K + 1) × ι, c q * ((v q.2 * r ^ q.1.1 : ℝ) : ℂ)
    have hfac :
        (∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
          star (c p) * c q * ((v p.2 * v q.2 * r ^ (p.1.1 + q.1.1) : ℝ) : ℂ)) =
        star S * S := by
      dsimp only [S]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, pow_add]
      push_cast
      ring
    rw [hfac, Complex.star_def, mul_comm _ S, Complex.mul_conj]
    exact ⟨Complex.ofReal_im _, by simpa using Complex.normSq_nonneg S⟩
  shifted_hankel_pos K c := by
    let S : ℂ := ∑ q : Fin (K + 1) × ι, c q * ((v q.2 * r ^ q.1.1 : ℝ) : ℂ)
    have hfac :
        (∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
          star (c p) * c q * ((v p.2 * v q.2 * r ^ (p.1.1 + q.1.1 + 1) : ℝ) : ℂ)) =
        ((r : ℂ) * (star S * S)) := by
      dsimp only [S]
      rw [star_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
        pow_succ, pow_add]
      push_cast
      ring
    rw [hfac, Complex.star_def, mul_comm _ S, Complex.mul_conj, ← Complex.ofReal_mul]
    exact ⟨Complex.ofReal_im _, by
      rw [Complex.ofReal_re]
      exact mul_nonneg hr (Complex.normSq_nonneg S)⟩

/-- **Complexified Multi-Time Multi-Channel Pre-Quotient State Space**:
Finitely supported formal complex linear combinations `∑_{(a, α)} ψ(a, α) · T^a |Φ_α⟩` across all
discrete Euclidean time shifts `a : ℕ` and observable channels `α : ι`. -/
abbrev OSFormalState (ι : Type*) := (ℕ × ι) →₀ ℂ

/-- **Discrete Euclidean Time-Shift `ℂ`-Linear Operator on `OSFormalState ι`**. -/
noncomputable def osFormalShift {ι : Type*} (τ : ℕ) :
    OSFormalState ι →ₗ[ℂ] OSFormalState ι :=
  Finsupp.lmapDomain ℂ ℂ (fun p : ℕ × ι => (p.1 + τ, p.2))

theorem osFormalShift_zero {ι : Type*} (ψ : OSFormalState ι) :
    osFormalShift 0 ψ = ψ := by
  change Finsupp.mapDomain (fun p : ℕ × ι => (p.1 + 0, p.2)) ψ = ψ
  have hid : (fun p : ℕ × ι => (p.1 + 0, p.2)) = id := by
    funext p; cases p; simp
  rw [hid, Finsupp.mapDomain_id]

theorem osFormalShift_comp {ι : Type*} (τ₁ τ₂ : ℕ) (ψ : OSFormalState ι) :
    osFormalShift τ₁ (osFormalShift τ₂ ψ) = osFormalShift (τ₁ + τ₂) ψ := by
  change Finsupp.mapDomain (fun p : ℕ × ι => (p.1 + τ₁, p.2))
      (Finsupp.mapDomain (fun p : ℕ × ι => (p.1 + τ₂, p.2)) ψ) =
    Finsupp.mapDomain (fun p : ℕ × ι => (p.1 + (τ₁ + τ₂), p.2)) ψ
  rw [← Finsupp.mapDomain_comp]
  have hcomp :
      ((fun p : ℕ × ι => (p.1 + τ₁, p.2)) ∘ (fun p : ℕ × ι => (p.1 + τ₂, p.2))) =
        (fun p : ℕ × ι => (p.1 + (τ₁ + τ₂), p.2)) := by
    funext p; dsimp; congr 1; omega
  rw [hcomp]

/-- **Complex Sesquilinear Multi-Channel OS Semigroup Form `⟨ψ, T^n φ⟩`** on `OSFormalState ι`. -/
noncomputable def osFormalTransferInner {ι : Type*}
    (Γ : ι → ι → ℕ → ℝ) (ψ φ : OSFormalState ι) (n : ℕ) : ℂ :=
  ψ.sum fun p zp => φ.sum fun q zq =>
    star zp * zq * (Γ p.2 q.2 (p.1 + q.1 + n) : ℂ)

/-- **Complex Sesquilinear Multi-Channel OS Pre-Inner Product `⟨ψ, φ⟩`** on `OSFormalState ι`. -/
noncomputable def osFormalInner {ι : Type*}
    (Γ : ι → ι → ℕ → ℝ) (ψ φ : OSFormalState ι) : ℂ :=
  osFormalTransferInner Γ ψ φ 0

private theorem osFormalTransferInner_zero_left {ι : Type*}
    (Γ : ι → ι → ℕ → ℝ) (φ : OSFormalState ι) (n : ℕ) :
    osFormalTransferInner Γ 0 φ n = 0 := by
  unfold osFormalTransferInner; simp

private theorem osFormalTransferInner_zero_right {ι : Type*}
    (Γ : ι → ι → ℕ → ℝ) (ψ : OSFormalState ι) (n : ℕ) :
    osFormalTransferInner Γ ψ 0 n = 0 := by
  unfold osFormalTransferInner; simp

private theorem osFormalTransferInner_add_left {ι : Type*}
    (Γ : ι → ι → ℕ → ℝ) (ψ₁ ψ₂ φ : OSFormalState ι) (n : ℕ) :
    osFormalTransferInner Γ (ψ₁ + ψ₂) φ n =
      osFormalTransferInner Γ ψ₁ φ n + osFormalTransferInner Γ ψ₂ φ n := by
  unfold osFormalTransferInner
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun p z₁ z₂ => ?_)
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [star_add]; ring

private theorem osFormalTransferInner_add_right {ι : Type*}
    (Γ : ι → ι → ℕ → ℝ) (ψ φ₁ φ₂ : OSFormalState ι) (n : ℕ) :
    osFormalTransferInner Γ ψ (φ₁ + φ₂) n =
      osFormalTransferInner Γ ψ φ₁ n + osFormalTransferInner Γ ψ φ₂ n := by
  unfold osFormalTransferInner
  rw [← Finsupp.sum_add]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

private theorem osFormalTransferInner_smul_left {ι : Type*}
    (Γ : ι → ι → ℕ → ℝ) (z : ℂ) (ψ φ : OSFormalState ι) (n : ℕ) :
    osFormalTransferInner Γ (z • ψ) φ n = star z * osFormalTransferInner Γ ψ φ n := by
  unfold osFormalTransferInner
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only
  rw [Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [smul_eq_mul, star_mul']; ring

private theorem osFormalTransferInner_smul_right {ι : Type*}
    (Γ : ι → ι → ℕ → ℝ) (z : ℂ) (ψ φ : OSFormalState ι) (n : ℕ) :
    osFormalTransferInner Γ ψ (z • φ) n = z * osFormalTransferInner Γ ψ φ n := by
  unfold osFormalTransferInner
  rw [Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [smul_eq_mul]; ring

private theorem osFormalTransferInner_sub_left {ι : Type*}
    (Γ : ι → ι → ℕ → ℝ) (ψ₁ ψ₂ φ : OSFormalState ι) (n : ℕ) :
    osFormalTransferInner Γ (ψ₁ - ψ₂) φ n =
      osFormalTransferInner Γ ψ₁ φ n - osFormalTransferInner Γ ψ₂ φ n := by
  rw [sub_eq_add_neg, show -ψ₂ = (-1 : ℂ) • ψ₂ by simp,
    osFormalTransferInner_add_left, osFormalTransferInner_smul_left]
  simp [sub_eq_add_neg]

private theorem osFormalTransferInner_sub_right {ι : Type*}
    (Γ : ι → ι → ℕ → ℝ) (ψ φ₁ φ₂ : OSFormalState ι) (n : ℕ) :
    osFormalTransferInner Γ ψ (φ₁ - φ₂) n =
      osFormalTransferInner Γ ψ φ₁ n - osFormalTransferInner Γ ψ φ₂ n := by
  rw [sub_eq_add_neg, show -φ₂ = (-1 : ℂ) • φ₂ by simp,
    osFormalTransferInner_add_right, osFormalTransferInner_smul_right]
  simp [sub_eq_add_neg]

private theorem osFormalTransferInner_finsetSum_left {ι α : Type*}
    (Γ : ι → ι → ℕ → ℝ) (s : Finset α) (f : α → OSFormalState ι)
    (φ : OSFormalState ι) (n : ℕ) :
    osFormalTransferInner Γ (∑ a ∈ s, f a) φ n =
      ∑ a ∈ s, osFormalTransferInner Γ (f a) φ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [osFormalTransferInner_zero_left]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, osFormalTransferInner_add_left, ih, Finset.sum_insert ha]

private theorem osFormalTransferInner_finsetSum_right {ι α : Type*}
    (Γ : ι → ι → ℕ → ℝ) (ψ : OSFormalState ι) (s : Finset α)
    (f : α → OSFormalState ι) (n : ℕ) :
    osFormalTransferInner Γ ψ (∑ a ∈ s, f a) n =
      ∑ a ∈ s, osFormalTransferInner Γ ψ (f a) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [osFormalTransferInner_zero_right]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, osFormalTransferInner_add_right, ih, Finset.sum_insert ha]

private theorem osFormalTransferInner_shift_left {ι : Type*}
    (Γ : ι → ι → ℕ → ℝ) (σ : ℕ) (ψ φ : OSFormalState ι) (n : ℕ) :
    osFormalTransferInner Γ (osFormalShift σ ψ) φ n =
      osFormalTransferInner Γ ψ φ (σ + n) := by
  unfold osFormalTransferInner
  change (Finsupp.mapDomain (fun p : ℕ × ι => (p.1 + σ, p.2)) ψ).sum _ = _
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun p z₁ z₂ => by
    rw [← Finsupp.sum_add]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [star_add]; ring)]
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp only
  rw [show p.1 + σ + q.1 + n = p.1 + q.1 + (σ + n) by omega]

private theorem osFormalTransferInner_shift_right {ι : Type*}
    (Γ : ι → ι → ℕ → ℝ) (τ : ℕ) (ψ φ : OSFormalState ι) (n : ℕ) :
    osFormalTransferInner Γ ψ (osFormalShift τ φ) n =
      osFormalTransferInner Γ ψ φ (n + τ) := by
  unfold osFormalTransferInner
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only
  change (Finsupp.mapDomain (fun q : ℕ × ι => (q.1 + τ, q.2)) φ).sum _ = _
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp only
  rw [show p.1 + (q.1 + τ) + n = p.1 + q.1 + (n + τ) by omega]

private theorem star_osFormalTransferInner {ι : Type*} [Fintype ι]
    {Γ : ι → ι → ℕ → ℝ} (hΓ : IsJointMultiChannelOSGramFamily Γ)
    (ψ φ : OSFormalState ι) (n : ℕ) :
    star (osFormalTransferInner Γ ψ φ n) = osFormalTransferInner Γ φ ψ n := by
  unfold osFormalTransferInner
  dsimp only [Finsupp.sum]
  rw [star_sum]
  calc
    ∑ p ∈ ψ.support, star (∑ q ∈ φ.support, star (ψ p) * φ q * (Γ p.2 q.2 (p.1 + q.1 + n) : ℂ))
        = ∑ p ∈ ψ.support, ∑ q ∈ φ.support,
            star (φ q) * ψ p * (Γ q.2 p.2 (q.1 + p.1 + n) : ℂ) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [star_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          have hreal : star (Γ p.2 q.2 (p.1 + q.1 + n) : ℂ) = (Γ p.2 q.2 (p.1 + q.1 + n) : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal]
          rw [star_mul', star_mul', star_star, hreal, hΓ.symm p.2 q.2,
            show p.1 + q.1 + n = q.1 + p.1 + n by omega]
          ring
    _ = ∑ q ∈ φ.support, ∑ p ∈ ψ.support,
          star (φ q) * ψ p * (Γ q.2 p.2 (q.1 + p.1 + n) : ℂ) := Finset.sum_comm

private theorem osFormalTransferInner_eq_finSum {ι : Type*} [Fintype ι]
    (Γ : ι → ι → ℕ → ℝ) (ψ φ : OSFormalState ι) (n K : ℕ)
    (hψ : ∀ p ∈ ψ.support, p.1 ≤ K) (hφ : ∀ q ∈ φ.support, q.1 ≤ K) :
    osFormalTransferInner Γ ψ φ n =
      ∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
        star (ψ (p.1.1, p.2)) * φ (q.1.1, q.2) * (Γ p.2 q.2 (p.1.1 + q.1.1 + n) : ℂ) := by
  let emb : Fin (K + 1) × ι ↪ ℕ × ι :=
    ⟨fun p => (p.1.1, p.2), fun p q h =>
      Prod.ext (Fin.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩
  let S : Finset (ℕ × ι) := (Finset.univ : Finset (Fin (K + 1) × ι)).map emb
  have hsub_ψ : ψ.support ⊆ S := by
    intro p hp
    refine Finset.mem_map.mpr ⟨(⟨p.1, Nat.lt_succ_of_le (hψ p hp)⟩, p.2), Finset.mem_univ _, rfl⟩
  have hsub_φ : φ.support ⊆ S := by
    intro q hq
    refine Finset.mem_map.mpr ⟨(⟨q.1, Nat.lt_succ_of_le (hφ q hq)⟩, q.2), Finset.mem_univ _, rfl⟩
  unfold osFormalTransferInner
  rw [Finsupp.sum_of_support_subset ψ hsub_ψ _ (fun _ _ => by simp)]
  have hinner : ∀ p ∈ S,
      (φ.sum fun q zq => star (ψ p) * zq * (Γ p.2 q.2 (p.1 + q.1 + n) : ℂ)) =
        ∑ q ∈ S, star (ψ p) * φ q * (Γ p.2 q.2 (p.1 + q.1 + n) : ℂ) :=
    fun p _ => Finsupp.sum_of_support_subset φ hsub_φ _ (fun _ _ => by simp)
  rw [Finset.sum_congr rfl hinner, Finset.sum_map]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_map]
  rfl

private theorem osFormalTransferInner_self_nonneg {ι : Type*} [Fintype ι]
    {Γ : ι → ι → ℕ → ℝ} (hΓ : IsJointMultiChannelOSGramFamily Γ)
    (ψ : OSFormalState ι) (n : ℕ) :
    (osFormalTransferInner Γ ψ ψ n).im = 0 ∧
      0 ≤ (osFormalTransferInner Γ ψ ψ n).re := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · let ξ := osFormalShift m ψ
    have hshift : osFormalTransferInner Γ ψ ψ (2 * m) = osFormalTransferInner Γ ξ ξ 0 := by
      dsimp only [ξ]
      rw [osFormalTransferInner_shift_left, osFormalTransferInner_shift_right,
        show m + 0 + m = 2 * m by omega]
    rw [hshift]
    let K : ℕ := ξ.support.sup Prod.fst
    have hξ : ∀ p ∈ ξ.support, p.1 ≤ K := fun p hp => Finset.le_sup (f := Prod.fst) hp
    rw [osFormalTransferInner_eq_finSum Γ ξ ξ 0 K hξ hξ]
    simpa only [Nat.add_zero] using hΓ.hankel_pos K (fun p => ξ (p.1.1, p.2))
  · let ξ := osFormalShift m ψ
    have hshift : osFormalTransferInner Γ ψ ψ (2 * m + 1) = osFormalTransferInner Γ ξ ξ 1 := by
      dsimp only [ξ]
      rw [osFormalTransferInner_shift_left, osFormalTransferInner_shift_right,
        show m + 1 + m = 2 * m + 1 by omega]
    rw [hshift]
    let K : ℕ := ξ.support.sup Prod.fst
    have hξ : ∀ p ∈ ξ.support, p.1 ≤ K := fun p hp => Finset.le_sup (f := Prod.fst) hp
    rw [osFormalTransferInner_eq_finSum Γ ξ ξ 1 K hξ hξ]
    exact hΓ.shifted_hankel_pos K (fun p => ξ (p.1.1, p.2))

private theorem norm_osFormalTransferInner_sq_le {ι : Type*} [Fintype ι]
    {Γ : ι → ι → ℕ → ℝ} (hΓ : IsJointMultiChannelOSGramFamily Γ)
    (ψ φ : OSFormalState ι) (n : ℕ) :
    ‖osFormalTransferInner Γ ψ φ n‖ ^ 2 ≤
      (osFormalTransferInner Γ ψ ψ n).re * (osFormalTransferInner Γ φ φ n).re := by
  set w : ℂ := osFormalTransferInner Γ ψ φ n
  set A : ℝ := (osFormalTransferInner Γ ψ ψ n).re
  set B : ℝ := (osFormalTransferInner Γ φ φ n).re
  rw [← Complex.normSq_eq_norm_sq]
  by_cases hw : Complex.normSq w = 0
  · rw [hw]
    exact mul_nonneg (osFormalTransferInner_self_nonneg hΓ ψ n).2
      (osFormalTransferInner_self_nonneg hΓ φ n).2
  · have hw_pos : 0 < Complex.normSq w :=
      lt_of_le_of_ne (Complex.normSq_nonneg w) (Ne.symm hw)
    have hquad : ∀ t : ℝ, 0 ≤ A + 2 * t * Complex.normSq w + t ^ 2 * (Complex.normSq w * B) := by
      intro t
      let z : ℂ := (t : ℂ) * star w
      have hnn := (osFormalTransferInner_self_nonneg hΓ (ψ + z • φ) n).2
      have hexp :
          osFormalTransferInner Γ (ψ + z • φ) (ψ + z • φ) n =
            osFormalTransferInner Γ ψ ψ n +
              z * w + star z * star w + (star z * z) * osFormalTransferInner Γ φ φ n := by
        rw [osFormalTransferInner_add_left, osFormalTransferInner_add_right,
          osFormalTransferInner_add_right, osFormalTransferInner_smul_right,
          osFormalTransferInner_smul_left, osFormalTransferInner_smul_left,
          osFormalTransferInner_smul_right, ← star_osFormalTransferInner hΓ ψ φ n]
        dsimp only [w]; ring
      rw [hexp] at hnn
      have hzw : z * w = ((t * Complex.normSq w : ℝ) : ℂ) := by
        dsimp only [z]
        rw [mul_assoc, Complex.star_def, mul_comm _ w, Complex.mul_conj, Complex.ofReal_mul]
      have hszw : star z * star w = ((t * Complex.normSq w : ℝ) : ℂ) := by
        rw [← star_mul', hzw, Complex.star_def, Complex.conj_ofReal]
      have hszz : star z * z = ((t ^ 2 * Complex.normSq w : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm _ z, Complex.mul_conj]
        dsimp only [z]
        rw [map_mul, Complex.normSq_ofReal, Complex.star_def, Complex.normSq_conj,
          Complex.ofReal_mul]
        push_cast; ring
      rw [hzw, hszw, hszz] at hnn
      have hre :
          (osFormalTransferInner Γ ψ ψ n +
              ((t * Complex.normSq w : ℝ) : ℂ) +
              ((t * Complex.normSq w : ℝ) : ℂ) +
              ((t ^ 2 * Complex.normSq w : ℝ) : ℂ) * osFormalTransferInner Γ φ φ n).re =
            A + 2 * t * Complex.normSq w + t ^ 2 * (Complex.normSq w * B) := by
        have himφ := (osFormalTransferInner_self_nonneg hΓ φ n).1
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          himφ, mul_zero, sub_zero, A, B]
        ring
      rwa [hre] at hnn
    by_cases hB : B = 0
    · exfalso
      have hq := hquad (-(A + 1) / (2 * Complex.normSq w))
      rw [hB, mul_zero, mul_zero, add_zero] at hq
      have hcancel :
          2 * (-(A + 1) / (2 * Complex.normSq w)) * Complex.normSq w = -(A + 1) := by
        field_simp [ne_of_gt hw_pos]
      linarith
    · have hB_pos : 0 < B :=
        lt_of_le_of_ne (osFormalTransferInner_self_nonneg hΓ φ n).2 (Ne.symm hB)
      have hq := hquad (-1 / B)
      have hsimp :
          A + 2 * (-1 / B) * Complex.normSq w + (-1 / B) ^ 2 * (Complex.normSq w * B) =
            A - Complex.normSq w / B := by
        field_simp [ne_of_gt hB_pos]; ring
      rw [hsimp] at hq
      have hdiv : Complex.normSq w / B ≤ A := by linarith
      exact (div_le_iff₀ hB_pos).mp hdiv

private theorem isStieltjesHankelPositiveCorrelator_osFormalTransferInner_self
    {ι : Type*} [Fintype ι]
    {Γ : ι → ι → ℕ → ℝ} (hΓ : IsJointMultiChannelOSGramFamily Γ)
    (ψ : OSFormalState ι) :
    IsStieltjesHankelPositiveCorrelator (fun n => (osFormalTransferInner Γ ψ ψ n).re) := by
  have hcast : ∀ m : ℕ,
      (((osFormalTransferInner Γ ψ ψ m).re : ℝ) : ℂ) = osFormalTransferInner Γ ψ ψ m := by
    intro m
    refine Complex.ext rfl ?_
    rw [Complex.ofReal_im, (osFormalTransferInner_self_nonneg hΓ ψ m).1]
  have hform : ∀ (M r : ℕ) (u : Fin (M + 1) → ℂ),
      (∑ a : Fin (M + 1), ∑ b : Fin (M + 1),
        star (u a) * u b * (((osFormalTransferInner Γ ψ ψ (a.1 + b.1 + r)).re : ℝ) : ℂ)) =
      osFormalTransferInner Γ
        (∑ a : Fin (M + 1), u a • osFormalShift a.1 ψ)
        (∑ b : Fin (M + 1), u b • osFormalShift b.1 ψ) r := by
    intro M r u
    rw [osFormalTransferInner_finsetSum_left]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [osFormalTransferInner_finsetSum_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [osFormalTransferInner_smul_left, osFormalTransferInner_smul_right,
      osFormalTransferInner_shift_left, osFormalTransferInner_shift_right,
      hcast (a.1 + b.1 + r), show a.1 + r + b.1 = a.1 + b.1 + r by omega]
    ring
  constructor
  · intro M u
    have hf := hform M 0 u
    simp only [Nat.add_zero] at hf
    rw [hf]
    exact osFormalTransferInner_self_nonneg hΓ _ 0
  · intro M u
    rw [hform M 1 u]
    exact osFormalTransferInner_self_nonneg hΓ _ 1

private theorem osFormalTransferInner_self_le_exp_of_channel_expDecay
    {ι : Type*} [Fintype ι]
    {Γ : ι → ι → ℕ → ℝ} (hΓ : IsJointMultiChannelOSGramFamily Γ)
    {γ : ℝ} (hγ_nn : 0 ≤ γ)
    (hdec : ∀ α γ_ch : ι, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n : ℕ,
      |Γ α γ_ch n| ≤ C₀ * Real.exp (-γ * (n : ℝ)))
    (ψ : OSFormalState ι) :
    IsContinuumOSCorrelator (fun n => (osFormalTransferInner Γ ψ ψ n).re) ∧
      Antitone (fun n => (osFormalTransferInner Γ ψ ψ n).re) ∧
      ∀ n : ℕ,
        0 ≤ (osFormalTransferInner Γ ψ ψ n).re ∧
          (osFormalTransferInner Γ ψ ψ n).re ≤
            (osFormalInner Γ ψ ψ).re * Real.exp (-γ * (n : ℝ)) := by
  choose Cmat hC_nn hC_bd using hdec
  set M_ψ : ℝ :=
    ∑ p ∈ ψ.support, ∑ q ∈ ψ.support,
      ‖ψ p‖ * ‖ψ q‖ * Cmat p.2 q.2 * Real.exp (-γ * ((p.1 + q.1 : ℕ) : ℝ))
  have hM_nn : 0 ≤ M_ψ :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
      mul_nonneg
        (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hC_nn p.2 q.2))
        (le_of_lt (Real.exp_pos _))
  have hG_bd : ∀ n : ℕ,
      (osFormalTransferInner Γ ψ ψ n).re ≤ M_ψ * Real.exp (-γ * (n : ℝ)) := by
    intro n
    have hle_norm : (osFormalTransferInner Γ ψ ψ n).re ≤ ‖osFormalTransferInner Γ ψ ψ n‖ :=
      Complex.re_le_norm _
    have hnorm_sum :
        ‖osFormalTransferInner Γ ψ ψ n‖ ≤ M_ψ * Real.exp (-γ * (n : ℝ)) := by
      unfold osFormalTransferInner
      dsimp only [Finsupp.sum]
      calc
        ‖∑ p ∈ ψ.support, ∑ q ∈ ψ.support,
            star (ψ p) * ψ q * (Γ p.2 q.2 (p.1 + q.1 + n) : ℂ)‖
            ≤ ∑ p ∈ ψ.support,
                ‖∑ q ∈ ψ.support, star (ψ p) * ψ q * (Γ p.2 q.2 (p.1 + q.1 + n) : ℂ)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ p ∈ ψ.support, ∑ q ∈ ψ.support,
              ‖star (ψ p) * ψ q * (Γ p.2 q.2 (p.1 + q.1 + n) : ℂ)‖ :=
              Finset.sum_le_sum fun p _ => norm_sum_le _ _
        _ ≤ ∑ p ∈ ψ.support, ∑ q ∈ ψ.support,
              (‖ψ p‖ * ‖ψ q‖ * Cmat p.2 q.2 * Real.exp (-γ * ((p.1 + q.1 : ℕ) : ℝ))) *
                Real.exp (-γ * (n : ℝ)) := by
              refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
              rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
              have hexp_split :
                  Real.exp (-γ * ((p.1 + q.1 + n : ℕ) : ℝ)) =
                    Real.exp (-γ * ((p.1 + q.1 : ℕ) : ℝ)) * Real.exp (-γ * (n : ℝ)) := by
                rw [← Real.exp_add]; congr 1; push_cast; ring
              calc
                ‖ψ p‖ * ‖ψ q‖ * |Γ p.2 q.2 (p.1 + q.1 + n)|
                    ≤ ‖ψ p‖ * ‖ψ q‖ *
                        (Cmat p.2 q.2 * Real.exp (-γ * ((p.1 + q.1 + n : ℕ) : ℝ))) :=
                      mul_le_mul_of_nonneg_left (hC_bd p.2 q.2 _)
                        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                _ = (‖ψ p‖ * ‖ψ q‖ * Cmat p.2 q.2 *
                      Real.exp (-γ * ((p.1 + q.1 : ℕ) : ℝ))) *
                        Real.exp (-γ * (n : ℝ)) := by rw [hexp_split]; ring
        _ = M_ψ * Real.exp (-γ * (n : ℝ)) := by
              dsimp only [M_ψ]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_mul]
    exact le_trans hle_norm hnorm_sum
  have hst := isStieltjesHankelPositiveCorrelator_osFormalTransferInner_self hΓ ψ
  have hbdd_above : ∃ B : ℝ, ∀ n : ℕ, (osFormalTransferInner Γ ψ ψ n).re ≤ B := by
    refine ⟨M_ψ, fun n => ?_⟩
    have hexp_le1 : Real.exp (-γ * (n : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have hn_nn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith)
    calc
      (osFormalTransferInner Γ ψ ψ n).re ≤ M_ψ * Real.exp (-γ * (n : ℝ)) := hG_bd n
      _ ≤ M_ψ * 1 := mul_le_mul_of_nonneg_left hexp_le1 hM_nn
      _ = M_ψ := mul_one _
  rcases hst.isContinuumOSCorrelator_of_bddAbove hbdd_above with ⟨hOS, hanti⟩
  refine ⟨hOS, hanti, fun n => ⟨(osFormalTransferInner_self_nonneg hΓ ψ n).2, ?_⟩⟩
  exact hOS.le_mul_exp_of_eventually_le (Filter.Eventually.of_forall hG_bd) n

/-- **OS Null-Space `ℂ`-Submodule `𝒩 = {ψ ∈ OSFormalState ι | ⟨ψ, ψ⟩ = 0}`**. -/
noncomputable def osNullSubmodule {ι : Type*} [Fintype ι]
    {Γ : ι → ι → ℕ → ℝ} (hΓ : IsJointMultiChannelOSGramFamily Γ) :
    Submodule ℂ (OSFormalState ι) where
  carrier := {ψ | (osFormalInner Γ ψ ψ).re = 0}
  zero_mem' := by
    change (osFormalTransferInner Γ 0 0 0).re = 0
    rw [osFormalTransferInner_zero_left]; rfl
  add_mem' {u v} hu hv := by
    have hu' : (osFormalInner Γ u u).re = 0 := hu
    have hv' : (osFormalInner Γ v v).re = 0 := hv
    change (osFormalTransferInner Γ (u + v) (u + v) 0).re = 0
    have huv0 : osFormalTransferInner Γ u v 0 = 0 := by
      have hcs := norm_osFormalTransferInner_sq_le hΓ u v 0
      change ‖osFormalTransferInner Γ u v 0‖ ^ 2 ≤
        (osFormalInner Γ u u).re * (osFormalInner Γ v v).re at hcs
      rw [hu', zero_mul] at hcs
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
    have hvu0 : osFormalTransferInner Γ v u 0 = 0 := by
      rw [← star_osFormalTransferInner hΓ u v 0, huv0, star_zero]
    rw [osFormalTransferInner_add_left, osFormalTransferInner_add_right,
      osFormalTransferInner_add_right, huv0, hvu0]
    change (osFormalInner Γ u u + 0 + (0 + osFormalInner Γ v v)).re = 0
    simp [Complex.add_re, hu', hv']
  smul_mem' z {u} hu := by
    have hu' : (osFormalInner Γ u u).re = 0 := hu
    change (osFormalTransferInner Γ (z • u) (z • u) 0).re = 0
    rw [osFormalTransferInner_smul_left, osFormalTransferInner_smul_right]
    have hzz : star z * (z * osFormalTransferInner Γ u u 0) =
        ((Complex.normSq z : ℝ) : ℂ) * osFormalTransferInner Γ u u 0 := by
      rw [← mul_assoc, Complex.star_def, mul_comm _ z, Complex.mul_conj]
    rw [hzz]
    have him : (osFormalInner Γ u u).im = 0 := (osFormalTransferInner_self_nonneg hΓ u 0).1
    change (((Complex.normSq z : ℝ) : ℂ) * osFormalInner Γ u u).re = 0
    simp [Complex.mul_re, him, hu']

/-- **Complexified OS Null-Space Quotient Pre-Hilbert Space `OSFormalState ι ⧸ 𝒩`**
(prior to metric completion to the full Hilbert space `ℋ_OS`). -/
abbrev OSQuotientSpace {ι : Type*} [Fintype ι]
    {Γ : ι → ι → ℕ → ℝ} (hΓ : IsJointMultiChannelOSGramFamily Γ) :=
  OSFormalState ι ⧸ osNullSubmodule hΓ

private theorem osFormalInner_congr_of_sub_null {ι : Type*} [Fintype ι]
    {Γ : ι → ι → ℕ → ℝ} (hΓ : IsJointMultiChannelOSGramFamily Γ)
    {u₁ u₂ v₁ v₂ : OSFormalState ι}
    (hu : u₁ - u₂ ∈ osNullSubmodule hΓ) (hv : v₁ - v₂ ∈ osNullSubmodule hΓ) :
    osFormalInner Γ u₁ v₁ = osFormalInner Γ u₂ v₂ := by
  have h1 : osFormalInner Γ (u₁ - u₂) v₁ = 0 := by
    have hcs := norm_osFormalTransferInner_sq_le hΓ (u₁ - u₂) v₁ 0
    have hu0 : (osFormalTransferInner Γ (u₁ - u₂) (u₁ - u₂) 0).re = 0 := hu
    rw [hu0, zero_mul] at hcs
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
  have h2 : osFormalInner Γ u₂ (v₁ - v₂) = 0 := by
    have hcs := norm_osFormalTransferInner_sq_le hΓ u₂ (v₁ - v₂) 0
    have hv0 : (osFormalTransferInner Γ (v₁ - v₂) (v₁ - v₂) 0).re = 0 := hv
    rw [hv0, mul_zero] at hcs
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _)))
  unfold osFormalInner at h1 h2 ⊢
  rw [osFormalTransferInner_sub_left] at h1
  rw [osFormalTransferInner_sub_right] at h2
  calc
    osFormalTransferInner Γ u₁ v₁ 0 = osFormalTransferInner Γ u₂ v₁ 0 := sub_eq_zero.mp h1
    _ = osFormalTransferInner Γ u₂ v₂ 0 := sub_eq_zero.mp h2

/-- **Well-Defined Complex Sesquilinear Inner Product on `OSQuotientSpace hΓ`**. -/
noncomputable def osQuotientInner {ι : Type*} [Fintype ι]
    {Γ : ι → ι → ℕ → ℝ} (hΓ : IsJointMultiChannelOSGramFamily Γ) :
    OSQuotientSpace hΓ → OSQuotientSpace hΓ → ℂ :=
  Quotient.lift₂ (osFormalInner Γ) fun u₁ v₁ u₂ v₂ hu hv => by
    have hu' : u₁ - u₂ ∈ osNullSubmodule hΓ :=
      (Submodule.Quotient.eq (osNullSubmodule hΓ)).mp (Quotient.sound hu)
    have hv' : v₁ - v₂ ∈ osNullSubmodule hΓ :=
      (Submodule.Quotient.eq (osNullSubmodule hΓ)).mp (Quotient.sound hv)
    exact osFormalInner_congr_of_sub_null hΓ hu' hv'

/-- **Squared Pre-Hilbert Norm `‖Ψ‖²_{ℋ_OS}` on `OSQuotientSpace hΓ`**. -/
noncomputable def osQuotientNormSq {ι : Type*} [Fintype ι]
    {Γ : ι → ι → ℕ → ℝ} (hΓ : IsJointMultiChannelOSGramFamily Γ)
    (Ψ : OSQuotientSpace hΓ) : ℝ :=
  (osQuotientInner hΓ Ψ Ψ).re

/-- **Strict Positive-Definiteness of `osQuotientNormSq` on `OSQuotientSpace hΓ`**:
Every zero-norm state in `OSQuotientSpace hΓ` is identically `0` (`osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0`). -/
theorem osQuotientNormSq_nonneg_and_eq_zero_iff {ι : Type*} [Fintype ι]
    {Γ : ι → ι → ℕ → ℝ} (hΓ : IsJointMultiChannelOSGramFamily Γ)
    (Ψ : OSQuotientSpace hΓ) :
    (osQuotientInner hΓ Ψ Ψ).im = 0 ∧
      0 ≤ osQuotientNormSq hΓ Ψ ∧
      (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0) := by
  refine Submodule.Quotient.induction_on (osNullSubmodule hΓ) Ψ fun ψ => ?_
  have hmk : osQuotientInner hΓ (Submodule.Quotient.mk ψ) (Submodule.Quotient.mk ψ) =
      osFormalInner Γ ψ ψ := rfl
  have hnn := osFormalTransferInner_self_nonneg hΓ ψ 0
  refine ⟨by rw [hmk]; exact hnn.1, by unfold osQuotientNormSq; rw [hmk]; exact hnn.2, ?_⟩
  unfold osQuotientNormSq
  rw [hmk, Submodule.Quotient.mk_eq_zero]
  rfl

/-- **Well-Defined Quotient OS Contraction Semigroup Operator `T^τ` on `OSQuotientSpace hΓ`**:
When `Γ` is channelwise bounded, `osFormalShift τ` preserves `osNullSubmodule hΓ` and descends to a
`ℂ`-linear operator on `OSQuotientSpace hΓ`. -/
noncomputable def osQuotientShift {ι : Type*} [Fintype ι]
    {Γ : ι → ι → ℕ → ℝ} (hΓ : IsJointMultiChannelOSGramFamily Γ)
    (hbd : ∀ α γ : ι, ∃ B : ℝ, ∀ n : ℕ, |Γ α γ n| ≤ B) (τ : ℕ) :
    OSQuotientSpace hΓ →ₗ[ℂ] OSQuotientSpace hΓ :=
  Submodule.mapQ (osNullSubmodule hΓ) (osNullSubmodule hΓ) (osFormalShift τ) (by
    intro u hu
    have hu' : (osFormalInner Γ u u).re = 0 := hu
    have hdec0 : ∀ α γ_ch : ι, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n : ℕ,
        |Γ α γ_ch n| ≤ C₀ * Real.exp (-0 * (n : ℝ)) := by
      intro α γ_ch
      rcases hbd α γ_ch with ⟨B, hB⟩
      refine ⟨max B 0, le_max_right B 0, fun n => ?_⟩
      simpa using le_trans (hB n) (le_max_left B 0)
    rcases osFormalTransferInner_self_le_exp_of_channel_expDecay hΓ le_rfl hdec0 u with
      ⟨_, _, hle⟩
    change (osFormalTransferInner Γ (osFormalShift τ u) (osFormalShift τ u) 0).re = 0
    rw [osFormalTransferInner_shift_left, osFormalTransferInner_shift_right,
      show τ + 0 + τ = 2 * τ by omega]
    have h1 := (hle (2 * τ)).1
    have h2 := (hle (2 * τ)).2
    rw [hu', zero_mul] at h2
    linarith)

/-- **Quotient Equivalence Class `[|Φ_α⟩] ∈ OSQuotientSpace hΓ` of Observable Channel `α : ι`**. -/
noncomputable def osChannelClass {ι : Type*} [Fintype ι]
    {Γ : ι → ι → ℕ → ℝ} (hΓ : IsJointMultiChannelOSGramFamily Γ) (α : ι) :
    OSQuotientSpace hΓ :=
  Submodule.Quotient.mk (Finsupp.single (0, α) 1)

/-- **Joint Multi-Channel Quotient Semigroup Consistency, Self-Adjointness, and Unit-Prefactor
Contraction on `OSQuotientSpace hΓ`**:
Whenever `Γ` satisfies `IsJointMultiChannelOSGramFamily Γ` and channelwise exponential bounds
`|Γ α γ n| ≤ C₀ * exp(-γ * n)` (`0 ≤ γ`), log-convex self-improvement upgrades every complex
multi-channel superposition `Ψ, Φ : OSQuotientSpace hΓ` to **exact unit-prefactor** contraction
`‖⟨Ψ, T^n Φ⟩‖ ≤ √(‖Ψ‖² ‖Φ‖²) exp(-γ n)` and `‖T^n Ψ‖² ≤ ‖Ψ‖² exp(-2 γ n)` on the single
quotient pre-Hilbert space `OSQuotientSpace hΓ`. -/
theorem osQuotientShift_semigroup_and_contraction {ι : Type*} [Fintype ι]
    {Γ : ι → ι → ℕ → ℝ} (hΓ : IsJointMultiChannelOSGramFamily Γ)
    (hbd : ∀ α γ_ch : ι, ∃ B : ℝ, ∀ n : ℕ, |Γ α γ_ch n| ≤ B)
    {γ : ℝ} (hγ_nn : 0 ≤ γ)
    (hdec : ∀ α γ_ch : ι, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n : ℕ,
      |Γ α γ_ch n| ≤ C₀ * Real.exp (-γ * (n : ℝ))) :
    (∀ Ψ : OSQuotientSpace hΓ, osQuotientShift hΓ hbd 0 Ψ = Ψ) ∧
    (∀ (τ₁ τ₂ : ℕ) (Ψ : OSQuotientSpace hΓ),
      osQuotientShift hΓ hbd τ₁ (osQuotientShift hΓ hbd τ₂ Ψ) =
        osQuotientShift hΓ hbd (τ₁ + τ₂) Ψ) ∧
    (∀ (τ : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
      osQuotientInner hΓ (osQuotientShift hΓ hbd τ Ψ) Φ =
        osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd τ Φ)) ∧
    (∀ (α γ_ch : ι) (n : ℕ),
      osQuotientInner hΓ (osChannelClass hΓ α)
        (osQuotientShift hΓ hbd n (osChannelClass hΓ γ_ch)) = (Γ α γ_ch n : ℂ)) ∧
    (∀ (n : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
      ‖osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd n Φ)‖ ≤
        Real.sqrt (osQuotientNormSq hΓ Ψ * osQuotientNormSq hΓ Φ) *
          Real.exp (-γ * (n : ℝ))) ∧
    (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
      osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
        osQuotientNormSq hΓ Ψ * Real.exp (-2 * γ * (n : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Ψ
    refine Submodule.Quotient.induction_on (osNullSubmodule hΓ) Ψ fun ψ => ?_
    change Submodule.Quotient.mk (osFormalShift 0 ψ) = Submodule.Quotient.mk ψ
    rw [osFormalShift_zero]
  · intro τ₁ τ₂ Ψ
    refine Submodule.Quotient.induction_on (osNullSubmodule hΓ) Ψ fun ψ => ?_
    change Submodule.Quotient.mk (osFormalShift τ₁ (osFormalShift τ₂ ψ)) =
      Submodule.Quotient.mk (osFormalShift (τ₁ + τ₂) ψ)
    rw [osFormalShift_comp]
  · intro τ Ψ Φ
    refine Submodule.Quotient.induction_on (osNullSubmodule hΓ) Ψ fun ψ => ?_
    refine Submodule.Quotient.induction_on (osNullSubmodule hΓ) Φ fun φ => ?_
    change osFormalTransferInner Γ (osFormalShift τ ψ) φ 0 =
      osFormalTransferInner Γ ψ (osFormalShift τ φ) 0
    rw [osFormalTransferInner_shift_left, osFormalTransferInner_shift_right,
      show τ + 0 = 0 + τ by omega]
  · intro α γ_ch n
    change osFormalTransferInner Γ (Finsupp.single (0, α) 1)
      (osFormalShift n (Finsupp.single (0, γ_ch) 1)) 0 = (Γ α γ_ch n : ℂ)
    rw [osFormalTransferInner_shift_right, Nat.zero_add]
    unfold osFormalTransferInner
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp
  · intro n Ψ Φ
    refine Submodule.Quotient.induction_on (osNullSubmodule hΓ) Ψ fun ψ => ?_
    refine Submodule.Quotient.induction_on (osNullSubmodule hΓ) Φ fun φ => ?_
    change ‖osFormalTransferInner Γ ψ (osFormalShift n φ) 0‖ ≤
      Real.sqrt ((osFormalInner Γ ψ ψ).re * (osFormalInner Γ φ φ).re) *
        Real.exp (-γ * (n : ℝ))
    rw [osFormalTransferInner_shift_right, Nat.zero_add]
    have hcs := norm_osFormalTransferInner_sq_le hΓ ψ φ n
    rcases osFormalTransferInner_self_le_exp_of_channel_expDecay hΓ hγ_nn hdec ψ with
      ⟨_, _, hψ_bd⟩
    rcases osFormalTransferInner_self_le_exp_of_channel_expDecay hΓ hγ_nn hdec φ with
      ⟨_, _, hφ_bd⟩
    have h0_nn : 0 ≤ (osFormalInner Γ ψ ψ).re * (osFormalInner Γ φ φ).re :=
      mul_nonneg (hψ_bd 0).1 (hφ_bd 0).1
    have hsq_le :
        ‖osFormalTransferInner Γ ψ φ n‖ ^ 2 ≤
          (Real.sqrt ((osFormalInner Γ ψ ψ).re * (osFormalInner Γ φ φ).re) *
            Real.exp (-γ * (n : ℝ))) ^ 2 := by
      calc
        ‖osFormalTransferInner Γ ψ φ n‖ ^ 2
            ≤ (osFormalTransferInner Γ ψ ψ n).re * (osFormalTransferInner Γ φ φ n).re := hcs
        _ ≤ ((osFormalInner Γ ψ ψ).re * Real.exp (-γ * (n : ℝ))) *
              ((osFormalInner Γ φ φ).re * Real.exp (-γ * (n : ℝ))) :=
              mul_le_mul (hψ_bd n).2 (hφ_bd n).2 (hφ_bd n).1
                (mul_nonneg (hψ_bd 0).1 (le_of_lt (Real.exp_pos _)))
        _ = ((osFormalInner Γ ψ ψ).re * (osFormalInner Γ φ φ).re) *
              (Real.exp (-γ * (n : ℝ))) ^ 2 := by ring
        _ = (Real.sqrt ((osFormalInner Γ ψ ψ).re * (osFormalInner Γ φ φ).re) *
              Real.exp (-γ * (n : ℝ))) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt h0_nn]
    have h := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (le_of_lt (Real.exp_pos _)))] at h
  · intro n Ψ
    refine Submodule.Quotient.induction_on (osNullSubmodule hΓ) Ψ fun ψ => ?_
    change (osFormalTransferInner Γ (osFormalShift n ψ) (osFormalShift n ψ) 0).re ≤
      (osFormalInner Γ ψ ψ).re * Real.exp (-2 * γ * (n : ℝ))
    rw [osFormalTransferInner_shift_left, osFormalTransferInner_shift_right,
      show n + 0 + n = 2 * n by omega]
    rcases osFormalTransferInner_self_le_exp_of_channel_expDecay hΓ hγ_nn hdec ψ with
      ⟨_, _, hψ_bd⟩
    have h2n := (hψ_bd (2 * n)).2
    have hexp_eq : Real.exp (-γ * ((2 * n : ℕ) : ℝ)) = Real.exp (-2 * γ * (n : ℝ)) := by
      congr 1; push_cast; ring
    rwa [hexp_eq] at h2n

/-- **Exact Channel Symmetry of `osCrossCorrelator` on Any 4D Periodic `SU(N)` Torus**. -/
theorem osCrossCorrelator_comm (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (F G : GaugeConfig N L → ℝ) (τ : ℕ) :
    osCrossCorrelator N L β F G τ = osCrossCorrelator N L β G F τ := by
  unfold osCrossCorrelator wilsonCovariance
  rw [wilsonExpectation_siteReflectConfig β F,
    wilsonExpectation_timeShiftConfig β (τ : ZMod (L 0)) G,
    wilsonExpectation_siteReflectConfig β G,
    wilsonExpectation_timeShiftConfig β (τ : ZMod (L 0)) F]
  set μF := wilsonExpectation N L β F
  set μG := wilsonExpectation N L β G
  let h : GaugeConfig N L → ℝ := fun U =>
    (F (siteReflectConfig U) - μF) * (G (timeShiftConfig (τ : ZMod (L 0)) U) - μG)
  change wilsonExpectation N L β h = _
  rw [← wilsonExpectation_timeShiftConfig β (-(τ : ZMod (L 0))) h,
    ← wilsonExpectation_siteReflectConfig β
      (fun U => h (timeShiftConfig (-(τ : ZMod (L 0))) U))]
  congr 1
  funext V
  dsimp only [h]
  have h1 :
      siteReflectConfig (timeShiftConfig (-(τ : ZMod (L 0))) (siteReflectConfig V)) =
        timeShiftConfig (τ : ZMod (L 0)) V := by
    rw [siteReflectConfig_timeShiftConfig, neg_neg, siteReflectConfig_involutive]
  have h2 :
      timeShiftConfig (τ : ZMod (L 0))
          (timeShiftConfig (-(τ : ZMod (L 0))) (siteReflectConfig V)) =
        siteReflectConfig V := by
    rw [timeShiftConfig_add, neg_add_cancel, timeShiftConfig_zero]
  rw [h1, h2, mul_comm]

/-- **All-Order Unshifted Joint Multi-Channel OS Block-Hankel Reflection Positivity on Finite 4D
`SU(N)` Tori**:
For any finite family `{F α}` (`α : ι`, `[Fintype ι]`) of positive-window observables drawn from
the **same** 4D `SU(N)` Wilson measure on an even-time torus `L` (`L 0 = 2 * M`), every sample
`τ : Fin (K + 1) → ℕ` with `∀ a α, τ a + r α ≤ M`, and every complex multi-channel vector
`c : Fin (K + 1) × ι → ℂ`, the joint block-Hankel form is real and non-negative. -/
theorem osCrossCorrelator_jointHankel_sampled_complex_nonneg {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (β : ℝ) {ι : Type*} [Fintype ι] {r : ι → ℕ}
    (F : ι → GaugeConfig N L → ℝ) (hF : ∀ α : ι, IsMultiTimePosWindowObservable (r α) (F α))
    {K : ℕ} (τ : Fin (K + 1) → ℕ) (hτ : ∀ (a : Fin (K + 1)) (α : ι), τ a + r α ≤ M)
    (c : Fin (K + 1) × ι → ℂ) :
    (∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
      star (c p) * c q *
        (osCrossCorrelator N L β (F p.2) (F q.2) (τ p.1 + τ q.1) : ℂ)).im = 0 ∧
    0 ≤ (∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
      star (c p) * c q *
        (osCrossCorrelator N L β (F p.2) (F q.2) (τ p.1 + τ q.1) : ℂ)).re := by
  let μ : ι → ℝ := fun α => wilsonExpectation N L β (F α)
  let Φ : GaugeConfig N L → ℂ := fun U =>
    ∑ p : Fin (K + 1) × ι, c p *
      ((F p.2 (timeShiftConfig (τ p.1 : ZMod (L 0)) U) - μ p.2 : ℝ) : ℂ)
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum _ fun p _ =>
      continuous_const.mul
        (Complex.continuous_ofReal.comp
          (((hF p.2).continuous.comp (continuous_timeShiftConfig _)).sub continuous_const))
  have hΦ_pos : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsClosedPosHalfLink M e → U₁ e = U₂ e) → Φ U₁ = Φ U₂ := by
    intro U₁ U₂ heq
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [(hF p.2).shifted_congr_closedPosHalf heven (hτ p.1 p.2) heq]
  have hRP := wilsonExpectationC_siteReflect_pos heven β hΦ_cont hΦ_pos
  have hexpand :
      wilsonExpectationC N L β (fun U => star (Φ (siteReflectConfig U)) * Φ U) =
        ∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
          star (c p) * c q *
            (osCrossCorrelator N L β (F p.2) (F q.2) (τ p.1 + τ q.1) : ℂ) := by
    have hpt :
        (fun U : GaugeConfig N L => star (Φ (siteReflectConfig U)) * Φ U) =
        fun U => ∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
          (star (c p) * c q) *
            (((F p.2 (timeShiftConfig (τ p.1 : ZMod (L 0)) (siteReflectConfig U)) - μ p.2) *
              (F q.2 (timeShiftConfig (τ q.1 : ZMod (L 0)) U) - μ q.2) : ℝ) : ℂ) := by
      funext U
      dsimp only [Φ]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, Complex.ofReal_mul]
      ring
    rw [hpt, wilsonExpectationC_finsetSum]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [wilsonExpectationC_finsetSum]
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [wilsonExpectationC_const_mul, wilsonExpectationC_ofReal]
        dsimp only [μ]
        rw [siteReflect_cross_shift_expectation β (F p.2) (F q.2) (τ p.1) (τ q.1)]
      · intro q _
        exact continuous_const.mul
          (Complex.continuous_ofReal.comp
            ((((hF p.2).continuous.comp (continuous_timeShiftConfig _)).comp
              continuous_siteReflectConfig).sub continuous_const |>.mul
              (((hF q.2).continuous.comp (continuous_timeShiftConfig _)).sub continuous_const)))
    · intro p _
      refine continuous_finsetSum _ fun q _ => ?_
      exact continuous_const.mul
        (Complex.continuous_ofReal.comp
          ((((hF p.2).continuous.comp (continuous_timeShiftConfig _)).comp
            continuous_siteReflectConfig).sub continuous_const |>.mul
            (((hF q.2).continuous.comp (continuous_timeShiftConfig _)).sub continuous_const)))
  rwa [hexpand] at hRP

/-- **All-Order Shifted Joint Multi-Channel OS Block-Hankel Reflection Positivity on Finite 4D
`SU(N)` Tori**:
For any finite family `{F α}` (`α : ι`, `[Fintype ι]`) of positive-window observables drawn from
the **same** 4D `SU(N)` Wilson measure (`L 0 = 2 * M`, `2 ≤ M`, `0 ≤ β`), every sample
`τ : Fin (K + 1) → ℕ` with `∀ a α, τ a + 1 + r α ≤ M`, and every `c : Fin (K + 1) × ι → ℂ`,
the shifted joint block-Hankel form is real and non-negative. -/
theorem osCrossCorrelator_jointShiftedHankel_sampled_complex_nonneg {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {ι : Type*} [Fintype ι] {r : ι → ℕ}
    (F : ι → GaugeConfig N L → ℝ) (hF : ∀ α : ι, IsMultiTimePosWindowObservable (r α) (F α))
    {K : ℕ} (τ : Fin (K + 1) → ℕ) (hτ : ∀ (a : Fin (K + 1)) (α : ι), τ a + 1 + r α ≤ M)
    (c : Fin (K + 1) × ι → ℂ) :
    (∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
      star (c p) * c q *
        (osCrossCorrelator N L β (F p.2) (F q.2) (τ p.1 + τ q.1 + 1) : ℂ)).im = 0 ∧
    0 ≤ (∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
      star (c p) * c q *
        (osCrossCorrelator N L β (F p.2) (F q.2) (τ p.1 + τ q.1 + 1) : ℂ)).re := by
  let μ : ι → ℝ := fun α => wilsonExpectation N L β (F α)
  let Φ : GaugeConfig N L → ℂ := fun U =>
    ∑ p : Fin (K + 1) × ι, c p *
      ((F p.2 (timeShiftConfig ((τ p.1 + 1 : ℕ) : ZMod (L 0)) U) - μ p.2 : ℝ) : ℂ)
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum _ fun p _ =>
      continuous_const.mul
        (Complex.continuous_ofReal.comp
          (((hF p.2).continuous.comp (continuous_timeShiftConfig _)).sub continuous_const))
  have hΦ_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L),
      Φ (gaugeTransform g U) = Φ U := by
    intro g U
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [timeShiftConfig_gaugeTransform, (hF p.2).gaugeInvariant]
  have hΦ_pos : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsLinkPosHalf M e → U₁ e = U₂ e) → Φ U₁ = Φ U₂ := by
    intro U₁ U₂ heq
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [(hF p.2).shifted_succ_congr_linkPosHalf heven (hτ p.1 p.2) heq]
  have hRP := wilsonExpectationC_linkReflect_pos heven hM2 hβ hΦ_cont hΦ_gauge hΦ_pos
  have hexpand :
      wilsonExpectationC N L β (fun U => star (Φ (linkReflectConfig U)) * Φ U) =
        ∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
          star (c p) * c q *
            (osCrossCorrelator N L β (F p.2) (F q.2) (τ p.1 + τ q.1 + 1) : ℂ) := by
    have hpt :
        (fun U : GaugeConfig N L => star (Φ (linkReflectConfig U)) * Φ U) =
        fun U => ∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
          (star (c p) * c q) *
            (((F p.2 (timeShiftConfig ((τ p.1 + 1 : ℕ) : ZMod (L 0)) (linkReflectConfig U)) -
                μ p.2) *
              (F q.2 (timeShiftConfig ((τ q.1 + 1 : ℕ) : ZMod (L 0)) U) - μ q.2) : ℝ) : ℂ) := by
      funext U
      dsimp only [Φ]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, Complex.ofReal_mul]
      ring
    rw [hpt, wilsonExpectationC_finsetSum]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [wilsonExpectationC_finsetSum]
      · refine Finset.sum_congr rfl fun q _ => ?_
        rw [wilsonExpectationC_const_mul, wilsonExpectationC_ofReal]
        dsimp only [μ]
        rw [linkReflect_cross_shift_expectation β (F p.2) (F q.2) (τ p.1) (τ q.1)]
      · intro q _
        exact continuous_const.mul
          (Complex.continuous_ofReal.comp
            ((((hF p.2).continuous.comp (continuous_timeShiftConfig _)).comp
              continuous_linkReflectConfig).sub continuous_const |>.mul
              (((hF q.2).continuous.comp (continuous_timeShiftConfig _)).sub continuous_const)))
    · intro p _
      refine continuous_finsetSum _ fun q _ => ?_
      exact continuous_const.mul
        (Complex.continuous_ofReal.comp
          ((((hF p.2).continuous.comp (continuous_timeShiftConfig _)).comp
            continuous_linkReflectConfig).sub continuous_const |>.mul
            (((hF q.2).continuous.comp (continuous_timeShiftConfig _)).sub continuous_const)))
  rwa [hexpand] at hRP


/-! ## Section 6: Finite-Torus OS Log-Convex Chord Inequality, OS-Norm-Bounded Multi-Channel Compactness vs. Contraction, and Non-Degenerate Continuum `OSQuotientSpace` -/

private theorem eq_zero_of_nonneg_of_sq_nonpos {x : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ 0) : x = 0 := by
  by_contra hne
  have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
  have hsq : 0 < x ^ 2 := by rw [sq]; exact mul_pos hp hp
  linarith

private theorem logConvex_chord_pow_le_of_pos (f : ℕ → ℝ) {K : ℕ}
    (hall_pos : ∀ t : ℕ, t ≤ K → 0 < f t)
    (hlc : ∀ t : ℕ, 1 ≤ t → t < K → (f t) ^ 2 ≤ f (t - 1) * f (t + 1))
    {τ : ℕ} (hτ_lt : τ < K) :
    (f τ) ^ K ≤ (f 0) ^ (K - τ) * (f K) ^ τ := by
  have hf0_pos : 0 < f 0 := hall_pos 0 (Nat.zero_le K)
  have hfK_pos : 0 < f K := hall_pos K le_rfl
  let g : ℕ → ℝ := fun t => Real.log (f t)
  let Δ : ℕ → ℝ := fun i => g (i + 1) - g i
  have hΔ_step : ∀ i : ℕ, i + 1 < K → Δ i ≤ Δ (i + 1) := by
    intro i hi
    have h1 := hlc (i + 1) (by omega) hi
    have h2 : i + 1 + 1 = i + 2 := by omega
    rw [Nat.add_sub_cancel, h2] at h1
    have hfi1 : 0 < f (i + 1) := hall_pos (i + 1) (by omega)
    have hfi0 : 0 < f i := hall_pos i (by omega)
    have hfi2 : 0 < f (i + 2) := hall_pos (i + 2) (by omega)
    have hlog := Real.log_le_log (sq_pos_of_pos hfi1) h1
    rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (ne_of_gt hfi0) (ne_of_gt hfi2)] at hlog
    dsimp only [Δ, g]
    rw [h2]
    linarith
  have hΔ_mono : ∀ i j : ℕ, i ≤ j → j < K → Δ i ≤ Δ j := by
    intro i j hij hjK
    induction j with
    | zero =>
        have hi0 : i = 0 := by omega
        subst hi0; exact le_rfl
    | succ j ih =>
        by_cases hij' : i ≤ j
        · exact le_trans (ih hij' (by omega)) (hΔ_step j hjK)
        · have heq : i = j + 1 := by omega
          subst heq; exact le_rfl
  have htele : ∀ n : ℕ, ∑ i ∈ Finset.range n, Δ i = g n - g 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [Δ]; ring
  have hsum_left : ∑ i ∈ Finset.range τ, Δ i = g τ - g 0 := htele τ
  have hsum_right : ∑ j ∈ Finset.Ico τ K, Δ j = g K - g τ := by
    have hsplit := Finset.sum_range_add_sum_Ico Δ (le_of_lt hτ_lt)
    rw [hsum_left, htele K] at hsplit
    linarith
  have hdbl :
      ∑ i ∈ Finset.range τ, ∑ j ∈ Finset.Ico τ K, Δ i ≤
        ∑ i ∈ Finset.range τ, ∑ j ∈ Finset.Ico τ K, Δ j := by
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    have hi_lt : i < τ := Finset.mem_range.mp hi
    have hj_mem := Finset.mem_Ico.mp hj
    exact hΔ_mono i j (by omega) hj_mem.2
  have hlhs_eq :
      (∑ i ∈ Finset.range τ, ∑ _j ∈ Finset.Ico τ K, Δ i) =
        ((K - τ : ℕ) : ℝ) * (g τ - g 0) := by
    simp_rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [← Finset.mul_sum, hsum_left]
  have hrhs_eq :
      (∑ _i ∈ Finset.range τ, ∑ j ∈ Finset.Ico τ K, Δ j) =
        (τ : ℝ) * (g K - g τ) := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← Finset.mul_sum, hsum_right]
  rw [hlhs_eq, hrhs_eq] at hdbl
  have hK_split : ((K - τ : ℕ) : ℝ) + (τ : ℝ) = (K : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (le_of_lt hτ_lt)
  have hg_ineq : (K : ℝ) * g τ ≤ ((K - τ : ℕ) : ℝ) * g 0 + (τ : ℝ) * g K := by
    have hrew : (K : ℝ) * g τ = (((K - τ : ℕ) : ℝ) + (τ : ℝ)) * g τ := by
      rw [hK_split]
    linarith
  have hexp := Real.exp_le_exp.mpr hg_ineq
  have hexp_lhs : Real.exp ((K : ℝ) * g τ) = (f τ) ^ K := by
    dsimp only [g]
    rw [Real.exp_nat_mul, Real.exp_log (hall_pos τ (le_of_lt hτ_lt))]
  have hexp_rhs :
      Real.exp (((K - τ : ℕ) : ℝ) * g 0 + (τ : ℝ) * g K) =
        (f 0) ^ (K - τ) * (f K) ^ τ := by
    dsimp only [g]
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log hf0_pos, Real.exp_log hfK_pos]
  rwa [hexp_lhs, hexp_rhs] at hexp

private theorem logConvex_chord_pow_le (f : ℕ → ℝ) {K : ℕ} (hK : 1 ≤ K)
    (hnn : ∀ t : ℕ, t ≤ K → 0 ≤ f t)
    (hlc : ∀ t : ℕ, 1 ≤ t → t < K → (f t) ^ 2 ≤ f (t - 1) * f (t + 1))
    {τ : ℕ} (hτ : τ ≤ K) :
    (f τ) ^ K ≤ (f 0) ^ (K - τ) * (f K) ^ τ := by
  by_cases hτ0 : τ = 0
  · subst hτ0; simp
  · by_cases hτK : τ = K
    · subst hτK; simp
    · have hτ1 : 1 ≤ τ := Nat.pos_of_ne_zero hτ0
      have hτ_lt : τ < K := lt_of_le_of_ne hτ hτK
      by_cases hex0 : ∃ t : ℕ, 1 ≤ t ∧ t < K ∧ f t ≤ 0
      · rcases hex0 with ⟨t, ht1, htK, hft_le⟩
        have hft0 : f t = 0 := le_antisymm hft_le (hnn t (le_of_lt htK))
        have hfwd : ∀ d : ℕ, t + d < K → f (t + d) = 0 := by
          intro d
          induction d with
          | zero => intro _; simpa using hft0
          | succ d ih =>
              intro htd
              rw [← Nat.add_assoc] at htd ⊢
              have h1 := hlc (t + d + 1) (by omega) htd
              rw [Nat.add_sub_cancel, ih (by omega), zero_mul] at h1
              exact eq_zero_of_nonneg_of_sq_nonpos (hnn (t + d + 1) (le_of_lt htd)) h1
        have hbwd : ∀ d : ℕ, 1 ≤ t - d → d ≤ t → f (t - d) = 0 := by
          intro d
          induction d with
          | zero => intro _ _; simpa using hft0
          | succ d ih =>
              intro h1_sub hd_le
              have hs_lt : t - (d + 1) < K := by omega
              have h1 := hlc (t - (d + 1)) h1_sub hs_lt
              have hidx : t - (d + 1) + 1 = t - d := by omega
              rw [hidx, ih (by omega) (by omega), mul_zero] at h1
              exact eq_zero_of_nonneg_of_sq_nonpos (hnn (t - (d + 1)) (le_of_lt hs_lt)) h1
        have hfτ0 : f τ = 0 := by
          by_cases hcmp : t ≤ τ
          · have h := hfwd (τ - t) (by omega)
            rwa [Nat.add_sub_of_le hcmp] at h
          · have h := hbwd (t - τ) (by omega) (by omega)
            rwa [Nat.sub_sub_self (by omega)] at h
        rw [hfτ0, zero_pow (by omega : K ≠ 0)]
        exact mul_nonneg (pow_nonneg (hnn 0 (Nat.zero_le K)) _) (pow_nonneg (hnn K le_rfl) _)
      · have hpos_int : ∀ t : ℕ, 1 ≤ t → t < K → 0 < f t := by
          intro t ht1 htK
          by_contra hnp
          exact hex0 ⟨t, ht1, htK, not_lt.mp hnp⟩
        have hf1_pos : 0 < f 1 := hpos_int 1 le_rfl (by omega)
        have hfKm1_pos : 0 < f (K - 1) := hpos_int (K - 1) (by omega) (by omega)
        have hf0_pos : 0 < f 0 := by
          have h1 := hlc 1 le_rfl (by omega)
          have hsq : 0 < (f 1) ^ 2 := sq_pos_of_pos hf1_pos
          by_contra h0
          have hf0_eq : f 0 = 0 := le_antisymm (not_lt.mp h0) (hnn 0 (Nat.zero_le K))
          rw [Nat.sub_self, hf0_eq, zero_mul] at h1
          linarith
        have hfK_pos : 0 < f K := by
          have h1 := hlc (K - 1) (by omega) (by omega)
          have hsq : 0 < (f (K - 1)) ^ 2 := sq_pos_of_pos hfKm1_pos
          rw [show K - 1 + 1 = K by omega] at h1
          by_contra h0
          have hfK_eq : f K = 0 := le_antisymm (not_lt.mp h0) (hnn K le_rfl)
          rw [hfK_eq, mul_zero] at h1
          linarith
        have hall_pos : ∀ t : ℕ, t ≤ K → 0 < f t := by
          intro t ht
          by_cases ht0 : t = 0
          · rwa [ht0]
          · by_cases htK : t = K
            · rwa [htK]
            · exact hpos_int t (Nat.pos_of_ne_zero ht0) (lt_of_le_of_ne ht htK)
        exact logConvex_chord_pow_le_of_pos f hall_pos hlc hτ_lt

/-- **Finite-Torus Multi-Time OS Log-Convex Chord Inequality**:
On any even-time 4D periodic torus `L 0 = 2 * M` (`2 ≤ M`, `0 ≤ β`), for any multi-time
positive-window observable `IsMultiTimePosWindowObservable r F`, any endpoint `1 ≤ K` with
`K + r ≤ M`, and any `τ ≤ K`,
`(osCorrelator N L β F τ) ^ K ≤ (osCorrelator N L β F 0) ^ (K - τ) * (osCorrelator N L β F K) ^ τ`. -/
theorem osCorrelator_pow_le_chord {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M r K : ℕ}
    (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β)
    {F : GaugeConfig N L → ℝ} (hF : IsMultiTimePosWindowObservable r F)
    (hK1 : 1 ≤ K) (hKM : K + r ≤ M) {τ : ℕ} (hτ : τ ≤ K) :
    (osCorrelator N L β F τ) ^ K ≤
      (osCorrelator N L β F 0) ^ (K - τ) * (osCorrelator N L β F K) ^ τ :=
  logConvex_chord_pow_le (osCorrelator N L β F) hK1
    (fun t ht => osCorrelator_nonneg heven hM2 hβ hF (by omega) (by omega))
    (fun t ht1 htK => osCorrelator_unit_logConvex heven hM2 hβ hF ht1 (by omega))
    hτ

/-- **All-Coupling Slab-Free OS-Norm Horizon Bound for Rescaled Multi-Time OS Correlators**:
Bounds `Z² osCorrelator N L β F τ` purely in terms of the OS Hilbert-norm bound
`Z² osCorrelator N L β F 0 ≤ B_os` and the sub-horizon exponent `(τ / (M - r)) ln(max 1 (Z² Var_β(F)))`
(valid at **all** `β ≥ 0` with **zero** slab contraction hypothesis, reconciling unit OS-norm
renormalization of positive-time-shifted states with `t = 0` UV variance divergence). -/
theorem osCorrelator_rescaled_le_of_osNormBound {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M r : ℕ}
    (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) {β Z B_os : ℝ} (hβ : 0 ≤ β)
    {F : GaugeConfig N L → ℝ} (hF : IsMultiTimePosWindowObservable r F)
    (hrM : r < M) (hos0 : Z ^ 2 * osCorrelator N L β F 0 ≤ B_os)
    {τ : ℕ} (hτ : τ ≤ M - r) :
    Z ^ 2 * osCorrelator N L β F τ ≤
      max B_os 1 *
        Real.exp
          (((τ : ℝ) / ((M - r : ℕ) : ℝ)) *
            Real.log (max 1 (Z ^ 2 * wilsonVariance N L β F))) := by
  set K : ℕ := M - r
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hKM : K + r ≤ M := by dsimp only [K]; omega
  set B₁ : ℝ := max B_os 1
  have hB₁_ge1 : 1 ≤ B₁ := le_max_right _ _
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le zero_lt_one hB₁_ge1
  set Mv : ℝ := max 1 (Z ^ 2 * wilsonVariance N L β F)
  have hMv_ge1 : 1 ≤ Mv := le_max_left _ _
  have hMv_pos : 0 < Mv := lt_of_lt_of_le zero_lt_one hMv_ge1
  have hFτ_nn : 0 ≤ osCorrelator N L β F τ :=
    osCorrelator_nonneg heven hM2 hβ hF (by omega) (by omega)
  have hF0_nn : 0 ≤ osCorrelator N L β F 0 :=
    osCorrelator_nonneg heven hM2 hβ hF (by omega) (by omega)
  have hFK_nn : 0 ≤ osCorrelator N L β F K :=
    osCorrelator_nonneg heven hM2 hβ hF (by omega) (by omega)
  have hFK_le_var : osCorrelator N L β F K ≤ wilsonVariance N L β F := by
    set μF := wilsonExpectation N L β F
    let Ft : GaugeConfig N L → ℝ := fun U => F (siteReflectConfig U) - μF
    let Gt : GaugeConfig N L → ℝ := fun U => F (timeShiftConfig (K : ZMod (L 0)) U) - μF
    have hFt_c : Continuous Ft :=
      (hF.continuous.comp continuous_siteReflectConfig).sub continuous_const
    have hGt_c : Continuous Gt :=
      (hF.continuous.comp (continuous_timeShiftConfig (K : ZMod (L 0)))).sub continuous_const
    have hcs := wilsonExpectation_mul_sq_le_l2 β hFt_c hGt_c
    have hcorr : osCorrelator N L β F K = wilsonExpectation N L β (fun U => Ft U * Gt U) := by
      unfold osCorrelator osCrossCorrelator wilsonCovariance
      rw [wilsonExpectation_siteReflectConfig β F, wilsonExpectation_timeShiftConfig β _ F]
    have hv1 : wilsonExpectation N L β (fun U => (Ft U) ^ 2) = wilsonVariance N L β F := by
      have h := wilsonVariance_siteReflectConfig β F
      unfold wilsonVariance at h
      rwa [wilsonExpectation_siteReflectConfig β F] at h
    have hv2 : wilsonExpectation N L β (fun U => (Gt U) ^ 2) = wilsonVariance N L β F := by
      have h := wilsonVariance_timeShiftConfig β (K : ZMod (L 0)) F
      unfold wilsonVariance at h
      rwa [wilsonExpectation_timeShiftConfig β _ F] at h
    rw [← hcorr, hv1, hv2, ← sq] at hcs
    have h := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq hFK_nn, Real.sqrt_sq (wilsonVariance_nonneg β F)] at h
  have hZFK_le : Z ^ 2 * osCorrelator N L β F K ≤ Mv :=
    le_trans (mul_le_mul_of_nonneg_left hFK_le_var (sq_nonneg Z)) (le_max_right _ _)
  have hZ0_le : Z ^ 2 * osCorrelator N L β F 0 ≤ B₁ := le_trans hos0 (le_max_left _ _)
  have hchord := osCorrelator_pow_le_chord heven hM2 hβ hF hK1 hKM hτ
  have hpow_le :
      (Z ^ 2 * osCorrelator N L β F τ) ^ K ≤
        (B₁ * Real.exp (((τ : ℝ) / (K : ℝ)) * Real.log Mv)) ^ K := by
    have hZpow : (Z ^ 2) ^ K = (Z ^ 2) ^ (K - τ) * (Z ^ 2) ^ τ := by
      rw [← pow_add, Nat.sub_add_cancel hτ]
    have hlhs :
        (Z ^ 2 * osCorrelator N L β F τ) ^ K ≤
          (Z ^ 2 * osCorrelator N L β F 0) ^ (K - τ) *
            (Z ^ 2 * osCorrelator N L β F K) ^ τ := by
      rw [mul_pow, mul_pow, mul_pow, hZpow]
      have h := mul_le_mul_of_nonneg_left hchord (pow_nonneg (sq_nonneg Z) K)
      rw [hZpow] at h
      linarith [show ((Z ^ 2) ^ (K - τ) * (Z ^ 2) ^ τ) *
          (osCorrelator N L β F 0 ^ (K - τ) * osCorrelator N L β F K ^ τ) =
        ((Z ^ 2) ^ (K - τ) * osCorrelator N L β F 0 ^ (K - τ)) *
          ((Z ^ 2) ^ τ * osCorrelator N L β F K ^ τ) by ring]
    have hB_pow : (Z ^ 2 * osCorrelator N L β F 0) ^ (K - τ) ≤ B₁ ^ K :=
      le_trans (pow_le_pow_left₀ (mul_nonneg (sq_nonneg Z) hF0_nn) hZ0_le _)
        (pow_le_pow_right₀ hB₁_ge1 (Nat.sub_le K τ))
    have hM_pow : (Z ^ 2 * osCorrelator N L β F K) ^ τ ≤ Mv ^ τ :=
      pow_le_pow_left₀ (mul_nonneg (sq_nonneg Z) hFK_nn) hZFK_le τ
    have hrhs_eq :
        (B₁ * Real.exp (((τ : ℝ) / (K : ℝ)) * Real.log Mv)) ^ K = B₁ ^ K * Mv ^ τ := by
      rw [mul_pow, ← Real.exp_nat_mul]
      have hKr_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (K : ℝ) * (((τ : ℝ) / (K : ℝ)) * Real.log Mv) = (τ : ℝ) * Real.log Mv := by
        field_simp [hKr_ne]
      rw [harg, Real.exp_nat_mul, Real.exp_log hMv_pos]
    rw [hrhs_eq]
    exact le_trans hlhs
      (mul_le_mul hB_pow hM_pow
        (pow_nonneg (mul_nonneg (sq_nonneg Z) hFK_nn) _) (pow_nonneg (le_of_lt hB₁_pos) _))
  exact le_of_pow_le_pow_left₀ (by omega : K ≠ 0)
    (mul_nonneg (le_of_lt hB₁_pos) (le_of_lt (Real.exp_pos _))) hpow_le

/-- **OS-Norm-Bounded Block-Transfer Exponential Decay via Finite-Torus Log-Convex Chord**:
Under `HasBlockTransferContraction N L M ℓ β q₀` (`1 ≤ ℓ`, `0 < q₀ < 1`), bounds
`Z² osCorrelator N L β F τ` at any `τ ≤ M - r` with **exact cancellation of `M - r` in the
exponential decay rate** `((-ln q₀) / ℓ) * τ` while damping `Z² Var_β(F) * (q₀⁻¹)^{S_R}` by the
sub-horizon power `τ / (M - r)`. -/
theorem osCorrelator_rescaled_le_of_osNormBound_and_blockTransfer {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ r S_R : ℕ}
    (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) (hℓ1 : 1 ≤ ℓ) (hSR : 1 ≤ S_R)
    {β q₀ Z B_os : ℝ} (hβ : 0 ≤ β) (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1)
    (hblk : HasBlockTransferContraction N L M ℓ β q₀)
    {F : GaugeConfig N L → ℝ} (hF : IsMultiTimePosWindowObservable r F)
    (hrM : r < M) (hs₀ : (r + ℓ - 1) / ℓ ≤ S_R - 1)
    (hos0 : Z ^ 2 * osCorrelator N L β F 0 ≤ B_os)
    {τ : ℕ} (hτ : τ ≤ M - r) :
    Z ^ 2 * osCorrelator N L β F τ ≤
      max B_os 1 *
        Real.exp
          (((τ : ℝ) / ((M - r : ℕ) : ℝ)) *
              Real.log (max 1 (Z ^ 2 * wilsonVariance N L β F) * (q₀⁻¹) ^ S_R) -
            ((-Real.log q₀) / (ℓ : ℝ)) * (τ : ℝ)) := by
  set K : ℕ := M - r
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hKM : K + r ≤ M := by dsimp only [K]; omega
  set B₁ : ℝ := max B_os 1
  have hB₁_ge1 : 1 ≤ B₁ := le_max_right _ _
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le zero_lt_one hB₁_ge1
  set Mv : ℝ := max 1 (Z ^ 2 * wilsonVariance N L β F)
  have hMv_pos : 0 < Mv := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hinv_ge1 : 1 ≤ (q₀⁻¹) ^ S_R :=
    one_le_pow₀ (one_le_inv₀ hq_pos |>.mpr (le_of_lt hq_lt1))
  have hinv_pos : 0 < (q₀⁻¹) ^ S_R := lt_of_lt_of_le zero_lt_one hinv_ge1
  have hF0_nn : 0 ≤ osCorrelator N L β F 0 :=
    osCorrelator_nonneg heven hM2 hβ hF (by omega) (by omega)
  have hFK_nn : 0 ≤ osCorrelator N L β F K :=
    osCorrelator_nonneg heven hM2 hβ hF (by omega) (by omega)
  have hbd_K :
      osCorrelator N L β F K ≤
        wilsonVariance N L β F *
          ((q₀⁻¹) ^ S_R * Real.exp (-((-Real.log q₀) / (ℓ : ℝ)) * (K : ℝ))) := by
    have hraw := abs_osCrossCorrelator_le_of_blockTransferContraction
      heven hℓ1 (le_of_lt hq_pos) hblk hF hF hK1 hKM
    have h1 : osCorrelator N L β F K ≤ |osCrossCorrelator N L β F F K| := le_abs_self _
    have hsqrt_var :
        Real.sqrt (wilsonVariance N L β F * wilsonVariance N L β F) =
          wilsonVariance N L β F := by
      rw [← sq, Real.sqrt_sq (wilsonVariance_nonneg β F)]
    rw [hsqrt_var] at hraw
    set E : ℕ := K / ℓ - (r + ℓ - 1) / ℓ
    have hqE :
        q₀ ^ E ≤
          (q₀⁻¹) ^ S_R * Real.exp (-((-Real.log q₀) / (ℓ : ℝ)) * (K : ℝ)) := by
      have hdiv_le_ESR : K / ℓ + 1 ≤ E + S_R := by dsimp only [E]; omega
      have hlt_mul : K < (K / ℓ + 1) * ℓ := by
        have hdm := Nat.div_add_mod K ℓ
        have hml := Nat.mod_lt K (by omega : 0 < ℓ)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (K / ℓ)]
        omega
      have hK_le : (K : ℝ) ≤ ((E + S_R : ℕ) : ℝ) * (ℓ : ℝ) := by
        exact_mod_cast le_trans (le_of_lt hlt_mul) (Nat.mul_le_mul_right ℓ hdiv_le_ESR)
      have hℓr_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ1
      have hlog_neg : Real.log q₀ < 0 := Real.log_neg hq_pos hq_lt1
      have hexp_ge :
          q₀ ^ (E + S_R) ≤ Real.exp (-((-Real.log q₀) / (ℓ : ℝ)) * (K : ℝ)) := by
        have hq_exp : q₀ ^ (E + S_R) = Real.exp (((E + S_R : ℕ) : ℝ) * Real.log q₀) := by
          rw [Real.exp_nat_mul, Real.exp_log hq_pos]
        rw [hq_exp]
        apply Real.exp_le_exp.mpr
        have hdiv : (K : ℝ) / (ℓ : ℝ) ≤ ((E + S_R : ℕ) : ℝ) := (div_le_iff₀ hℓr_pos).mpr hK_le
        have hmul := mul_le_mul_of_nonpos_right hdiv (le_of_lt hlog_neg)
        linarith [show -((-Real.log q₀) / (ℓ : ℝ)) * (K : ℝ) =
          ((K : ℝ) / (ℓ : ℝ)) * Real.log q₀ by ring]
      have hsplit : q₀ ^ E = (q₀⁻¹) ^ S_R * q₀ ^ (E + S_R) := by
        rw [pow_add, inv_pow]
        field_simp [ne_of_gt (pow_pos hq_pos S_R)]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left hexp_ge (le_of_lt hinv_pos)
    exact le_trans h1
      (le_trans hraw (mul_le_mul_of_nonneg_left hqE (wilsonVariance_nonneg β F)))
  have hZFK_le :
      Z ^ 2 * osCorrelator N L β F K ≤
        (Mv * (q₀⁻¹) ^ S_R) * Real.exp (-((-Real.log q₀) / (ℓ : ℝ)) * (K : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hbd_K (sq_nonneg Z)
    have h2 : Z ^ 2 * wilsonVariance N L β F ≤ Mv := le_max_right _ _
    calc
      Z ^ 2 * osCorrelator N L β F K
          ≤ (Z ^ 2 * wilsonVariance N L β F) *
              ((q₀⁻¹) ^ S_R * Real.exp (-((-Real.log q₀) / (ℓ : ℝ)) * (K : ℝ))) := by
            linarith
      _ ≤ Mv * ((q₀⁻¹) ^ S_R * Real.exp (-((-Real.log q₀) / (ℓ : ℝ)) * (K : ℝ))) :=
          mul_le_mul_of_nonneg_right h2
            (mul_nonneg (le_of_lt hinv_pos) (le_of_lt (Real.exp_pos _)))
      _ = (Mv * (q₀⁻¹) ^ S_R) * Real.exp (-((-Real.log q₀) / (ℓ : ℝ)) * (K : ℝ)) := by ring
  have hZ0_le : Z ^ 2 * osCorrelator N L β F 0 ≤ B₁ := le_trans hos0 (le_max_left _ _)
  have hchord := osCorrelator_pow_le_chord heven hM2 hβ hF hK1 hKM hτ
  have hpow_le :
      (Z ^ 2 * osCorrelator N L β F τ) ^ K ≤
        (B₁ *
          Real.exp
            (((τ : ℝ) / (K : ℝ)) * Real.log (Mv * (q₀⁻¹) ^ S_R) -
              ((-Real.log q₀) / (ℓ : ℝ)) * (τ : ℝ))) ^ K := by
    have hZpow : (Z ^ 2) ^ K = (Z ^ 2) ^ (K - τ) * (Z ^ 2) ^ τ := by
      rw [← pow_add, Nat.sub_add_cancel hτ]
    have hlhs :
        (Z ^ 2 * osCorrelator N L β F τ) ^ K ≤
          (Z ^ 2 * osCorrelator N L β F 0) ^ (K - τ) *
            (Z ^ 2 * osCorrelator N L β F K) ^ τ := by
      rw [mul_pow, mul_pow, mul_pow, hZpow]
      have h := mul_le_mul_of_nonneg_left hchord (pow_nonneg (sq_nonneg Z) K)
      rw [hZpow] at h
      linarith [show ((Z ^ 2) ^ (K - τ) * (Z ^ 2) ^ τ) *
          (osCorrelator N L β F 0 ^ (K - τ) * osCorrelator N L β F K ^ τ) =
        ((Z ^ 2) ^ (K - τ) * osCorrelator N L β F 0 ^ (K - τ)) *
          ((Z ^ 2) ^ τ * osCorrelator N L β F K ^ τ) by ring]
    have hB_pow : (Z ^ 2 * osCorrelator N L β F 0) ^ (K - τ) ≤ B₁ ^ K :=
      le_trans (pow_le_pow_left₀ (mul_nonneg (sq_nonneg Z) hF0_nn) hZ0_le _)
        (pow_le_pow_right₀ hB₁_ge1 (Nat.sub_le K τ))
    have hM_pow :
        (Z ^ 2 * osCorrelator N L β F K) ^ τ ≤
          ((Mv * (q₀⁻¹) ^ S_R) * Real.exp (-((-Real.log q₀) / (ℓ : ℝ)) * (K : ℝ))) ^ τ :=
      pow_le_pow_left₀ (mul_nonneg (sq_nonneg Z) hFK_nn) hZFK_le τ
    have hrhs_eq :
        (B₁ *
          Real.exp
            (((τ : ℝ) / (K : ℝ)) * Real.log (Mv * (q₀⁻¹) ^ S_R) -
              ((-Real.log q₀) / (ℓ : ℝ)) * (τ : ℝ))) ^ K =
          B₁ ^ K *
            ((Mv * (q₀⁻¹) ^ S_R) * Real.exp (-((-Real.log q₀) / (ℓ : ℝ)) * (K : ℝ))) ^ τ := by
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      have hKr_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg :
          (K : ℝ) *
              (((τ : ℝ) / (K : ℝ)) * Real.log (Mv * (q₀⁻¹) ^ S_R) -
                ((-Real.log q₀) / (ℓ : ℝ)) * (τ : ℝ)) =
            (τ : ℝ) * Real.log (Mv * (q₀⁻¹) ^ S_R) +
              (τ : ℝ) * (-((-Real.log q₀) / (ℓ : ℝ)) * (K : ℝ)) := by
        field_simp [hKr_ne]; ring
      rw [harg, Real.exp_add, Real.exp_nat_mul,
        Real.exp_log (mul_pos hMv_pos hinv_pos)]
    rw [hrhs_eq]
    exact le_trans hlhs
      (mul_le_mul hB_pow hM_pow
        (pow_nonneg (mul_nonneg (sq_nonneg Z) hFK_nn) _) (pow_nonneg (le_of_lt hB₁_pos) _))
  exact le_of_pow_le_pow_left₀ (by omega : K ≠ 0)
    (mul_nonneg (le_of_lt hB₁_pos) (le_of_lt (Real.exp_pos _))) hpow_le

/-- Every diagonal channel `Γ α α` of a joint multi-channel OS Gram family satisfies full all-order
Stieltjes double-Hankel reflection positivity (`IsStieltjesHankelPositiveCorrelator (Γ α α)`). -/
theorem IsJointMultiChannelOSGramFamily.stieltjes_diag
    {ι : Type*} [Fintype ι] {Γ : ι → ι → ℕ → ℝ}
    (hΓ : IsJointMultiChannelOSGramFamily Γ) (α : ι) :
    IsStieltjesHankelPositiveCorrelator (Γ α α) := by
  classical
  constructor
  · intro K c
    let ce : Fin (K + 1) × ι → ℂ := fun p => if p.2 = α then c p.1 else 0
    have h := hΓ.hankel_pos K ce
    have hsum :
        (∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
          star (ce p) * ce q * (Γ p.2 q.2 (p.1.1 + q.1.1) : ℂ)) =
        ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          star (c i) * c j * (Γ α α (i.1 + j.1) : ℂ) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single α
        (fun β _ hβ => Finset.sum_eq_zero fun q _ => by simp [ce, hβ])
        (fun h => absurd (Finset.mem_univ α) h)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single α
        (fun γ _ hγ => by simp [ce, hγ])
        (fun h => absurd (Finset.mem_univ α) h)]
      simp [ce]
    rwa [hsum] at h
  · intro K c
    let ce : Fin (K + 1) × ι → ℂ := fun p => if p.2 = α then c p.1 else 0
    have h := hΓ.shifted_hankel_pos K ce
    have hsum :
        (∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
          star (ce p) * ce q * (Γ p.2 q.2 (p.1.1 + q.1.1 + 1) : ℂ)) =
        ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          star (c i) * c j * (Γ α α (i.1 + j.1 + 1) : ℂ) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single α
        (fun β _ hβ => Finset.sum_eq_zero fun q _ => by simp [ce, hβ])
        (fun h => absurd (Finset.mem_univ α) h)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single α
        (fun γ _ hγ => by simp [ce, hγ])
        (fun h => absurd (Finset.mem_univ α) h)]
      simp [ce]
    rwa [hsum] at h

/-- **Stage 1 — All-Coupling OS-Norm-Bounded Multi-Channel Subsequential Compactness and
Complexified Quotient Semigroup Construction (Zero Slab Contraction Hypothesis)**:
Separates continuum multi-channel OS compactness from weak-coupling contraction rates: replacing
the Euclidean `L²(μ_β)` variance bound `(Z_k α)² Var_β(F_k α) ≤ V_max` by an **OS Hilbert-norm
bound** `(Z_k α)² osCorrelator(F_k α, 0) ≤ B_os` together with sub-horizon UV variance control
`(m_k / M_k) ln(max 1 ((Z_k α)² Var_β(F_k α))) → 0` (which reconciles unit OS-norm renormalization
of positive-time-shifted states with `t = 0` UV contact divergence), extracts a single common
subsequence `φ` and a joint continuum OS Gram family `Γ` on `OSQuotientSpace hΓ` with strict
positive-definiteness and non-expansive self-adjoint semigroup `osQuotientShift`. -/
theorem exists_subseq_continuum_jointMultiChannel_osQuotient_of_osNormBound
    {N : ℕ} (hN : 1 ≤ N) {Λ_L δ : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ)
    {ι : Type*} [Fintype ι]
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (rseq : ℕ → ι → ℕ)
    (hR_phys : ∃ R_phys : ℝ, 0 ≤ R_phys ∧ ∀ᶠ k in atTop,
      ∀ α : ι, (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_phys)
    (Fseq : ∀ k, ι → GaugeConfig N (Lseq k) → ℝ)
    (hF : ∀ (k : ℕ) (α : ι), IsMultiTimePosWindowObservable (rseq k α) (Fseq k α))
    (Zseq : ℕ → ι → ℝ)
    (hos_bd : ∃ B_os : ℝ, 0 ≤ B_os ∧ ∀ᶠ k in atTop,
      ∀ α : ι, (Zseq k α) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) 0 ≤ B_os)
    (huv_os : ∀ α : ι,
      Tendsto
        (fun k =>
          ((mseq k : ℝ) *
            Real.log (max 1 ((Zseq k α) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α)))) /
            (Mseq k : ℝ))
        atTop (nhds 0)) :
    ∃ (φ : ℕ → ℕ) (Γ : ι → ι → ℕ → ℝ)
      (hΓ : IsJointMultiChannelOSGramFamily Γ)
      (hbd : ∀ α γ : ι, ∃ B : ℝ, ∀ n : ℕ, |Γ α γ n| ≤ B),
      StrictMono φ ∧
      (∀ (α γ : ι) (n : ℕ),
        Tendsto
          (fun j =>
            (Zseq (φ j) α * Zseq (φ j) γ) *
              osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
                (Fseq (φ j) α) (Fseq (φ j) γ) (n * mseq (φ j)))
          atTop (nhds (Γ α γ n))) ∧
      (∀ α : ι,
        IsStieltjesHankelPositiveCorrelator (Γ α α) ∧
          IsContinuumOSCorrelator (Γ α α) ∧
          Antitone (Γ α α)) ∧
      (∀ Ψ : OSQuotientSpace hΓ,
        0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
      (∀ Ψ : OSQuotientSpace hΓ, osQuotientShift hΓ hbd 0 Ψ = Ψ) ∧
      (∀ (τ₁ τ₂ : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientShift hΓ hbd τ₁ (osQuotientShift hΓ hbd τ₂ Ψ) =
          osQuotientShift hΓ hbd (τ₁ + τ₂) Ψ) ∧
      (∀ (τ : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
        osQuotientInner hΓ (osQuotientShift hΓ hbd τ Ψ) Φ =
          osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd τ Φ)) ∧
      (∀ (α γ : ι) (n : ℕ),
        osQuotientInner hΓ (osChannelClass hΓ α)
          (osQuotientShift hΓ hbd n (osChannelClass hΓ γ)) = (Γ α γ n : ℂ)) ∧
      (∀ (n : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
        ‖osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd n Φ)‖ ≤
          Real.sqrt (osQuotientNormSq hΓ Ψ * osQuotientNormSq hΓ Φ)) ∧
      (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
          osQuotientNormSq hΓ Ψ) ∧
      (∀ (α γ : ι) (n : ℕ),
        |Γ α γ n| ≤ Real.sqrt (Γ α α 0 * Γ γ γ 0)) := by
  rcases hos_bd with ⟨B_os, hBos_nn, hos_ev⟩
  rcases hR_phys with ⟨R_phys, hR_nn, hR_ev⟩
  set B₁ : ℝ := max B_os 1
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB₁_nn : 0 ≤ B₁ := le_of_lt hB₁_pos
  have ha0 : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN hΛ).comp hβ_top
  have hM2_ev : ∀ᶠ k in atTop, 2 ≤ Mseq k := by
    filter_upwards [(hphys_vol 0).eventually_ge_atTop 4,
      ha0.eventually (gt_mem_nhds zero_lt_one)] with k hk0 hka1
    have hle : (4 : ℝ) ≤ (Lseq k 0 : ℝ) * 1 :=
      le_trans hk0 (mul_le_mul_of_nonneg_left (le_of_lt hka1) (Nat.cast_nonneg _))
    have hL4 : 4 ≤ Lseq k 0 := by exact_mod_cast (show (4 : ℝ) ≤ (Lseq k 0 : ℝ) by linarith)
    have he := heven k
    omega
  have hr_half_ev : ∀ᶠ k in atTop, ∀ α : ι, 2 * rseq k α + 2 ≤ Mseq k := by
    filter_upwards [hR_ev,
      (hphys_vol 0).eventually_ge_atTop (4 * (R_phys + 1)),
      ha0.eventually (gt_mem_nhds zero_lt_one),
      hβ_top.eventually_gt_atTop 0] with k hkR hk0 hka1 hβk α
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hL0 : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
        2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
      rw [heven k]; push_cast; ring
    have hprod_lt :
        ((2 * rseq k α + 2 : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤
          (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
      have hrew : ((2 * rseq k α + 2 : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
          2 * ((rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) +
            2 * twoLoopLatticeSpacing N Λ_L (βseq k) := by push_cast; ring
      have hRa := hkR α
      linarith
    exact_mod_cast le_of_mul_le_mul_right hprod_lt ha_pos
  have hhor_ev : ∀ B : ℕ, ∀ᶠ k in atTop, ∀ α : ι, B * mseq k + rseq k α ≤ Mseq k := by
    intro B
    filter_upwards [hmesh.eventually (gt_mem_nhds (by linarith [hδ] : δ < 2 * δ)),
      hR_ev,
      (hphys_vol 0).eventually_ge_atTop (2 * ((B : ℝ) * (2 * δ) + R_phys + 1)),
      hβ_top.eventually_gt_atTop 0] with k hkm hkR hk0 hβk α
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hL0 : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
        2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
      rw [heven k]; push_cast; ring
    have hprod_lt :
        ((B * mseq k + rseq k α : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) <
          (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
      have hrew : ((B * mseq k + rseq k α : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
          (B : ℝ) * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) +
            (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by push_cast; ring
      have hBm : (B : ℝ) * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) ≤
          (B : ℝ) * (2 * δ) :=
        mul_le_mul_of_nonneg_left (le_of_lt hkm) (Nat.cast_nonneg B)
      have hRa := hkR α
      linarith
    exact le_of_lt (Nat.cast_lt.mp (lt_of_mul_lt_mul_right hprod_lt (le_of_lt ha_pos)))
  let raw : ℕ → (ι × ι × ℕ → ℝ) := fun k p =>
    (Zseq k p.1 * Zseq k p.2.1) *
      osCrossCorrelator N (Lseq k) (βseq k) (Fseq k p.1) (Fseq k p.2.1) (p.2.2 * mseq k)
  -- Pointwise eventual bound `|raw k (α, γ, n)| ≤ 2 * B₁` for every fixed `(α, γ, n)`
  have hdiag_ub : ∀ (α : ι) (n : ℕ),
      ∃ u : ℕ → ℝ, Tendsto u atTop (nhds B₁) ∧
        ∀ᶠ k in atTop,
          0 ≤ (Zseq k α) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) (n * mseq k) ∧
            (Zseq k α) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) (n * mseq k) ≤ u k := by
    intro α n
    let qv : ℕ → ℝ := fun k =>
      ((mseq k : ℝ) *
        Real.log (max 1 ((Zseq k α) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α)))) /
        (Mseq k : ℝ)
    let u : ℕ → ℝ := fun k => B₁ * Real.exp ((2 * (n : ℝ)) * qv k)
    have hu_lim : Tendsto u atTop (nhds B₁) := by
      have h1 : Tendsto (fun k => (2 * (n : ℝ)) * qv k) atTop (nhds 0) := by
        simpa only [mul_zero] using (huv_os α).const_mul (2 * (n : ℝ))
      have h2 := (Real.continuous_exp.continuousAt.tendsto.comp h1).const_mul B₁
      simpa only [u, Function.comp_def, Real.exp_zero, mul_one] using h2
    refine ⟨u, hu_lim, ?_⟩
    filter_upwards [hos_ev, hM2_ev, hr_half_ev, hhor_ev n, hβ_top.eventually_gt_atTop 0]
      with k hosk hM2k hr2k hhorn hβk
    have hr_lt_M : rseq k α < Mseq k := by have := hr2k α; omega
    have hτ_le : n * mseq k ≤ Mseq k - rseq k α := by have := hhorn α; omega
    have hF_nn : 0 ≤ osCorrelator N (Lseq k) (βseq k) (Fseq k α) (n * mseq k) :=
      osCorrelator_nonneg (heven k) hM2k (le_of_lt hβk) (hF k α)
        (le_of_lt hr_lt_M) (by omega)
    refine ⟨mul_nonneg (sq_nonneg _) hF_nn, ?_⟩
    have hbd := osCorrelator_rescaled_le_of_osNormBound (heven k) hM2k (le_of_lt hβk)
      (hF k α) hr_lt_M (hosk α) hτ_le
    refine le_trans hbd (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB₁_nn)
    have hlog_nn :
        0 ≤ Real.log (max 1 ((Zseq k α) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α))) :=
      Real.log_nonneg (le_max_left _ _)
    have hM_pos : (0 : ℝ) < (Mseq k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub_ge : (Mseq k : ℝ) / 2 ≤ ((Mseq k - rseq k α : ℕ) : ℝ) := by
      have hnat : Mseq k ≤ 2 * (Mseq k - rseq k α) := by have := hr2k α; omega
      have hreal : (Mseq k : ℝ) ≤ 2 * ((Mseq k - rseq k α : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hdiv_le :
        (((n * mseq k : ℕ) : ℝ) / ((Mseq k - rseq k α : ℕ) : ℝ)) ≤
          (((n * mseq k : ℕ) : ℝ) / ((Mseq k : ℝ) / 2)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (half_pos hM_pos) hsub_ge
    have hmul := mul_le_mul_of_nonneg_right hdiv_le hlog_nn
    have hrew :
        (((n * mseq k : ℕ) : ℝ) / ((Mseq k : ℝ) / 2)) *
            Real.log (max 1 ((Zseq k α) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α))) =
          (2 * (n : ℝ)) * qv k := by
      dsimp only [qv]
      push_cast
      field_simp [ne_of_gt hM_pos]
    linarith
  have hraw_pt_ub : ∀ (α γ : ι) (n : ℕ),
      ∃ w : ℕ → ℝ, Tendsto w atTop (nhds B₁) ∧
        ∀ᶠ k in atTop, |raw k (α, γ, n)| ≤ w k := by
    intro α γ n
    rcases hdiag_ub α n with ⟨uα, huα_lim, huα_ev⟩
    rcases hdiag_ub γ n with ⟨uγ, huγ_lim, huγ_ev⟩
    let w : ℕ → ℝ := fun k => Real.sqrt (uα k * uγ k)
    have hw_lim : Tendsto w atTop (nhds B₁) := by
      have h1 := (Real.continuous_sqrt.continuousAt.tendsto).comp (huα_lim.mul huγ_lim)
      simpa only [w, Function.comp_def, ← sq, Real.sqrt_sq hB₁_nn] using h1
    refine ⟨w, hw_lim, ?_⟩
    filter_upwards [huα_ev, huγ_ev, hM2_ev, hhor_ev n, hr_half_ev,
      hβ_top.eventually_gt_atTop 0] with k ⟨hα_nn, hα_le⟩ ⟨hγ_nn, hγ_le⟩ hM2k hhorn hr2k hβk
    have hτ_cs : (n * mseq k + 1) / 2 + max (rseq k α) (rseq k γ) ≤ Mseq k := by
      have h1 := hhorn α
      have h2 := hhorn γ
      have h3 := hr2k α
      have h4 := hr2k γ
      rcases max_choice (rseq k α) (rseq k γ) with hmax | hmax <;> rw [hmax] <;> omega
    have hcs := osCrossCorrelator_sq_le_mul (heven k) hM2k (le_of_lt hβk)
      (hF k α) (hF k γ) hτ_cs
    have hsq :
        (raw k (α, γ, n)) ^ 2 ≤ uα k * uγ k := by
      dsimp only [raw]
      calc
        ((Zseq k α * Zseq k γ) *
            osCrossCorrelator N (Lseq k) (βseq k) (Fseq k α) (Fseq k γ) (n * mseq k)) ^ 2
            = ((Zseq k α) ^ 2 * (Zseq k γ) ^ 2) *
                (osCrossCorrelator N (Lseq k) (βseq k) (Fseq k α) (Fseq k γ) (n * mseq k)) ^ 2 := by
              ring
        _ ≤ ((Zseq k α) ^ 2 * (Zseq k γ) ^ 2) *
              (osCorrelator N (Lseq k) (βseq k) (Fseq k α) (n * mseq k) *
                osCorrelator N (Lseq k) (βseq k) (Fseq k γ) (n * mseq k)) :=
            mul_le_mul_of_nonneg_left hcs (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = ((Zseq k α) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) (n * mseq k)) *
              ((Zseq k γ) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k γ) (n * mseq k)) := by
            ring
        _ ≤ uα k * uγ k := mul_le_mul hα_le hγ_le hγ_nn (le_trans hα_nn hα_le)
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs] at h
  let clampSeq : ℕ → (ι × ι × ℕ → ℝ) := fun k p => max (-(2 * B₁)) (min (2 * B₁) (raw k p))
  let Kset : Set (ι × ι × ℕ → ℝ) := Set.univ.pi fun _ => Set.Icc (-(2 * B₁)) (2 * B₁)
  have hK_compact : IsCompact Kset := isCompact_univ_pi fun _ => isCompact_Icc
  have hclamp_mem : ∀ k : ℕ, clampSeq k ∈ Kset := by
    intro k p _
    dsimp only [clampSeq]
    exact ⟨le_max_left (-(2 * B₁)) _, max_le (by linarith) (min_le_left (2 * B₁) _)⟩
  obtain ⟨Γ_prod, _, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hclamp_mem
  let Γ : ι → ι → ℕ → ℝ := fun α γ n => Γ_prod (α, γ, n)
  have hclamp_pt : ∀ (α γ : ι) (n : ℕ),
      Tendsto (fun j => clampSeq (φ j) (α, γ, n)) atTop (nhds (Γ α γ n)) :=
    fun α γ n => tendsto_pi_nhds.mp hφ_lim (α, γ, n)
  have hlim : ∀ (α γ : ι) (n : ℕ),
      Tendsto (fun j => raw (φ j) (α, γ, n)) atTop (nhds (Γ α γ n)) := by
    intro α γ n
    rcases hraw_pt_ub α γ n with ⟨w, hw_lim, hw_ev⟩
    have hev2 : ∀ᶠ k in atTop, |raw k (α, γ, n)| ≤ 2 * B₁ := by
      filter_upwards [hw_ev, hw_lim.eventually (gt_mem_nhds (by linarith : B₁ < 2 * B₁))]
        with k hk hwk
      exact le_trans hk (le_of_lt hwk)
    refine (hclamp_pt α γ n).congr' ?_
    filter_upwards [hφ_mono.tendsto_atTop.eventually hev2] with j hj
    have hbd_j := abs_le.mp hj
    dsimp only [clampSeq]
    rw [min_eq_right hbd_j.2, max_eq_right hbd_j.1]
  have hΓ_le_B₁ : ∀ (α γ : ι) (n : ℕ), |Γ α γ n| ≤ B₁ := by
    intro α γ n
    rcases hraw_pt_ub α γ n with ⟨w, hw_lim, hw_ev⟩
    exact le_of_tendsto_of_tendsto
      (continuous_abs.continuousAt.tendsto.comp (hlim α γ n))
      (hw_lim.comp hφ_mono.tendsto_atTop)
      (hφ_mono.tendsto_atTop.eventually hw_ev)
  have hΓ : IsJointMultiChannelOSGramFamily Γ := by
    refine ⟨?_, ?_, ?_⟩
    · intro α γ n
      refine tendsto_nhds_unique (hlim α γ n) ((hlim γ α n).congr fun j => ?_)
      dsimp only [raw]
      rw [mul_comm (Zseq _ α), osCrossCorrelator_comm]
    · intro K c
      have hsum_lim :
          Tendsto
            (fun j => ∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
              star (c p) * c q * (raw (φ j) (p.2, q.2, p.1.1 + q.1.1) : ℂ))
            atTop
            (nhds (∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
              star (c p) * c q * (Γ p.2 q.2 (p.1.1 + q.1.1) : ℂ))) :=
        tendsto_finsetSum _ fun p _ =>
          tendsto_finsetSum _ fun q _ =>
            tendsto_const_nhds.mul
              (Complex.continuous_ofReal.continuousAt.tendsto.comp (hlim p.2 q.2 (p.1.1 + q.1.1)))
      have hev_pos : ∀ᶠ j in atTop,
          (∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
            star (c p) * c q * (raw (φ j) (p.2, q.2, p.1.1 + q.1.1) : ℂ)).im = 0 ∧
          0 ≤ (∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
            star (c p) * c q * (raw (φ j) (p.2, q.2, p.1.1 + q.1.1) : ℂ)).re := by
        filter_upwards [hφ_mono.tendsto_atTop.eventually (hhor_ev K)] with j hj
        let cZ : Fin (K + 1) × ι → ℂ := fun p => (Zseq (φ j) p.2 : ℂ) * c p
        let τs : Fin (K + 1) → ℕ := fun a => a.1 * mseq (φ j)
        have hτs : ∀ (a : Fin (K + 1)) (α : ι), τs a + rseq (φ j) α ≤ Mseq (φ j) := by
          intro a α
          have ha_le : a.1 * mseq (φ j) ≤ K * mseq (φ j) :=
            Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp a.2)
          exact le_trans (Nat.add_le_add_right ha_le _) (hj α)
        have hRP := osCrossCorrelator_jointHankel_sampled_complex_nonneg
          (heven (φ j)) (βseq (φ j)) (Fseq (φ j)) (hF (φ j)) τs hτs cZ
        have heq_sum :
            (∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
              star (cZ p) * cZ q *
                (osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
                  (Fseq (φ j) p.2) (Fseq (φ j) q.2) (τs p.1 + τs q.1) : ℂ)) =
            ∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
              star (c p) * c q * (raw (φ j) (p.2, q.2, p.1.1 + q.1.1) : ℂ) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          dsimp only [cZ, τs, raw]
          have hZ_star : star (Zseq (φ j) p.2 : ℂ) = (Zseq (φ j) p.2 : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal]
          rw [star_mul', hZ_star, ← Nat.add_mul, Complex.ofReal_mul, Complex.ofReal_mul]
          ring
        rwa [heq_sum] at hRP
      have him_lim := Complex.continuous_im.continuousAt.tendsto.comp hsum_lim
      have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hsum_lim
      exact ⟨tendsto_nhds_unique him_lim
          (tendsto_const_nhds.congr' (hev_pos.mono fun _ h => h.1.symm)),
        ge_of_tendsto hre_lim (hev_pos.mono fun _ h => h.2)⟩
    · intro K c
      have hsum_lim :
          Tendsto
            (fun j => ∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
              star (c p) * c q * (raw (φ j) (p.2, q.2, p.1.1 + q.1.1 + 1) : ℂ))
            atTop
            (nhds (∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
              star (c p) * c q * (Γ p.2 q.2 (p.1.1 + q.1.1 + 1) : ℂ))) :=
        tendsto_finsetSum _ fun p _ =>
          tendsto_finsetSum _ fun q _ =>
            tendsto_const_nhds.mul
              (Complex.continuous_ofReal.continuousAt.tendsto.comp
                (hlim p.2 q.2 (p.1.1 + q.1.1 + 1)))
      have hev_pos : ∀ᶠ j in atTop,
          (∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
            star (c p) * c q * (raw (φ j) (p.2, q.2, p.1.1 + q.1.1 + 1) : ℂ)).im = 0 ∧
          0 ≤ (∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
            star (c p) * c q * (raw (φ j) (p.2, q.2, p.1.1 + q.1.1 + 1) : ℂ)).re := by
        filter_upwards [hφ_mono.tendsto_atTop.eventually (hhor_ev (K + 1)),
          hφ_mono.tendsto_atTop.eventually hM2_ev,
          hφ_mono.tendsto_atTop.eventually (hβ_top.eventually_gt_atTop 0)]
          with j hj hkM2 hβk
        let cZ : Fin (K + 1) × ι → ℂ := fun p => (Zseq (φ j) p.2 : ℂ) * c p
        rcases Nat.even_or_odd' (mseq (φ j)) with ⟨h, hm_ev | hm_odd⟩
        · let τs : Fin (K + 1) → ℕ := fun a => a.1 * mseq (φ j) + h
          have hτs : ∀ (a : Fin (K + 1)) (α : ι), τs a + rseq (φ j) α ≤ Mseq (φ j) := by
            intro a α
            have ha_le : a.1 * mseq (φ j) + h ≤ (K + 1) * mseq (φ j) := by
              have h1 : a.1 ≤ K := Nat.lt_succ_iff.mp a.2
              have h2 : a.1 * mseq (φ j) ≤ K * mseq (φ j) := Nat.mul_le_mul_right _ h1
              rw [Nat.add_mul, Nat.one_mul]; omega
            exact le_trans (Nat.add_le_add_right ha_le _) (hj α)
          have hRP := osCrossCorrelator_jointHankel_sampled_complex_nonneg
            (heven (φ j)) (βseq (φ j)) (Fseq (φ j)) (hF (φ j)) τs hτs cZ
          have heq_sum :
              (∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
                star (cZ p) * cZ q *
                  (osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
                    (Fseq (φ j) p.2) (Fseq (φ j) q.2) (τs p.1 + τs q.1) : ℂ)) =
              ∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
                star (c p) * c q * (raw (φ j) (p.2, q.2, p.1.1 + q.1.1 + 1) : ℂ) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            dsimp only [cZ, τs, raw]
            have hZ_star : star (Zseq (φ j) p.2 : ℂ) = (Zseq (φ j) p.2 : ℂ) := by
              rw [Complex.star_def, Complex.conj_ofReal]
            have htime : p.1.1 * mseq (φ j) + h + (q.1.1 * mseq (φ j) + h) =
                (p.1.1 + q.1.1 + 1) * mseq (φ j) := by
              rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
            rw [star_mul', hZ_star, htime, Complex.ofReal_mul, Complex.ofReal_mul]
            ring
          rwa [heq_sum] at hRP
        · let τs : Fin (K + 1) → ℕ := fun a => a.1 * mseq (φ j) + h
          have hτs : ∀ (a : Fin (K + 1)) (α : ι), τs a + 1 + rseq (φ j) α ≤ Mseq (φ j) := by
            intro a α
            have ha_le : a.1 * mseq (φ j) + h + 1 ≤ (K + 1) * mseq (φ j) := by
              have h1 : a.1 ≤ K := Nat.lt_succ_iff.mp a.2
              have h2 : a.1 * mseq (φ j) ≤ K * mseq (φ j) := Nat.mul_le_mul_right _ h1
              rw [Nat.add_mul, Nat.one_mul]; omega
            exact le_trans (Nat.add_le_add_right ha_le _) (hj α)
          have hRP := osCrossCorrelator_jointShiftedHankel_sampled_complex_nonneg
            (heven (φ j)) hkM2 (le_of_lt hβk) (Fseq (φ j)) (hF (φ j)) τs hτs cZ
          have heq_sum :
              (∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
                star (cZ p) * cZ q *
                  (osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
                    (Fseq (φ j) p.2) (Fseq (φ j) q.2) (τs p.1 + τs q.1 + 1) : ℂ)) =
              ∑ p : Fin (K + 1) × ι, ∑ q : Fin (K + 1) × ι,
                star (c p) * c q * (raw (φ j) (p.2, q.2, p.1.1 + q.1.1 + 1) : ℂ) := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            dsimp only [cZ, τs, raw]
            have hZ_star : star (Zseq (φ j) p.2 : ℂ) = (Zseq (φ j) p.2 : ℂ) := by
              rw [Complex.star_def, Complex.conj_ofReal]
            have htime : p.1.1 * mseq (φ j) + h + (q.1.1 * mseq (φ j) + h) + 1 =
                (p.1.1 + q.1.1 + 1) * mseq (φ j) := by
              rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
            rw [star_mul', hZ_star, htime, Complex.ofReal_mul, Complex.ofReal_mul]
            ring
          rwa [heq_sum] at hRP
      have him_lim := Complex.continuous_im.continuousAt.tendsto.comp hsum_lim
      have hre_lim := Complex.continuous_re.continuousAt.tendsto.comp hsum_lim
      exact ⟨tendsto_nhds_unique him_lim
          (tendsto_const_nhds.congr' (hev_pos.mono fun _ h => h.1.symm)),
        ge_of_tendsto hre_lim (hev_pos.mono fun _ h => h.2)⟩
  have hbd : ∀ α γ : ι, ∃ B : ℝ, ∀ n : ℕ, |Γ α γ n| ≤ B :=
    fun α γ => ⟨B₁, fun n => hΓ_le_B₁ α γ n⟩
  have hdec0 : ∀ α γ : ι, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n : ℕ,
      |Γ α γ n| ≤ C₀ * Real.exp (-(0 : ℝ) * (n : ℝ)) := by
    intro α γ
    refine ⟨B₁, hB₁_nn, fun n => ?_⟩
    simpa using hΓ_le_B₁ α γ n
  rcases osQuotientShift_semigroup_and_contraction hΓ hbd (le_refl (0 : ℝ)) hdec0 with
    ⟨hT0, hTcomp, hTsa, hTch, hTcs, hTnorm⟩
  have hdiag_props : ∀ α : ι,
      IsStieltjesHankelPositiveCorrelator (Γ α α) ∧
        IsContinuumOSCorrelator (Γ α α) ∧
        Antitone (Γ α α) := by
    intro α
    have hst := hΓ.stieltjes_diag α
    rcases hst.isContinuumOSCorrelator_of_bddAbove ⟨B₁, fun n => le_trans (le_abs_self _) (hΓ_le_B₁ α α n)⟩
      with ⟨hOS, hanti⟩
    exact ⟨hst, hOS, hanti⟩
  refine ⟨φ, Γ, hΓ, hbd, hφ_mono, hlim, hdiag_props,
    fun Ψ => ⟨(osQuotientNormSq_nonneg_and_eq_zero_iff hΓ Ψ).2.1,
      (osQuotientNormSq_nonneg_and_eq_zero_iff hΓ Ψ).2.2⟩,
    hT0, hTcomp, hTsa, hTch,
    fun n Ψ Φ => by simpa using hTcs n Ψ Φ,
    fun n Ψ => by simpa using hTnorm n Ψ,
    fun α γ n => ?_⟩
  have hcs_ch := hTcs n (osChannelClass hΓ α) (osChannelClass hΓ γ)
  rw [hTch α γ n, Complex.norm_real, Real.norm_eq_abs] at hcs_ch
  have hnorm_eq : ∀ β : ι, osQuotientNormSq hΓ (osChannelClass hΓ β) = Γ β β 0 := by
    intro β
    unfold osQuotientNormSq
    have h := hTch β β 0
    rw [hT0] at h
    rw [h, Complex.ofReal_re]
  rw [hnorm_eq α, hnorm_eq γ] at hcs_ch
  simpa using hcs_ch

/-- **Stage 2 — OS-Norm-Bounded Multi-Channel Continuum Semigroup Contraction on `OSQuotientSpace`
under 4D Macroscopic-Spacetime Slab Covariance Decay**:
Combines Stage 1's all-coupling OS-norm-bounded multi-channel compactness with `hmacro_4d_slab`
(`0 < q₀ < 1` at physical slab thickness `d_blk > 0`) via
`osCorrelator_rescaled_le_of_osNormBound_and_blockTransfer` to prove universal unit-prefactor
exponential contraction at physical rate `(-ln q₀) / d_blk > 0` across all `Ψ, Φ ∈ OSQuotientSpace hΓ`,
with **no** uniform Euclidean `L²(μ_β)` variance bound required. -/
theorem exists_subseq_continuum_jointMultiChannel_osQuotient_contraction_of_osNormBound
    {N : ℕ} (hN : 1 ≤ N) {Λ_L δ d_blk q₀ : ℝ}
    (hΛ : 0 < Λ_L) (hδ : 0 < δ) (hd : 0 < d_blk)
    (hq_pos : 0 < q₀) (hq_lt1 : q₀ < 1)
    {ι : Type*} [Fintype ι]
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (Mseq : ℕ → ℕ) (heven : ∀ k, Lseq k 0 = 2 * Mseq k)
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (hphys_vol : ∀ μ : Fin 4,
      Tendsto (fun k => (Lseq k μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) atTop atTop)
    (mseq : ℕ → ℕ)
    (hmesh : Tendsto (fun k => (mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
      atTop (nhds δ))
    (hmacro_4d_slab : ∃ D_phys D_time : ℝ, 0 < D_phys ∧ 0 < D_time ∧ ∀ᶠ k in atTop,
      ∀ (L' : Fin 4 → ℕ) [∀ μ, NeZero (L' μ)] (M' : ℕ),
        L' 0 = 2 * M' →
        D_time ≤ (M' : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) →
        (∀ i : Fin 3, D_phys ≤ (L' i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) →
        HasCenteredGaugeInvariantSlabCovarianceDecay N L' M'
          (Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))) (βseq k) q₀)
    (rseq : ℕ → ι → ℕ)
    (hR_phys : ∃ R_phys : ℝ, 0 ≤ R_phys ∧ ∀ᶠ k in atTop,
      ∀ α : ι, (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_phys)
    (Fseq : ∀ k, ι → GaugeConfig N (Lseq k) → ℝ)
    (hF : ∀ (k : ℕ) (α : ι), IsMultiTimePosWindowObservable (rseq k α) (Fseq k α))
    (Zseq : ℕ → ι → ℝ)
    (hos_bd : ∃ B_os : ℝ, 0 ≤ B_os ∧ ∀ᶠ k in atTop,
      ∀ α : ι, (Zseq k α) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) 0 ≤ B_os)
    (huv_os : ∀ α : ι,
      Tendsto
        (fun k =>
          ((mseq k : ℝ) *
            Real.log (max 1 ((Zseq k α) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α)))) /
            (Mseq k : ℝ))
        atTop (nhds 0)) :
    ∃ (φ : ℕ → ℕ) (Γ : ι → ι → ℕ → ℝ)
      (hΓ : IsJointMultiChannelOSGramFamily Γ)
      (hbd : ∀ α γ : ι, ∃ B : ℝ, ∀ n : ℕ, |Γ α γ n| ≤ B),
      StrictMono φ ∧
      0 < (-Real.log q₀) / d_blk ∧
      (∀ (α γ : ι) (n : ℕ),
        Tendsto
          (fun j =>
            (Zseq (φ j) α * Zseq (φ j) γ) *
              osCrossCorrelator N (Lseq (φ j)) (βseq (φ j))
                (Fseq (φ j) α) (Fseq (φ j) γ) (n * mseq (φ j)))
          atTop (nhds (Γ α γ n))) ∧
      (∀ α : ι,
        IsStieltjesHankelPositiveCorrelator (Γ α α) ∧
          IsContinuumOSCorrelator (Γ α α) ∧
          Antitone (Γ α α)) ∧
      (∀ Ψ : OSQuotientSpace hΓ,
        0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
      (∀ Ψ : OSQuotientSpace hΓ, osQuotientShift hΓ hbd 0 Ψ = Ψ) ∧
      (∀ (τ₁ τ₂ : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientShift hΓ hbd τ₁ (osQuotientShift hΓ hbd τ₂ Ψ) =
          osQuotientShift hΓ hbd (τ₁ + τ₂) Ψ) ∧
      (∀ (τ : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
        osQuotientInner hΓ (osQuotientShift hΓ hbd τ Ψ) Φ =
          osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd τ Φ)) ∧
      (∀ (α γ : ι) (n : ℕ),
        osQuotientInner hΓ (osChannelClass hΓ α)
          (osQuotientShift hΓ hbd n (osChannelClass hΓ γ)) = (Γ α γ n : ℂ)) ∧
      (∀ (n : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
        ‖osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd n Φ)‖ ≤
          Real.sqrt (osQuotientNormSq hΓ Ψ * osQuotientNormSq hΓ Φ) *
            Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) ∧
      (∀ (n : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd n Ψ) ≤
          osQuotientNormSq hΓ Ψ *
            Real.exp (-2 * ((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) ∧
      (∀ (α γ : ι) (n : ℕ),
        |Γ α γ n| ≤
          Real.sqrt (Γ α α 0 * Γ γ γ 0) *
            Real.exp (-((-Real.log q₀) / d_blk) * ((n : ℝ) * δ))) := by
  -- Invoke Stage 1 directly for compactness and joint multi-channel OS Gram quotient structure
  rcases exists_subseq_continuum_jointMultiChannel_osQuotient_of_osNormBound
    hN hΛ hδ Lseq Mseq heven βseq hβ_top hphys_vol mseq hmesh rseq hR_phys Fseq hF Zseq
    hos_bd huv_os with
    ⟨φ, Γ, hΓ, hbd, hφ_mono, hlim, hdiag_props, hq_pd, _, _, _, _, _, _, hΓ_cs0⟩
  rcases hos_bd with ⟨B_os, hBos_nn, hos_ev⟩
  rcases hR_phys with ⟨R_phys, _, hR_ev⟩
  rcases hmacro_4d_slab with ⟨D_phys, D_time, _, _, hmacro_ev⟩
  let ℓseq : ℕ → ℕ := fun k => Nat.ceil (d_blk / twoLoopLatticeSpacing N Λ_L (βseq k))
  rcases tendsto_ceil_div_twoLoopLatticeSpacing_mul hN hΛ hd βseq hβ_top with ⟨hℓ2_ev, hℓ_phys⟩
  set m_phys : ℝ := (-Real.log q₀) / d_blk
  have hm_pos : 0 < m_phys := div_pos (neg_pos.mpr (Real.log_neg hq_pos hq_lt1)) hd
  set B₁ : ℝ := max B_os 1
  have hB₁_nn : 0 ≤ B₁ := le_trans zero_le_one (le_max_right _ _)
  have ha0 : Tendsto (fun k => twoLoopLatticeSpacing N Λ_L (βseq k)) atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN hΛ).comp hβ_top
  have hM2_ev : ∀ᶠ k in atTop, 2 ≤ Mseq k := by
    filter_upwards [(hphys_vol 0).eventually_ge_atTop 4,
      ha0.eventually (gt_mem_nhds zero_lt_one)] with k hk0 hka1
    have hle : (4 : ℝ) ≤ (Lseq k 0 : ℝ) * 1 :=
      le_trans hk0 (mul_le_mul_of_nonneg_left (le_of_lt hka1) (Nat.cast_nonneg _))
    have hL4 : 4 ≤ Lseq k 0 := by exact_mod_cast (show (4 : ℝ) ≤ (Lseq k 0 : ℝ) by linarith)
    have he := heven k; omega
  have hr_half_ev : ∀ᶠ k in atTop, ∀ α : ι, 2 * rseq k α + 2 ≤ Mseq k := by
    filter_upwards [hR_ev,
      (hphys_vol 0).eventually_ge_atTop (4 * (R_phys + 1)),
      ha0.eventually (gt_mem_nhds zero_lt_one),
      hβ_top.eventually_gt_atTop 0] with k hkR hk0 hka1 hβk α
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hL0 : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
        2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
      rw [heven k]; push_cast; ring
    have hprod_lt :
        ((2 * rseq k α + 2 : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤
          (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
      have hrew : ((2 * rseq k α + 2 : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
          2 * ((rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) +
            2 * twoLoopLatticeSpacing N Λ_L (βseq k) := by push_cast; ring
      have hRa := hkR α; linarith
    exact_mod_cast le_of_mul_le_mul_right hprod_lt ha_pos
  have hhor_ev : ∀ B : ℕ, ∀ᶠ k in atTop, ∀ α : ι, B * mseq k + rseq k α ≤ Mseq k := by
    intro B
    filter_upwards [hmesh.eventually (gt_mem_nhds (by linarith : δ < δ + 1)),
      hR_ev,
      (hphys_vol 0).eventually_ge_atTop (2 * ((B : ℝ) * (δ + 1) + R_phys + 1)),
      hβ_top.eventually_gt_atTop 0] with k hkm hkR hk0 hβk α
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hL0 : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
        2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
      rw [heven k]; push_cast; ring
    have hprod_lt :
        ((B * mseq k + rseq k α : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) <
          (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
      have hrew : ((B * mseq k + rseq k α : ℕ) : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
          (B : ℝ) * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) +
            (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by push_cast; ring
      have hBm : (B : ℝ) * ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) ≤
          (B : ℝ) * (δ + 1) :=
        mul_le_mul_of_nonneg_left (le_of_lt hkm) (Nat.cast_nonneg B)
      have hRa := hkR α; linarith
    exact le_of_lt (Nat.cast_lt.mp (lt_of_mul_lt_mul_right hprod_lt (le_of_lt ha_pos)))
  have hDt_ev : ∀ᶠ k in atTop,
      D_time ≤ (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
    filter_upwards [(hphys_vol 0).eventually_ge_atTop (2 * D_time)] with k hk0
    have hL0 : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
        2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
      rw [heven k]; push_cast; ring
    linarith
  have hDp_ev : ∀ᶠ k in atTop,
      ∀ i : Fin 3, D_phys ≤ (Lseq k i.succ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) := by
    have h1 := (hphys_vol 1).eventually_ge_atTop D_phys
    have h2 := (hphys_vol 2).eventually_ge_atTop D_phys
    have h3 := (hphys_vol 3).eventually_ge_atTop D_phys
    filter_upwards [h1, h2, h3] with k hk1 hk2 hk3 i
    fin_cases i
    · exact hk1
    · exact hk2
    · exact hk3
  have hblk_ev : ∀ᶠ k in atTop,
      HasBlockTransferContraction N (Lseq k) (Mseq k) (ℓseq k) (βseq k) q₀ := by
    filter_upwards [hmacro_ev, hDt_ev, hDp_ev, hℓ2_ev] with k hk_m hk_Dt hk_Dp hk_ℓ2
    exact (hasBlockTransferContraction_iff_centeredGaugeInvariantSlabCovariance
      (heven k) hk_ℓ2 (βseq k) q₀).mpr (hk_m (Lseq k) (Mseq k) (heven k) hk_Dt hk_Dp)
  let S_R : ℕ := Nat.ceil (R_phys / (d_blk / 2)) + 2
  have hSR1 : 1 ≤ S_R := by dsimp only [S_R]; omega
  have hs₀_ev : ∀ᶠ k in atTop, ∀ α : ι, (rseq k α + ℓseq k - 1) / ℓseq k ≤ S_R - 1 := by
    filter_upwards [hR_ev,
      hℓ_phys.eventually (lt_mem_nhds (by linarith : d_blk / 2 < d_blk)),
      hβ_top.eventually_gt_atTop 0, hℓ2_ev] with k hkR hkℓ hβk hkℓ2 α
    have hkℓ2' : 2 ≤ ℓseq k := hkℓ2
    have ha_pos : 0 < twoLoopLatticeSpacing N Λ_L (βseq k) :=
      twoLoopLatticeSpacing_pos hN hΛ hβk
    have hceil_le : R_phys ≤ (Nat.ceil (R_phys / (d_blk / 2)) : ℝ) * (d_blk / 2) :=
      (div_le_iff₀ (half_pos hd)).mp (Nat.le_ceil _)
    have hr_le : (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤
        ((Nat.ceil (R_phys / (d_blk / 2)) : ℕ) : ℝ) *
          ((ℓseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
      calc
        (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤ R_phys := hkR α
        _ ≤ (Nat.ceil (R_phys / (d_blk / 2)) : ℝ) * (d_blk / 2) := hceil_le
        _ ≤ (Nat.ceil (R_phys / (d_blk / 2)) : ℝ) *
              ((ℓseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) :=
            mul_le_mul_of_nonneg_left (le_of_lt hkℓ) (Nat.cast_nonneg _)
    have hr_nat : rseq k α ≤ Nat.ceil (R_phys / (d_blk / 2)) * ℓseq k := by
      have hmul : (rseq k α : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) ≤
          ((Nat.ceil (R_phys / (d_blk / 2)) * ℓseq k : ℕ) : ℝ) *
            twoLoopLatticeSpacing N Λ_L (βseq k) := by
        simpa only [Nat.cast_mul, mul_assoc] using hr_le
      exact_mod_cast le_of_mul_le_mul_right hmul ha_pos
    have hnum_lt : rseq k α + ℓseq k - 1 < (Nat.ceil (R_phys / (d_blk / 2)) + 1) * ℓseq k := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hdiv_lt : (rseq k α + ℓseq k - 1) / ℓseq k < Nat.ceil (R_phys / (d_blk / 2)) + 1 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < ℓseq k)).mpr hnum_lt
    dsimp only [S_R]; omega
  have hm_over_M : Tendsto (fun k => (mseq k : ℝ) / (Mseq k : ℝ)) atTop (nhds 0) := by
    have hMa_top : Tendsto (fun k => (Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))
        atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [(hphys_vol 0).eventually_ge_atTop (2 * B)] with k hk
      have hL0 : (Lseq k 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k) =
          2 * ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) := by
        rw [heven k]; push_cast; ring
      linarith
    have hinv0 : Tendsto (fun k => ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))⁻¹)
        atTop (nhds 0) := tendsto_inv_atTop_zero.comp hMa_top
    have hprod : Tendsto
        (fun k => ((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) *
          ((Mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))⁻¹)
        atTop (nhds 0) := by
      simpa only [mul_zero] using hmesh.mul hinv0
    refine hprod.congr' ?_
    filter_upwards [hβ_top.eventually_gt_atTop 0] with k hβk
    have ha_ne : twoLoopLatticeSpacing N Λ_L (βseq k) ≠ 0 :=
      ne_of_gt (twoLoopLatticeSpacing_pos hN hΛ hβk)
    field_simp [ha_ne]
  have hrate_lim : ∀ n : ℕ,
      Tendsto
        (fun k => -((-Real.log q₀) / (ℓseq k : ℝ)) * ((n * mseq k : ℕ) : ℝ))
        atTop
        (nhds (-m_phys * ((n : ℝ) * δ))) := by
    intro n
    have hquot :
        Tendsto
          (fun k =>
            -(-Real.log q₀) *
              (((mseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k)) /
                ((ℓseq k : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq k))) * (n : ℝ))
          atTop
          (nhds (-(-Real.log q₀) * (δ / d_blk) * (n : ℝ))) :=
      ((hmesh.div hℓ_phys (ne_of_gt hd)).const_mul (-(-Real.log q₀))).mul_const (n : ℝ)
    have harg_eq : -(-Real.log q₀) * (δ / d_blk) * (n : ℝ) = -m_phys * ((n : ℝ) * δ) := by
      dsimp only [m_phys]; ring
    rw [harg_eq] at hquot
    refine hquot.congr' ?_
    filter_upwards [hβ_top.eventually_gt_atTop 0, hℓ2_ev] with k hβk hkℓ2
    have hkℓ2' : 2 ≤ ℓseq k := hkℓ2
    have ha_ne : twoLoopLatticeSpacing N Λ_L (βseq k) ≠ 0 :=
      ne_of_gt (twoLoopLatticeSpacing_pos hN hΛ hβk)
    have hℓ_ne : (ℓseq k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [ha_ne, hℓ_ne]
  have hdiag_dec : ∀ (α : ι) (n : ℕ),
      ∃ u : ℕ → ℝ,
        Tendsto u atTop (nhds (B₁ * Real.exp (-m_phys * ((n : ℝ) * δ)))) ∧
        ∀ᶠ k in atTop,
          0 ≤ (Zseq k α) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) (n * mseq k) ∧
            (Zseq k α) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) (n * mseq k) ≤ u k := by
    intro α n
    have hinv_ge1 : 1 ≤ (q₀⁻¹) ^ S_R :=
      one_le_pow₀ (one_le_inv₀ hq_pos |>.mpr (le_of_lt hq_lt1))
    let qv : ℕ → ℝ := fun k =>
      ((mseq k : ℝ) *
        Real.log (max 1 ((Zseq k α) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α)))) /
        (Mseq k : ℝ)
    let rem : ℕ → ℝ := fun k =>
      (2 * (n : ℝ)) * qv k +
        (2 * (n : ℝ) * Real.log ((q₀⁻¹) ^ S_R)) * ((mseq k : ℝ) / (Mseq k : ℝ))
    let u : ℕ → ℝ := fun k =>
      B₁ * Real.exp (rem k + (-((-Real.log q₀) / (ℓseq k : ℝ)) * ((n * mseq k : ℕ) : ℝ)))
    have hrem0 : Tendsto rem atTop (nhds 0) := by
      have h1 : Tendsto (fun k => (2 * (n : ℝ)) * qv k) atTop (nhds 0) := by
        simpa only [mul_zero] using (huv_os α).const_mul (2 * (n : ℝ))
      have h2 : Tendsto
          (fun k => (2 * (n : ℝ) * Real.log ((q₀⁻¹) ^ S_R)) * ((mseq k : ℝ) / (Mseq k : ℝ)))
          atTop (nhds 0) := by
        simpa only [mul_zero] using hm_over_M.const_mul (2 * (n : ℝ) * Real.log ((q₀⁻¹) ^ S_R))
      simpa only [add_zero] using h1.add h2
    have hu_lim : Tendsto u atTop (nhds (B₁ * Real.exp (-m_phys * ((n : ℝ) * δ)))) := by
      have hsum := hrem0.add (hrate_lim n)
      rw [zero_add] at hsum
      exact (Real.continuous_exp.continuousAt.tendsto.comp hsum).const_mul B₁
    refine ⟨u, hu_lim, ?_⟩
    filter_upwards [hos_ev, hM2_ev, hr_half_ev, hhor_ev n, hblk_ev, hℓ2_ev, hs₀_ev,
      hβ_top.eventually_gt_atTop 0]
      with k hosk hM2k hr2k hhorn hblkk hkℓ2 hsk hβk
    have hkℓ2' : 2 ≤ ℓseq k := hkℓ2
    have hr_lt_M : rseq k α < Mseq k := by have := hr2k α; omega
    have hτ_le : n * mseq k ≤ Mseq k - rseq k α := by have := hhorn α; omega
    have hF_nn : 0 ≤ osCorrelator N (Lseq k) (βseq k) (Fseq k α) (n * mseq k) :=
      osCorrelator_nonneg (heven k) hM2k (le_of_lt hβk) (hF k α)
        (le_of_lt hr_lt_M) (by omega)
    refine ⟨mul_nonneg (sq_nonneg _) hF_nn, ?_⟩
    have hbd := osCorrelator_rescaled_le_of_osNormBound_and_blockTransfer
      (heven k) hM2k (by omega : 1 ≤ ℓseq k) hSR1 (le_of_lt hβk) hq_pos hq_lt1
      hblkk (hF k α) hr_lt_M (hsk α) (hosk α) hτ_le
    refine le_trans hbd (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB₁_nn)
    set Mv : ℝ := max 1 ((Zseq k α) ^ 2 * wilsonVariance N (Lseq k) (βseq k) (Fseq k α))
    have hMv_pos : 0 < Mv := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hinv_pos : 0 < (q₀⁻¹) ^ S_R := lt_of_lt_of_le zero_lt_one hinv_ge1
    have hlog_prod_nn : 0 ≤ Real.log (Mv * (q₀⁻¹) ^ S_R) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hinv_ge1)
    have hM_pos : (0 : ℝ) < (Mseq k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub_ge : (Mseq k : ℝ) / 2 ≤ ((Mseq k - rseq k α : ℕ) : ℝ) := by
      have hnat : Mseq k ≤ 2 * (Mseq k - rseq k α) := by have := hr2k α; omega
      have hreal : (Mseq k : ℝ) ≤ 2 * ((Mseq k - rseq k α : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hdiv_le :
        (((n * mseq k : ℕ) : ℝ) / ((Mseq k - rseq k α : ℕ) : ℝ)) ≤
          (((n * mseq k : ℕ) : ℝ) / ((Mseq k : ℝ) / 2)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (half_pos hM_pos) hsub_ge
    have hmul := mul_le_mul_of_nonneg_right hdiv_le hlog_prod_nn
    have hrew :
        (((n * mseq k : ℕ) : ℝ) / ((Mseq k : ℝ) / 2)) * Real.log (Mv * (q₀⁻¹) ^ S_R) =
          rem k := by
      rw [Real.log_mul (ne_of_gt hMv_pos) (ne_of_gt hinv_pos)]
      dsimp only [rem, qv, Mv]
      push_cast
      field_simp [ne_of_gt hM_pos]
    linarith
  have hdec : ∀ α γ : ι, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ n : ℕ,
      |Γ α γ n| ≤ C₀ * Real.exp (-(m_phys * δ) * (n : ℝ)) := by
    intro α γ
    refine ⟨B₁, hB₁_nn, fun n => ?_⟩
    have harg : -(m_phys * δ) * (n : ℝ) = -m_phys * ((n : ℝ) * δ) := by ring
    rw [harg]
    rcases hdiag_dec α n with ⟨uα, huα_lim, huα_ev⟩
    rcases hdiag_dec γ n with ⟨uγ, huγ_lim, huγ_ev⟩
    let w : ℕ → ℝ := fun k => Real.sqrt (uα k * uγ k)
    have htarget_nn : 0 ≤ B₁ * Real.exp (-m_phys * ((n : ℝ) * δ)) :=
      mul_nonneg hB₁_nn (le_of_lt (Real.exp_pos _))
    have hw_lim : Tendsto w atTop (nhds (B₁ * Real.exp (-m_phys * ((n : ℝ) * δ)))) := by
      have h1 := (Real.continuous_sqrt.continuousAt.tendsto).comp (huα_lim.mul huγ_lim)
      simpa only [w, Function.comp_def, ← sq, Real.sqrt_sq htarget_nn] using h1
    have hev_w : ∀ᶠ k in atTop,
        |(Zseq k α * Zseq k γ) *
            osCrossCorrelator N (Lseq k) (βseq k) (Fseq k α) (Fseq k γ) (n * mseq k)| ≤ w k := by
      filter_upwards [huα_ev, huγ_ev, hM2_ev, hhor_ev n, hr_half_ev,
        hβ_top.eventually_gt_atTop 0] with k ⟨hα_nn, hα_le⟩ ⟨hγ_nn, hγ_le⟩ hM2k hhorn hr2k hβk
      have hτ_cs : (n * mseq k + 1) / 2 + max (rseq k α) (rseq k γ) ≤ Mseq k := by
        have h1 := hhorn α; have h2 := hhorn γ; have h3 := hr2k α; have h4 := hr2k γ
        rcases max_choice (rseq k α) (rseq k γ) with hmax | hmax <;> rw [hmax] <;> omega
      have hcs := osCrossCorrelator_sq_le_mul (heven k) hM2k (le_of_lt hβk)
        (hF k α) (hF k γ) hτ_cs
      have hsq :
          ((Zseq k α * Zseq k γ) *
              osCrossCorrelator N (Lseq k) (βseq k) (Fseq k α) (Fseq k γ) (n * mseq k)) ^ 2 ≤
            uα k * uγ k := by
        calc
          ((Zseq k α * Zseq k γ) *
              osCrossCorrelator N (Lseq k) (βseq k) (Fseq k α) (Fseq k γ) (n * mseq k)) ^ 2
              = ((Zseq k α) ^ 2 * (Zseq k γ) ^ 2) *
                  (osCrossCorrelator N (Lseq k) (βseq k) (Fseq k α) (Fseq k γ) (n * mseq k)) ^ 2 := by
                ring
          _ ≤ ((Zseq k α) ^ 2 * (Zseq k γ) ^ 2) *
                (osCorrelator N (Lseq k) (βseq k) (Fseq k α) (n * mseq k) *
                  osCorrelator N (Lseq k) (βseq k) (Fseq k γ) (n * mseq k)) :=
              mul_le_mul_of_nonneg_left hcs (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          _ = ((Zseq k α) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k α) (n * mseq k)) *
                ((Zseq k γ) ^ 2 * osCorrelator N (Lseq k) (βseq k) (Fseq k γ) (n * mseq k)) := by
              ring
          _ ≤ uα k * uγ k := mul_le_mul hα_le hγ_le hγ_nn (le_trans hα_nn hα_le)
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs] at h
    exact le_of_tendsto_of_tendsto
      (continuous_abs.continuousAt.tendsto.comp (hlim α γ n))
      (hw_lim.comp hφ_mono.tendsto_atTop)
      (hφ_mono.tendsto_atTop.eventually hev_w)
  rcases osQuotientShift_semigroup_and_contraction hΓ hbd
    (mul_nonneg (le_of_lt hm_pos) (le_of_lt hδ)) hdec with
    ⟨hT0, hTcomp, hTsa, hTch, hTcs, hTnorm⟩
  have hexp_rw1 : ∀ n : ℕ,
      Real.exp (-(m_phys * δ) * (n : ℝ)) = Real.exp (-m_phys * ((n : ℝ) * δ)) :=
    fun n => by congr 1; ring
  have hexp_rw2 : ∀ n : ℕ,
      Real.exp (-2 * (m_phys * δ) * (n : ℝ)) = Real.exp (-2 * m_phys * ((n : ℝ) * δ)) :=
    fun n => by congr 1; ring
  refine ⟨φ, Γ, hΓ, hbd, hφ_mono, hm_pos, hlim, hdiag_props, hq_pd, hT0, hTcomp, hTsa, hTch,
    fun n Ψ Φ => by simpa only [hexp_rw1 n] using hTcs n Ψ Φ,
    fun n Ψ => by simpa only [hexp_rw2 n] using hTnorm n Ψ,
    fun α γ n => ?_⟩
  have hcs_ch := hTcs n (osChannelClass hΓ α) (osChannelClass hΓ γ)
  rw [hTch α γ n, Complex.norm_real, Real.norm_eq_abs, hexp_rw1 n] at hcs_ch
  have hnorm_eq : ∀ β : ι, osQuotientNormSq hΓ (osChannelClass hΓ β) = Γ β β 0 := by
    intro β
    unfold osQuotientNormSq
    have h := hTch β β 0
    rw [hT0] at h
    rw [h, Complex.ofReal_re]
  rwa [hnorm_eq α, hnorm_eq γ] at hcs_ch


end TruthMines.YangMills4DMassGap
