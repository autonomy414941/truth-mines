module

public import TruthMines.YangMills4DMassGap.UniqueInfiniteVolumeLimit

/-!
# All-Sector Multi-Time Osterwalder–Schrader Hilbert-Space Positivity, Semigroup Contraction on `Ω^⊥`, and Subsequence-Free `ℤ⁴` Operator-Norm Spectral Gap

Lifts the single-slice (`x_0 = 0`, spatial-link-only) correlator calculus of `SliceCorrelatorHankel`,
`LinkReflectionPositivity`, `ContinuumMassGapBridge`, and `UniqueInfiniteVolumeLimit` to **arbitrary
multi-time globally `SU(N)` gauge-invariant positive-window observables** supported on
`IsClosedPosHalfLink r` (`0 ≤ r ≤ M`, allowing both temporal links on `0 → 1, …, r - 1 → r` and
spatial links on slices `0, …, r`—spanning the full dense observable core `𝒜_+` of the
Osterwalder–Schrader Hilbert space `ℋ_OS`, including temporal-spatial electric plaquettes `F_{0i}`,
multi-time Wilson loops, and odd-parity time-difference operators):

1. **Bounded Stieltjes Double-Hankel Monotonicity Theorem**
   (`IsStieltjesHankelPositiveCorrelator.isContinuumOSCorrelator_of_bddAbove`):
   Every real sequence `G : ℕ → ℝ` that is bounded above (`∃ B, ∀ n, G n ≤ B`) and satisfies
   `IsStieltjesHankelPositiveCorrelator G` automatically satisfies `IsContinuumOSCorrelator G` and
   `Antitone G` (`∀ n, G n ≤ G 0`, and `G 0 = 0 → ∀ n, G n = 0`), removing any need for
   finite-torus periodic-mirror monotonicity when `F ∘ siteReflectConfig ≠ F`.
2. **Exact 4D `SU(N)` Multi-Time OS Sesquilinear Inner Product, All-Order Double-Hankel Positivity,
   Parity-Free OS Cauchy–Schwarz, and Non-Zero-Slice Electric & Odd-Parity Witnesses**
   (`IsMultiTimePosWindowObservable`, `osCrossCorrelator`, `osCorrelator`,
   `osCorrelator_hankel_sampled_complex_nonneg`,
   `osCorrelator_shiftedHankel_sampled_complex_nonneg`,
   `osCorrelator_nonneg`, `osCorrelator_unit_logConvex`,
   `osCrossCorrelator_sq_le_mul`, `abs_osCrossCorrelator_le_sqrt`,
   `temporalPlaquette01`, `not_isZeroSliceSpatialObservable_temporalPlaquette01`,
   `twoSlicePlaquetteDiff`, `twoSlicePlaquetteDiff_linkReflectConfig`,
   `osCorrelator_twoSlicePlaquetteDiff_zero_eq`):
   Establishes unshifted and shifted all-order Hankel PSD, half-window unit-step log-convexity, and
   parity-free sesquilinear Cauchy–Schwarz
   `|⟨P_{Ω^⊥} F, T^τ P_{Ω^⊥} G⟩_OS| ≤ √(⟨P_{Ω^⊥} F, T^τ P_{Ω^⊥} F⟩_OS · ⟨P_{Ω^⊥} G, T^τ P_{Ω^⊥} G⟩_OS)`
   across all odd and even `τ : ℕ` (`τ + max r₁ r₂ ≤ M`).
3. **All-Sector `Ω^⊥` OS Hilbert-Norm Semigroup Contraction from Centered Two-Region Slab Covariance**
   (`abs_osCrossCorrelator_le_of_blockTransferContraction`,
   `zeroTemp_allSector_osHilbert_contraction_of_centeredSlabCovariance`,
   `continuum_allSector_osHilbert_contraction_of_physicalSlabRate`):
   Proves that `HasCenteredGaugeInvariantSlabCovarianceDecay` (equivalently
   `HasGaugeInvariantSlabConditionalVarianceFloor`) at fixed physical block thickness
   `ℓ(β_k) = ⌈d_blk / a(N, Λ_L, β_k)⌉` implies **unit-prefactor operator-norm contraction in the
   true vacuum-subtracted OS Hilbert norm `‖P_{Ω^⊥} ·‖_{ℋ_OS}` at the universal mass gap
   `m_phys = (-ln q₀) / d_blk > 0` across every multi-time gauge-invariant channel `(F, G)` in
   `Ω^⊥`** (eliminating `Var_β(F) / ‖P_{Ω^⊥} F‖_{ℋ_OS}²` and annihilating all OS null vectors).
4. **Subsequence-Free All-Sector Infinite-Volume `ℤ⁴` OS Inner Product & Operator-Norm Spectral Gap (`0 < β < 1 / 72`)**
   (`IsLocalMultiTimeBoxObservable`, `liftLocalMultiTimeObservable`,
   `infiniteVolumeOSCrossCorrelator`, `infiniteVolumeOSCorrelator`,
   `tendsto_infiniteVolumeOSCrossCorrelator_of_exhausting`,
   `infiniteVolumeOSCorrelator_stieltjes_and_sharp_massGap`,
   `abs_infiniteVolumeOSCrossCorrelator_le_sharp`,
   `infiniteVolumeOSCorrelator_twoSlicePlaquetteDiff_zero_pos`):
   Constructs the unique subsequence-free `ℤ⁴` OS inner product across arbitrary anisotropic
   exhausting 4D tori for all `C⁰` local multi-time gauge-invariant box observables `(Φ, Ψ)` of
   arbitrary finite temporal depths `r₁ < S₁`, `r₂ < S₂`, proving
   `|⟨P_{Ω^⊥} Φ, T_{ℤ⁴}^τ P_{Ω^⊥} Ψ⟩_{ℋ_OS}| ≤ (72 β)^τ ‖P_{Ω^⊥} Φ‖_{ℋ_OS} ‖P_{Ω^⊥} Ψ‖_{ℋ_OS}`
   for all `τ : ℕ` and strict OS norm positivity in the odd-parity `twoSlicePlaquetteDiff` sector
   across the entire Dobrushin regime (`0 < β < 1 / 72`, `N ≥ 2`).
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

/-! ## Section 4: Subsequence-Free All-Sector Infinite-Volume `ℤ⁴` OS Inner Product & Operator-Norm Spectral Gap (`0 < β < 1 / 72`) -/

/-- **Continuous Globally `SU(N)` Gauge-Invariant Finite-Box Multi-Time Positive-Window Observable**:
Generalizes `IsLocalZeroSliceBoxObservable` (`r = 0`) to arbitrary local multi-time observables
`Φ : GaugeConfig N (Lbox S) → ℝ` of finite temporal depth `r < S`, allowing both temporal links on
`0 → 1, …, r - 1 → r` and spatial links on slices `0, …, r` inside `[0, S)⁴` without wrap-around. -/
structure IsLocalMultiTimeBoxObservable {N S : ℕ} [NeZero S]
    (r : ℕ) (Φ : GaugeConfig N (Lbox S) → ℝ) : Prop where
  depth_lt : r < S
  continuous : Continuous Φ
  gaugeInvariant : ∀ (g : Site4D (Lbox S) → SUN N) (W : GaugeConfig N (Lbox S)),
    Φ (gaugeTransform g W) = Φ W
  posWindowNonWrap : ∀ W₁ W₂ : GaugeConfig N (Lbox S),
    (∀ e : Link4D (Lbox S),
      IsClosedPosHalfLink r e → (e.1 e.2).val + 1 < S → W₁ e = W₂ e) →
      Φ W₁ = Φ W₂

/-- Every `IsLocalZeroSliceBoxObservable` on `Lbox S` is automatically an `r = 0`
`IsLocalMultiTimeBoxObservable`. -/
theorem isLocalMultiTimeBoxObservable_of_zeroSlice {N S : ℕ} [NeZero S]
    {Φ : GaugeConfig N (Lbox S) → ℝ} (hΦ : IsLocalZeroSliceBoxObservable Φ) :
    IsLocalMultiTimeBoxObservable 0 Φ where
  depth_lt := Nat.pos_of_ne_zero (NeZero.ne S)
  continuous := hΦ.continuous
  gaugeInvariant := hΦ.gaugeInvariant
  posWindowNonWrap W₁ W₂ h :=
    hΦ.zeroSliceNonWrap W₁ W₂ fun e he0 heμ hlt =>
      h e (by unfold IsClosedPosHalfLink; simp [heμ, he0]) hlt

/-- Lifts a finite-box multi-time observable `Φ : GaugeConfig N (Lbox S) → ℝ` to an arbitrary 4D
periodic torus `L` anchored at `(0, x₁, x₂, x₃)`. -/
def liftLocalMultiTimeObservable {N S : ℕ} {L : Fin 4 → ℕ}
    (Φ : GaugeConfig N (Lbox S) → ℝ) (x : Site4D L) (U : GaugeConfig N L) : ℝ :=
  Φ (restrictToBox (Function.update x 0 0) U)

theorem continuous_liftLocalMultiTimeObservable {N S : ℕ} [NeZero S]
    {L : Fin 4 → ℕ} {r : ℕ} {Φ : GaugeConfig N (Lbox S) → ℝ}
    (hΦ : IsLocalMultiTimeBoxObservable r Φ) (x : Site4D L) :
    Continuous (liftLocalMultiTimeObservable Φ x) :=
  hΦ.continuous.comp (continuous_restrictToBox (Function.update x 0 0))

private theorem embedBoxSite_shiftSite_dir_multi {S : ℕ} [NeZero S]
    {L : Fin 4 → ℕ} (x₀ : Site4D L) {y : Site4D (Lbox S)} {μ : Fin 4}
    (hyμ : (y μ).val + 1 < S) :
    embedBoxSite L x₀ (shiftSite y μ) = shiftSite (embedBoxSite L x₀ y) μ := by
  ext ρ
  by_cases h : ρ = μ
  · subst h
    simp only [embedBoxSite, shiftSite, Function.update_self]
    have hval : (y ρ + 1).val = (y ρ).val + 1 := by
      have hcast : y ρ + 1 = (((y ρ).val + 1 : ℕ) : ZMod S) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [hcast]
      exact ZMod.val_natCast_of_lt hyμ
    rw [hval, Nat.cast_add, Nat.cast_one, add_assoc]
  · simp [embedBoxSite, shiftSite, h]

theorem liftLocalMultiTimeObservable_gaugeTransform {N S : ℕ} [NeZero S]
    {L : Fin 4 → ℕ} {r : ℕ} {Φ : GaugeConfig N (Lbox S) → ℝ}
    (hΦ : IsLocalMultiTimeBoxObservable r Φ) (x : Site4D L)
    (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    liftLocalMultiTimeObservable Φ x (gaugeTransform g U) =
      liftLocalMultiTimeObservable Φ x U := by
  unfold liftLocalMultiTimeObservable
  let x₀ : Site4D L := Function.update x 0 0
  let gBox : Site4D (Lbox S) → SUN N := fun y => g (embedBoxSite L x₀ y)
  rw [← hΦ.gaugeInvariant gBox (restrictToBox x₀ U)]
  refine hΦ.posWindowNonWrap _ _ fun ⟨y, μ⟩ _ hyμ => ?_
  dsimp only [restrictToBox, embedBoxLink, gaugeTransform, gBox]
  rw [embedBoxSite_shiftSite_dir_multi x₀ hyμ]

theorem isMultiTimePosWindowObservable_liftLocalMultiTimeObservable {N S : ℕ} [NeZero S]
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {r : ℕ} (hrL0 : r < L 0)
    {Φ : GaugeConfig N (Lbox S) → ℝ} (hΦ : IsLocalMultiTimeBoxObservable r Φ)
    (x : Site4D L) :
    IsMultiTimePosWindowObservable r (liftLocalMultiTimeObservable Φ x) where
  continuous := continuous_liftLocalMultiTimeObservable hΦ x
  gaugeInvariant := liftLocalMultiTimeObservable_gaugeTransform hΦ x
  posWindow U₁ U₂ h := by
    unfold liftLocalMultiTimeObservable
    refine hΦ.posWindowNonWrap _ _ fun ⟨y, μ⟩ hy _ => ?_
    dsimp only [restrictToBox, embedBoxLink]
    refine h (embedBoxSite L (Function.update x 0 0) y, μ) ?_
    unfold IsClosedPosHalfLink at hy ⊢
    by_cases hμ : μ = 0
    · simp only [hμ, ↓reduceIte] at hy ⊢
      have hv : (embedBoxSite L (Function.update x 0 0) y 0).val = (y 0).val := by
        simp only [embedBoxSite, Function.update_self, zero_add]
        exact ZMod.val_natCast_of_lt (by omega)
      rw [hv]; exact hy
    · simp only [hμ, ↓reduceIte] at hy ⊢
      have hv : (embedBoxSite L (Function.update x 0 0) y 0).val = (y 0).val := by
        simp only [embedBoxSite, Function.update_self, zero_add]
        exact ZMod.val_natCast_of_lt (by omega)
      rw [hv]; exact hy

/-- Concrete non-zero-slice local witness 1: `(0, 1)` temporal-spatial electric plaquette on `Lbox 2`
(`r = 1 < 2`). -/
theorem isLocalMultiTimeBoxObservable_temporalPlaquette01 (N : ℕ) :
    IsLocalMultiTimeBoxObservable 1
      (temporalPlaquette01 (N := N) (0 : Site4D (Lbox 2))) where
  depth_lt := by decide
  continuous :=
    (Complex.continuous_re.comp
      ((continuous_plaquetteHolonomy _).subtype_val.matrix_trace)).div_const _
  gaugeInvariant g W := by
    unfold temporalPlaquette01
    rw [trace_plaquetteHolonomy_gaugeTransform]
  posWindowNonWrap W₁ W₂ h := by
    unfold temporalPlaquette01 temporalPlaquette01Obj plaquetteHolonomy
    dsimp only
    have h0 : Function.update (0 : Site4D (Lbox 2)) 0 0 = 0 := by
      ext ρ; by_cases hρ : ρ = 0 <;> simp [hρ]
    rw [h0]
    have hl1 : W₁ (0, 0) = W₂ (0, 0) :=
      h (0, 0)
        (by unfold IsClosedPosHalfLink; change (0 : ZMod 2).val < 1; decide)
        (by change (0 : ZMod 2).val + 1 < 2; decide)
    have hl2 : W₁ (shiftSite 0 0, 1) = W₂ (shiftSite 0 0, 1) :=
      h (shiftSite 0 0, 1)
        (by
          unfold IsClosedPosHalfLink
          simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte, shiftSite, Function.update_self]
          change (1 : ZMod 2).val ≤ 1; decide)
        (by
          simp only [shiftSite, Function.update_of_ne (show (1 : Fin 4) ≠ 0 by decide)]
          change (0 : ZMod 2).val + 1 < 2; decide)
    have hl3 : W₁ (shiftSite 0 1, 0) = W₂ (shiftSite 0 1, 0) :=
      h (shiftSite 0 1, 0)
        (by
          unfold IsClosedPosHalfLink
          simp only [↓reduceIte, shiftSite, Function.update_of_ne (show (0 : Fin 4) ≠ 1 by decide)]
          change (0 : ZMod 2).val < 1; decide)
        (by
          simp only [shiftSite, Function.update_of_ne (show (0 : Fin 4) ≠ 1 by decide)]
          change (0 : ZMod 2).val + 1 < 2; decide)
    have hl4 : W₁ (0, 1) = W₂ (0, 1) :=
      h (0, 1)
        (by
          unfold IsClosedPosHalfLink
          simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte]
          change (0 : ZMod 2).val ≤ 1; decide)
        (by change (0 : ZMod 2).val + 1 < 2; decide)
    change (W₁ (0, 0) * W₁ (shiftSite 0 0, 1) *
        (W₁ (shiftSite 0 1, 0))⁻¹ * (W₁ (0, 1))⁻¹).1.trace.re / (N : ℝ) =
      (W₂ (0, 0) * W₂ (shiftSite 0 0, 1) *
        (W₂ (shiftSite 0 1, 0))⁻¹ * (W₂ (0, 1))⁻¹).1.trace.re / (N : ℝ)
    rw [hl1, hl2, hl3, hl4]

/-- Concrete non-zero-slice local witness 2: odd-parity two-slice spatial-plaquette difference
`D_P = P_{12}(1, 0) - P_{12}(0, 0)` on `Lbox 2` (`r = 1 < 2`). -/
theorem isLocalMultiTimeBoxObservable_twoSlicePlaquetteDiff (N : ℕ) :
    IsLocalMultiTimeBoxObservable 1
      (twoSlicePlaquetteDiff (N := N) (0 : Site4D (Lbox 2))) where
  depth_lt := by decide
  continuous :=
    ((continuous_zeroSliceSpatialPlaquette 0).comp (continuous_timeShiftConfig 1)).sub
      (continuous_zeroSliceSpatialPlaquette 0)
  gaugeInvariant g W := by
    unfold twoSlicePlaquetteDiff
    rw [timeShiftConfig_gaugeTransform,
      zeroSliceSpatialPlaquette_gaugeTransform,
      zeroSliceSpatialPlaquette_gaugeTransform]
  posWindowNonWrap W₁ W₂ h := by
    unfold twoSlicePlaquetteDiff
    have h0eq :
        zeroSliceSpatialPlaquette (0 : Site4D (Lbox 2)) W₁ =
          zeroSliceSpatialPlaquette (0 : Site4D (Lbox 2)) W₂ :=
      (isLocalZeroSliceBoxObservable_spatialPlaquette N).zeroSliceNonWrap W₁ W₂
        fun e he0 heμ hlt =>
          h e (by unfold IsClosedPosHalfLink; simp [heμ, he0]) hlt
    have h1eq :
        zeroSliceSpatialPlaquette (0 : Site4D (Lbox 2)) (timeShiftConfig 1 W₁) =
          zeroSliceSpatialPlaquette (0 : Site4D (Lbox 2)) (timeShiftConfig 1 W₂) :=
      (isLocalZeroSliceBoxObservable_spatialPlaquette N).zeroSliceNonWrap _ _
        fun ⟨y, μ⟩ hy0 hμ hlt => by
          dsimp only at hy0 hμ hlt
          rw [timeShiftConfig_apply, timeShiftConfig_apply]
          refine h (timeShiftSite 1 y, μ) ?_ ?_
          · unfold IsClosedPosHalfLink
            simp only [hμ, ↓reduceIte, timeShiftSite, Function.update_self, hy0, zero_add]
            change (1 : ZMod 2).val ≤ 1; decide
          · simp only [timeShiftSite, Function.update_of_ne hμ]
            exact hlt
    rw [h1eq, h0eq]

theorem liftLocalMultiTimeObservable_twoSlicePlaquetteDiff_eq {N : ℕ}
    {L : Fin 4 → ℕ} (x : Site4D L) :
    liftLocalMultiTimeObservable
      (twoSlicePlaquetteDiff (N := N) (0 : Site4D (Lbox 2))) x =
      twoSlicePlaquetteDiff x := by
  funext U
  unfold liftLocalMultiTimeObservable twoSlicePlaquetteDiff
  have h0_eq := congrFun (liftLocalZeroSliceObservable_spatialPlaquette_eq (N := N) x) U
  unfold liftLocalZeroSliceObservable at h0_eq
  have h1_eq :
      zeroSliceSpatialPlaquette (0 : Site4D (Lbox 2))
          (timeShiftConfig 1 (restrictToBox (Function.update x 0 0) U)) =
        zeroSliceSpatialPlaquette x (timeShiftConfig 1 U) := by
    have hshift :
        zeroSliceSpatialPlaquette x (timeShiftConfig 1 U) =
          zeroSliceSpatialPlaquette (0 : Site4D (Lbox 2))
            (restrictToBox (Function.update (timeShiftSite 1 (Function.update x 0 0)) 0 1) U) := by
      -- Compare directly via `isLocalZeroSliceBoxObservable_spatialPlaquette`
      have h1U := congrFun (liftLocalZeroSliceObservable_spatialPlaquette_eq (N := N) x)
        (timeShiftConfig 1 U)
      unfold liftLocalZeroSliceObservable at h1U
      rw [← h1U]
      refine (isLocalZeroSliceBoxObservable_spatialPlaquette N).zeroSliceNonWrap _ _
        fun ⟨y, μ⟩ hy0 hμ _ => ?_
      dsimp only at hy0 hμ
      dsimp only [restrictToBox, embedBoxLink]
      rw [timeShiftConfig_apply]
      congr 1; refine Prod.ext ?_ rfl; ext ρ
      by_cases hρ : ρ = 0
      · subst hρ
        simp [embedBoxSite, timeShiftSite, hy0]
      · simp [embedBoxSite, timeShiftSite, hρ]
    rw [hshift]
    refine (isLocalZeroSliceBoxObservable_spatialPlaquette N).zeroSliceNonWrap _ _
      fun ⟨y, μ⟩ hy0 hμ _ => ?_
    dsimp only at hy0 hμ
    rw [timeShiftConfig_apply]
    dsimp only [restrictToBox, embedBoxLink]
    congr 1; refine Prod.ext ?_ rfl; ext ρ
    by_cases hρ : ρ = 0
    · subst hρ
      simp only [embedBoxSite, timeShiftSite, Function.update_self, hy0, zero_add,
        ZMod.val_zero, Nat.cast_zero, add_zero]
      have hv1 : (1 : ZMod 2).val = 1 := by decide
      rw [hv1, Nat.cast_one]
    · simp [embedBoxSite, timeShiftSite, hρ]
  rw [h1_eq, h0_eq]

private theorem abs_le_localBoxSupNorm_multi {N S : ℕ}
    {Φ : GaugeConfig N (Lbox S) → ℝ} (hΦ : Continuous Φ) (W : GaugeConfig N (Lbox S)) :
    |Φ W| ≤ localBoxSupNorm Φ :=
  le_csSup (isCompact_range hΦ.abs).bddAbove ⟨W, rfl⟩

private theorem localBoxSupNorm_nonneg_multi {N S : ℕ}
    {Φ : GaugeConfig N (Lbox S) → ℝ} (hΦ : Continuous Φ) :
    0 ≤ localBoxSupNorm Φ :=
  le_trans (abs_nonneg (Φ (fun _ => 1))) (abs_le_localBoxSupNorm_multi hΦ (fun _ => 1))

private theorem linkOsc_mul_le_weighted_multi {N M : ℕ} [NeZero M]
    (e : Link4D (Lbox M)) {f g : GaugeConfig N (Lbox M) → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    {Bf Bg : ℝ} (hBf : ∀ W, |f W| ≤ Bf) (hBg : ∀ W, |g W| ≤ Bg) :
    linkOsc e (fun W => f W * g W) ≤ Bg * linkOsc e f + Bf * linkOsc e g := by
  have hBf_nn : 0 ≤ Bf := le_trans (abs_nonneg (f (fun _ => 1))) (hBf _)
  have hBg_nn : 0 ≤ Bg := le_trans (abs_nonneg (g (fun _ => 1))) (hBg _)
  rw [linkOsc_le_iff e (F := fun W => f W * g W) (hf.mul hg)
    (add_nonneg (mul_nonneg hBg_nn (linkOsc_nonneg e hf))
      (mul_nonneg hBf_nn (linkOsc_nonneg e hg)))]
  intro W V₁ V₂
  let W₁ := Function.update W e V₁
  let W₂ := Function.update W e V₂
  calc
    |f W₁ * g W₁ - f W₂ * g W₂|
        = |(f W₁ - f W₂) * g W₁ + f W₂ * (g W₁ - g W₂)| := by ring_nf
    _ ≤ |(f W₁ - f W₂) * g W₁| + |f W₂ * (g W₁ - g W₂)| := abs_add_le _ _
    _ = |g W₁| * |f W₁ - f W₂| + |f W₂| * |g W₁ - g W₂| := by
        rw [abs_mul, abs_mul, mul_comm |f W₁ - f W₂|]
    _ ≤ Bg * linkOsc e f + Bf * linkOsc e g :=
        add_le_add
          (mul_le_mul (hBg W₁) (abs_sub_update_le_linkOsc e hf W V₁ V₂) (abs_nonneg _) hBg_nn)
          (mul_le_mul (hBf W₂) (abs_sub_update_le_linkOsc e hg W V₁ V₂) (abs_nonneg _) hBf_nn)

private def multiBoxAnchor (R r₁ : ℕ) {L : Fin 4 → ℕ} (x : Site4D L) : Site4D L :=
  Function.update (fun μ => Function.update x 0 0 μ - ((R + 1 : ℕ) : ZMod (L μ)))
    0 (-(((R + 1 + r₁ : ℕ) : ZMod (L 0))))

private def boxForwardLink (R S M t₀ : ℕ) (e₀ : Link4D (Lbox S)) : Link4D (Lbox M) :=
  (Function.update (fun ρ : Fin 4 => ((R + 1 + (e₀.1 ρ).val : ℕ) : ZMod M))
    0 (((R + 1 + t₀ + (e₀.1 0).val : ℕ) : ZMod M)), e₀.2)

private def pullForwardBox {N : ℕ} (R S M t₀ : ℕ)
    (W : GaugeConfig N (Lbox M)) : GaugeConfig N (Lbox S) :=
  fun e₀ => W (boxForwardLink R S M t₀ e₀)

private def boxReflLink (R S M r₁ : ℕ) (e₀ : Link4D (Lbox S)) : Link4D (Lbox M) :=
  (Function.update (fun ρ : Fin 4 => ((R + 1 + (e₀.1 ρ).val : ℕ) : ZMod M))
    0 (((if e₀.2 = 0 then R + r₁ - (e₀.1 0).val else R + 1 + r₁ - (e₀.1 0).val : ℕ) : ZMod M)),
    e₀.2)

private def pullReflectedBox {N : ℕ} (R S M r₁ : ℕ)
    (W : GaugeConfig N (Lbox M)) : GaugeConfig N (Lbox S) :=
  fun e₀ => if e₀.2 = 0 then (W (boxReflLink R S M r₁ e₀))⁻¹ else W (boxReflLink R S M r₁ e₀)

private theorem continuous_pullForwardBox (N R S M t₀ : ℕ) :
    Continuous (pullForwardBox (N := N) R S M t₀) :=
  continuous_pi fun e₀ => continuous_apply (boxForwardLink R S M t₀ e₀)

private theorem continuous_pullReflectedBox (N R S M r₁ : ℕ) :
    Continuous (pullReflectedBox (N := N) R S M r₁) := by
  refine continuous_pi fun e₀ => ?_
  unfold pullReflectedBox
  by_cases h : e₀.2 = 0
  · simp only [h, ↓reduceIte]; exact (continuous_apply _).inv
  · simp only [h, ↓reduceIte]; exact continuous_apply _

private theorem pullForwardBox_osc_bounds {N S : ℕ} [NeZero S]
    {R M t₀ r : ℕ} [NeZero M] (hR : 1 ≤ R)
    (hSM : R + 1 + S + R ≤ M) (htM : R + 1 + t₀ + r + R < M)
    {Φ : GaugeConfig N (Lbox S) → ℝ} (hΦ : IsLocalMultiTimeBoxObservable r Φ)
    {γ : ℝ} (hγ_nn : 0 ≤ γ) :
    let f : GaugeConfig N (Lbox M) → ℝ := fun W => Φ (pullForwardBox R S M t₀ W)
    (∑ b ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter
        (fun e => ¬IsInteriorBoxLink e), linkOsc b f = 0) ∧
    (∑ e ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter
        (fun e => IsInteriorBoxLink e),
        Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e f ≤
      localBoxOscSum Φ * Real.exp (-γ * (R : ℝ))) := by
  let f : GaugeConfig N (Lbox M) → ℝ := fun W => Φ (pullForwardBox R S M t₀ W)
  have hf_cont : Continuous f := hΦ.continuous.comp (continuous_pullForwardBox N R S M t₀)
  let PosSet : Finset (Link4D (Lbox S)) :=
    Finset.univ.filter fun e₀ : Link4D (Lbox S) => IsClosedPosHalfLink r e₀
  let Im : Finset (Link4D (Lbox M)) := PosSet.image (boxForwardLink R S M t₀)
  have hinj : ∀ a ∈ PosSet, ∀ b ∈ PosSet,
      boxForwardLink R S M t₀ a = boxForwardLink R S M t₀ b → a = b := by
    intro ⟨y₁, μ₁⟩ ha ⟨y₂, μ₂⟩ hb heq
    rcases Prod.mk.inj heq with ⟨hsite, hμ_eq⟩
    dsimp only [boxForwardLink] at hsite hμ_eq
    subst hμ_eq
    congr 1
    ext ρ
    have ha_pos : IsClosedPosHalfLink r (y₁, μ₁) := (Finset.mem_filter.mp ha).2
    have hb_pos : IsClosedPosHalfLink r (y₂, μ₁) := (Finset.mem_filter.mp hb).2
    have hy1_0 : (y₁ 0).val ≤ r := by
      dsimp only [IsClosedPosHalfLink] at ha_pos; split_ifs at ha_pos <;> omega
    have hy2_0 : (y₂ 0).val ≤ r := by
      dsimp only [IsClosedPosHalfLink] at hb_pos; split_ifs at hb_pos <;> omega
    have hc := congrArg ZMod.val (congrFun hsite ρ)
    by_cases hρ : ρ = 0
    · subst hρ
      simp only [Function.update_self] at hc
      rw [ZMod.val_natCast_of_lt (show R + 1 + t₀ + (y₁ 0).val < M by omega),
        ZMod.val_natCast_of_lt (show R + 1 + t₀ + (y₂ 0).val < M by omega)] at hc
      exact ZMod.val_injective S (by omega)
    · have hy1 : (y₁ ρ).val < S := ZMod.val_lt (y₁ ρ)
      have hy2 : (y₂ ρ).val < S := ZMod.val_lt (y₂ ρ)
      simp only [Function.update_of_ne hρ] at hc
      rw [ZMod.val_natCast_of_lt (show R + 1 + (y₁ ρ).val < M by omega),
        ZMod.val_natCast_of_lt (show R + 1 + (y₂ ρ).val < M by omega)] at hc
      exact ZMod.val_injective S (by omega)
  have hzero_out : ∀ e : Link4D (Lbox M), e ∉ Im → linkOsc e f = 0 := by
    intro e he_not
    refine linkOsc_eq_zero_of_indep e hf_cont fun W V₁ V₂ => ?_
    dsimp only [f]
    refine hΦ.posWindowNonWrap _ _ fun e₀ he₀ _ => ?_
    have hmem : e₀ ∈ PosSet := Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, he₀⟩
    have hne : boxForwardLink R S M t₀ e₀ ≠ e := fun h =>
      he_not (Finset.mem_image.mpr ⟨e₀, hmem, h⟩)
    simp [pullForwardBox, hne]
  have hdist : ∀ e ∈ Im, R ≤ boxBoundaryDist e.1 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    have he₀_pos : IsClosedPosHalfLink r e₀ := (Finset.mem_filter.mp he₀).2
    have hy0_le : (e₀.1 0).val ≤ r := by
      dsimp only [IsClosedPosHalfLink] at he₀_pos; split_ifs at he₀_pos <;> omega
    unfold boxBoundaryDist
    rw [Finset.le_inf'_iff]
    intro ρ _
    dsimp only [Lbox]
    by_cases hρ : ρ = 0
    · subst hρ
      dsimp only [boxForwardLink]
      simp only [Function.update_self]
      rw [ZMod.val_natCast_of_lt (show R + 1 + t₀ + (e₀.1 0).val < M by omega)]
      omega
    · have hy_lt : (e₀.1 ρ).val < S := ZMod.val_lt (e₀.1 ρ)
      dsimp only [boxForwardLink]
      simp only [Function.update_of_ne hρ]
      rw [ZMod.val_natCast_of_lt (show R + 1 + (e₀.1 ρ).val < M by omega)]
      omega
  have hIm_int : ∀ e ∈ Im, IsInteriorBoxLink e := fun e he =>
    (isInteriorBoxLink_iff_pos_boxBoundaryDist e).mpr (le_trans hR (hdist e he))
  have hle_im : ∀ e₀ ∈ PosSet,
      linkOsc (boxForwardLink R S M t₀ e₀) f ≤ linkOsc e₀ Φ := by
    intro e₀ he₀
    rw [linkOsc_le_iff _ hf_cont (linkOsc_nonneg e₀ hΦ.continuous)]
    intro W V₁ V₂
    dsimp only [f]
    have hupd : ∀ V : SUN N,
        Φ (pullForwardBox R S M t₀ (Function.update W (boxForwardLink R S M t₀ e₀) V)) =
          Φ (Function.update (pullForwardBox R S M t₀ W) e₀ V) := fun V => by
      refine hΦ.posWindowNonWrap _ _ fun e' he' _ => ?_
      have he'_mem : e' ∈ PosSet := Finset.mem_filter.mpr ⟨Finset.mem_univ e', he'⟩
      by_cases h : e' = e₀
      · subst h; simp [pullForwardBox]
      · have hne : boxForwardLink R S M t₀ e' ≠ boxForwardLink R S M t₀ e₀ :=
          fun hEq => h (hinj e' he'_mem e₀ he₀ hEq)
        simp [pullForwardBox, h, hne]
    rw [hupd V₁, hupd V₂]
    exact abs_sub_update_le_linkOsc e₀ hΦ.continuous (pullForwardBox R S M t₀ W) V₁ V₂
  refine ⟨?_, ?_⟩
  · refine Finset.sum_eq_zero fun b hb => hzero_out b fun hmem => ?_
    exact (Finset.mem_filter.mp hb).2 (hIm_int b hmem)
  · have hsub : Im ⊆
        (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => IsInteriorBoxLink e) :=
      fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ e, hIm_int e he⟩
    rw [← Finset.sum_subset hsub]
    · calc
        ∑ e ∈ Im, Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e f
            ≤ ∑ e ∈ Im, Real.exp (-γ * (R : ℝ)) * linkOsc e f := by
              refine Finset.sum_le_sum fun e he => ?_
              have hdr : (R : ℝ) ≤ (boxBoundaryDist e.1 : ℝ) := by exact_mod_cast hdist e he
              exact mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (by nlinarith))
                (linkOsc_nonneg e hf_cont)
        _ = Real.exp (-γ * (R : ℝ)) * ∑ e ∈ Im, linkOsc e f := (Finset.mul_sum _ _ _).symm
        _ = Real.exp (-γ * (R : ℝ)) *
              ∑ e₀ ∈ PosSet, linkOsc (boxForwardLink R S M t₀ e₀) f := by
            rw [Finset.sum_image hinj]
        _ ≤ Real.exp (-γ * (R : ℝ)) * ∑ e₀ ∈ PosSet, linkOsc e₀ Φ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun e₀ he₀ => hle_im e₀ he₀)
              (le_of_lt (Real.exp_pos (-γ * (R : ℝ))))
        _ ≤ Real.exp (-γ * (R : ℝ)) * localBoxOscSum Φ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun e₀ => linkOsc_nonneg e₀ hΦ.continuous)
              (le_of_lt (Real.exp_pos (-γ * (R : ℝ))))
        _ = localBoxOscSum Φ * Real.exp (-γ * (R : ℝ)) := mul_comm _ _
    · intro e _ he_not
      rw [hzero_out e he_not, mul_zero]

private theorem pullReflectedBox_osc_bounds {N S : ℕ} [NeZero S]
    {R M r₁ : ℕ} [NeZero M] (hR : 1 ≤ R)
    (hSM : R + 1 + S + R ≤ M) (hrM : R + 1 + r₁ + R < M)
    {Φ : GaugeConfig N (Lbox S) → ℝ} (hΦ : IsLocalMultiTimeBoxObservable r₁ Φ)
    {γ : ℝ} (hγ_nn : 0 ≤ γ) :
    let f : GaugeConfig N (Lbox M) → ℝ := fun W => Φ (pullReflectedBox R S M r₁ W)
    (∑ b ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter
        (fun e => ¬IsInteriorBoxLink e), linkOsc b f = 0) ∧
    (∑ e ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter
        (fun e => IsInteriorBoxLink e),
        Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e f ≤
      localBoxOscSum Φ * Real.exp (-γ * (R : ℝ))) := by
  let f : GaugeConfig N (Lbox M) → ℝ := fun W => Φ (pullReflectedBox R S M r₁ W)
  have hf_cont : Continuous f := hΦ.continuous.comp (continuous_pullReflectedBox N R S M r₁)
  let PosSet : Finset (Link4D (Lbox S)) :=
    Finset.univ.filter fun e₀ : Link4D (Lbox S) => IsClosedPosHalfLink r₁ e₀
  let Im : Finset (Link4D (Lbox M)) := PosSet.image (boxReflLink R S M r₁)
  have hinj : ∀ a ∈ PosSet, ∀ b ∈ PosSet,
      boxReflLink R S M r₁ a = boxReflLink R S M r₁ b → a = b := by
    intro ⟨y₁, μ₁⟩ ha ⟨y₂, μ₂⟩ hb heq
    rcases Prod.mk.inj heq with ⟨hsite, hμ_eq⟩
    dsimp only [boxReflLink] at hsite hμ_eq
    subst hμ_eq
    congr 1
    ext ρ
    have ha_pos : IsClosedPosHalfLink r₁ (y₁, μ₁) := (Finset.mem_filter.mp ha).2
    have hb_pos : IsClosedPosHalfLink r₁ (y₂, μ₁) := (Finset.mem_filter.mp hb).2
    have hc := congrArg ZMod.val (congrFun hsite ρ)
    by_cases hρ : ρ = 0
    · subst hρ
      simp only [Function.update_self] at hc
      dsimp only [IsClosedPosHalfLink] at ha_pos hb_pos
      by_cases hμ : μ₁ = 0
      · simp only [hμ, ↓reduceIte] at ha_pos hb_pos hc
        have hlt1 : R + r₁ - (y₁ 0).val < M := by omega
        have hlt2 : R + r₁ - (y₂ 0).val < M := by omega
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hc
        exact ZMod.val_injective S (by omega)
      · simp only [hμ, ↓reduceIte] at ha_pos hb_pos hc
        have hlt1 : R + 1 + r₁ - (y₁ 0).val < M := by omega
        have hlt2 : R + 1 + r₁ - (y₂ 0).val < M := by omega
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hc
        exact ZMod.val_injective S (by omega)
    · have hy1 : (y₁ ρ).val < S := ZMod.val_lt (y₁ ρ)
      have hy2 : (y₂ ρ).val < S := ZMod.val_lt (y₂ ρ)
      simp only [Function.update_of_ne hρ] at hc
      rw [ZMod.val_natCast_of_lt (show R + 1 + (y₁ ρ).val < M by omega),
        ZMod.val_natCast_of_lt (show R + 1 + (y₂ ρ).val < M by omega)] at hc
      exact ZMod.val_injective S (by omega)
  have hzero_out : ∀ e : Link4D (Lbox M), e ∉ Im → linkOsc e f = 0 := by
    intro e he_not
    refine linkOsc_eq_zero_of_indep e hf_cont fun W V₁ V₂ => ?_
    dsimp only [f]
    refine hΦ.posWindowNonWrap _ _ fun e₀ he₀ _ => ?_
    have hmem : e₀ ∈ PosSet := Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, he₀⟩
    have hne : boxReflLink R S M r₁ e₀ ≠ e := fun h =>
      he_not (Finset.mem_image.mpr ⟨e₀, hmem, h⟩)
    by_cases hμ : e₀.2 = 0 <;> simp [pullReflectedBox, hμ, hne]
  have hdist : ∀ e ∈ Im, R ≤ boxBoundaryDist e.1 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
    have he₀_pos : IsClosedPosHalfLink r₁ e₀ := (Finset.mem_filter.mp he₀).2
    unfold boxBoundaryDist
    rw [Finset.le_inf'_iff]
    intro ρ _
    dsimp only [Lbox]
    by_cases hρ : ρ = 0
    · subst hρ
      dsimp only [boxReflLink]
      simp only [Function.update_self]
      dsimp only [IsClosedPosHalfLink] at he₀_pos
      by_cases hμ : e₀.2 = 0
      · simp only [hμ, ↓reduceIte] at he₀_pos ⊢
        have hlt : R + r₁ - (e₀.1 0).val < M := by omega
        rw [ZMod.val_natCast_of_lt hlt]
        omega
      · simp only [hμ, ↓reduceIte] at he₀_pos ⊢
        have hlt : R + 1 + r₁ - (e₀.1 0).val < M := by omega
        rw [ZMod.val_natCast_of_lt hlt]
        omega
    · have hy_lt : (e₀.1 ρ).val < S := ZMod.val_lt (e₀.1 ρ)
      dsimp only [boxReflLink]
      simp only [Function.update_of_ne hρ]
      rw [ZMod.val_natCast_of_lt (show R + 1 + (e₀.1 ρ).val < M by omega)]
      omega
  have hIm_int : ∀ e ∈ Im, IsInteriorBoxLink e := fun e he =>
    (isInteriorBoxLink_iff_pos_boxBoundaryDist e).mpr (le_trans hR (hdist e he))
  have hle_im : ∀ e₀ ∈ PosSet,
      linkOsc (boxReflLink R S M r₁ e₀) f ≤ linkOsc e₀ Φ := by
    intro e₀ he₀
    rw [linkOsc_le_iff _ hf_cont (linkOsc_nonneg e₀ hΦ.continuous)]
    intro W V₁ V₂
    dsimp only [f]
    let mapVal : SUN N → SUN N := fun V => if e₀.2 = 0 then V⁻¹ else V
    have hupd : ∀ V : SUN N,
        Φ (pullReflectedBox R S M r₁ (Function.update W (boxReflLink R S M r₁ e₀) V)) =
          Φ (Function.update (pullReflectedBox R S M r₁ W) e₀ (mapVal V)) := fun V => by
      refine hΦ.posWindowNonWrap _ _ fun e' he' _ => ?_
      have he'_mem : e' ∈ PosSet := Finset.mem_filter.mpr ⟨Finset.mem_univ e', he'⟩
      by_cases h : e' = e₀
      · subst h
        by_cases hμ : e'.2 = 0 <;> simp [pullReflectedBox, mapVal, hμ]
      · have hne : boxReflLink R S M r₁ e' ≠ boxReflLink R S M r₁ e₀ :=
          fun hEq => h (hinj e' he'_mem e₀ he₀ hEq)
        by_cases hμ : e'.2 = 0 <;> simp [pullReflectedBox, h, hne, hμ]
    rw [hupd V₁, hupd V₂]
    exact abs_sub_update_le_linkOsc e₀ hΦ.continuous (pullReflectedBox R S M r₁ W)
      (mapVal V₁) (mapVal V₂)
  refine ⟨?_, ?_⟩
  · refine Finset.sum_eq_zero fun b hb => hzero_out b fun hmem => ?_
    exact (Finset.mem_filter.mp hb).2 (hIm_int b hmem)
  · have hsub : Im ⊆
        (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => IsInteriorBoxLink e) :=
      fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ e, hIm_int e he⟩
    rw [← Finset.sum_subset hsub]
    · calc
        ∑ e ∈ Im, Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e f
            ≤ ∑ e ∈ Im, Real.exp (-γ * (R : ℝ)) * linkOsc e f := by
              refine Finset.sum_le_sum fun e he => ?_
              have hdr : (R : ℝ) ≤ (boxBoundaryDist e.1 : ℝ) := by exact_mod_cast hdist e he
              exact mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (by nlinarith))
                (linkOsc_nonneg e hf_cont)
        _ = Real.exp (-γ * (R : ℝ)) * ∑ e ∈ Im, linkOsc e f := (Finset.mul_sum _ _ _).symm
        _ = Real.exp (-γ * (R : ℝ)) *
              ∑ e₀ ∈ PosSet, linkOsc (boxReflLink R S M r₁ e₀) f := by
            rw [Finset.sum_image hinj]
        _ ≤ Real.exp (-γ * (R : ℝ)) * ∑ e₀ ∈ PosSet, linkOsc e₀ Φ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun e₀ he₀ => hle_im e₀ he₀)
              (le_of_lt (Real.exp_pos (-γ * (R : ℝ))))
        _ ≤ Real.exp (-γ * (R : ℝ)) * localBoxOscSum Φ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun e₀ => linkOsc_nonneg e₀ hΦ.continuous)
              (le_of_lt (Real.exp_pos (-γ * (R : ℝ))))
        _ = localBoxOscSum Φ * Real.exp (-γ * (R : ℝ)) := mul_comm _ _
    · intro e _ he_not
      rw [hzero_out e he_not, mul_zero]

private theorem pullMultiTimeBox_restrict_eq {N S₁ S₂ : ℕ} [NeZero S₁] [NeZero S₂]
    {R M r₁ r₂ τ : ℕ} [NeZero M]
    (hS₁M : R + 1 + S₁ < M) (hS₂M : R + 1 + S₂ < M)
    (hr₁M : R + 1 + 2 * r₁ < M) (hτM : R + 1 + r₁ + τ + r₂ < M)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {Φ : GaugeConfig N (Lbox S₁) → ℝ} (hΦ : IsLocalMultiTimeBoxObservable r₁ Φ)
    {Ψ : GaugeConfig N (Lbox S₂) → ℝ} (hΨ : IsLocalMultiTimeBoxObservable r₂ Ψ)
    (x : Site4D L) (U : GaugeConfig N L) :
    Φ (pullForwardBox R S₁ M r₁ (restrictToBox (M := M) (multiBoxAnchor R r₁ x) U)) =
      liftLocalMultiTimeObservable Φ x U ∧
    Ψ (pullForwardBox R S₂ M r₁ (restrictToBox (M := M) (multiBoxAnchor R r₁ x) U)) =
      liftLocalMultiTimeObservable Ψ x U ∧
    Φ (pullReflectedBox R S₁ M r₁ (restrictToBox (M := M) (multiBoxAnchor R r₁ x) U)) =
      liftLocalMultiTimeObservable Φ x (siteReflectConfig U) ∧
    Ψ (pullForwardBox R S₂ M (r₁ + τ) (restrictToBox (M := M) (multiBoxAnchor R r₁ x) U)) =
      liftLocalMultiTimeObservable Ψ x (timeShiftConfig (τ : ZMod (L 0)) U) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold liftLocalMultiTimeObservable
    refine hΦ.posWindowNonWrap _ _ fun ⟨z, μ⟩ hz _ => ?_
    have hz0_le : (z 0).val ≤ r₁ := by
      dsimp only [IsClosedPosHalfLink] at hz; split_ifs at hz <;> omega
    dsimp only [pullForwardBox, boxForwardLink, restrictToBox, embedBoxLink]
    congr 1; refine Prod.ext ?_ rfl; ext ρ
    by_cases hρ : ρ = 0
    · subst hρ
      simp only [embedBoxSite, multiBoxAnchor, Function.update_self]
      rw [ZMod.val_natCast_of_lt (show R + 1 + r₁ + (z 0).val < M by omega)]
      push_cast; ring
    · have hz_lt : (z ρ).val < S₁ := ZMod.val_lt (z ρ)
      simp only [embedBoxSite, multiBoxAnchor, Function.update_of_ne hρ]
      rw [ZMod.val_natCast_of_lt (show R + 1 + (z ρ).val < M by omega)]
      push_cast; ring
  · unfold liftLocalMultiTimeObservable
    refine hΨ.posWindowNonWrap _ _ fun ⟨z, μ⟩ hz _ => ?_
    have hz0_le : (z 0).val ≤ r₂ := by
      dsimp only [IsClosedPosHalfLink] at hz; split_ifs at hz <;> omega
    dsimp only [pullForwardBox, boxForwardLink, restrictToBox, embedBoxLink]
    congr 1; refine Prod.ext ?_ rfl; ext ρ
    by_cases hρ : ρ = 0
    · subst hρ
      simp only [embedBoxSite, multiBoxAnchor, Function.update_self]
      rw [ZMod.val_natCast_of_lt (show R + 1 + r₁ + (z 0).val < M by omega)]
      push_cast; ring
    · have hz_lt : (z ρ).val < S₂ := ZMod.val_lt (z ρ)
      simp only [embedBoxSite, multiBoxAnchor, Function.update_of_ne hρ]
      rw [ZMod.val_natCast_of_lt (show R + 1 + (z ρ).val < M by omega)]
      push_cast; ring
  · unfold liftLocalMultiTimeObservable
    refine hΦ.posWindowNonWrap _ _ fun ⟨z, μ⟩ hz _ => ?_
    dsimp only [IsClosedPosHalfLink] at hz
    dsimp only [pullReflectedBox, boxReflLink, restrictToBox, embedBoxLink]
    unfold siteReflectConfig
    by_cases hμ : μ = 0
    · subst hμ
      simp only [↓reduceIte] at hz ⊢
      apply congrArg Inv.inv
      congr 1
      unfold reflectPartnerLink
      simp only [↓reduceIte]
      refine Prod.ext ?_ rfl; ext ρ
      by_cases hρ : ρ = 0
      · subst hρ
        simp only [embedBoxSite, multiBoxAnchor, siteReflectShift, Function.update_self]
        have hlt : R + r₁ - (z 0).val < M := by omega
        rw [ZMod.val_natCast_of_lt hlt]
        have hnat : (R + r₁ - (z 0).val) + (z 0).val + 1 = R + 1 + r₁ := by omega
        have hcast :
            (((R + r₁ - (z 0).val) + (z 0).val + 1 : ℕ) : ZMod (L 0)) =
              ((R + 1 + r₁ : ℕ) : ZMod (L 0)) := congrArg Nat.cast hnat
        push_cast at hcast ⊢
        linear_combination hcast
      · have hz_lt : (z ρ).val < S₁ := ZMod.val_lt (z ρ)
        simp only [embedBoxSite, multiBoxAnchor, siteReflectShift, Function.update_of_ne hρ]
        rw [ZMod.val_natCast_of_lt (show R + 1 + (z ρ).val < M by omega)]
        push_cast; ring
    · simp only [hμ, ↓reduceIte] at hz ⊢
      congr 1
      unfold reflectPartnerLink
      simp only [hμ, ↓reduceIte]
      refine Prod.ext ?_ rfl; ext ρ
      by_cases hρ : ρ = 0
      · subst hρ
        simp only [embedBoxSite, multiBoxAnchor, siteReflect, Function.update_self]
        have hlt : R + 1 + r₁ - (z 0).val < M := by omega
        rw [ZMod.val_natCast_of_lt hlt]
        have hnat : (R + 1 + r₁ - (z 0).val) + (z 0).val = R + 1 + r₁ := by omega
        have hcast :
            (((R + 1 + r₁ - (z 0).val) + (z 0).val : ℕ) : ZMod (L 0)) =
              ((R + 1 + r₁ : ℕ) : ZMod (L 0)) := congrArg Nat.cast hnat
        push_cast at hcast ⊢
        linear_combination hcast
      · have hz_lt : (z ρ).val < S₁ := ZMod.val_lt (z ρ)
        simp only [embedBoxSite, multiBoxAnchor, siteReflect, Function.update_of_ne hρ]
        rw [ZMod.val_natCast_of_lt (show R + 1 + (z ρ).val < M by omega)]
        push_cast; ring
  · unfold liftLocalMultiTimeObservable
    refine hΨ.posWindowNonWrap _ _ fun ⟨z, μ⟩ hz _ => ?_
    have hz0_le : (z 0).val ≤ r₂ := by
      dsimp only [IsClosedPosHalfLink] at hz; split_ifs at hz <;> omega
    dsimp only [pullForwardBox, boxForwardLink, restrictToBox, embedBoxLink]
    rw [timeShiftConfig_apply]
    congr 1; refine Prod.ext ?_ rfl; ext ρ
    by_cases hρ : ρ = 0
    · subst hρ
      simp only [embedBoxSite, multiBoxAnchor, timeShiftSite, Function.update_self]
      rw [ZMod.val_natCast_of_lt (show R + 1 + (r₁ + τ) + (z 0).val < M by omega)]
      push_cast; ring
    · have hz_lt : (z ρ).val < S₂ := ZMod.val_lt (z ρ)
      simp only [embedBoxSite, multiBoxAnchor, timeShiftSite, Function.update_of_ne hρ]
      rw [ZMod.val_natCast_of_lt (show R + 1 + (z ρ).val < M by omega)]
      push_cast; ring

/-- Explicit finite-volume Dobrushin Cauchy prefactor for a pair of `C⁰` local multi-time box
observables `Φ : GaugeConfig N (Lbox S₁) → ℝ`, `Ψ : GaugeConfig N (Lbox S₂) → ℝ`. -/
noncomputable def multiTimeCrossCauchyConst {N S₁ S₂ : ℕ} [NeZero S₁] [NeZero S₂] (β : ℝ)
    (Φ : GaugeConfig N (Lbox S₁) → ℝ) (Ψ : GaugeConfig N (Lbox S₂) → ℝ) : ℝ :=
  (4 * (localBoxSupNorm Ψ * localBoxOscSum Φ + localBoxSupNorm Φ * localBoxOscSum Ψ) *
    Real.sqrt (72 * β)) / (1 - Real.sqrt (72 * β))

/-- **Universal Finite-Volume Dobrushin Cauchy Bound for Arbitrary `C⁰` Local Multi-Time OS Cross-Correlators**:
For every `N ≥ 1`, `0 < β < 1 / 72`, `r₁ < S₁`, `r₂ < S₂`, `τ : ℕ`, `R ≥ 1`, and **any two** 4D
periodic tori `L₁, L₂` with `∀ μ, 2 * R + max S₁ S₂ + 2 * r₁ + r₂ + τ + 2 ≤ L₁ μ, L₂ μ` and sites
`x₁, x₂`,
`|osCrossCorrelator N L₁ β (lift Φ x₁) (lift Ψ x₁) τ -
  osCrossCorrelator N L₂ β (lift Φ x₂) (lift Ψ x₂) τ| ≤
  multiTimeCrossCauchyConst β Φ Ψ * exp(-dobrushinMassGap β * R)`. -/
theorem abs_osCrossCorrelator_liftLocal_sub_le
    {N S₁ S₂ r₁ r₂ : ℕ} [NeZero S₁] [NeZero S₂] (hN : 1 ≤ N)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    {Φ : GaugeConfig N (Lbox S₁) → ℝ} (hΦ : IsLocalMultiTimeBoxObservable r₁ Φ)
    {Ψ : GaugeConfig N (Lbox S₂) → ℝ} (hΨ : IsLocalMultiTimeBoxObservable r₂ Ψ)
    (τ : ℕ) {R : ℕ} (hR : 1 ≤ R)
    {L₁ L₂ : Fin 4 → ℕ} [∀ μ, NeZero (L₁ μ)] [∀ μ, NeZero (L₂ μ)]
    (hML₁ : ∀ μ, 2 * R + max S₁ S₂ + 2 * r₁ + r₂ + τ + 2 ≤ L₁ μ)
    (hML₂ : ∀ μ, 2 * R + max S₁ S₂ + 2 * r₁ + r₂ + τ + 2 ≤ L₂ μ)
    (x₁ : Site4D L₁) (x₂ : Site4D L₂) :
    |osCrossCorrelator N L₁ β
        (liftLocalMultiTimeObservable Φ x₁) (liftLocalMultiTimeObservable Ψ x₁) τ -
      osCrossCorrelator N L₂ β
        (liftLocalMultiTimeObservable Φ x₂) (liftLocalMultiTimeObservable Ψ x₂) τ| ≤
      multiTimeCrossCauchyConst β Φ Ψ * Real.exp (-dobrushinMassGap β * (R : ℝ)) := by
  have hS₁1 : 1 ≤ S₁ := Nat.pos_of_ne_zero (NeZero.ne S₁)
  have hS₂1 : 1 ≤ S₂ := Nat.pos_of_ne_zero (NeZero.ne S₂)
  have hS₁_le : S₁ ≤ max S₁ S₂ := le_max_left _ _
  have hS₂_le : S₂ ≤ max S₁ S₂ := le_max_right _ _
  set M : ℕ := 2 * R + max S₁ S₂ + 2 * r₁ + r₂ + τ + 2
  have : NeZero M := ⟨by dsimp [M]; omega⟩
  set γ : ℝ := dobrushinMassGap β
  have hγ_pos : 0 < γ := dobrushinMassGap_pos hβ_pos hβ_lt
  have hρ_eq : 72 * β * Real.exp γ = Real.sqrt (72 * β) := by
    dsimp only [γ]
    set u : ℝ := 72 * β
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have hsq : (Real.sqrt u) ^ 2 = u := Real.sq_sqrt (le_of_lt hu_pos)
    have hlog_sqrt : Real.log (Real.sqrt u) = (1 / 2 : ℝ) * Real.log u := by
      have h2 := Real.log_pow (Real.sqrt u) 2
      rw [hsq] at h2; push_cast at h2; linarith
    have hd : dobrushinMassGap β = -Real.log (Real.sqrt u) := by
      unfold dobrushinMassGap; change -(1 / 2 : ℝ) * Real.log u = _; linarith
    rw [hd, Real.exp_neg, Real.exp_log hsqrt_pos]
    calc u * (Real.sqrt u)⁻¹ = (Real.sqrt u) ^ 2 * (Real.sqrt u)⁻¹ := by rw [hsq]
      _ = Real.sqrt u := by field_simp [ne_of_gt hsqrt_pos]
  have hsqrt_pos : 0 < Real.sqrt (72 * β) := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_lt1 : Real.sqrt (72 * β) < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hρ_lt1 : 72 * β * Real.exp γ < 1 := by rw [hρ_eq]; exact hsqrt_lt1
  have hratio_nn : 0 ≤ (72 * β * Real.exp γ) / (1 - 72 * β * Real.exp γ) := by
    rw [hρ_eq]; exact div_nonneg (le_of_lt hsqrt_pos) (by linarith)
  let f₀ : GaugeConfig N (Lbox M) → ℝ := fun W => Φ (pullForwardBox R S₁ M r₁ W)
  let g₀ : GaugeConfig N (Lbox M) → ℝ := fun W => Ψ (pullForwardBox R S₂ M r₁ W)
  let fRefl : GaugeConfig N (Lbox M) → ℝ := fun W => Φ (pullReflectedBox R S₁ M r₁ W)
  let gTau : GaugeConfig N (Lbox M) → ℝ := fun W => Ψ (pullForwardBox R S₂ M (r₁ + τ) W)
  have hf₀_cont : Continuous f₀ := hΦ.continuous.comp (continuous_pullForwardBox N R S₁ M r₁)
  have hg₀_cont : Continuous g₀ := hΨ.continuous.comp (continuous_pullForwardBox N R S₂ M r₁)
  have hfR_cont : Continuous fRefl := hΦ.continuous.comp (continuous_pullReflectedBox N R S₁ M r₁)
  have hgT_cont : Continuous gTau :=
    hΨ.continuous.comp (continuous_pullForwardBox N R S₂ M (r₁ + τ))
  rcases pullForwardBox_osc_bounds (M := M) (t₀ := r₁) hR
    (by dsimp [M]; omega) (by dsimp [M]; omega) hΦ (le_of_lt hγ_pos) with ⟨hf₀_B, hf₀_A⟩
  rcases pullForwardBox_osc_bounds (M := M) (t₀ := r₁) hR
    (by dsimp [M]; omega) (by dsimp [M]; omega) hΨ (le_of_lt hγ_pos) with ⟨hg₀_B, hg₀_A⟩
  rcases pullReflectedBox_osc_bounds (M := M) hR
    (by dsimp [M]; omega) (by dsimp [M]; omega) hΦ (le_of_lt hγ_pos) with ⟨hfR_B, hfR_A⟩
  rcases pullForwardBox_osc_bounds (M := M) (t₀ := r₁ + τ) hR
    (by dsimp [M]; omega) (by dsimp [M]; omega) hΨ (le_of_lt hγ_pos) with ⟨hgT_B, hgT_A⟩
  have hS₁M : R + 1 + S₁ < M := by dsimp [M]; omega
  have hS₂M : R + 1 + S₂ < M := by dsimp [M]; omega
  have hr₁M : R + 1 + 2 * r₁ < M := by dsimp [M]; omega
  have hτM : R + 1 + r₁ + τ + r₂ < M := by dsimp [M]; omega
  have hμΦ_diff :
      |wilsonExpectation N L₁ β (liftLocalMultiTimeObservable Φ x₁) -
          wilsonExpectation N L₂ β (liftLocalMultiTimeObservable Φ x₂)| ≤
        ((2 * localBoxOscSum Φ * Real.sqrt (72 * β)) / (1 - Real.sqrt (72 * β))) *
          Real.exp (-γ * (R : ℝ)) := by
    have heq1 : (fun U : GaugeConfig N L₁ => f₀ (restrictToBox (multiBoxAnchor R r₁ x₁) U)) =
        liftLocalMultiTimeObservable Φ x₁ :=
      funext fun U => (pullMultiTimeBox_restrict_eq hS₁M hS₂M hr₁M hτM hΦ hΨ x₁ U).1
    have heq2 : (fun U : GaugeConfig N L₂ => f₀ (restrictToBox (multiBoxAnchor R r₁ x₂) U)) =
        liftLocalMultiTimeObservable Φ x₂ :=
      funext fun U => (pullMultiTimeBox_restrict_eq hS₁M hS₂M hr₁M hτM hΦ hΨ x₂ U).1
    rw [← heq1, ← heq2]
    have hcmp := abs_wilsonExpectation_restrictToBox_sub_le (N := N) (M := M) hN
      (multiBoxAnchor R r₁ x₁) (multiBoxAnchor R r₁ x₂) hML₁ hML₂
      (le_of_lt hβ_pos) (le_of_lt hγ_pos) hρ_lt1 hf₀_cont
    calc
      |wilsonExpectation N L₁ β (fun U => f₀ (restrictToBox (multiBoxAnchor R r₁ x₁) U)) -
          wilsonExpectation N L₂ β (fun U => f₀ (restrictToBox (multiBoxAnchor R r₁ x₂) U))|
          ≤ 2 * (0 + ((72 * β * Real.exp γ) / (1 - 72 * β * Real.exp γ)) *
              (localBoxOscSum Φ * Real.exp (-γ * (R : ℝ)))) := by
            refine le_trans hcmp ?_
            rw [hf₀_B]
            exact mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hf₀_A hratio_nn)) (by norm_num)
      _ = ((2 * localBoxOscSum Φ * Real.sqrt (72 * β)) / (1 - Real.sqrt (72 * β))) *
            Real.exp (-γ * (R : ℝ)) := by rw [hρ_eq]; ring
  have hμΨ_diff :
      |wilsonExpectation N L₁ β (liftLocalMultiTimeObservable Ψ x₁) -
          wilsonExpectation N L₂ β (liftLocalMultiTimeObservable Ψ x₂)| ≤
        ((2 * localBoxOscSum Ψ * Real.sqrt (72 * β)) / (1 - Real.sqrt (72 * β))) *
          Real.exp (-γ * (R : ℝ)) := by
    have heq1 : (fun U : GaugeConfig N L₁ => g₀ (restrictToBox (multiBoxAnchor R r₁ x₁) U)) =
        liftLocalMultiTimeObservable Ψ x₁ :=
      funext fun U => (pullMultiTimeBox_restrict_eq hS₁M hS₂M hr₁M hτM hΦ hΨ x₁ U).2.1
    have heq2 : (fun U : GaugeConfig N L₂ => g₀ (restrictToBox (multiBoxAnchor R r₁ x₂) U)) =
        liftLocalMultiTimeObservable Ψ x₂ :=
      funext fun U => (pullMultiTimeBox_restrict_eq hS₁M hS₂M hr₁M hτM hΦ hΨ x₂ U).2.1
    rw [← heq1, ← heq2]
    have hcmp := abs_wilsonExpectation_restrictToBox_sub_le (N := N) (M := M) hN
      (multiBoxAnchor R r₁ x₁) (multiBoxAnchor R r₁ x₂) hML₁ hML₂
      (le_of_lt hβ_pos) (le_of_lt hγ_pos) hρ_lt1 hg₀_cont
    calc
      |wilsonExpectation N L₁ β (fun U => g₀ (restrictToBox (multiBoxAnchor R r₁ x₁) U)) -
          wilsonExpectation N L₂ β (fun U => g₀ (restrictToBox (multiBoxAnchor R r₁ x₂) U))|
          ≤ 2 * (0 + ((72 * β * Real.exp γ) / (1 - 72 * β * Real.exp γ)) *
              (localBoxOscSum Ψ * Real.exp (-γ * (R : ℝ)))) := by
            refine le_trans hcmp ?_
            rw [hg₀_B]
            exact mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg₀_A hratio_nn)) (by norm_num)
      _ = ((2 * localBoxOscSum Ψ * Real.sqrt (72 * β)) / (1 - Real.sqrt (72 * β))) *
            Real.exp (-γ * (R : ℝ)) := by rw [hρ_eq]; ring
  have hprod_diff :
      |wilsonExpectation N L₁ β
          (fun U => liftLocalMultiTimeObservable Φ x₁ (siteReflectConfig U) *
            liftLocalMultiTimeObservable Ψ x₁ (timeShiftConfig (τ : ZMod (L₁ 0)) U)) -
        wilsonExpectation N L₂ β
          (fun U => liftLocalMultiTimeObservable Φ x₂ (siteReflectConfig U) *
            liftLocalMultiTimeObservable Ψ x₂ (timeShiftConfig (τ : ZMod (L₂ 0)) U))| ≤
        ((2 * (localBoxSupNorm Ψ * localBoxOscSum Φ + localBoxSupNorm Φ * localBoxOscSum Ψ) *
          Real.sqrt (72 * β)) / (1 - Real.sqrt (72 * β))) * Real.exp (-γ * (R : ℝ)) := by
    let fp : GaugeConfig N (Lbox M) → ℝ := fun W => fRefl W * gTau W
    have hfp_cont : Continuous fp := hfR_cont.mul hgT_cont
    have heq1 : (fun U : GaugeConfig N L₁ => fp (restrictToBox (multiBoxAnchor R r₁ x₁) U)) =
        fun U => liftLocalMultiTimeObservable Φ x₁ (siteReflectConfig U) *
          liftLocalMultiTimeObservable Ψ x₁ (timeShiftConfig (τ : ZMod (L₁ 0)) U) := by
      funext U
      rcases pullMultiTimeBox_restrict_eq hS₁M hS₂M hr₁M hτM hΦ hΨ x₁ U with ⟨_, _, h1, h2⟩
      dsimp only [fp, fRefl, gTau]
      rw [h1, h2]
    have heq2 : (fun U : GaugeConfig N L₂ => fp (restrictToBox (multiBoxAnchor R r₁ x₂) U)) =
        fun U => liftLocalMultiTimeObservable Φ x₂ (siteReflectConfig U) *
          liftLocalMultiTimeObservable Ψ x₂ (timeShiftConfig (τ : ZMod (L₂ 0)) U) := by
      funext U
      rcases pullMultiTimeBox_restrict_eq hS₁M hS₂M hr₁M hτM hΦ hΨ x₂ U with ⟨_, _, h1, h2⟩
      dsimp only [fp, fRefl, gTau]
      rw [h1, h2]
    rw [← heq1, ← heq2]
    have hfp_osc : ∀ e : Link4D (Lbox M),
        linkOsc e fp ≤ localBoxSupNorm Ψ * linkOsc e fRefl + localBoxSupNorm Φ * linkOsc e gTau :=
      fun e => linkOsc_mul_le_weighted_multi e hfR_cont hgT_cont
        (fun W => abs_le_localBoxSupNorm_multi hΦ.continuous _)
        (fun W => abs_le_localBoxSupNorm_multi hΨ.continuous _)
    have hfp_B :
        ∑ b ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => ¬IsInteriorBoxLink e),
          linkOsc b fp ≤ 0 := by
      calc
        ∑ b ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => ¬IsInteriorBoxLink e),
            linkOsc b fp
            ≤ ∑ b ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => ¬IsInteriorBoxLink e),
                (localBoxSupNorm Ψ * linkOsc b fRefl + localBoxSupNorm Φ * linkOsc b gTau) :=
              Finset.sum_le_sum fun b _ => hfp_osc b
        _ = 0 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hfR_B, hgT_B]
            ring
    have hfp_A :
        ∑ e ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => IsInteriorBoxLink e),
          Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e fp ≤
        (localBoxSupNorm Ψ * localBoxOscSum Φ + localBoxSupNorm Φ * localBoxOscSum Ψ) *
          Real.exp (-γ * (R : ℝ)) := by
      calc
        ∑ e ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => IsInteriorBoxLink e),
            Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e fp
            ≤ ∑ e ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => IsInteriorBoxLink e),
                (localBoxSupNorm Ψ * (Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e fRefl) +
                  localBoxSupNorm Φ * (Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e gTau)) := by
              refine Finset.sum_le_sum fun e _ => ?_
              have hm := mul_le_mul_of_nonneg_left (hfp_osc e)
                (le_of_lt (Real.exp_pos (-γ * (boxBoundaryDist e.1 : ℝ))))
              linarith
        _ = localBoxSupNorm Ψ *
              (∑ e ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => IsInteriorBoxLink e),
                Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e fRefl) +
            localBoxSupNorm Φ *
              (∑ e ∈ (Finset.univ : Finset (Link4D (Lbox M))).filter (fun e => IsInteriorBoxLink e),
                Real.exp (-γ * (boxBoundaryDist e.1 : ℝ)) * linkOsc e gTau) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ localBoxSupNorm Ψ * (localBoxOscSum Φ * Real.exp (-γ * (R : ℝ))) +
              localBoxSupNorm Φ * (localBoxOscSum Ψ * Real.exp (-γ * (R : ℝ))) :=
            add_le_add
              (mul_le_mul_of_nonneg_left hfR_A (localBoxSupNorm_nonneg_multi hΨ.continuous))
              (mul_le_mul_of_nonneg_left hgT_A (localBoxSupNorm_nonneg_multi hΦ.continuous))
        _ = (localBoxSupNorm Ψ * localBoxOscSum Φ + localBoxSupNorm Φ * localBoxOscSum Ψ) *
              Real.exp (-γ * (R : ℝ)) := by ring
    have hcmp := abs_wilsonExpectation_restrictToBox_sub_le (N := N) (M := M) hN
      (multiBoxAnchor R r₁ x₁) (multiBoxAnchor R r₁ x₂) hML₁ hML₂
      (le_of_lt hβ_pos) (le_of_lt hγ_pos) hρ_lt1 hfp_cont
    calc
      |wilsonExpectation N L₁ β (fun U => fp (restrictToBox (multiBoxAnchor R r₁ x₁) U)) -
          wilsonExpectation N L₂ β (fun U => fp (restrictToBox (multiBoxAnchor R r₁ x₂) U))|
          ≤ 2 * (0 + ((72 * β * Real.exp γ) / (1 - 72 * β * Real.exp γ)) *
              ((localBoxSupNorm Ψ * localBoxOscSum Φ + localBoxSupNorm Φ * localBoxOscSum Ψ) *
                Real.exp (-γ * (R : ℝ)))) := by
            refine le_trans hcmp ?_
            exact mul_le_mul_of_nonneg_left
              (add_le_add hfp_B (mul_le_mul_of_nonneg_left hfp_A hratio_nn)) (by norm_num)
      _ = ((2 * (localBoxSupNorm Ψ * localBoxOscSum Φ + localBoxSupNorm Φ * localBoxOscSum Ψ) *
            Real.sqrt (72 * β)) / (1 - Real.sqrt (72 * β))) * Real.exp (-γ * (R : ℝ)) := by
            rw [hρ_eq]; ring
  have hmean_le : ∀ {S r : ℕ} [NeZero S] {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
      {Θ : GaugeConfig N (Lbox S) → ℝ} (_hΘ : IsLocalMultiTimeBoxObservable r Θ) (x : Site4D L),
      |wilsonExpectation N L β (liftLocalMultiTimeObservable Θ x)| ≤ localBoxSupNorm Θ := by
    intro S r _ L _ Θ hΘ x
    have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
    unfold wilsonExpectation
    rw [abs_div, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    calc
      |∫ U : GaugeConfig N L, liftLocalMultiTimeObservable Θ x U * boltzmannWeight β U
          ∂(configHaar N L)|
          ≤ ∫ U : GaugeConfig N L, |liftLocalMultiTimeObservable Θ x U * boltzmannWeight β U|
              ∂(configHaar N L) := by
            simpa only [Real.norm_eq_abs] using
              (norm_integral_le_integral_norm
                (fun U : GaugeConfig N L =>
                  liftLocalMultiTimeObservable Θ x U * boltzmannWeight β U))
      _ ≤ ∫ _U : GaugeConfig N L, localBoxSupNorm Θ * boltzmannWeight β _U
            ∂(configHaar N L) := by
            refine integral_mono
              (((continuous_liftLocalMultiTimeObservable hΘ x).mul
                (continuous_boltzmannWeight β)).abs.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)) fun U => ?_
            rw [abs_mul, abs_of_pos (boltzmannWeight_pos β U)]
            exact mul_le_mul_of_nonneg_right
              (abs_le_localBoxSupNorm_multi hΘ.continuous _)
              (le_of_lt (boltzmannWeight_pos β U))
      _ = localBoxSupNorm Θ * partitionFunction N L β := by
            rw [integral_const_mul]; rfl
  rw [osCrossCorrelator_eq_sub_mul β
      (continuous_liftLocalMultiTimeObservable hΦ x₁)
      (continuous_liftLocalMultiTimeObservable hΨ x₁) τ,
    osCrossCorrelator_eq_sub_mul β
      (continuous_liftLocalMultiTimeObservable hΦ x₂)
      (continuous_liftLocalMultiTimeObservable hΨ x₂) τ]
  set μΦ₁ := wilsonExpectation N L₁ β (liftLocalMultiTimeObservable Φ x₁)
  set μΦ₂ := wilsonExpectation N L₂ β (liftLocalMultiTimeObservable Φ x₂)
  set μΨ₁ := wilsonExpectation N L₁ β (liftLocalMultiTimeObservable Ψ x₁)
  set μΨ₂ := wilsonExpectation N L₂ β (liftLocalMultiTimeObservable Ψ x₂)
  set E₁ := wilsonExpectation N L₁ β
    (fun U => liftLocalMultiTimeObservable Φ x₁ (siteReflectConfig U) *
      liftLocalMultiTimeObservable Ψ x₁ (timeShiftConfig (τ : ZMod (L₁ 0)) U))
  set E₂ := wilsonExpectation N L₂ β
    (fun U => liftLocalMultiTimeObservable Φ x₂ (siteReflectConfig U) *
      liftLocalMultiTimeObservable Ψ x₂ (timeShiftConfig (τ : ZMod (L₂ 0)) U))
  have hmul_diff :
      |μΦ₁ * μΨ₁ - μΦ₂ * μΨ₂| ≤
        localBoxSupNorm Ψ * |μΦ₁ - μΦ₂| + localBoxSupNorm Φ * |μΨ₁ - μΨ₂| := by
    calc
      |μΦ₁ * μΨ₁ - μΦ₂ * μΨ₂|
          = |(μΦ₁ - μΦ₂) * μΨ₁ + μΦ₂ * (μΨ₁ - μΨ₂)| := by ring_nf
      _ ≤ |(μΦ₁ - μΦ₂) * μΨ₁| + |μΦ₂ * (μΨ₁ - μΨ₂)| := abs_add_le _ _
      _ = |μΨ₁| * |μΦ₁ - μΦ₂| + |μΦ₂| * |μΨ₁ - μΨ₂| := by
          rw [abs_mul, abs_mul, mul_comm |μΦ₁ - μΦ₂|]
      _ ≤ localBoxSupNorm Ψ * |μΦ₁ - μΦ₂| + localBoxSupNorm Φ * |μΨ₁ - μΨ₂| :=
          add_le_add
            (mul_le_mul_of_nonneg_right (hmean_le hΨ x₁) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (hmean_le hΦ x₂) (abs_nonneg _))
  calc
    |(E₁ - μΦ₁ * μΨ₁) - (E₂ - μΦ₂ * μΨ₂)|
        = |(E₁ - E₂) - (μΦ₁ * μΨ₁ - μΦ₂ * μΨ₂)| := by ring_nf
    _ ≤ |E₁ - E₂| + |μΦ₁ * μΨ₁ - μΦ₂ * μΨ₂| := abs_sub _ _
    _ ≤ |E₁ - E₂| + (localBoxSupNorm Ψ * |μΦ₁ - μΦ₂| + localBoxSupNorm Φ * |μΨ₁ - μΨ₂|) :=
        add_le_add le_rfl hmul_diff
    _ ≤ ((2 * (localBoxSupNorm Ψ * localBoxOscSum Φ + localBoxSupNorm Φ * localBoxOscSum Ψ) *
          Real.sqrt (72 * β)) / (1 - Real.sqrt (72 * β))) * Real.exp (-γ * (R : ℝ)) +
        (localBoxSupNorm Ψ *
            (((2 * localBoxOscSum Φ * Real.sqrt (72 * β)) / (1 - Real.sqrt (72 * β))) *
              Real.exp (-γ * (R : ℝ))) +
          localBoxSupNorm Φ *
            (((2 * localBoxOscSum Ψ * Real.sqrt (72 * β)) / (1 - Real.sqrt (72 * β))) *
              Real.exp (-γ * (R : ℝ)))) :=
        add_le_add hprod_diff
          (add_le_add
            (mul_le_mul_of_nonneg_left hμΦ_diff (localBoxSupNorm_nonneg_multi hΨ.continuous))
            (mul_le_mul_of_nonneg_left hμΨ_diff (localBoxSupNorm_nonneg_multi hΦ.continuous)))
    _ = multiTimeCrossCauchyConst β Φ Ψ * Real.exp (-dobrushinMassGap β * (R : ℝ)) := by
        unfold multiTimeCrossCauchyConst
        dsimp only [γ]
        ring

/-- **Canonical Infinite-Volume 4D `SU(N)` `ℤ⁴` Vacuum-Subtracted OS Sesquilinear Inner Product
`⟨P_{Ω^⊥} Φ, T_{ℤ⁴}^τ P_{Ω^⊥} Ψ⟩_{ℋ_OS}`**:
Defined directly (with zero choice of subsequence) as the Cauchy limit of `osCrossCorrelator`
along `evenHypercubicTorus k = (2(k + 1))⁴`. -/
noncomputable def infiniteVolumeOSCrossCorrelator (N : ℕ) {S₁ S₂ : ℕ} [NeZero S₁] [NeZero S₂]
    (β : ℝ) (Φ : GaugeConfig N (Lbox S₁) → ℝ) (Ψ : GaugeConfig N (Lbox S₂) → ℝ) (τ : ℕ) : ℝ :=
  limUnder atTop fun k : ℕ =>
    osCrossCorrelator N (evenHypercubicTorus k) β
      (liftLocalMultiTimeObservable Φ (fun _ => 0))
      (liftLocalMultiTimeObservable Ψ (fun _ => 0)) τ

/-- **Canonical Infinite-Volume 4D `SU(N)` `ℤ⁴` Diagonal OS Semigroup Matrix Element
`⟨P_{Ω^⊥} Φ, T_{ℤ⁴}^τ P_{Ω^⊥} Φ⟩_{ℋ_OS}`** (with `τ = 0` giving `‖P_{Ω^⊥} Φ‖_{ℋ_OS(ℤ⁴)}²`). -/
noncomputable def infiniteVolumeOSCorrelator (N : ℕ) {S : ℕ} [NeZero S]
    (β : ℝ) (Φ : GaugeConfig N (Lbox S) → ℝ) (τ : ℕ) : ℝ :=
  infiniteVolumeOSCrossCorrelator N β Φ Φ τ

theorem tendsto_evenHypercubicTorus_infiniteVolumeOSCrossCorrelator
    {N S₁ S₂ r₁ r₂ : ℕ} [NeZero S₁] [NeZero S₂] (hN : 1 ≤ N)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    {Φ : GaugeConfig N (Lbox S₁) → ℝ} (hΦ : IsLocalMultiTimeBoxObservable r₁ Φ)
    {Ψ : GaugeConfig N (Lbox S₂) → ℝ} (hΨ : IsLocalMultiTimeBoxObservable r₂ Ψ)
    (τ : ℕ) :
    Tendsto
      (fun k : ℕ =>
        osCrossCorrelator N (evenHypercubicTorus k) β
          (liftLocalMultiTimeObservable Φ (fun _ => 0))
          (liftLocalMultiTimeObservable Ψ (fun _ => 0)) τ)
      atTop
      (nhds (infiniteVolumeOSCrossCorrelator N β Φ Ψ τ)) := by
  let u : ℕ → ℝ := fun k =>
    osCrossCorrelator N (evenHypercubicTorus k) β
      (liftLocalMultiTimeObservable Φ (fun _ => 0))
      (liftLocalMultiTimeObservable Ψ (fun _ => 0)) τ
  set C : ℝ := multiTimeCrossCauchyConst β Φ Ψ
  set m : ℝ := dobrushinMassGap β
  have hm_pos : 0 < m := dobrushinMassGap_pos hβ_pos hβ_lt
  have hexp0 : Tendsto (fun R : ℕ => Real.exp (-m * (R : ℝ))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop)
  have hCexp0 : Tendsto (fun R : ℕ => C * Real.exp (-m * (R : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hexp0
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp hCexp0) ε hε
    let R : ℕ := max R₀ 1
    have hR1 : 1 ≤ R := Nat.le_max_right R₀ 1
    have hR_lt : C * Real.exp (-m * (R : ℝ)) < ε := by
      have hdist := hR₀ R (Nat.le_max_left R₀ 1)
      rw [Real.dist_eq, sub_zero] at hdist
      exact lt_of_le_of_lt (le_abs_self _) hdist
    refine ⟨R + max S₁ S₂ + 2 * r₁ + r₂ + τ + 1, fun k₁ hk₁ k₂ hk₂ => ?_⟩
    rw [Real.dist_eq]
    have hML₁ : ∀ μ : Fin 4,
        2 * R + max S₁ S₂ + 2 * r₁ + r₂ + τ + 2 ≤ evenHypercubicTorus k₁ μ := fun _ => by
      dsimp [evenHypercubicTorus]; omega
    have hML₂ : ∀ μ : Fin 4,
        2 * R + max S₁ S₂ + 2 * r₁ + r₂ + τ + 2 ≤ evenHypercubicTorus k₂ μ := fun _ => by
      dsimp [evenHypercubicTorus]; omega
    exact lt_of_le_of_lt
      (abs_osCrossCorrelator_liftLocal_sub_le
        hN hβ_pos hβ_lt hΦ hΨ τ hR1 hML₁ hML₂ (fun _ => 0) (fun _ => 0))
      hR_lt
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  unfold infiniteVolumeOSCrossCorrelator
  change Tendsto u atTop (nhds (limUnder atTop u))
  rwa [hg.limUnder_eq]

/-- **Universal Subsequence-Free Thermodynamic Convergence for Arbitrary `C⁰` Local Multi-Time OS
Cross-Correlators on `ℤ⁴` (`0 < β < 1 / 72`)**: -/
theorem tendsto_infiniteVolumeOSCrossCorrelator_of_exhausting
    {N S₁ S₂ r₁ r₂ : ℕ} [NeZero S₁] [NeZero S₂] (hN : 1 ≤ N)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    {Φ : GaugeConfig N (Lbox S₁) → ℝ} (hΦ : IsLocalMultiTimeBoxObservable r₁ Φ)
    {Ψ : GaugeConfig N (Lbox S₂) → ℝ} (hΨ : IsLocalMultiTimeBoxObservable r₂ Ψ)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (hL_top : ∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop)
    (xseq : ∀ k, Site4D (Lseq k)) (τ : ℕ) :
    Tendsto
      (fun k =>
        osCrossCorrelator N (Lseq k) β
          (liftLocalMultiTimeObservable Φ (xseq k))
          (liftLocalMultiTimeObservable Ψ (xseq k)) τ)
      atTop
      (nhds (infiniteVolumeOSCrossCorrelator N β Φ Ψ τ)) := by
  set C : ℝ := multiTimeCrossCauchyConst β Φ Ψ
  set m : ℝ := dobrushinMassGap β
  have hm_pos : 0 < m := dobrushinMassGap_pos hβ_pos hβ_lt
  have hexp0 : Tendsto (fun R : ℕ => Real.exp (-m * (R : ℝ))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop)
  have hCexp0 : Tendsto (fun R : ℕ => C * Real.exp (-m * (R : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hexp0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp hCexp0) ε hε
  let R : ℕ := max R₀ 1
  have hR1 : 1 ≤ R := Nat.le_max_right R₀ 1
  have hR_lt : C * Real.exp (-m * (R : ℝ)) < ε := by
    have hdist := hR₀ R (Nat.le_max_left R₀ 1)
    rw [Real.dist_eq, sub_zero] at hdist
    exact lt_of_le_of_lt (le_abs_self _) hdist
  have hev : ∀ᶠ k in atTop,
      ∀ μ : Fin 4, 2 * R + max S₁ S₂ + 2 * r₁ + r₂ + τ + 2 ≤ Lseq k μ :=
    Filter.eventually_all.mpr fun μ =>
      (hL_top μ).eventually_ge_atTop (2 * R + max S₁ S₂ + 2 * r₁ + r₂ + τ + 2)
  have hlim_ref :=
    tendsto_evenHypercubicTorus_infiniteVolumeOSCrossCorrelator hN hβ_pos hβ_lt hΦ hΨ τ
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨K₀, fun k hk => ?_⟩
  rw [Real.dist_eq]
  have hdiff_le :
      |osCrossCorrelator N (Lseq k) β
          (liftLocalMultiTimeObservable Φ (xseq k))
          (liftLocalMultiTimeObservable Ψ (xseq k)) τ -
        infiniteVolumeOSCrossCorrelator N β Φ Ψ τ| ≤
        C * Real.exp (-m * (R : ℝ)) := by
    refine le_of_tendsto ((tendsto_const_nhds.sub hlim_ref).abs) ?_
    filter_upwards [eventually_ge_atTop (R + max S₁ S₂ + 2 * r₁ + r₂ + τ + 1)] with j hj
    have hML₂ : ∀ μ : Fin 4,
        2 * R + max S₁ S₂ + 2 * r₁ + r₂ + τ + 2 ≤ evenHypercubicTorus j μ := fun _ => by
      dsimp [evenHypercubicTorus]; omega
    exact abs_osCrossCorrelator_liftLocal_sub_le
      hN hβ_pos hβ_lt hΦ hΨ τ hR1 (hK₀ k hk) hML₂ (xseq k) (fun _ => 0)
  exact lt_of_le_of_lt hdiff_le hR_lt

/-- **Self-Improved Unit-Prefactor Infinite-Volume `ℤ⁴` Diagonal OS Hilbert-Norm Contraction across
Arbitrary Multi-Time Channels (`0 < β < 1 / 72`)**:
Every `C⁰` local multi-time positive-window box observable `Φ : GaugeConfig N (Lbox S) → ℝ` of
temporal depth `r < S` obeys:
1. Subsequence-free convergence along every exhausting 4D torus sequence `Lseq → ∞⁴`;
2. `IsStieltjesHankelPositiveCorrelator (infiniteVolumeOSCorrelator N β Φ)`,
   `IsContinuumOSCorrelator`, and `Antitone`;
3. **Exact unit-prefactor OS Hilbert-norm contraction at the doubled rate `m(β) = -ln(72 β) > 0`**:
   `∀ τ : ℕ, 0 ≤ infiniteVolumeOSCorrelator N β Φ τ ∧
      infiniteVolumeOSCorrelator N β Φ τ ≤ infiniteVolumeOSCorrelator N β Φ 0 * (72 * β) ^ τ`. -/
theorem infiniteVolumeOSCorrelator_stieltjes_and_sharp_massGap
    {N S r : ℕ} [NeZero S] (hN : 1 ≤ N)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    {Φ : GaugeConfig N (Lbox S) → ℝ} (hΦ : IsLocalMultiTimeBoxObservable r Φ) :
    (∀ (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)],
      (∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop) →
      ∀ (xseq : ∀ k, Site4D (Lseq k)) (τ : ℕ),
        Tendsto
          (fun k =>
            osCorrelator N (Lseq k) β (liftLocalMultiTimeObservable Φ (xseq k)) τ)
          atTop
          (nhds (infiniteVolumeOSCorrelator N β Φ τ))) ∧
    0 < -Real.log (72 * β) ∧
    IsStieltjesHankelPositiveCorrelator (infiniteVolumeOSCorrelator N β Φ) ∧
    IsContinuumOSCorrelator (infiniteVolumeOSCorrelator N β Φ) ∧
    Antitone (infiniteVolumeOSCorrelator N β Φ) ∧
    (∀ τ : ℕ,
      0 ≤ infiniteVolumeOSCorrelator N β Φ τ ∧
        infiniteVolumeOSCorrelator N β Φ τ ≤
          infiniteVolumeOSCorrelator N β Φ 0 * (72 * β) ^ τ) := by
  have hconv : ∀ (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)],
      (∀ μ : Fin 4, Tendsto (fun k => Lseq k μ) atTop atTop) →
      ∀ (xseq : ∀ k, Site4D (Lseq k)) (τ : ℕ),
        Tendsto
          (fun k => osCorrelator N (Lseq k) β (liftLocalMultiTimeObservable Φ (xseq k)) τ)
          atTop
          (nhds (infiniteVolumeOSCorrelator N β Φ τ)) := fun Lseq _ hL xseq τ =>
    tendsto_infiniteVolumeOSCrossCorrelator_of_exhausting hN hβ_pos hβ_lt hΦ hΦ Lseq hL xseq τ
  have h72_pos : 0 < 72 * β := by linarith
  have h72_lt1 : 72 * β < 1 := by linarith
  have hm_pos : 0 < -Real.log (72 * β) := neg_pos.mpr (Real.log_neg h72_pos h72_lt1)
  let Lref : ℕ → Fin 4 → ℕ := evenHypercubicTorus
  have hlim_ref : ∀ τ : ℕ,
      Tendsto
        (fun k => osCorrelator N (Lref k) β (liftLocalMultiTimeObservable Φ (fun _ => 0)) τ)
        atTop
        (nhds (infiniteVolumeOSCorrelator N β Φ τ)) :=
    tendsto_evenHypercubicTorus_infiniteVolumeOSCrossCorrelator hN hβ_pos hβ_lt hΦ hΦ
  -- Step 1: Stieltjes double-Hankel positivity + boundedness along `Lref`
  have hst : IsStieltjesHankelPositiveCorrelator (infiniteVolumeOSCorrelator N β Φ) := by
    constructor
    · intro K c
      have hsum_lim :
          Tendsto
            (fun k => ∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
              star (c a) * c b *
                (osCorrelator N (Lref k) β
                  (liftLocalMultiTimeObservable Φ (fun _ => 0)) (a.1 + b.1) : ℂ))
            atTop
            (nhds (∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
              star (c a) * c b * (infiniteVolumeOSCorrelator N β Φ (a.1 + b.1) : ℂ))) :=
        tendsto_finsetSum _ fun a _ =>
          tendsto_finsetSum _ fun b _ =>
            tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
              (hlim_ref (a.1 + b.1)))
      have hev : ∀ᶠ k in atTop,
          (∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
            star (c a) * c b *
              (osCorrelator N (Lref k) β
                (liftLocalMultiTimeObservable Φ (fun _ => 0)) (a.1 + b.1) : ℂ)).im = 0 ∧
          0 ≤ (∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
            star (c a) * c b *
              (osCorrelator N (Lref k) β
                (liftLocalMultiTimeObservable Φ (fun _ => 0)) (a.1 + b.1) : ℂ)).re := by
        filter_upwards [eventually_ge_atTop (K + r + 1)] with k hk
        have hrL0 : r < Lref k 0 := by dsimp [Lref, evenHypercubicTorus]; omega
        have hev0 : Lref k 0 = 2 * (k + 1) := rfl
        exact osCorrelator_hankel_sampled_complex_nonneg hev0 β
          (isMultiTimePosWindowObservable_liftLocalMultiTimeObservable hrL0 hΦ (fun _ => 0))
          (fun a : Fin (K + 1) => a.1) (fun a => by omega) c
      exact ⟨tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hsum_lim)
          (tendsto_const_nhds.congr' (hev.mono fun _ h => h.1.symm)),
        ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hsum_lim)
          (hev.mono fun _ h => h.2)⟩
    · intro K c
      have hsum_lim :
          Tendsto
            (fun k => ∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
              star (c a) * c b *
                (osCorrelator N (Lref k) β
                  (liftLocalMultiTimeObservable Φ (fun _ => 0)) (a.1 + b.1 + 1) : ℂ))
            atTop
            (nhds (∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
              star (c a) * c b * (infiniteVolumeOSCorrelator N β Φ (a.1 + b.1 + 1) : ℂ))) :=
        tendsto_finsetSum _ fun a _ =>
          tendsto_finsetSum _ fun b _ =>
            tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
              (hlim_ref (a.1 + b.1 + 1)))
      have hev : ∀ᶠ k in atTop,
          (∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
            star (c a) * c b *
              (osCorrelator N (Lref k) β
                (liftLocalMultiTimeObservable Φ (fun _ => 0)) (a.1 + b.1 + 1) : ℂ)).im = 0 ∧
          0 ≤ (∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
            star (c a) * c b *
              (osCorrelator N (Lref k) β
                (liftLocalMultiTimeObservable Φ (fun _ => 0)) (a.1 + b.1 + 1) : ℂ)).re := by
        filter_upwards [eventually_ge_atTop (K + r + 2)] with k hk
        have hrL0 : r < Lref k 0 := by dsimp [Lref, evenHypercubicTorus]; omega
        have hev0 : Lref k 0 = 2 * (k + 1) := rfl
        exact osCorrelator_shiftedHankel_sampled_complex_nonneg hev0 (by omega)
          (le_of_lt hβ_pos)
          (isMultiTimePosWindowObservable_liftLocalMultiTimeObservable hrL0 hΦ (fun _ => 0))
          (fun a : Fin (K + 1) => a.1) (fun a => by omega) c
      exact ⟨tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hsum_lim)
          (tendsto_const_nhds.congr' (hev.mono fun _ h => h.1.symm)),
        ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hsum_lim)
          (hev.mono fun _ h => h.2)⟩
  have hbdd : ∃ B₀ : ℝ, ∀ τ : ℕ, infiniteVolumeOSCorrelator N β Φ τ ≤ B₀ := by
    refine ⟨4 * (localBoxSupNorm Φ) ^ 2, fun τ => ?_⟩
    refine le_of_tendsto (hlim_ref τ) (Filter.Eventually.of_forall fun k => ?_)
    let F₀ : GaugeConfig N (Lref k) → ℝ := liftLocalMultiTimeObservable Φ (fun _ => 0)
    have hc : Continuous F₀ := continuous_liftLocalMultiTimeObservable hΦ (fun _ => 0)
    have hB : ∀ U, |F₀ U| ≤ localBoxSupNorm Φ :=
      fun U => abs_le_localBoxSupNorm_multi hΦ.continuous _
    refine le_trans (le_abs_self _) ?_
    unfold osCorrelator osCrossCorrelator wilsonCovariance
    have hcs := wilsonExpectation_mul_sq_le_l2 β
      (f := fun U => F₀ (siteReflectConfig U) -
        wilsonExpectation N (Lref k) β (fun U => F₀ (siteReflectConfig U)))
      (g := fun U => F₀ (timeShiftConfig (τ : ZMod (Lref k 0)) U) -
        wilsonExpectation N (Lref k) β
          (fun U => F₀ (timeShiftConfig (τ : ZMod (Lref k 0)) U)))
      ((hc.comp continuous_siteReflectConfig).sub continuous_const)
      ((hc.comp (continuous_timeShiftConfig _)).sub continuous_const)
    change _ ≤ wilsonVariance N (Lref k) β (fun U => F₀ (siteReflectConfig U)) *
        wilsonVariance N (Lref k) β (fun U => F₀ (timeShiftConfig (τ : ZMod (Lref k 0)) U)) at hcs
    rw [wilsonVariance_siteReflectConfig β F₀,
      wilsonVariance_timeShiftConfig β _ F₀] at hcs
    have hv := wilsonVariance_le_four_mul_sq β hc hB
    have hsq :
        (wilsonExpectation N (Lref k) β
          (fun U =>
            (F₀ (siteReflectConfig U) -
              wilsonExpectation N (Lref k) β (fun U => F₀ (siteReflectConfig U))) *
              (F₀ (timeShiftConfig (τ : ZMod (Lref k 0)) U) -
                wilsonExpectation N (Lref k) β
                  (fun U => F₀ (timeShiftConfig (τ : ZMod (Lref k 0)) U))))) ^ 2 ≤
          (4 * (localBoxSupNorm Φ) ^ 2) ^ 2 := by
      calc _ ≤ wilsonVariance N (Lref k) β F₀ * wilsonVariance N (Lref k) β F₀ := hcs
        _ ≤ (4 * (localBoxSupNorm Φ) ^ 2) * (4 * (localBoxSupNorm Φ) ^ 2) :=
            mul_le_mul hv hv (wilsonVariance_nonneg β F₀) (by positivity)
        _ = (4 * (localBoxSupNorm Φ) ^ 2) ^ 2 := (sq _).symm
    have hs := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hs
    exact hs
  rcases hst.isContinuumOSCorrelator_of_bddAbove hbdd with ⟨hOS, hanti⟩
  -- Step 2: Upgrade volume-uniform Dobrushin decay via `hOS.le_mul_pow_of_forall_lt`
  have hsharp : ∀ τ : ℕ,
      0 ≤ infiniteVolumeOSCorrelator N β Φ τ ∧
        infiniteVolumeOSCorrelator N β Φ τ ≤
          infiniteVolumeOSCorrelator N β Φ 0 * (72 * β) ^ τ := by
    intro τ
    refine ⟨hOS.nonneg τ, ?_⟩
    refine hOS.le_mul_pow_of_forall_lt h72_pos h72_lt1 ?_ τ
    intro γ hγ_pos hγ_lt
    have hρ_lt1 : 72 * β * Real.exp γ < 1 := by
      have hexp_lt : Real.exp γ < (72 * β)⁻¹ := by
        rw [← Real.exp_log h72_pos, ← Real.exp_neg]
        exact Real.exp_lt_exp.mpr hγ_lt
      calc 72 * β * Real.exp γ < 72 * β * (72 * β)⁻¹ :=
          mul_lt_mul_of_pos_left hexp_lt h72_pos
        _ = 1 := mul_inv_cancel₀ (ne_of_gt h72_pos)
    refine ⟨((72 * β * Real.exp γ) / (1 - 72 * β * Real.exp γ)) *
        Real.exp (γ * (r : ℝ)) * (localBoxOscSum Φ) ^ 2, ?_⟩
    filter_upwards [eventually_ge_atTop (r + 1)] with K hKr1
    refine le_of_tendsto (hlim_ref K) ?_
    filter_upwards [eventually_ge_atTop (K + r + S + 2)] with k hk
    let L : Fin 4 → ℕ := Lref k
    have hL_eq : ∀ μ : Fin 4, L μ = 2 * (k + 1) := fun _ => rfl
    have hSL : ∀ μ : Fin 4, S ≤ L μ := fun μ => by rw [hL_eq μ]; omega
    let PosSet : Finset (Link4D (Lbox S)) :=
      Finset.univ.filter fun e₀ : Link4D (Lbox S) => IsClosedPosHalfLink r e₀
    let x₀ : Site4D L := fun _ => 0
    have hx₀_upd : Function.update x₀ 0 0 = x₀ := by
      ext ρ; by_cases hρ : ρ = 0 <;> simp [x₀, hρ]
    let embShift : Link4D (Lbox S) → Link4D L := fun e₀ =>
      (timeShiftSite (K : ZMod (L 0)) (embedBoxSite L x₀ e₀.1), e₀.2)
    let embRefl : Link4D (Lbox S) → Link4D L := fun e₀ =>
      reflectPartnerLink (embedBoxLink L x₀ e₀)
    have hemb_inj : Function.Injective (embedBoxLink (M := S) L x₀) := by
      intro ⟨y₁, μ₁⟩ ⟨y₂, μ₂⟩ heq
      rcases Prod.mk.inj heq with ⟨hy, rfl⟩
      refine Prod.ext ?_ rfl
      ext ρ
      have hc := congrArg ZMod.val (congrFun hy ρ)
      simp only [embedBoxSite, x₀, zero_add] at hc
      have h1 : (y₁ ρ).val < L ρ := lt_of_lt_of_le (ZMod.val_lt (y₁ ρ)) (hSL ρ)
      have h2 : (y₂ ρ).val < L ρ := lt_of_lt_of_le (ZMod.val_lt (y₂ ρ)) (hSL ρ)
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hc
      exact ZMod.val_injective S hc
    have hembShift_inj : Function.Injective embShift := by
      intro ⟨y₁, μ₁⟩ ⟨y₂, μ₂⟩ heq
      rcases Prod.mk.inj heq with ⟨hy, rfl⟩
      have hy' : embedBoxSite L x₀ y₁ = embedBoxSite L x₀ y₂ := by
        have h := congrArg (timeShiftSite (-(K : ZMod (L 0)))) hy
        simpa [timeShiftSite_add, timeShiftSite_zero] using h
      exact hemb_inj (Prod.ext hy' rfl)
    have hembRefl_inj : Function.Injective embRefl := by
      intro e₁ e₂ heq
      have h := congrArg reflectPartnerLink heq
      rw [reflectPartnerLink_involutive, reflectPartnerLink_involutive] at h
      exact hemb_inj h
    let B : Finset (Link4D L) := PosSet.image embShift
    let D : Finset (Link4D L) := PosSet.image embRefl
    let H_obs : GaugeConfig N L → ℝ :=
      fun U => liftLocalMultiTimeObservable Φ x₀ (siteReflectConfig U)
    let G_obs : GaugeConfig N L → ℝ :=
      fun U => liftLocalMultiTimeObservable Φ x₀ (timeShiftConfig (K : ZMod (L 0)) U)
    have hH_cont : Continuous H_obs :=
      (continuous_liftLocalMultiTimeObservable hΦ x₀).comp continuous_siteReflectConfig
    have hG_cont : Continuous G_obs :=
      (continuous_liftLocalMultiTimeObservable hΦ x₀).comp (continuous_timeShiftConfig _)
    have hB_dist : ∀ b ∈ B, circleDist (b.1 0) (K : ZMod (L 0)) ≤ r := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨e₀, he₀, rfl⟩
      have he₀_pos : IsClosedPosHalfLink r e₀ := (Finset.mem_filter.mp he₀).2
      have hy0_le : (e₀.1 0).val ≤ r := by
        unfold IsClosedPosHalfLink at he₀_pos; split_ifs at he₀_pos <;> omega
      refine le_trans (min_le_left _ _) ?_
      dsimp only [embShift, timeShiftSite, embedBoxSite, x₀]
      simp only [Function.update_self, zero_add, add_sub_cancel_right]
      rw [ZMod.val_natCast_of_lt (by rw [hL_eq 0]; omega)]
      exact hy0_le
    have hG_indep : ∀ e : Link4D L, e ∉ B →
        ∀ (U : GaugeConfig N L) (V : SUN N), G_obs (Function.update U e V) = G_obs U := by
      intro e he_not U V
      dsimp only [G_obs]
      unfold liftLocalMultiTimeObservable
      rw [hx₀_upd]
      refine hΦ.posWindowNonWrap _ _ fun e₀ he₀ _ => ?_
      have hmem : e₀ ∈ PosSet := Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, he₀⟩
      have hne : embShift e₀ ≠ e := fun h => he_not (Finset.mem_image.mpr ⟨e₀, hmem, h⟩)
      dsimp only [restrictToBox, embedBoxLink]
      rw [timeShiftConfig_apply, timeShiftConfig_apply]
      exact Function.update_of_ne hne V U
    have hH_zero_out_D : ∀ e : Link4D L, e ∉ D → linkOsc e H_obs = 0 := by
      intro e he_not
      refine linkOsc_eq_zero_of_indep e hH_cont fun U V₁ V₂ => ?_
      dsimp only [H_obs]
      unfold liftLocalMultiTimeObservable
      rw [hx₀_upd]
      refine hΦ.posWindowNonWrap _ _ fun e₀ he₀ _ => ?_
      have hmem : e₀ ∈ PosSet := Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, he₀⟩
      have hne : embRefl e₀ ≠ e := fun h => he_not (Finset.mem_image.mpr ⟨e₀, hmem, h⟩)
      have hEq1 : Function.update U e V₁ (embRefl e₀) = U (embRefl e₀) :=
        Function.update_of_ne hne V₁ U
      have hEq2 : Function.update U e V₂ (embRefl e₀) = U (embRefl e₀) :=
        Function.update_of_ne hne V₂ U
      dsimp only [restrictToBox, siteReflectConfig]
      change (if (embedBoxLink L x₀ e₀).2 = 0 then (Function.update U e V₁ (embRefl e₀))⁻¹
          else Function.update U e V₁ (embRefl e₀)) =
        (if (embedBoxLink L x₀ e₀).2 = 0 then (Function.update U e V₂ (embRefl e₀))⁻¹
          else Function.update U e V₂ (embRefl e₀))
      rw [hEq1, hEq2]
    have hDB_disj : ∀ b ∈ B, b ∉ D := by
      intro b hb hD
      rcases Finset.mem_image.mp hb with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp hD with ⟨e₂, he₂, heq⟩
      have he₁_pos : IsClosedPosHalfLink r e₁ := (Finset.mem_filter.mp he₁).2
      have he₂_pos : IsClosedPosHalfLink r e₂ := (Finset.mem_filter.mp he₂).2
      have hy₁_le : (e₁.1 0).val ≤ r := by
        unfold IsClosedPosHalfLink at he₁_pos; split_ifs at he₁_pos <;> omega
      have hb_val : ((embShift e₁).1 0).val = (e₁.1 0).val + K := by
        dsimp only [embShift, timeShiftSite, embedBoxSite, x₀]
        simp only [Function.update_self, zero_add, ← Nat.cast_add]
        exact ZMod.val_natCast_of_lt (by rw [hL_eq 0]; omega)
      have hd_val : ((embRefl e₂).1 0).val = 0 ∨ L 0 - r ≤ ((embRefl e₂).1 0).val := by
        dsimp only [embRefl, embedBoxLink]
        unfold IsClosedPosHalfLink at he₂_pos
        unfold reflectPartnerLink
        by_cases hμ : e₂.2 = 0
        · simp only [hμ, ↓reduceIte] at he₂_pos ⊢
          right
          simp only [siteReflectShift, embedBoxSite, x₀, Function.update_self, zero_add]
          rw [zmod_val_neg_sub_one,
            ZMod.val_natCast_of_lt (show (e₂.1 0).val < L 0 by rw [hL_eq 0]; omega)]
          have hL0 := hL_eq 0
          omega
        · simp only [hμ, ↓reduceIte] at he₂_pos ⊢
          simp only [siteReflect, embedBoxSite, x₀, Function.update_self, zero_add]
          rcases Nat.eq_zero_or_pos (e₂.1 0).val with hz0 | hz_pos
          · left; simp [hz0]
          · right
            have hv_pos : 1 ≤ ((e₂.1 0).val : ZMod (L 0)).val := by
              rw [ZMod.val_natCast_of_lt (show (e₂.1 0).val < L 0 by rw [hL_eq 0]; omega)]
              exact hz_pos
            rw [zmod_val_neg_of_pos hv_pos,
              ZMod.val_natCast_of_lt (show (e₂.1 0).val < L 0 by rw [hL_eq 0]; omega)]
            omega
      have heq_val : ((embRefl e₂).1 0).val = ((embShift e₁).1 0).val :=
        congrArg (fun link : Link4D L => (link.1 0).val) heq
      have hL0 := hL_eq 0
      rcases hd_val with h0 | hhi <;> omega
    have hH_disj : ∀ b ∈ B, linkOsc b H_obs = 0 :=
      fun b hb => hH_zero_out_D b (hDB_disj b hb)
    have hD_dist : ∀ e ∈ D, K ≤ circleDist (e.1 0) (K : ZMod (L 0)) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
      have he₀_pos : IsClosedPosHalfLink r e₀ := (Finset.mem_filter.mp he₀).2
      -- Write `(embRefl e₀).1 0 = -((j : ℕ) : ZMod (L 0))` for `0 ≤ j ≤ r`
      have hj_ex : ∃ j : ℕ, j ≤ r ∧ ((embRefl e₀).1 0) = -((j : ℕ) : ZMod (L 0)) := by
        dsimp only [embRefl, embedBoxLink]
        unfold IsClosedPosHalfLink at he₀_pos
        unfold reflectPartnerLink
        by_cases hμ : e₀.2 = 0
        · simp only [hμ, ↓reduceIte] at he₀_pos ⊢
          refine ⟨(e₀.1 0).val + 1, by omega, ?_⟩
          simp only [siteReflectShift, embedBoxSite, x₀, Function.update_self, zero_add]
          push_cast; ring
        · simp only [hμ, ↓reduceIte] at he₀_pos ⊢
          refine ⟨(e₀.1 0).val, he₀_pos, ?_⟩
          simp only [siteReflect, embedBoxSite, x₀, Function.update_self, zero_add]
      rcases hj_ex with ⟨j, hj_le, hj_eq⟩
      rw [hj_eq]
      unfold circleDist
      have hL0 := hL_eq 0
      have h1_arg : -((j : ℕ) : ZMod (L 0)) - (K : ZMod (L 0)) =
          -(((K + j : ℕ) : ZMod (L 0))) := by push_cast; ring
      have h2_arg : (K : ZMod (L 0)) - -((j : ℕ) : ZMod (L 0)) =
          ((K + j : ℕ) : ZMod (L 0)) := by push_cast; ring
      rw [h1_arg, h2_arg]
      have hKj_lt : K + j < L 0 := by omega
      have hKj_pos : 1 ≤ (((K + j : ℕ) : ZMod (L 0))).val := by
        rw [ZMod.val_natCast_of_lt hKj_lt]; omega
      rw [zmod_val_neg_of_pos hKj_pos, ZMod.val_natCast_of_lt hKj_lt]
      omega
    have hG_osc_sum : ∑ b ∈ B, linkOsc b G_obs ≤ localBoxOscSum Φ := by
      rw [Finset.sum_image fun a _ b _ h => hembShift_inj h]
      calc ∑ e₀ ∈ PosSet, linkOsc (embShift e₀) G_obs
          ≤ ∑ e₀ ∈ PosSet, linkOsc e₀ Φ := by
            refine Finset.sum_le_sum fun e₀ _ => ?_
            rw [linkOsc_le_iff _ hG_cont (linkOsc_nonneg e₀ hΦ.continuous)]
            intro U V₁ V₂
            have hupd : ∀ V : SUN N,
                G_obs (Function.update U (embShift e₀) V) =
                  Φ (Function.update
                    (restrictToBox x₀ (timeShiftConfig (K : ZMod (L 0)) U)) e₀ V) := fun V => by
              dsimp only [G_obs]
              unfold liftLocalMultiTimeObservable
              rw [hx₀_upd]
              congr 1; funext e'
              by_cases h : e' = e₀
              · subst h; simp [restrictToBox, embedBoxLink, timeShiftConfig_apply, embShift]
              · have hne : embShift e' ≠ embShift e₀ := hembShift_inj.ne h
                simp [restrictToBox, embedBoxLink, timeShiftConfig_apply, embShift, h, hne]
            rw [hupd V₁, hupd V₂]
            exact abs_sub_update_le_linkOsc e₀ hΦ.continuous _ V₁ V₂
        _ ≤ localBoxOscSum Φ :=
            Finset.sum_le_univ_sum_of_nonneg fun e₀ => linkOsc_nonneg e₀ hΦ.continuous
    have hH_osc_sum :
        ∑ e ∈ (Finset.univ : Finset (Link4D L)).filter (fun e => e ∉ B),
          Real.exp (-γ * (circleDist (e.1 0) (K : ZMod (L 0)) : ℝ)) * linkOsc e H_obs ≤
        localBoxOscSum Φ * Real.exp (-γ * (K : ℝ)) := by
      have hD_sub : D ⊆ (Finset.univ : Finset (Link4D L)).filter (fun e => e ∉ B) :=
        fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ e, fun hb => hDB_disj e hb he⟩
      rw [← Finset.sum_subset hD_sub]
      · calc
          ∑ e ∈ D, Real.exp (-γ * (circleDist (e.1 0) (K : ZMod (L 0)) : ℝ)) * linkOsc e H_obs
              ≤ ∑ e ∈ D, Real.exp (-γ * (K : ℝ)) * linkOsc e H_obs := by
                refine Finset.sum_le_sum fun e he => ?_
                have hdr : (K : ℝ) ≤ (circleDist (e.1 0) (K : ZMod (L 0)) : ℝ) := by
                  exact_mod_cast hD_dist e he
                exact mul_le_mul_of_nonneg_right
                  (Real.exp_le_exp.mpr (by nlinarith))
                  (linkOsc_nonneg e hH_cont)
          _ = Real.exp (-γ * (K : ℝ)) * ∑ e ∈ D, linkOsc e H_obs := (Finset.mul_sum _ _ _).symm
          _ = Real.exp (-γ * (K : ℝ)) * ∑ e₀ ∈ PosSet, linkOsc (embRefl e₀) H_obs := by
              rw [Finset.sum_image fun a _ b _ h => hembRefl_inj h]
          _ ≤ Real.exp (-γ * (K : ℝ)) * ∑ e₀ ∈ PosSet, linkOsc e₀ Φ := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e₀ _ => ?_)
                (le_of_lt (Real.exp_pos (-γ * (K : ℝ))))
              rw [linkOsc_le_iff _ hH_cont (linkOsc_nonneg e₀ hΦ.continuous)]
              intro U V₁ V₂
              let mapVal : SUN N → SUN N := fun V => if e₀.2 = 0 then V⁻¹ else V
              have hupd : ∀ V : SUN N,
                  H_obs (Function.update U (embRefl e₀) V) =
                    Φ (Function.update (restrictToBox x₀ (siteReflectConfig U)) e₀ (mapVal V)) :=
                fun V => by
                dsimp only [H_obs]
                unfold liftLocalMultiTimeObservable
                rw [hx₀_upd]
                congr 1; funext e'
                by_cases h : e' = e₀
                · subst h
                  simp only [Function.update_self]
                  dsimp only [restrictToBox, siteReflectConfig, mapVal]
                  have hEq : Function.update U (embRefl e') V (embRefl e') = V :=
                    Function.update_self (embRefl e') V U
                  change (if (embedBoxLink L x₀ e').2 = 0 then
                      (Function.update U (embRefl e') V (embRefl e'))⁻¹
                    else Function.update U (embRefl e') V (embRefl e')) = _
                  rw [hEq]; rfl
                · have hne : embRefl e' ≠ embRefl e₀ := hembRefl_inj.ne h
                  simp only [Function.update_of_ne h]
                  dsimp only [restrictToBox, siteReflectConfig]
                  have hEq : Function.update U (embRefl e₀) V (embRefl e') = U (embRefl e') :=
                    Function.update_of_ne hne V U
                  change (if (embedBoxLink L x₀ e').2 = 0 then
                      (Function.update U (embRefl e₀) V (embRefl e'))⁻¹
                    else Function.update U (embRefl e₀) V (embRefl e')) = _
                  rw [hEq]
              rw [hupd V₁, hupd V₂]
              exact abs_sub_update_le_linkOsc e₀ hΦ.continuous _ (mapVal V₁) (mapVal V₂)
          _ ≤ Real.exp (-γ * (K : ℝ)) * localBoxOscSum Φ :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_univ_sum_of_nonneg fun e₀ => linkOsc_nonneg e₀ hΦ.continuous)
                (le_of_lt (Real.exp_pos (-γ * (K : ℝ))))
          _ = localBoxOscSum Φ * Real.exp (-γ * (K : ℝ)) := mul_comm _ _
      · intro e _ he_not
        rw [hH_zero_out_D e he_not, mul_zero]
    have hcov_bd := abs_wilsonCovariance_le_volumeUniformDecay hN
      (le_of_lt hβ_pos) (le_of_lt hγ_pos) hρ_lt1 (K : ZMod (L 0)) r B hB_dist
      hH_cont hG_cont hH_disj hG_indep
    have hratio_nn :
        0 ≤ ((72 * β * Real.exp γ) / (1 - 72 * β * Real.exp γ)) * Real.exp (γ * (r : ℝ)) := by
      have : 0 < 1 - 72 * β * Real.exp γ := by linarith
      positivity
    have hosc_nn : 0 ≤ localBoxOscSum Φ :=
      Finset.sum_nonneg fun e₀ _ => linkOsc_nonneg e₀ hΦ.continuous
    calc
      osCorrelator N L β (liftLocalMultiTimeObservable Φ x₀) K
          ≤ |wilsonCovariance N L β H_obs G_obs| := le_abs_self _
      _ ≤ (((72 * β * Real.exp γ) / (1 - 72 * β * Real.exp γ)) * Real.exp (γ * (r : ℝ))) *
            (∑ b ∈ B, linkOsc b G_obs) *
            (∑ e ∈ (Finset.univ : Finset (Link4D L)).filter (fun e => e ∉ B),
              Real.exp (-γ * (circleDist (e.1 0) (K : ZMod (L 0)) : ℝ)) * linkOsc e H_obs) := by
          simpa only [mul_assoc] using hcov_bd
      _ ≤ (((72 * β * Real.exp γ) / (1 - 72 * β * Real.exp γ)) * Real.exp (γ * (r : ℝ))) *
            localBoxOscSum Φ *
            (localBoxOscSum Φ * Real.exp (-γ * (K : ℝ))) := by
          have h1 :
              (∑ b ∈ B, linkOsc b G_obs) *
                (∑ e ∈ (Finset.univ : Finset (Link4D L)).filter (fun e => e ∉ B),
                  Real.exp (-γ * (circleDist (e.1 0) (K : ZMod (L 0)) : ℝ)) * linkOsc e H_obs) ≤
              localBoxOscSum Φ * (localBoxOscSum Φ * Real.exp (-γ * (K : ℝ))) :=
            mul_le_mul hG_osc_sum hH_osc_sum
              (Finset.sum_nonneg fun e _ =>
                mul_nonneg (le_of_lt (Real.exp_pos (-γ * (circleDist (e.1 0) (K : ZMod (L 0)) : ℝ))))
                  (linkOsc_nonneg e hH_cont))
              hosc_nn
          have h2 := mul_le_mul_of_nonneg_left h1 hratio_nn
          linarith
      _ = (((72 * β * Real.exp γ) / (1 - 72 * β * Real.exp γ)) *
            Real.exp (γ * (r : ℝ)) * (localBoxOscSum Φ) ^ 2) * Real.exp (-γ * (K : ℝ)) := by
          ring
  exact ⟨hconv, hm_pos, hst, hOS, hanti, hsharp⟩

/-- **All-Sector Subsequence-Free Infinite-Volume `ℤ⁴` Operator-Norm Spectral-Gap Bound
(`0 < β < 1 / 72`)**:
For **every** pair of `C⁰` local multi-time gauge-invariant box observables
`Φ : GaugeConfig N (Lbox S₁) → ℝ` (depth `r₁ < S₁`) and `Ψ : GaugeConfig N (Lbox S₂) → ℝ`
(depth `r₂ < S₂`) and **every** Euclidean time separation `τ : ℕ` (odd or even, including `τ = 0`):
`|⟨P_{Ω^⊥} Φ, T_{ℤ⁴}^τ P_{Ω^⊥} Ψ⟩_{ℋ_OS}| ≤ (72 * β)^τ * ‖P_{Ω^⊥} Φ‖_{ℋ_OS} * ‖P_{Ω^⊥} Ψ‖_{ℋ_OS}`
with exact OS null-vector annihilation `infiniteVolumeOSCorrelator N β Φ 0 = 0 →
∀ τ, infiniteVolumeOSCrossCorrelator N β Φ Ψ τ = 0`. -/
theorem abs_infiniteVolumeOSCrossCorrelator_le_sharp
    {N S₁ S₂ r₁ r₂ : ℕ} [NeZero S₁] [NeZero S₂] (hN : 1 ≤ N)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72)
    {Φ : GaugeConfig N (Lbox S₁) → ℝ} (hΦ : IsLocalMultiTimeBoxObservable r₁ Φ)
    {Ψ : GaugeConfig N (Lbox S₂) → ℝ} (hΨ : IsLocalMultiTimeBoxObservable r₂ Ψ) :
    (∀ τ : ℕ,
      |infiniteVolumeOSCrossCorrelator N β Φ Ψ τ| ≤
        Real.sqrt (infiniteVolumeOSCorrelator N β Φ 0 * infiniteVolumeOSCorrelator N β Ψ 0) *
          (72 * β) ^ τ) ∧
    (infiniteVolumeOSCorrelator N β Φ 0 = 0 →
      ∀ τ : ℕ, infiniteVolumeOSCrossCorrelator N β Φ Ψ τ = 0) := by
  have h72_nn : 0 ≤ 72 * β := by linarith
  rcases infiniteVolumeOSCorrelator_stieltjes_and_sharp_massGap hN hβ_pos hβ_lt hΦ with
    ⟨_, _, _, _, _, hsharpΦ⟩
  rcases infiniteVolumeOSCorrelator_stieltjes_and_sharp_massGap hN hβ_pos hβ_lt hΨ with
    ⟨_, _, _, _, _, hsharpΨ⟩
  have hlimΦ := tendsto_evenHypercubicTorus_infiniteVolumeOSCrossCorrelator hN hβ_pos hβ_lt hΦ hΦ
  have hlimΨ := tendsto_evenHypercubicTorus_infiniteVolumeOSCrossCorrelator hN hβ_pos hβ_lt hΨ hΨ
  have hlimΦΨ := tendsto_evenHypercubicTorus_infiniteVolumeOSCrossCorrelator hN hβ_pos hβ_lt hΦ hΨ
  have hmain : ∀ τ : ℕ,
      |infiniteVolumeOSCrossCorrelator N β Φ Ψ τ| ≤
        Real.sqrt (infiniteVolumeOSCorrelator N β Φ 0 * infiniteVolumeOSCorrelator N β Ψ 0) *
          (72 * β) ^ τ := by
    intro τ
    have hcs_lim :
        (infiniteVolumeOSCrossCorrelator N β Φ Ψ τ) ^ 2 ≤
          infiniteVolumeOSCorrelator N β Φ τ * infiniteVolumeOSCorrelator N β Ψ τ := by
      refine le_of_tendsto_of_tendsto ((hlimΦΨ τ).pow 2) ((hlimΦ τ).mul (hlimΨ τ)) ?_
      filter_upwards [eventually_ge_atTop (τ + max r₁ r₂ + 2)] with k hk
      have hev0 : evenHypercubicTorus k 0 = 2 * (k + 1) := rfl
      have hr₁_lt : r₁ < evenHypercubicTorus k 0 := by
        dsimp [evenHypercubicTorus]; have := le_max_left r₁ r₂; omega
      have hr₂_lt : r₂ < evenHypercubicTorus k 0 := by
        dsimp [evenHypercubicTorus]; have := le_max_right r₁ r₂; omega
      exact osCrossCorrelator_sq_le_mul hev0 (by omega) (le_of_lt hβ_pos)
        (isMultiTimePosWindowObservable_liftLocalMultiTimeObservable hr₁_lt hΦ (fun _ => 0))
        (isMultiTimePosWindowObservable_liftLocalMultiTimeObservable hr₂_lt hΨ (fun _ => 0))
        (by omega)
    have hprod_le :
        infiniteVolumeOSCorrelator N β Φ τ * infiniteVolumeOSCorrelator N β Ψ τ ≤
          (Real.sqrt (infiniteVolumeOSCorrelator N β Φ 0 * infiniteVolumeOSCorrelator N β Ψ 0) *
            (72 * β) ^ τ) ^ 2 := by
      calc
        infiniteVolumeOSCorrelator N β Φ τ * infiniteVolumeOSCorrelator N β Ψ τ
            ≤ (infiniteVolumeOSCorrelator N β Φ 0 * (72 * β) ^ τ) *
                (infiniteVolumeOSCorrelator N β Ψ 0 * (72 * β) ^ τ) :=
              mul_le_mul (hsharpΦ τ).2 (hsharpΨ τ).2 (hsharpΨ τ).1
                (mul_nonneg (hsharpΦ 0).1 (pow_nonneg h72_nn τ))
        _ = (Real.sqrt (infiniteVolumeOSCorrelator N β Φ 0 * infiniteVolumeOSCorrelator N β Ψ 0) *
              (72 * β) ^ τ) ^ 2 := by
              rw [mul_pow (Real.sqrt _) ((72 * β) ^ τ) 2,
                Real.sq_sqrt (mul_nonneg (hsharpΦ 0).1 (hsharpΨ 0).1)]
              ring
    have h := Real.sqrt_le_sqrt (le_trans hcs_lim hprod_le)
    rwa [Real.sqrt_sq_eq_abs,
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg h72_nn τ))] at h
  refine ⟨hmain, fun h0 τ => ?_⟩
  have h := hmain τ
  rw [h0, zero_mul, Real.sqrt_zero, zero_mul] at h
  exact abs_nonpos_iff.mp h

/-- **Strict Non-Degeneracy of the Odd-Parity Multi-Time Sector `twoSlicePlaquetteDiff` in
`ℋ_OS(ℤ⁴)` Across the Entire Dobrushin Regime (`0 < β < 1 / 72`, `N ≥ 2`)**:
Combining `osCorrelator_twoSlicePlaquetteDiff_zero_eq` (`C_D(0) = G_P(0) - 2 G_P(1) + G_P(2)`),
unit-step OS log-convexity `(G_P 1)² ≤ G_P 0 * G_P 2`, and sharp unit-step contraction
`G_P 1 ≤ 72 β G_P 0` proves
`0 < (1 - 72 * β)² * exp(-12 β) * haarTraceVariance N ≤
  infiniteVolumeOSCorrelator N β (twoSlicePlaquetteDiff (0 : Site4D (Lbox 2))) 0`. -/
theorem infiniteVolumeOSCorrelator_twoSlicePlaquetteDiff_zero_pos
    {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ_pos : 0 < β) (hβ_lt : β < 1 / 72) :
    0 < (1 - 72 * β) ^ 2 * Real.exp (-12 * β) * haarTraceVariance N ∧
      (1 - 72 * β) ^ 2 * Real.exp (-12 * β) * haarTraceVariance N ≤
        infiniteVolumeOSCorrelator N β (twoSlicePlaquetteDiff (N := N) (0 : Site4D (Lbox 2))) 0 := by
  have hN1 : 1 ≤ N := by omega
  have h1m : 0 < 1 - 72 * β := by linarith
  have hlb_pos : 0 < (1 - 72 * β) ^ 2 * Real.exp (-12 * β) * haarTraceVariance N :=
    mul_pos (mul_pos (sq_pos_of_pos h1m) (Real.exp_pos (-12 * β))) (haarTraceVariance_pos hN)
  refine ⟨hlb_pos, ?_⟩
  let D₀ : GaugeConfig N (Lbox 2) → ℝ := twoSlicePlaquetteDiff (0 : Site4D (Lbox 2))
  have hD₀ : IsLocalMultiTimeBoxObservable 1 D₀ :=
    isLocalMultiTimeBoxObservable_twoSlicePlaquetteDiff N
  have hlimD := tendsto_evenHypercubicTorus_infiniteVolumeOSCrossCorrelator
    hN1 hβ_pos hβ_lt hD₀ hD₀ 0
  have hL_top : ∀ μ : Fin 4, Tendsto (fun k => evenHypercubicTorus k μ) atTop atTop := fun _ => by
    rw [Filter.tendsto_atTop_atTop]
    intro B; refine ⟨B, fun k hk => ?_⟩
    dsimp [evenHypercubicTorus]; omega
  have hlimP : ∀ τ : ℕ,
      Tendsto
        (fun k =>
          sliceConnectedCorrelator N (evenHypercubicTorus k) β
            (zeroSliceSpatialPlaquette (fun _ => 0)) τ)
        atTop
        (nhds (infiniteVolumePlaquetteCorrelator N β τ)) :=
    fun τ => tendsto_infiniteVolumePlaquetteCorrelator_of_exhausting
      hN1 hβ_pos hβ_lt evenHypercubicTorus hL_top (fun _ _ => 0) τ
  have h2nd_diff :
      infiniteVolumeOSCorrelator N β D₀ 0 =
        infiniteVolumePlaquetteCorrelator N β 0 -
          2 * infiniteVolumePlaquetteCorrelator N β 1 +
          infiniteVolumePlaquetteCorrelator N β 2 := by
    have hrhs := ((hlimP 0).sub ((hlimP 1).const_mul 2)).add (hlimP 2)
    refine tendsto_nhds_unique hlimD (hrhs.congr fun k => ?_)
    have hev0 : evenHypercubicTorus k 0 = 2 * (k + 1) := rfl
    let x₀ : Site4D (evenHypercubicTorus k) := fun _ => 0
    have hlift_eq := liftLocalMultiTimeObservable_twoSlicePlaquetteDiff_eq (N := N) x₀
    have hId := osCorrelator_twoSlicePlaquetteDiff_zero_eq (N := N) hev0 β x₀
    dsimp only [D₀, x₀] at hlift_eq hId ⊢
    unfold osCorrelator at hId
    rw [hlift_eq]
    exact hId.symm
  rcases unique_infiniteVolume_zeroSlicePlaquette_sharp_massGap hN hβ_pos hβ_lt with
    ⟨_, hG0_lb, _, hOS_P, _, hsharp_P⟩
  set G : ℕ → ℝ := infiniteVolumePlaquetteCorrelator N β
  have hG0_pos : 0 < G 0 :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos (-12 * β)) (haarTraceVariance_pos hN)) hG0_lb
  have hlc1 : (G 1) ^ 2 ≤ G 0 * G 2 := by
    have h := hOS_P.logConvex 1 le_rfl
    simpa using h
  have hG1_le : G 1 ≤ G 0 * (72 * β) := by
    have h := (hsharp_P 1).2
    simpa using h
  have hdiff_ge : (1 - 72 * β) * G 0 ≤ G 0 - G 1 := by linarith
  have hmul_G0 :
      G 0 * ((1 - 72 * β) ^ 2 * G 0) ≤ G 0 * (G 0 - 2 * G 1 + G 2) := by
    calc
      G 0 * ((1 - 72 * β) ^ 2 * G 0)
          = ((1 - 72 * β) * G 0) ^ 2 := by ring
      _ ≤ (G 0 - G 1) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (le_of_lt h1m) (le_of_lt hG0_pos)) hdiff_ge 2
      _ = (G 0) ^ 2 - 2 * G 0 * G 1 + (G 1) ^ 2 := by ring
      _ ≤ (G 0) ^ 2 - 2 * G 0 * G 1 + G 0 * G 2 := by linarith
      _ = G 0 * (G 0 - 2 * G 1 + G 2) := by ring
  have h2nd_ge : (1 - 72 * β) ^ 2 * G 0 ≤ G 0 - 2 * G 1 + G 2 :=
    le_of_mul_le_mul_left hmul_G0 hG0_pos
  rw [h2nd_diff]
  calc
    (1 - 72 * β) ^ 2 * Real.exp (-12 * β) * haarTraceVariance N
        = (1 - 72 * β) ^ 2 * (Real.exp (-12 * β) * haarTraceVariance N) := by ring
    _ ≤ (1 - 72 * β) ^ 2 * G 0 := mul_le_mul_of_nonneg_left hG0_lb (sq_nonneg _)
    _ ≤ G 0 - 2 * G 1 + G 2 := h2nd_ge

end TruthMines.YangMills4DMassGap
