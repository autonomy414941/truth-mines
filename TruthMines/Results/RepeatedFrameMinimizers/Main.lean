module

public import TruthMines.Results.RepeatedFrameMinimizers.QuadraticRounding
public import TruthMines.Results.RepeatedFrameMinimizers.Competitor

/-!
# End-to-End Proofs of the Transition Rate and Strict Uniqueness for Repeated Orthonormal Bases

This module assembles all main results from `experiments/repeated-frame-minimizers/README.md` over
both `ℝ` and `ℂ` (polymorphically over `[RCLike 𝕜]` and specialized to `ℝ` and `ℂ`):

* `repeated_basis_optimality_near_two` (`RepeatedBasisOptimalityNearTwoStatement 𝕜`): for `d ≥ 2`,
  `0 < p < 2`, and `(2 - p) N ≥ 32768 d⁴`, balanced repeated orthonormal bases uniquely minimize
  `F_p` in `𝔽^d`.
* `simplex_tight_frame_competitor` (`SimplexTightFrameCompetitorStatement`) and
  `simplex_tight_frame_competitor_over` (`SimplexTightFrameCompetitorOverStatement 𝕜`, both from
  `Competitor.lean`): for `0 < r < d`, `r ≤ k`, and `(2 - p) N ≤ (d - r) / (4 d (d + 1))`, there
  exists a real (and hence `[RCLike 𝕜]`) unit configuration with `F_p(X) ≤ B - Δ / 2`.
* `divisible_repeated_basis_optimality` (`DivisibleRepeatedBasisOptimalityStatement 𝕜`): for
  `d ≥ 2`, `N ≥ d` with `d ∣ N`, balanced repeated orthonormal bases uniquely minimize `F_p` for
  every `0 < p < 2`.
* `transition_exponent_properties` (`TransitionExponentStatement 𝕜`): for `d ≥ 2` and
  `N > 16384 d⁴`, `0 < transitionExponent 𝕜 d N ≤ 2`,
  `optimalitySet 𝕜 d N = Set.Ioc 0 (transitionExponent 𝕜 d N)`, balanced repeated bases are the
  strict unique minimizers for every `0 < p < transitionExponent 𝕜 d N`,
  `transitionExponent 𝕜 d N = 2` whenever `N % d = 0`, and whenever `0 < N % d < d`,
  `(d - r) / (4 d (d + 1) N) < 2 - transitionExponent 𝕜 d N ≤ 32768 d⁴ / N`.
* `complex_le_real_transition` (`ComplexLeRealTransitionStatement`):
  `transitionExponent ℂ d N ≤ transitionExponent ℝ d N`.
* `repeated_frame_minimizers_full` (`RepeatedFrameMinimizersFullStatement`): complete bundled
  theorem over both `ℝ` and `ℂ`.
-/

open scoped BigOperators RealInnerProductSpace

@[expose] public section

namespace TruthMines.Results.RepeatedFrameMinimizers

/-! ### Elementary lower-bound defect penalty `s^(p/2) - s ≥ ((2 - p) / 2) s (1 - s)` -/

lemma sqOverlap_rpow_sub_ge {s p : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hp0 : 0 < p) (hp2 : p < 2) :
    ((2 - p) / 2) * (s * (1 - s)) ≤ s ^ (p / 2) - s := by
  have hp2_pos : 0 < p / 2 := by linarith
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · rw [Real.zero_rpow hp2_pos.ne', sub_self, zero_mul, mul_zero]
  · set a : ℝ := (2 - p) / 2
    have ha_pos : 0 < a := by dsimp only [a]; linarith
    have hpow_eq : s ^ (p / 2) = s * s ^ (-a) := by
      calc
        s ^ (p / 2) = s ^ ((1 : ℝ) + (-a)) := by congr 1; dsimp only [a]; ring
        _ = s ^ (1 : ℝ) * s ^ (-a) := Real.rpow_add hs_pos _ _
        _ = s * s ^ (-a) := by rw [Real.rpow_one]
    have hexp : Real.log s * (-a) + 1 ≤ s ^ (-a) := by
      rw [Real.rpow_def_of_pos hs_pos]
      simpa [add_comm] using Real.add_one_le_exp (Real.log s * (-a))
    have hlog : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
    have hstep : a * (1 - s) ≤ s ^ (-a) - 1 := by
      have h1 : a * (1 - s) ≤ a * (-Real.log s) :=
        mul_le_mul_of_nonneg_left (by linarith) ha_pos.le
      have h2 : a * (-Real.log s) = Real.log s * (-a) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hstep hs_pos.le
    calc
      a * (s * (1 - s)) = s * (a * (1 - s)) := by ring
      _ ≤ s * (s ^ (-a) - 1) := hmul
      _ = s ^ (p / 2) - s := by rw [hpow_eq]; ring

/-- Global defect penalty: for every unit configuration `X` and `0 < p < 2`,
`F_2(X) + ((2 - p) / 2) M(X) ≤ F_p(X)`. -/
lemma framePotential_ge_two_add_defect {𝕜 : Type*} [RCLike 𝕜] {d N : ℕ}
    {p : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    {X : Fin N → EuclideanSpace 𝕜 (Fin d)} (hX : IsUnitConfig X) :
    framePotential 2 X + ((2 - p) / 2) * overlapDefect X ≤ framePotential p X := by
  rw [framePotential_eq_sum_sqOverlap_rpow p X, framePotential_two_eq_sum_sqOverlap]
  unfold overlapDefect
  rw [Finset.mul_sum]
  have hterm : ∀ i j : Fin N,
      sqOverlap (X i) (X j) +
        ((2 - p) / 2) * (sqOverlap (X i) (X j) * (1 - sqOverlap (X i) (X j))) ≤
      (sqOverlap (X i) (X j)) ^ (p / 2) := fun i j ↦ by
    have h := sqOverlap_rpow_sub_ge (sqOverlap_nonneg (X i) (X j))
      (sqOverlap_le_one (hX i) (hX j)) hp0 hp2
    linarith
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ hterm i j

/-! ### First and third parts of the main theorem -/

/-- **Repeated-basis optimality near exponent `2`** (first part of the main theorem, over any
`[RCLike 𝕜]`). -/
theorem repeated_basis_optimality_near_two (𝕜 : Type*) [RCLike 𝕜] :
    RepeatedBasisOptimalityNearTwoStatement 𝕜 := by
  intro d N hd p hp0 hp2 hδN X hX
  have hd0 : 0 < d := by omega
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hN_gt : (16384 : ℝ) * (d : ℝ) ^ 4 < (N : ℝ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      by_contra hle
      have h0 : (N : ℝ) = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg N)
      rw [h0, mul_zero] at hδN
      have hpos : (0 : ℝ) < 32768 * (d : ℝ) ^ 4 := by positivity
      linarith
    have hlt : (2 - p) * (N : ℝ) < 2 * (N : ℝ) := mul_lt_mul_of_pos_right (by linarith) hN_pos
    linarith
  have hN8 : 8 * d ^ 2 ≤ N := by
    have hR : (8 : ℝ) * (d : ℝ) ^ 2 ≤ (N : ℝ) := by
      have hd2 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hdR]
      nlinarith only [hN_gt, hd2]
    exact_mod_cast hR
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN_gt
  have hround := quadratic_rounding_bound hd hN8 hX
  have hpen := framePotential_ge_two_add_defect hp0 hp2 hX
  have hM_nn : 0 ≤ overlapDefect X := overlapDefect_nonneg hX
  have hcoeff_ge : 8192 * (d : ℝ) ^ 4 / (N : ℝ) ≤ (2 - p) / 2 - 8192 * (d : ℝ) ^ 4 / (N : ℝ) := by
    have hdiv : 16384 * (d : ℝ) ^ 4 / (N : ℝ) ≤ (2 - p) / 2 := by
      rw [div_le_iff₀ hN_pos]
      linarith
    have halg : 16384 * (d : ℝ) ^ 4 / (N : ℝ) =
        8192 * (d : ℝ) ^ 4 / (N : ℝ) + 8192 * (d : ℝ) ^ 4 / (N : ℝ) := by ring
    linarith
  have hstrict_gap :
      balancedEnergy d N + (8192 * (d : ℝ) ^ 4 / (N : ℝ)) * overlapDefect X ≤ framePotential p X := by
    have h1 : balancedEnergy d N + ((2 - p) / 2 - 8192 * (d : ℝ) ^ 4 / (N : ℝ)) * overlapDefect X ≤
        framePotential p X := by
      have hrew : 8192 * (d : ℝ) ^ 4 * overlapDefect X / (N : ℝ) =
          (8192 * (d : ℝ) ^ 4 / (N : ℝ)) * overlapDefect X := by ring
      rw [hrew] at hround
      linarith
    have h2 : (8192 * (d : ℝ) ^ 4 / (N : ℝ)) * overlapDefect X ≤
        ((2 - p) / 2 - 8192 * (d : ℝ) ^ 4 / (N : ℝ)) * overlapDefect X :=
      mul_le_mul_of_nonneg_right hcoeff_ge hM_nn
    linarith
  have hcoeff_pos : 0 < 8192 * (d : ℝ) ^ 4 / (N : ℝ) := by positivity
  refine ⟨by nlinarith, ⟨fun heq ↦ ?_, fun hbal ↦ framePotential_of_isBalancedRepeatedBasis hd0 hp0 hbal⟩⟩
  have hM_le0 : overlapDefect X ≤ 0 := by nlinarith
  have hM0 : overlapDefect X = 0 := le_antisymm hM_le0 hM_nn
  exact ((zero_defect_energy_ge_balanced_and_eq_iff hd0 hp0 hX hM0).2).mp heq

/-- **Divisible-cardinality optimality** (third part of the main theorem, over any `[RCLike 𝕜]`). -/
theorem divisible_repeated_basis_optimality (𝕜 : Type*) [RCLike 𝕜] :
    DivisibleRepeatedBasisOptimalityStatement 𝕜 := by
  intro d N hd _hN hr0 p hp0 hp2 X hX
  have hd0 : 0 < d := by omega
  have hΔ0 : residueGap d N = 0 := by
    unfold residueGap
    rw [hr0]
    simp
  have hB_eq : balancedEnergy d N = (N : ℝ) ^ 2 / (d : ℝ) := by
    rw [balancedEnergy_eq_div_add_residueGap hd0, hΔ0, add_zero]
  have hW : balancedEnergy d N ≤ framePotential 2 X := by
    rw [hB_eq]
    exact welch_bound hd0 hX
  have hpen := framePotential_ge_two_add_defect hp0 hp2 hX
  have hM_nn : 0 ≤ overlapDefect X := overlapDefect_nonneg hX
  have hpos : 0 < (2 - p) / 2 := by linarith
  refine ⟨by nlinarith, ⟨fun heq ↦ ?_, fun hbal ↦ framePotential_of_isBalancedRepeatedBasis hd0 hp0 hbal⟩⟩
  have hM_le0 : overlapDefect X ≤ 0 := by nlinarith
  have hM0 : overlapDefect X = 0 := le_antisymm hM_le0 hM_nn
  exact ((zero_defect_energy_ge_balanced_and_eq_iff hd0 hp0 hX hM0).2).mp heq

/-! ### Transition exponent interval, strict uniqueness, and two-sided rate -/

/-- **Transition interval, strict uniqueness strictly below `p_*^𝔽`, and two-sided `Θ(1 / N)` rate**
over any `[RCLike 𝕜]` (`𝕜 = ℝ` or `ℂ`). -/
theorem transition_exponent_properties (𝕜 : Type*) [RCLike 𝕜] :
    TransitionExponentStatement 𝕜 := by
  intro d N hd hN
  have hd0 : 0 < d := by omega
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hN_gt : (16384 : ℝ) * (d : ℝ) ^ 4 < (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN_gt
  set p_lo : ℝ := 2 - 32768 * (d : ℝ) ^ 4 / (N : ℝ)
  have hp_lo_pos : 0 < p_lo := by
    dsimp only [p_lo]
    have hlt : 32768 * (d : ℝ) ^ 4 / (N : ℝ) < 2 := by
      rw [div_lt_iff₀ hN_pos]
      linarith
    linarith
  have hp_lo_lt2 : p_lo < 2 := by
    dsimp only [p_lo]
    have hpos : 0 < 32768 * (d : ℝ) ^ 4 / (N : ℝ) := by positivity
    linarith
  have hp_lo_mem : p_lo ∈ optimalitySet 𝕜 d N := by
    refine ⟨hp_lo_pos, hp_lo_lt2.le, fun X hX ↦ ?_⟩
    have hδN : 32768 * (d : ℝ) ^ 4 ≤ (2 - p_lo) * (N : ℝ) := by
      dsimp only [p_lo]
      have : (2 - (2 - 32768 * (d : ℝ) ^ 4 / (N : ℝ))) * (N : ℝ) = 32768 * (d : ℝ) ^ 4 := by
        field_simp [hN_pos.ne']; ring
      linarith
    exact (repeated_basis_optimality_near_two 𝕜 hd hp_lo_pos hp_lo_lt2 hδN X hX).1
  have hne : (optimalitySet 𝕜 d N).Nonempty := ⟨p_lo, hp_lo_mem⟩
  have hbdd : BddAbove (optimalitySet 𝕜 d N) := ⟨2, fun _ hp ↦ hp.2.1⟩
  set pstar : ℝ := transitionExponent 𝕜 d N
  have hp_lo_le : p_lo ≤ pstar := le_csSup hbdd hp_lo_mem
  have hpstar_pos : 0 < pstar := lt_of_lt_of_le hp_lo_pos hp_lo_le
  have hpstar_le2 : pstar ≤ 2 := csSup_le hne fun _ hp ↦ hp.2.1
  -- The upper endpoint pstar belongs to optimalitySet 𝕜 d N by continuity of F_p(X)
  have hpstar_mem : pstar ∈ optimalitySet 𝕜 d N := by
    refine ⟨hpstar_pos, hpstar_le2, fun X hX ↦ ?_⟩
    by_contra hlt
    have hlt' : framePotential pstar X < balancedEnergy d N := not_le.mp hlt
    have hcont : ContinuousAt (fun p : ℝ ↦ framePotential p X) pstar :=
      (framePotential_continuousOn X).continuousAt (Ioi_mem_nhds hpstar_pos)
    have hlt_ev : ∀ᶠ q in nhds pstar, framePotential q X < balancedEnergy d N :=
      hcont.eventually (gt_mem_nhds hlt')
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hlt_ev
    obtain ⟨q, hq_mem, hq_gt⟩ := exists_lt_of_lt_csSup hne (show pstar - ε < pstar by linarith)
    have hq_le : q ≤ pstar := le_csSup hbdd hq_mem
    have hdist : dist q pstar < ε := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hq_lt : framePotential q X < balancedEnergy d N := hball hdist
    have hq_ge : balancedEnergy d N ≤ framePotential q X := hq_mem.2.2 X hX
    linarith
  -- Part A: optimalitySet 𝕜 d N = Set.Ioc 0 pstar
  have hinterval : optimalitySet 𝕜 d N = Set.Ioc 0 pstar := by
    ext q
    constructor
    · intro hq
      exact ⟨hq.1, le_csSup hbdd hq⟩
    · rintro ⟨hq0, hq_le⟩
      refine ⟨hq0, hq_le.trans hpstar_le2, fun X hX ↦ ?_⟩
      have h1 : balancedEnergy d N ≤ framePotential pstar X := hpstar_mem.2.2 X hX
      have h2 : framePotential pstar X ≤ framePotential q X :=
        framePotential_antitoneOn hX hq0 hpstar_pos hq_le
      exact h1.trans h2
  -- Part B: strict uniqueness for every 0 < p < pstar
  have huniq : ∀ {p : ℝ}, 0 < p → p < pstar →
      ∀ X : Fin N → EuclideanSpace 𝕜 (Fin d), IsUnitConfig X →
        balancedEnergy d N ≤ framePotential p X ∧
        (framePotential p X = balancedEnergy d N ↔ IsBalancedRepeatedBasis X) := by
    intro p hp0 hp_lt X hX
    have hp_mem : p ∈ optimalitySet 𝕜 d N := by rw [hinterval]; exact ⟨hp0, hp_lt.le⟩
    refine ⟨hp_mem.2.2 X hX, ⟨fun heq ↦ ?_, fun hbal ↦ framePotential_of_isBalancedRepeatedBasis hd0 hp0 hbal⟩⟩
    have hFp_eq_Fpstar : framePotential p X = framePotential pstar X := by
      have h1 : balancedEnergy d N ≤ framePotential pstar X := hpstar_mem.2.2 X hX
      have h2 : framePotential pstar X ≤ framePotential p X :=
        framePotential_antitoneOn hX hp0 hpstar_pos hp_lt.le
      linarith
    have h01 : ∀ i j : Fin N, sqOverlap (X i) (X j) = 0 ∨ sqOverlap (X i) (X j) = 1 := by
      intro i j
      by_contra hnot
      push Not at hnot
      have hs0 : 0 < sqOverlap (X i) (X j) := lt_of_le_of_ne (sqOverlap_nonneg _ _) hnot.1.symm
      have hs1 : sqOverlap (X i) (X j) < 1 := lt_of_le_of_ne (sqOverlap_le_one (hX i) (hX j)) hnot.2
      have hterm_le : ∀ a b : Fin N,
          (sqOverlap (X a) (X b)) ^ (pstar / 2) ≤ (sqOverlap (X a) (X b)) ^ (p / 2) := by
        intro a b
        rcases eq_or_lt_of_le (sqOverlap_nonneg (X a) (X b)) with hz | hpos
        · rw [← hz, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
        · exact Real.rpow_le_rpow_of_exponent_ge hpos (sqOverlap_le_one (hX a) (hX b)) (by linarith)
      have hterm_lt : (sqOverlap (X i) (X j)) ^ (pstar / 2) < (sqOverlap (X i) (X j)) ^ (p / 2) :=
        Real.rpow_lt_rpow_of_exponent_gt hs0 hs1 (by linarith)
      have hrow_le : ∀ a : Fin N,
          ∑ b : Fin N, (sqOverlap (X a) (X b)) ^ (pstar / 2) ≤
          ∑ b : Fin N, (sqOverlap (X a) (X b)) ^ (p / 2) :=
        fun a ↦ Finset.sum_le_sum fun b _ ↦ hterm_le a b
      have hrow_lt :
          ∑ b : Fin N, (sqOverlap (X i) (X b)) ^ (pstar / 2) <
          ∑ b : Fin N, (sqOverlap (X i) (X b)) ^ (p / 2) :=
        Finset.sum_lt_sum (fun b _ ↦ hterm_le i b) ⟨j, Finset.mem_univ j, hterm_lt⟩
      have htot_lt : framePotential pstar X < framePotential p X := by
        rw [framePotential_eq_sum_sqOverlap_rpow pstar X, framePotential_eq_sum_sqOverlap_rpow p X]
        exact Finset.sum_lt_sum (fun a _ ↦ hrow_le a) ⟨i, Finset.mem_univ i, hrow_lt⟩
      linarith
    have hM0 : overlapDefect X = 0 := (overlapDefect_eq_zero_iff hX).mpr h01
    exact ((zero_defect_energy_ge_balanced_and_eq_iff hd0 hp0 hX hM0).2).mp heq
  -- Divisible case: N % d = 0 forces pstar = 2
  have hdiv_eq : N % d = 0 → pstar = 2 := by
    intro hmod
    have hd_le_N : d ≤ N :=
      le_trans (le_trans (Nat.le_self_pow (by decide) d) (Nat.le_mul_of_pos_left _ (by decide))) hN.le
    have hge : 2 ≤ pstar := by
      by_contra hlt
      push Not at hlt
      set q : ℝ := (pstar + 2) / 2
      have hq_gt : pstar < q := by dsimp only [q]; linarith
      have hq0 : 0 < q := lt_trans hpstar_pos hq_gt
      have hq2 : q < 2 := by dsimp only [q]; linarith
      have hq_mem : q ∈ optimalitySet 𝕜 d N :=
        ⟨hq0, hq2.le, fun X hX ↦ (divisible_repeated_basis_optimality 𝕜 hd hd_le_N hmod hq0 hq2 X hX).1⟩
      have hq_le : q ≤ pstar := le_csSup hbdd hq_mem
      linarith
    exact le_antisymm hpstar_le2 hge
  -- Two-sided Θ(1 / N) transition rate whenever 0 < N % d
  have hrate : 0 < N % d →
      (((d - N % d : ℕ) : ℝ) / (4 * (d : ℝ) * ((d : ℝ) + 1) * (N : ℝ))) < 2 - pstar ∧
      2 - pstar ≤ (32768 : ℝ) * (d : ℝ) ^ 4 / (N : ℝ) := by
    intro hr0
    have hupper : 2 - pstar ≤ (32768 : ℝ) * (d : ℝ) ^ 4 / (N : ℝ) := by
      dsimp only [p_lo] at hp_lo_le
      linarith
    refine ⟨?_, hupper⟩
    set k : ℕ := N / d
    set r : ℕ := N % d
    have hrd : r < d := Nat.mod_lt N hd0
    have hN_eq : k * d + r = N := by
      dsimp only [k, r]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod N d
    have hrk : r ≤ k := by
      have hd_le_k : d ≤ k := by
        have h1 : d * d ≤ N := by
          have hd2 : 4 ≤ d ^ 2 := by nlinarith only [hd]
          nlinarith only [hN, hd2]
        exact (Nat.le_div_iff_mul_le hd0).mpr h1
      omega
    set δ₀ : ℝ := ((d - r : ℕ) : ℝ) / (4 * (d : ℝ) * ((d : ℝ) + 1) * (N : ℝ))
    have hδ₀_pos : 0 < δ₀ := by
      have hsub_pos : (0 : ℝ) < ((d - r : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hrd
      positivity
    have hδ₀_lt1 : δ₀ < 1 := by
      dsimp only [δ₀]
      rw [div_lt_one (by positivity)]
      have hsub_le : ((d - r : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d r
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
        have : 1 ≤ N := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hN)
        exact_mod_cast this
      have h1 : 4 * (d : ℝ) * ((d : ℝ) + 1) ≤ 4 * (d : ℝ) * ((d : ℝ) + 1) * (N : ℝ) :=
        le_mul_of_one_le_right (by positivity) hN1
      nlinarith only [hdR, hsub_le, h1]
    set p₀ : ℝ := 2 - δ₀
    have hp₀_pos : 0 < p₀ := by dsimp only [p₀]; linarith
    have hp₀_lt2 : p₀ < 2 := by dsimp only [p₀]; linarith
    have hδ₀N : (2 - p₀) * (N : ℝ) ≤ ((d - r : ℕ) : ℝ) / (4 * (d : ℝ) * ((d : ℝ) + 1)) := by
      have heq : (2 - p₀) * (N : ℝ) = ((d - r : ℕ) : ℝ) / (4 * (d : ℝ) * ((d : ℝ) + 1)) := by
        dsimp only [p₀, δ₀]
        field_simp [hN_pos.ne', hd_pos.ne', (by linarith : (d : ℝ) + 1 ≠ 0)]
        ring
      exact heq.le
    have hcomp_eq : ∃ X : Fin (k * d + r) → EuclideanSpace 𝕜 (Fin d),
        IsUnitConfig X ∧ framePotential p₀ X ≤ balancedEnergy d (k * d + r) - residueGap d (k * d + r) / 2 :=
      simplex_tight_frame_competitor_over 𝕜 hd hr0 hrd hrk hp₀_pos hp₀_lt2 (by simpa [hN_eq] using hδ₀N)
    rw [hN_eq] at hcomp_eq
    obtain ⟨X_comp, hX_comp_unit, hX_comp_le⟩ := hcomp_eq
    have hΔ_pos : 0 < residueGap d N := residueGap_pos hd0 hr0
    have hnot_mem : p₀ ∉ optimalitySet 𝕜 d N := by
      intro hp₀_mem
      have hge := hp₀_mem.2.2 X_comp hX_comp_unit
      linarith
    rw [hinterval] at hnot_mem
    have hpstar_lt : pstar < p₀ := by
      by_contra hle
      exact hnot_mem ⟨hp₀_pos, not_lt.mp hle⟩
    dsimp only [p₀] at hpstar_lt
    linarith
  exact ⟨hpstar_pos, hpstar_le2, hinterval, huniq, hdiv_eq, hrate⟩

/-- **Field comparison**: `transitionExponent ℂ d N ≤ transitionExponent ℝ d N` for `d ≥ 2` and
`N > 16384 d⁴`. -/
theorem complex_le_real_transition : ComplexLeRealTransitionStatement := by
  intro d N hd hN
  have hsub : optimalitySet ℂ d N ⊆ optimalitySet ℝ d N := by
    intro p hp
    refine ⟨hp.1, hp.2.1, fun X hX ↦ ?_⟩
    have h := hp.2.2 (embedRealConfig ℂ X) (isUnitConfig_embedRealConfig hX)
    rwa [framePotential_embedRealConfig] at h
  have hneC : (optimalitySet ℂ d N).Nonempty := by
    have hN_gt : (16384 : ℝ) * (d : ℝ) ^ 4 < (N : ℝ) := by exact_mod_cast hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN_gt
    set p_lo : ℝ := 2 - 32768 * (d : ℝ) ^ 4 / (N : ℝ)
    have hp_lo_pos : 0 < p_lo := by
      dsimp only [p_lo]
      have hlt : 32768 * (d : ℝ) ^ 4 / (N : ℝ) < 2 := by rw [div_lt_iff₀ hN_pos]; linarith
      linarith
    have hp_lo_lt2 : p_lo < 2 := by
      dsimp only [p_lo]
      have hpos : 0 < 32768 * (d : ℝ) ^ 4 / (N : ℝ) := by positivity
      linarith
    refine ⟨p_lo, hp_lo_pos, hp_lo_lt2.le, fun X hX ↦ ?_⟩
    have hδN : 32768 * (d : ℝ) ^ 4 ≤ (2 - p_lo) * (N : ℝ) := by
      dsimp only [p_lo]
      have : (2 - (2 - 32768 * (d : ℝ) ^ 4 / (N : ℝ))) * (N : ℝ) = 32768 * (d : ℝ) ^ 4 := by
        field_simp [hN_pos.ne']; ring
      linarith
    exact (repeated_basis_optimality_near_two ℂ hd hp_lo_pos hp_lo_lt2 hδN X hX).1
  have hbddR : BddAbove (optimalitySet ℝ d N) := ⟨2, fun _ hp ↦ hp.2.1⟩
  exact csSup_le_csSup hbddR hneC hsub

/-- **Complete bundled theorem** over both `ℝ` and `ℂ`. -/
theorem repeated_frame_minimizers_full : RepeatedFrameMinimizersFullStatement :=
  ⟨repeated_basis_optimality_near_two ℝ,
   repeated_basis_optimality_near_two ℂ,
   simplex_tight_frame_competitor,
   simplex_tight_frame_competitor_over ℂ,
   divisible_repeated_basis_optimality ℝ,
   divisible_repeated_basis_optimality ℂ,
   transition_exponent_properties ℝ,
   transition_exponent_properties ℂ,
   complex_le_real_transition⟩

end TruthMines.Results.RepeatedFrameMinimizers
