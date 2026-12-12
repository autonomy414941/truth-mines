import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Sequences
import TruthMines.LonelyRunnerOpenRegime.Defs

set_option autoImplicit false

/-!
# Universal and Lacunary Gap Lower Bounds for Lonely Runner

This module proves:
* `universal_gap_lower_bound`: for any `k ≥ 1`, any nonzero real speeds `v : Fin k → ℝ`,
  and any `δ < 1 / (2 * k)`, `HasLonelyGap v δ` holds via an elementary finite-grid
  counting argument on `Finset.range N`.
* `integer_universal_gap_attained`: for any `k ≥ 1` and positive integer speeds
  `w : Fin k → ℕ`, the exact threshold `HasLonelyGap (fun i => (w i : ℝ)) (1 / (2 * k))`
  is attained on `[0, 1]` by compactness.
* `lacunary_gap_lower_bound`: for `r > 2`, if `0 < v 0` and `r * v i ≤ v (i + 1)`, then
  `HasLonelyGap v ((r - 2) / (2 * (r - 1)))` holds unconditionally for all `k ≥ 1` via
  nested good intervals.
* `lacunary_loneliness_threshold`: Bohman–Holzman–Kleitman's lacunary criterion
  `r ≥ 2 * k / (k - 1)` (`k ≥ 2`) implies `HasLonelyGap v (1 / (k + 1))`.
-/

namespace TruthMines.LonelyRunnerOpenRegime

private lemma card_nat_lt_in_Ioo (A B : ℝ) (_hAB : A < B) :
    ((Finset.range (Nat.floor (max B 0) + 1)).filter
      (fun m : ℕ => A < (m : ℝ) ∧ (m : ℝ) < B)).card ≤ Nat.floor (B - A) + 1 := by
  let S := (Finset.range (Nat.floor (max B 0) + 1)).filter
    (fun m : ℕ => A < (m : ℝ) ∧ (m : ℝ) < B)
  by_cases hne : S.Nonempty
  · obtain ⟨m₀, hm₀, hm₀_min⟩ := S.exists_min_image id hne
    have hm₀_mem := Finset.mem_filter.mp hm₀
    have hm₀_A : A < (m₀ : ℝ) := hm₀_mem.2.1
    have hsub : S ⊆ Finset.Ico m₀ (m₀ + (Nat.floor (B - A) + 1)) := by
      intro m hm
      have hm_mem := Finset.mem_filter.mp hm
      have hm_B : (m : ℝ) < B := hm_mem.2.2
      have hm_ge : m₀ ≤ m := hm₀_min m hm
      have hdiff : ((m - m₀ : ℕ) : ℝ) < B - A := by
        rw [Nat.cast_sub hm_ge]
        linarith
      have hlt_fl : m - m₀ < Nat.floor (B - A) + 1 := by
        exact Nat.lt_of_le_of_lt (Nat.le_floor hdiff.le) (Nat.lt_succ_self _)
      exact Finset.mem_Ico.mpr ⟨hm_ge, by omega⟩
    calc S.card ≤ (Finset.Ico m₀ (m₀ + (Nat.floor (B - A) + 1))).card :=
          Finset.card_le_card hsub
      _ = Nat.floor (B - A) + 1 := by simp
  · change S.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma bad_grid_count (a h δ : ℝ) (ha : 0 < a) (hh : 0 < h) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) (N : ℕ) :
    (((Finset.range N).filter (fun m : ℕ => fracDist (a * ((m : ℝ) * h)) < δ)).card : ℝ) ≤
      (a * (N : ℝ) * h + 2) * (2 * δ / (a * h) + 1) := by
  let S := (Finset.range N).filter (fun m : ℕ => fracDist (a * ((m : ℝ) * h)) < δ)
  let P := Finset.range (Nat.floor (a * (N : ℝ) * h) + 2)
  let F : ℕ → Finset ℕ := fun p =>
    (Finset.range (Nat.floor (max (((p : ℝ) + δ) / (a * h)) 0) + 1)).filter
      (fun m : ℕ => ((p : ℝ) - δ) / (a * h) < (m : ℝ) ∧ (m : ℝ) < ((p : ℝ) + δ) / (a * h))
  have hah : 0 < a * h := mul_pos ha hh
  have hS_sub : S ⊆ P.biUnion F := by
    intro m hm
    have hm_mem := Finset.mem_filter.mp hm
    have hm_N : m < N := Finset.mem_range.mp hm_mem.1
    have hfrac : fracDist (a * ((m : ℝ) * h)) < δ := hm_mem.2
    obtain ⟨p_int, hp_int⟩ := (fracDist_lt_iff_exists_int δ (a * ((m : ℝ) * h))).mp hfrac
    have hm_nonneg : 0 ≤ a * ((m : ℝ) * h) := by positivity
    have hp_nonneg : 0 ≤ p_int := by
      by_contra hneg
      push Not at hneg
      have hp1 : (p_int : ℝ) ≤ -1 := by exact_mod_cast (by omega : p_int ≤ -1)
      have h1 : 1 ≤ |a * ((m : ℝ) * h) - (p_int : ℝ)| := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      linarith
    let p : ℕ := p_int.toNat
    have hp_cast : (p : ℤ) = p_int := Int.toNat_of_nonneg hp_nonneg
    have hp_abs : |a * ((m : ℝ) * h) - (p : ℝ)| < δ := by
      simpa [← hp_cast] using hp_int
    have hm_lt_N : (m : ℝ) < (N : ℝ) := by exact_mod_cast hm_N
    have hp_lt : (p : ℝ) < a * (N : ℝ) * h + 1 := by
      have h1 : (p : ℝ) < a * ((m : ℝ) * h) + δ := (abs_lt.mp hp_abs).1 |> fun x => by linarith
      have h2 : a * ((m : ℝ) * h) ≤ a * (N : ℝ) * h := by
        have : a * ((m : ℝ) * h) = a * (m : ℝ) * h := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_lt_N.le ha.le) hh.le
      linarith
    have hp_mem : p ∈ P := by
      rw [Finset.mem_range]
      have h_lt_cast : (p : ℝ) < ((Nat.floor (a * (N : ℝ) * h) + 2 : ℕ) : ℝ) := by
        push_cast
        linarith [Nat.lt_floor_add_one (a * (N : ℝ) * h)]
      exact_mod_cast h_lt_cast
    refine Finset.mem_biUnion.mpr ⟨p, hp_mem, ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]
    have hm_lo : ((p : ℝ) - δ) / (a * h) < (m : ℝ) := by
      rw [div_lt_iff₀ hah]
      have := (abs_lt.mp hp_abs).1
      linarith [show a * ((m : ℝ) * h) = (m : ℝ) * (a * h) by ring]
    have hm_hi : (m : ℝ) < ((p : ℝ) + δ) / (a * h) := by
      rw [lt_div_iff₀ hah]
      have := (abs_lt.mp hp_abs).2
      linarith [show a * ((m : ℝ) * h) = (m : ℝ) * (a * h) by ring]
    refine ⟨?_, hm_lo, hm_hi⟩
    exact Nat.lt_of_le_of_lt (Nat.le_floor (le_trans hm_hi.le (le_max_left _ _))) (Nat.lt_succ_self _)
  have hcard_S : S.card ≤ P.sum (fun p => (F p).card) :=
    le_trans (Finset.card_le_card hS_sub) Finset.card_biUnion_le
  have hF_bound : ∀ p : ℕ, (F p).card ≤ Nat.floor (2 * δ / (a * h)) + 1 := by
    intro p
    have hAB : ((p : ℝ) - δ) / (a * h) < ((p : ℝ) + δ) / (a * h) := by
      apply div_lt_div_of_pos_right _ hah
      linarith
    have hdiff : ((p : ℝ) + δ) / (a * h) - ((p : ℝ) - δ) / (a * h) = 2 * δ / (a * h) := by
      field_simp [hah.ne']; ring
    simpa [F, hdiff] using card_nat_lt_in_Ioo _ _ hAB
  have hsum_le : P.sum (fun p => (F p).card) ≤
      P.card * (Nat.floor (2 * δ / (a * h)) + 1) := by
    calc P.sum (fun p => (F p).card)
        ≤ P.sum (fun _ => Nat.floor (2 * δ / (a * h)) + 1) :=
          Finset.sum_le_sum fun p _ => hF_bound p
      _ = P.card * (Nat.floor (2 * δ / (a * h)) + 1) := by simp
  have hcast : (S.card : ℝ) ≤ (P.card : ℝ) * ((Nat.floor (2 * δ / (a * h)) + 1 : ℕ) : ℝ) := by
    exact_mod_cast le_trans hcard_S hsum_le
  have hP_le : (P.card : ℝ) ≤ a * (N : ℝ) * h + 2 := by
    dsimp [P]
    rw [Finset.card_range]
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ a * (N : ℝ) * h)]
  have hF_le : ((Nat.floor (2 * δ / (a * h)) + 1 : ℕ) : ℝ) ≤ 2 * δ / (a * h) + 1 := by
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ 2 * δ / (a * h))]
  exact le_trans hcast (mul_le_mul hP_le hF_le (by positivity) (by positivity))

/-- **Universal Unconditional Gap Lower Bound**: for any `k ≥ 1`, any nonzero real speeds
`v : Fin k → ℝ`, and any `δ < 1 / (2 * k)`, there exists `t : ℝ` separating every runner
from `0` by at least `δ`. -/
theorem universal_gap_lower_bound {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℝ) (hv : ∀ i, v i ≠ 0)
    {δ : ℝ} (hδ : δ < 1 / (2 * (k : ℝ))) : HasLonelyGap v δ := by
  by_cases hδ_le : δ ≤ 0
  · exact ⟨0, fun i => le_trans hδ_le (fracDist_nonneg _)⟩
  push Not at hδ_le
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hδ_half : δ ≤ 1 / 2 := by
    have : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  let S_abs : ℝ := ∑ i : Fin k, |v i|
  have hS_pos : 0 < S_abs := by
    refine Finset.sum_pos' (fun i _ => abs_nonneg _) ⟨⟨0, hk⟩, Finset.mem_univ _, ?_⟩
    exact abs_pos.mpr (hv ⟨0, hk⟩)
  let ε : ℝ := 1 - 2 * (k : ℝ) * δ
  have hε_pos : 0 < ε := by
    dsimp [ε]
    have : 2 * (k : ℝ) * δ < 1 := by
      rw [lt_div_iff₀ (by positivity)] at hδ
      linarith
    linarith
  let h : ℝ := ε / (4 * S_abs)
  have hh_pos : 0 < h := by positivity
  have hh_sum : S_abs * h = ε / 4 := by
    dsimp [h]; field_simp [hS_pos.ne']
  let C : ℝ := ∑ i : Fin k, (4 * δ / (|v i| * h) + 2)
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun i _ => by positivity
  let N : ℕ := Nat.floor (C / (3 * ε / 4)) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_gt : C < (N : ℝ) * (3 * ε / 4) := by
    have hlt : C / (3 * ε / 4) < (N : ℝ) := by
      dsimp [N]
      push_cast
      exact Nat.lt_floor_add_one (C / (3 * ε / 4))
    rwa [div_lt_iff₀ (by positivity)] at hlt
  let bad : Fin k → Finset ℕ := fun i =>
    (Finset.range N).filter (fun m : ℕ => fracDist (v i * ((m : ℝ) * h)) < δ)
  have hbad_card : ∀ i : Fin k, ((bad i).card : ℝ) ≤
      (|v i| * (N : ℝ) * h + 2) * (2 * δ / (|v i| * h) + 1) := by
    intro i
    have h_eq : bad i = (Finset.range N).filter (fun m : ℕ => fracDist (|v i| * ((m : ℝ) * h)) < δ) := by
      ext m
      simp only [bad, Finset.mem_filter]
      constructor <;> rintro ⟨hm, hlt⟩ <;> refine ⟨hm, ?_⟩
      · rcases le_or_gt 0 (v i) with hvi | hvi
        · rwa [abs_of_nonneg hvi]
        · rwa [abs_of_neg hvi, neg_mul, fracDist_neg]
      · rcases le_or_gt 0 (v i) with hvi | hvi
        · rwa [abs_of_nonneg hvi] at hlt
        · rwa [abs_of_neg hvi, neg_mul, fracDist_neg] at hlt
    rw [h_eq]
    exact bad_grid_count |v i| h δ (abs_pos.mpr (hv i)) hh_pos hδ_le hδ_half N
  have hbad_expand : ∀ i : Fin k,
      (|v i| * (N : ℝ) * h + 2) * (2 * δ / (|v i| * h) + 1) =
        2 * δ * (N : ℝ) + |v i| * h * (N : ℝ) + (4 * δ / (|v i| * h) + 2) := by
    intro i
    field_simp [abs_ne_zero.mpr (hv i), hh_pos.ne']
    ring
  have htotal_bad : (((Finset.univ : Finset (Fin k)).biUnion bad).card : ℝ) < (N : ℝ) := by
    have h1 : (((Finset.univ : Finset (Fin k)).biUnion bad).card : ℝ) ≤
        ∑ i : Fin k, ((bad i).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ i : Fin k, ((bad i).card : ℝ) ≤
        ∑ i : Fin k, (2 * δ * (N : ℝ) + |v i| * h * (N : ℝ) + (4 * δ / (|v i| * h) + 2)) :=
      Finset.sum_le_sum fun i _ => le_trans (hbad_card i) (hbad_expand i).le
    have h3 : ∑ i : Fin k, (2 * δ * (N : ℝ) + |v i| * h * (N : ℝ) + (4 * δ / (|v i| * h) + 2)) =
        (2 * (k : ℝ) * δ + S_abs * h) * (N : ℝ) + C := by
      calc ∑ i : Fin k, (2 * δ * (N : ℝ) + |v i| * h * (N : ℝ) + (4 * δ / (|v i| * h) + 2))
          = (∑ _i : Fin k, 2 * δ * (N : ℝ)) + (∑ i : Fin k, |v i| * h * (N : ℝ)) + C := by
            simp only [Finset.sum_add_distrib, C]
        _ = (2 * (k : ℝ) * δ + S_abs * h) * (N : ℝ) + C := by
            have h_sum_v : ∑ x : Fin k, |v x| * h * (N : ℝ) = S_abs * (h * (N : ℝ)) := by
              simp_rw [mul_assoc, ← Finset.sum_mul, S_abs]
            rw [h_sum_v, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            ring
    have h4 : (2 * (k : ℝ) * δ + S_abs * h) * (N : ℝ) + C < (N : ℝ) := by
      rw [hh_sum]
      have h_id : 2 * (k : ℝ) * δ + ε / 4 = 1 - 3 * ε / 4 := by
        dsimp [ε]; ring
      rw [h_id]
      linarith
    linarith
  have hcard_lt : ((Finset.univ : Finset (Fin k)).biUnion bad).card < (Finset.range N).card := by
    rw [Finset.card_range]
    exact_mod_cast htotal_bad
  have hdiff : ((Finset.range N) \ ((Finset.univ : Finset (Fin k)).biUnion bad)).Nonempty := by
    rw [← Finset.card_pos]
    have hsub : (Finset.univ : Finset (Fin k)).biUnion bad ⊆ Finset.range N := by
      intro m hm
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hm
      exact (Finset.mem_filter.mp hi).1
    have := Finset.card_sdiff_of_subset hsub
    omega
  obtain ⟨m, hm⟩ := hdiff
  rw [Finset.mem_sdiff, Finset.mem_biUnion] at hm
  refine ⟨(m : ℝ) * h, fun i => ?_⟩
  by_contra hlt
  push Not at hlt
  exact hm.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hm.1, hlt⟩⟩

/-- **Attained Universal Gap for Integer Speeds**: for `k ≥ 1` and positive integer speeds
`w : Fin k → ℕ`, the universal threshold `1 / (2 * k)` is attained at some `t ∈ [0, 1]`. -/
theorem integer_universal_gap_attained {k : ℕ} (hk : 1 ≤ k) (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) :
    HasLonelyGap (fun i => (w i : ℝ)) (1 / (2 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hw_ne : ∀ i, (w i : ℝ) ≠ 0 := fun i => Nat.cast_ne_zero.mpr (hw i).ne'
  have hex : ∀ n : ℕ, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      IsLonelyAt (fun i => (w i : ℝ))
        (1 / (2 * (k : ℝ)) - 1 / (2 * (k : ℝ) * ((n : ℝ) + 2))) t := by
    intro n
    have hδ : 1 / (2 * (k : ℝ)) - 1 / (2 * (k : ℝ) * ((n : ℝ) + 2)) < 1 / (2 * (k : ℝ)) := by
      have : 0 < 1 / (2 * (k : ℝ) * ((n : ℝ) + 2)) := by positivity
      linarith
    obtain ⟨t, ht⟩ := universal_gap_lower_bound hk (fun i => (w i : ℝ)) hw_ne hδ
    refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, fun i => ?_⟩
    have hmul : (w i : ℝ) * Int.fract t =
        (w i : ℝ) * t - (((w i : ℤ) * ⌊t⌋ : ℤ) : ℝ) := by
      have ht_eq := Int.floor_add_fract t
      calc (w i : ℝ) * Int.fract t = (w i : ℝ) * (t - (⌊t⌋ : ℝ)) := by
            congr 1
        _ = (w i : ℝ) * t - (((w i : ℤ) * ⌊t⌋ : ℤ) : ℝ) := by push_cast; ring
    rw [hmul, fracDist_sub_int]
    exact ht i
  choose s hs_mem hs_lonely using hex
  obtain ⟨t_star, ht_star_mem, φ, hφ_mono, hφ_lim⟩ :=
    isCompact_Icc.isSeqCompact hs_mem
  refine ⟨t_star, fun i => ?_⟩
  rw [le_fracDist_iff_forall_int]
  intro m
  have h_le_seq : ∀ n : ℕ,
      1 / (2 * (k : ℝ)) - 1 / (2 * (k : ℝ) * ((φ n : ℝ) + 2)) ≤
        |(w i : ℝ) * s (φ n) - (m : ℝ)| := by
    intro n
    exact le_fracDist_iff_forall_int _ _ |>.mp (hs_lonely (φ n) i) m
  have h_lim_rhs : Filter.Tendsto (fun n => |(w i : ℝ) * s (φ n) - (m : ℝ)|)
      Filter.atTop (nhds |(w i : ℝ) * t_star - (m : ℝ)|) := by
    exact ((continuous_const.mul continuous_id |>.sub continuous_const).abs.continuousAt).tendsto.comp hφ_lim
  have h_lim_lhs : Filter.Tendsto
      (fun n => 1 / (2 * (k : ℝ)) - 1 / (2 * (k : ℝ) * ((φ n : ℝ) + 2)))
      Filter.atTop (nhds (1 / (2 * (k : ℝ)))) := by
    have hφ_atTop : Filter.Tendsto (fun n => (φ n : ℝ) + 2) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun B => ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt B
      refine ⟨N₀, fun n hn => ?_⟩
      have h1 : N₀ ≤ φ n := le_trans hn (hφ_mono.id_le n)
      have h2 : (N₀ : ℝ) ≤ (φ n : ℝ) := by exact_mod_cast h1
      linarith
    have h_inv : Filter.Tendsto (fun n => 1 / (2 * (k : ℝ) * ((φ n : ℝ) + 2))) Filter.atTop (nhds 0) := by
      simp only [one_div, mul_inv_rev]
      simpa [mul_comm] using
        (Filter.Tendsto.const_mul (2 * (k : ℝ))⁻¹ (tendsto_inv_atTop_zero.comp hφ_atTop))
    simpa using tendsto_const_nhds.sub h_inv
  exact le_of_tendsto_of_tendsto' h_lim_lhs h_lim_rhs h_le_seq

/-- **Lacunary / Geometric-Ratio Gap Lower Bound**: if `0 < v 0` and `r * v i ≤ v (i + 1)`
with `r > 2`, then `HasLonelyGap v δ` holds for `δ = (r - 2) / (2 * (r - 1))` for all `k ≥ 1`. -/
theorem lacunary_gap_lower_bound {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℝ)
    (hv0 : 0 < v ⟨0, hk⟩) {r δ : ℝ} (hr : 2 < r)
    (hstep : ∀ i : ℕ, ∀ hi : i + 1 < k, r * v ⟨i, by omega⟩ ≤ v ⟨i + 1, hi⟩)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ (r - 2) / (2 * (r - 1))) :
    HasLonelyGap v δ := by
  by_cases hδ_zero : δ = 0
  · subst hδ_zero
    exact ⟨0, fun i => fracDist_nonneg _⟩
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ_zero)
  have hr1 : 0 < r - 1 := by linarith
  have hδ_half : δ < 1 / 2 := by
    have : (r - 2) / (2 * (r - 1)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  let c : ℝ := 1 - 2 * δ
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have h_rc : 2 * δ + 2 * c ≤ r * c := by
    have hmul : (r - 1) * (2 * δ) ≤ r - 2 := by
      have := hδ
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    dsimp [c]
    linarith
  have hv_pos : ∀ m : ℕ, ∀ hm : m < k, 0 < v ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro _; exact hv0
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := hstep m hm
      linarith [mul_pos (by linarith : 0 < r) h1]
  have h_nested : ∀ m : ℕ, ∀ hm : m < k,
      ∃ a b : ℝ, b - a = c / v ⟨m, hm⟩ ∧
        (∀ j : ℕ, ∀ hj : j ≤ m, ∀ t ∈ Set.Icc a b,
          δ ≤ fracDist (v ⟨j, by omega⟩ * t)) := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine ⟨δ / v ⟨0, hm⟩, (1 - δ) / v ⟨0, hm⟩, ?_, ?_⟩
      · have h0_ne := (hv_pos 0 hm).ne'
        dsimp [c]
        field_simp [h0_ne]
        ring
      · intro j hj t ht
        have hj0 : j = 0 := by omega
        subst hj0
        have hv0' : 0 < v ⟨0, hm⟩ := hv_pos 0 hm
        have hlo : δ ≤ v ⟨0, hm⟩ * t := by
          have := ht.1
          rw [div_le_iff₀ hv0', mul_comm] at this
          exact this
        have hhi : v ⟨0, hm⟩ * t ≤ 1 - δ := by
          have := ht.2
          rw [le_div_iff₀ hv0', mul_comm] at this
          exact this
        have hlt1 : v ⟨0, hm⟩ * t < 1 := by linarith
        have hge0 : 0 ≤ v ⟨0, hm⟩ * t := by linarith
        have hfr : Int.fract (v ⟨0, hm⟩ * t) = v ⟨0, hm⟩ * t :=
          Int.fract_eq_self.mpr ⟨hge0, hlt1⟩
        unfold fracDist
        rw [hfr]
        exact le_min hlo (by linarith)
    | succ m ih =>
      intro hm
      obtain ⟨a, b, hlen, hgood⟩ := ih (by omega)
      let vm := v ⟨m, by omega⟩
      let vm1 := v ⟨m + 1, hm⟩
      have hvm_pos : 0 < vm := hv_pos m (by omega)
      have hvm1_pos : 0 < vm1 := hv_pos (m + 1) hm
      have hgap : 2 * δ + 2 * c ≤ vm1 * b - vm1 * a := by
        have h1 : vm1 * b - vm1 * a = vm1 * (b - a) := by ring
        rw [h1, hlen]
        have h2 : r * vm ≤ vm1 := hstep m hm
        have h3 : (2 * δ + 2 * c) * vm ≤ vm1 * c := by
          calc (2 * δ + 2 * c) * vm ≤ (r * c) * vm := mul_le_mul_of_nonneg_right h_rc hvm_pos.le
            _ = (r * vm) * c := by ring
            _ ≤ vm1 * c := mul_le_mul_of_nonneg_right h2 hc_pos.le
        rw [← mul_div_assoc, le_div_iff₀ hvm_pos]
        exact h3
      let xlo := vm1 * a
      let xhi := vm1 * b
      let p : ℤ := ⌈xlo - δ⌉
      have hp_ge : xlo - δ ≤ (p : ℝ) := Int.le_ceil _
      have hp_lt : (p : ℝ) < xlo - δ + 1 := Int.ceil_lt_add_one _
      by_cases hcase : xlo + c ≤ (p : ℝ) - δ
      · refine ⟨xlo / vm1, (xlo + c) / vm1, ?_, ?_⟩
        · change (xlo + c) / vm1 - xlo / vm1 = c / vm1
          field_simp [hvm1_pos.ne']; ring
        · intro j hj t ht
          have hsub : t ∈ Set.Icc a b := by
            refine ⟨?_, ?_⟩
            · have := ht.1
              dsimp [xlo] at this
              rw [div_le_iff₀ hvm1_pos, mul_comm t vm1] at this
              exact le_of_mul_le_mul_left this hvm1_pos
            · have := ht.2
              rw [le_div_iff₀ hvm1_pos] at this
              have : vm1 * t ≤ vm1 * b := by linarith [hgap]
              exact le_of_mul_le_mul_left this hvm1_pos
          by_cases hjm : j ≤ m
          · exact hgood j hjm t hsub
          · have hjeq : j = m + 1 := by omega
            subst hjeq
            have hy_lo : (p : ℝ) - 1 + δ ≤ vm1 * t := by
              have := ht.1
              rw [div_le_iff₀ hvm1_pos] at this
              linarith
            have hy_hi : vm1 * t ≤ (p : ℝ) - δ := by
              have := ht.2
              rw [le_div_iff₀ hvm1_pos] at this
              linarith
            have hshift : vm1 * t - ((p - 1 : ℤ) : ℝ) ∈ Set.Icc δ (1 - δ) := by
              push_cast
              exact ⟨by linarith, by linarith⟩
            have hfr : Int.fract (vm1 * t - ((p - 1 : ℤ) : ℝ)) = vm1 * t - ((p - 1 : ℤ) : ℝ) :=
              Int.fract_eq_self.mpr ⟨by linarith [hshift.1], by linarith [hshift.2]⟩
            rw [← fracDist_sub_int (vm1 * t) (p - 1)]
            unfold fracDist
            rw [hfr]
            exact le_min hshift.1 (by linarith [hshift.2])
      · push Not at hcase
        refine ⟨((p : ℝ) + δ) / vm1, ((p : ℝ) + δ + c) / vm1, ?_, ?_⟩
        · change ((p : ℝ) + δ + c) / vm1 - ((p : ℝ) + δ) / vm1 = c / vm1
          field_simp [hvm1_pos.ne']; ring
        · intro j hj t ht
          have hsub : t ∈ Set.Icc a b := by
            refine ⟨?_, ?_⟩
            · have := ht.1
              rw [div_le_iff₀ hvm1_pos] at this
              have : vm1 * a ≤ vm1 * t := by linarith [hp_ge]
              exact le_of_mul_le_mul_left this hvm1_pos
            · have := ht.2
              rw [le_div_iff₀ hvm1_pos] at this
              have : vm1 * t ≤ vm1 * b := by linarith [hgap]
              exact le_of_mul_le_mul_left this hvm1_pos
          by_cases hjm : j ≤ m
          · exact hgood j hjm t hsub
          · have hjeq : j = m + 1 := by omega
            subst hjeq
            have hy_lo : (p : ℝ) + δ ≤ vm1 * t := by
              have := ht.1
              rw [div_le_iff₀ hvm1_pos] at this
              linarith
            have hy_hi : vm1 * t ≤ (p : ℝ) + (1 - δ) := by
              have := ht.2
              rw [le_div_iff₀ hvm1_pos] at this
              dsimp [c] at this
              linarith
            have hshift : vm1 * t - (p : ℝ) ∈ Set.Icc δ (1 - δ) :=
              ⟨by linarith, by linarith⟩
            have hfr : Int.fract (vm1 * t - (p : ℝ)) = vm1 * t - (p : ℝ) :=
              Int.fract_eq_self.mpr ⟨by linarith [hshift.1], by linarith [hshift.2]⟩
            rw [← fracDist_sub_int (vm1 * t) p]
            unfold fracDist
            rw [hfr]
            exact le_min hshift.1 (by linarith [hshift.2])
  obtain ⟨a, b, hlen, hgood⟩ := h_nested (k - 1) (by omega)
  have hvk_pos : 0 < v ⟨k - 1, by omega⟩ := hv_pos (k - 1) (by omega)
  have ha_le_b : a ≤ b := by
    have : 0 ≤ c / v ⟨k - 1, by omega⟩ := div_nonneg hc_pos.le hvk_pos.le
    linarith
  refine ⟨a, fun i => ?_⟩
  have hi_le : (i : ℕ) ≤ k - 1 := by omega
  simpa using hgood (i : ℕ) hi_le a ⟨le_refl a, ha_le_b⟩

/-- **Bohman–Holzman–Kleitman Lacunary Loneliness Criterion**: for `k ≥ 2`, if `0 < v 0` and
every consecutive ratio satisfies `v (i + 1) / v i ≥ 2 * k / (k - 1) = 2 + 2 / (k - 1)`,
then the full Lonely Runner Conjecture bound `HasLonelyGap v (1 / (k + 1))` holds. -/
theorem lacunary_loneliness_threshold {k : ℕ} (hk : 2 ≤ k) (v : Fin k → ℝ)
    (hv0 : 0 < v ⟨0, by omega⟩)
    (hstep : ∀ i : ℕ, ∀ hi : i + 1 < k,
      (2 * (k : ℝ) / ((k : ℝ) - 1)) * v ⟨i, by omega⟩ ≤ v ⟨i + 1, hi⟩) :
    HasLonelyGap v (1 / ((k + 1 : ℕ) : ℝ)) := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr : 2 < 2 * (k : ℝ) / ((k : ℝ) - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hδ : 1 / ((k + 1 : ℕ) : ℝ) ≤
      (2 * (k : ℝ) / ((k : ℝ) - 1) - 2) / (2 * (2 * (k : ℝ) / ((k : ℝ) - 1) - 1)) := by
    have h_eq : (2 * (k : ℝ) / ((k : ℝ) - 1) - 2) / (2 * (2 * (k : ℝ) / ((k : ℝ) - 1) - 1)) =
        1 / ((k : ℝ) + 1) := by
      have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
      have hk1' : (k : ℝ) + 1 ≠ 0 := by linarith
      have hden : 2 * (2 * (k : ℝ) / ((k : ℝ) - 1) - 1) ≠ 0 := by
        have : 2 * (k : ℝ) / ((k : ℝ) - 1) - 1 = ((k : ℝ) + 1) / ((k : ℝ) - 1) := by
          field_simp [hk1]; ring
        rw [this]
        positivity
      rw [div_eq_div_iff hden hk1']
      field_simp [hk1]
      ring
    rw [h_eq]
    push_cast
    exact le_refl _
  exact lacunary_gap_lower_bound (by omega) v hv0 hr hstep (by positivity) hδ

end TruthMines.LonelyRunnerOpenRegime
