import Mathlib.Analysis.Complex.ExponentialBounds
import TruthMines.LonelyRunnerShiftedLacunary.NonDyadicLacunaryMeasure

set_option autoImplicit false

/-!
# Zero-Shave Connected-Component Adjoint Measure Engine and Shifted Lacunary Lonely Runner Theorems

Machine-checked advances on the finite-`k` lacunary and tail-lacunary Lonely Runner Conjecture
(including Wills' shifted Lonely Runner formulation with arbitrary real starting positions
`s_i ∈ ℝ`, where general shifted LRC fails at `k = 5` for `(1, 2, 3, 4, 5)`):

1. **Zero-Shave Connected-Component Adjoint Measure Engine
   (`exists_positive_shifted_lonely_time_of_tail_adjoint`)**:
   Instead of shaving interval endpoints by `h / v_n` (which hits the `2 e` shaving barrier) or
   rounding to a dyadic tree (which gives `3 e` in Rosenfeld's local-obstruction bound), we track
   exact connected closed-interval intersections on `[1, T + 1]`. By a right-endpoint uniqueness
   injection on pairwise-disjoint closed intervals, the cumulative good set after `s` runners has at
   most `1 + ∑_{j < s} (v_j T + 3)` components, while each component loses at most `2 δ / v_n`
   boundary measure at runner `n`. Coupling this zero-shave recurrence with an explicit
   Pascal-binomial backward adjoint weight sequence `adjBinom` eliminates the unknown intermediate
   measures by exact algebraic telescoping.
2. **All-`k ≥ 1` Universal Shifted Lacunary Lonely Runner Theorem at `c = 37 / 5 = 7.4 < 2.723 e`
   (`shifted_lacunary_lrc_all_k`)**:
   For **every** `k ≥ 1`, every tuple of positive real speeds `v : Fin k → ℝ` satisfying
   `(k + 1)^{(37 / 5) / (k + 1)} * v_i ≤ v_{i + 1}`, and **every** tuple of real starting shifts
   `s : Fin k → ℝ`, there exists `t > 0` such that `∀ i : Fin k, 1 / (k + 1) ≤ distInt (v_i t + s_i)`,
   strictly improving Rosenfeld's unshifted all-`k` constant `3 e ≈ 8.1548`
   (`arXiv:2509.14111v2`, Oct 2025, Section 8, Corollary 10), Dubickas's unshifted large-`k`
   constant `8 e ≈ 21.746` (`Glas. Mat. Ser. III 46 (2011), 25–30`, Corollary 1.2), and (for all
   `k ≥ 39`, where `(k + 1)^{(37 / 5) / (k + 1)} < 2`) Barajas–Serra's constant ratio `2`
   (`Discrete Math. 309 (2009), 5687–5696`) and Pandey's ratio `2(k + 1)/(k - 1)`
   (`J. Integer Seq. 12 (2009)`), while holding uniformly across all real phase shifts `s_i ∈ ℝ`.
3. **Sub-`2 e` Degree-`5` Algebraic Threshold (`c > 19 / 4 = 4.75 < 1.748 e < 2 e`, and General
   `delayPoly5` Threshold `c > c_* ≈ 4.748496`) under Linear Growth
   (`shifted_lacunary_lrc_above_delayPoly5`, `shifted_lacunary_lrc_sub_two_e`)**:
   For every `c` admitting `α ∈ [37 / 8, 5]` with `α < c` and `0 < delayPoly5 (1 / α)` — in
   particular for **every** `c > 19 / 4 = 4.75 < 1.7475 e < 2 e` (since
   `delayPoly5 (4 / 19) = 721 / 12380495 > 0`, strictly below the `2 e ≈ 5.4366` shifted
   endpoint-shaving threshold as well as Rosenfeld's `3 e` and Dubickas's `8 e`)
   — there exists `k₀` such that for all `k ≥ k₀`, every tuple of positive real speeds satisfying
   Dubickas's linear condition `(1 + c * log (k + 1) / (k + 1)) * v_i ≤ v_{i + 1}` (and a fortiori
   `(k + 1)^{c / (k + 1)} * v_i ≤ v_{i + 1}`) and arbitrary real shifts `s_i ∈ ℝ` admits `t > 0`
   with `∀ i : Fin k, 1 / (k + 1) ≤ distInt (v_i t + s_i)`.
4. **Shifted Tail-Lacunary Lonely Runner Theorem with Arbitrary Slowest `⌊(k + 1) / 7⌋` Runners at
   Sub-`2 e` Constant `c > 5` (`shifted_tail_lacunary_lrc_seventh_prefix`)**:
   For every `c > 5` (`< 1.840 e < 2 e`), there exists `k₀` such that for all `k ≥ k₀`, even when
   the slowest `m₀ ≤ (k + 1) / 7` positive speeds `0 < v_0 ≤ … ≤ v_{m₀ - 1}` are **completely
   arbitrary** and only indices `j ≥ m₀ - 1` satisfy
   `(1 + c * log (k + 1) / (k + 1)) * v_j ≤ v_{j + 1}`, every tuple of real shifts `s_i ∈ ℝ` admits
   `t > 0` with `∀ i : Fin k, 1 / (k + 1) ≤ distInt (v_i t + s_i)`, simultaneously surpassing
   Czerwinski (`Discrete Math. 341 (2018), 1301–1306`, Theorem 4) in unconstrained prefix fraction
   (`1 / 7 ≈ 0.1429` vs `1 / (8 e) ≈ 0.0460`, `3.11×` larger), lacunarity constant (`c > 5 < 2 e` vs
   `c > 8 e`, `> 4.3×` smaller), and arbitrary real starting shifts.
-/

namespace TruthMines.LonelyRunnerShiftedLacunary

open scoped BigOperators
open MeasureTheory Set TruthMines.LonelyRunnerSpectralGap

/-! ### Part I: Zero-shave exact closed-interval decomposition on `[1, T + 1]` -/

private def zslUnion : List (ℝ × ℝ) → Set ℝ
  | [] => ∅
  | p :: ps => Set.Icc p.1 p.2 ∪ zslUnion ps

private def zslLen : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p :: ps => (p.2 - p.1) + zslLen ps

private lemma mem_zslUnion {t : ℝ} {L : List (ℝ × ℝ)} :
    t ∈ zslUnion L ↔ ∃ p ∈ L, t ∈ Set.Icc p.1 p.2 := by
  induction L with
  | nil => simp [zslUnion]
  | cons p ps ih =>
      simp only [zslUnion, Set.mem_union, ih, List.mem_cons]
      constructor
      · rintro (hp | ⟨q, hq, htq⟩)
        · exact ⟨p, Or.inl rfl, hp⟩
        · exact ⟨q, Or.inr hq, htq⟩
      · rintro ⟨q, rfl | hq, htq⟩
        · exact Or.inl htq
        · exact Or.inr ⟨q, hq, htq⟩

private lemma measurableSet_zslUnion (L : List (ℝ × ℝ)) :
    MeasurableSet (zslUnion L) := by
  induction L with
  | nil => exact MeasurableSet.empty
  | cons _ ps ih => exact measurableSet_Icc.union ih

private def IsZslValid (T : ℝ) (L : List (ℝ × ℝ)) : Prop :=
  (∀ p ∈ L, 1 ≤ p.1 ∧ p.2 ≤ T + 1 ∧ p.1 ≤ p.2) ∧
    L.Pairwise (fun p q ↦ Disjoint (Set.Icc p.1 p.2) (Set.Icc q.1 q.2))

private lemma zslLen_nonneg {L : List (ℝ × ℝ)} (h : ∀ p ∈ L, p.1 ≤ p.2) :
    0 ≤ zslLen L := by
  induction L with
  | nil => simp [zslLen]
  | cons p ps ih =>
      simp only [zslLen]
      have hp : 0 ≤ p.2 - p.1 := sub_nonneg.mpr (h p List.mem_cons_self)
      exact add_nonneg hp (ih fun q hq ↦ h q (List.mem_cons_of_mem p hq))

private lemma volume_zslUnion_eq {T : ℝ} {L : List (ℝ × ℝ)} (hL : IsZslValid T L) :
    volume (zslUnion L) = ENNReal.ofReal (zslLen L) := by
  rcases hL with ⟨hbnd, hpair⟩
  induction L with
  | nil => simp [zslUnion, zslLen]
  | cons p ps ih =>
      rcases List.pairwise_cons.mp hpair with ⟨hdisj_head, hpair_tail⟩
      have hbnd_tail : ∀ q ∈ ps, 1 ≤ q.1 ∧ q.2 ≤ T + 1 ∧ q.1 ≤ q.2 :=
        fun q hq ↦ hbnd q (List.mem_cons_of_mem p hq)
      have hdisj : Disjoint (Set.Icc p.1 p.2) (zslUnion ps) := by
        rw [Set.disjoint_left]
        intro t htp htps
        rcases mem_zslUnion.mp htps with ⟨q, hq, htq⟩
        exact Set.disjoint_left.mp (hdisj_head q hq) htp htq
      simp only [zslUnion, zslLen]
      rw [measure_union hdisj (measurableSet_zslUnion ps), Real.volume_Icc,
        ih hbnd_tail hpair_tail]
      have hp_nn : 0 ≤ p.2 - p.1 := sub_nonneg.mpr (hbnd p List.mem_cons_self).2.2
      have hps_nn : 0 ≤ zslLen ps :=
        zslLen_nonneg fun q hq ↦ (hbnd_tail q hq).2.2
      rw [ENNReal.ofReal_add hp_nn hps_nn]

private lemma exists_mem_zslUnion_of_pos {T : ℝ} {L : List (ℝ × ℝ)}
    (hL : IsZslValid T L) (hpos : 0 < zslLen L) :
    ∃ t : ℝ, 1 ≤ t ∧ t ∈ zslUnion L := by
  rcases hL with ⟨hbnd, hpair⟩
  induction L with
  | nil => simp [zslLen] at hpos
  | cons p ps ih =>
      by_cases hp : 0 < p.2 - p.1
      · have hp_mem := hbnd p List.mem_cons_self
        refine ⟨p.1, hp_mem.1, ?_⟩
        simp only [zslUnion, Set.mem_union]
        exact Or.inl ⟨le_rfl, hp_mem.2.2⟩
      · have hps_pos : 0 < zslLen ps := by
          simp only [zslLen] at hpos
          linarith
        rcases ih hps_pos (fun q hq ↦ hbnd q (List.mem_cons_of_mem p hq))
            (List.pairwise_cons.mp hpair).2 with ⟨t, ht1, htps⟩
        exact ⟨t, ht1, Or.inr htps⟩

private noncomputable def zslClip (v s δ : ℝ) (p : ℝ × ℝ) (m : ℤ) : ℝ × ℝ :=
  (max p.1 (((m : ℝ) + δ - s) / v), min p.2 (((m : ℝ) + 1 - δ - s) / v))

private noncomputable def zslSubdivideOne (v s δ : ℝ) (p : ℝ × ℝ) : List (ℝ × ℝ) := by
  classical
  exact ((Finset.Icc ⌊v * p.1 + s⌋ ⌈v * p.2 + s⌉).toList.map (zslClip v s δ p)).filter
    fun q ↦ decide (q.1 ≤ q.2)

private noncomputable def zslSubdivideList (v s δ : ℝ) (L : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  L.flatMap (zslSubdivideOne v s δ)

private lemma zslSubdivideList_exact {T v s δ : ℝ} {L : List (ℝ × ℝ)}
    (hT : 0 < T) (hv : 0 < v) (hδ : 0 < δ) (_h2δ : 2 * δ < 1) (hL : IsZslValid T L) :
    IsZslValid T (zslSubdivideList v s δ L) ∧
      zslUnion (zslSubdivideList v s δ L) =
        zslUnion L ∩ {t : ℝ | δ ≤ distInt (v * t + s)} ∧
      ((zslSubdivideList v s δ L).length : ℝ) ≤ (L.length : ℝ) + (v * T + 3) := by
  classical
  rcases hL with ⟨hbnd, hpair⟩
  have hone : ∀ p ∈ L,
      IsZslValid T (zslSubdivideOne v s δ p) ∧
        (∀ q ∈ zslSubdivideOne v s δ p,
          Set.Icc q.1 q.2 ⊆ Set.Icc p.1 p.2 ∧
            ∀ t ∈ Set.Icc q.1 q.2, δ ≤ distInt (v * t + s)) ∧
        (∀ t ∈ Set.Icc p.1 p.2, δ ≤ distInt (v * t + s) →
          t ∈ zslUnion (zslSubdivideOne v s δ p)) := by
    intro p hp
    rcases hbnd p hp with ⟨hp1, hp2, hple⟩
    have hsub : ∀ q ∈ zslSubdivideOne v s δ p,
        1 ≤ q.1 ∧ q.2 ≤ T + 1 ∧ q.1 ≤ q.2 ∧
          Set.Icc q.1 q.2 ⊆ Set.Icc p.1 p.2 ∧
          ∀ t ∈ Set.Icc q.1 q.2, δ ≤ distInt (v * t + s) := by
      intro q hq
      simp only [zslSubdivideOne, List.mem_filter, List.mem_map, decide_eq_true_eq] at hq
      rcases hq with ⟨⟨m, _, rfl⟩, hqle⟩
      have hq1 : p.1 ≤ (zslClip v s δ p m).1 := le_max_left _ _
      have hq2 : (zslClip v s δ p m).2 ≤ p.2 := min_le_left _ _
      refine ⟨le_trans hp1 hq1, le_trans hq2 hp2, hqle,
        fun t ht ↦ ⟨le_trans hq1 ht.1, le_trans ht.2 hq2⟩, fun t ht ↦ ?_⟩
      have hlow : ((m : ℝ) + δ - s) / v ≤ t := le_trans (le_max_right _ _) ht.1
      have hhigh : t ≤ ((m : ℝ) + 1 - δ - s) / v := le_trans ht.2 (min_le_right _ _)
      rw [div_le_iff₀ hv] at hlow
      rw [le_div_iff₀ hv] at hhigh
      exact distInt_ge_of_mem_Icc_int (m := m) (by linarith) (by linarith)
    have hpair_map :
        ((Finset.Icc ⌊v * p.1 + s⌋ ⌈v * p.2 + s⌉).toList.map (zslClip v s δ p)).Pairwise
          (fun q₁ q₂ ↦ Disjoint (Set.Icc q₁.1 q₁.2) (Set.Icc q₂.1 q₂.2)) := by
      rw [List.pairwise_map]
      refine ((Finset.nodup_toList _).pairwise_of_forall_ne fun m₁ _ m₂ _ hne ↦ ?_)
      rw [Set.disjoint_left]
      intro t ht1 ht2
      have h1_high : t ≤ ((m₁ : ℝ) + 1 - δ - s) / v := le_trans ht1.2 (min_le_right _ _)
      have h1_low : ((m₁ : ℝ) + δ - s) / v ≤ t := le_trans (le_max_right _ _) ht1.1
      have h2_high : t ≤ ((m₂ : ℝ) + 1 - δ - s) / v := le_trans ht2.2 (min_le_right _ _)
      have h2_low : ((m₂ : ℝ) + δ - s) / v ≤ t := le_trans (le_max_right _ _) ht2.1
      rw [le_div_iff₀ hv] at h1_high h2_high
      rw [div_le_iff₀ hv] at h1_low h2_low
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm_le : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast (show m₁ + 1 ≤ m₂ by omega)
        linarith
      · have hm_le : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast (show m₂ + 1 ≤ m₁ by omega)
        linarith
    refine ⟨⟨fun q hq ↦ ⟨(hsub q hq).1, (hsub q hq).2.1, (hsub q hq).2.2.1⟩,
      by simpa only [zslSubdivideOne] using hpair_map.filter _⟩,
      fun q hq ↦ (hsub q hq).2.2.2, fun t htp hdist ↦ ?_⟩
    set m : ℤ := ⌊v * t + s⌋
    have hf_eq : (m : ℝ) + Int.fract (v * t + s) = v * t + s := Int.floor_add_fract (v * t + s)
    have hm_low : (m : ℝ) + δ ≤ v * t + s := by
      unfold distInt at hdist
      linarith [le_trans hdist (min_le_left _ _)]
    have hm_high : v * t + s ≤ (m : ℝ) + 1 - δ := by
      unfold distInt at hdist
      linarith [le_trans hdist (min_le_right _ _)]
    have hm_mem : m ∈ (Finset.Icc ⌊v * p.1 + s⌋ ⌈v * p.2 + s⌉).toList := by
      rw [Finset.mem_toList, Finset.mem_Icc]
      refine ⟨Int.floor_mono (by nlinarith [htp.1]),
        le_trans (Int.floor_le_ceil _) (Int.ceil_mono (by nlinarith [htp.2]))⟩
    set q := zslClip v s δ p m
    have htq : t ∈ Set.Icc q.1 q.2 := by
      refine ⟨max_le htp.1 ?_, le_min htp.2 ?_⟩
      · rw [div_le_iff₀ hv]; linarith
      · rw [le_div_iff₀ hv]; linarith
    rw [mem_zslUnion]
    refine ⟨q, ?_, htq⟩
    simp only [zslSubdivideOne, List.mem_filter, List.mem_map, decide_eq_true_eq]
    exact ⟨⟨m, hm_mem, rfl⟩, le_trans htq.1 htq.2⟩
  set L' := zslSubdivideList v s δ L
  have hvalid' : IsZslValid T L' := by
    refine ⟨?_, ?_⟩
    · intro q hq
      simp only [L', zslSubdivideList, List.mem_flatMap] at hq
      rcases hq with ⟨p, hp, hqp⟩
      exact (hone p hp).1.1 q hqp
    · dsimp only [L', zslSubdivideList]
      induction L with
      | nil => simp
      | cons p ps ih =>
          rcases List.pairwise_cons.mp hpair with ⟨hdisj_p, hpair_ps⟩
          have hbnd_ps : ∀ r ∈ ps, 1 ≤ r.1 ∧ r.2 ≤ T + 1 ∧ r.1 ≤ r.2 :=
            fun r hr ↦ hbnd r (List.mem_cons_of_mem p hr)
          have hone_ps := fun r hr ↦ hone r (List.mem_cons_of_mem p hr)
          rw [List.flatMap_cons, List.pairwise_append]
          refine ⟨(hone p List.mem_cons_self).1.2, ih hbnd_ps hpair_ps hone_ps, ?_⟩
          intro q₁ hq1 q₂ hq2
          rw [List.mem_flatMap] at hq2
          rcases hq2 with ⟨r, hr, hqr⟩
          exact Disjoint.mono
            ((hone p List.mem_cons_self).2.1 q₁ hq1).1
            ((hone_ps r hr).2.1 q₂ hqr).1
            (hdisj_p r hr)
  have heq_union : zslUnion L' = zslUnion L ∩ {t : ℝ | δ ≤ distInt (v * t + s)} := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_zslUnion]
    constructor
    · rintro ⟨q, hq, htq⟩
      simp only [L', zslSubdivideList, List.mem_flatMap] at hq
      rcases hq with ⟨p, hp, hqp⟩
      exact ⟨⟨p, hp, ((hone p hp).2.1 q hqp).1 htq⟩, ((hone p hp).2.1 q hqp).2 t htq⟩
    · rintro ⟨⟨p, hp, htp⟩, hdist⟩
      have hmem1 := (hone p hp).2.2 t htp hdist
      rw [mem_zslUnion] at hmem1
      rcases hmem1 with ⟨q, hqp, htq⟩
      refine ⟨q, ?_, htq⟩
      simp only [L', zslSubdivideList, List.mem_flatMap]
      exact ⟨p, hp, hqp⟩
  refine ⟨hvalid', heq_union, ?_⟩
  have hnodup_snd : (L'.map Prod.snd).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine hvalid'.2.imp_of_mem fun {q₁ q₂} hq₁ hq₂ hdisj heq ↦ ?_
    have h1 : q₁.2 ∈ Set.Icc q₁.1 q₁.2 := ⟨(hvalid'.1 q₁ hq₁).2.2, le_rfl⟩
    have h2 : q₁.2 ∈ Set.Icc q₂.1 q₂.2 := by
      rw [heq]
      exact ⟨(hvalid'.1 q₂ hq₂).2.2, le_rfl⟩
    exact Set.disjoint_left.mp hdisj h1 h2
  set M : Finset ℤ := Finset.Icc ⌊v + s⌋ ⌈v * (T + 1) + s⌉
  let βf : ℤ → ℝ := fun m ↦ ((m : ℝ) + 1 - δ - s) / v
  have hsub_finset :
      (L'.map Prod.snd).toFinset ⊆ (L.map Prod.snd).toFinset ∪ M.image βf := by
    intro y hy
    rw [List.mem_toFinset, List.mem_map] at hy
    rcases hy with ⟨q, hq, rfl⟩
    simp only [L', zslSubdivideList, List.mem_flatMap, zslSubdivideOne, List.mem_filter,
      List.mem_map, Finset.mem_toList, Finset.mem_Icc, decide_eq_true_eq] at hq
    rcases hq with ⟨p, hp, ⟨m, ⟨hm_lo, hm_hi⟩, rfl⟩, _⟩
    rcases hbnd p hp with ⟨hp1, hp2, _⟩
    have hm_M : m ∈ M := by
      dsimp [M]
      rw [Finset.mem_Icc]
      exact ⟨le_trans (Int.floor_mono (by nlinarith)) hm_lo,
        le_trans hm_hi (Int.ceil_mono (by nlinarith))⟩
    rw [Finset.mem_union]
    rcases min_choice p.2 (βf m) with hmin_p | hmin_β
    · left
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨p, hp, by simpa [zslClip, βf] using hmin_p.symm⟩
    · right
      rw [Finset.mem_image]
      exact ⟨m, hm_M, by simpa [zslClip, βf] using hmin_β.symm⟩
  have hcard_nat : L'.length ≤ L.length + M.card := by
    have hc1 : (L'.map Prod.snd).toFinset.card = L'.length := by
      rw [List.toFinset_card_of_nodup hnodup_snd, List.length_map]
    calc
      L'.length = (L'.map Prod.snd).toFinset.card := hc1.symm
      _ ≤ ((L.map Prod.snd).toFinset ∪ M.image βf).card := Finset.card_le_card hsub_finset
      _ ≤ (L.map Prod.snd).toFinset.card + (M.image βf).card := Finset.card_union_le _ _
      _ ≤ (L.map Prod.snd).length + M.card :=
          Nat.add_le_add (List.toFinset_card_le _) Finset.card_image_le
      _ = L.length + M.card := by rw [List.length_map]
  have hM_real : ((M.card : ℕ) : ℝ) ≤ v * T + 3 := by
    set aℤ : ℤ := ⌊v + s⌋
    set bℤ : ℤ := ⌈v * (T + 1) + s⌉
    have habℤ : aℤ ≤ bℤ := by
      have hreal : (aℤ : ℝ) ≤ (bℤ : ℝ) :=
        le_trans (Int.floor_le (v + s))
          (le_trans (by nlinarith : v + s ≤ v * (T + 1) + s) (Int.le_ceil _))
      exact_mod_cast hreal
    have hcard_eq : M.card = (bℤ + 1 - aℤ).toNat := by
      dsimp [M, aℤ, bℤ]
      exact Int.card_Icc _ _
    have hnn : 0 ≤ bℤ + 1 - aℤ := by omega
    have hcast : ((M.card : ℕ) : ℝ) = (bℤ : ℝ) + 1 - (aℤ : ℝ) := by
      rw [hcard_eq]
      have hz : (((bℤ + 1 - aℤ).toNat : ℕ) : ℤ) = bℤ + 1 - aℤ := Int.toNat_of_nonneg hnn
      have hr : (((bℤ + 1 - aℤ).toNat : ℕ) : ℝ) = ((bℤ + 1 - aℤ : ℤ) : ℝ) := by
        exact_mod_cast hz
      rw [hr]
      push_cast
      ring
    have hb_lt : (bℤ : ℝ) < v * (T + 1) + s + 1 := Int.ceil_lt_add_one _
    have ha_gt : v + s - 1 < (aℤ : ℝ) := Int.sub_one_lt_floor _
    linarith
  have hcard_r : (L'.length : ℝ) ≤ (L.length : ℝ) + ((M.card : ℕ) : ℝ) := by
    exact_mod_cast hcard_nat
  linarith

private lemma volume_zslUnion_bad_le {v s δ : ℝ} (hv : 0 < v) (hδ0 : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2) :
    ∀ {L : List (ℝ × ℝ)}, (∀ p ∈ L, p.1 ≤ p.2) →
      volume {t ∈ zslUnion L | distInt (v * t + s) ≤ δ} ≤
        ENNReal.ofReal (2 * δ * zslLen L + (2 * δ / v) * (L.length : ℝ)) := by
  intro L hple
  induction L with
  | nil => simp [zslUnion, zslLen]
  | cons p ps ih =>
      have hp : p.1 ≤ p.2 := hple p List.mem_cons_self
      have hps : ∀ q ∈ ps, q.1 ≤ q.2 := fun q hq ↦ hple q (List.mem_cons_of_mem p hq)
      have hsub :
          {t ∈ zslUnion (p :: ps) | distInt (v * t + s) ≤ δ} ⊆
            {t ∈ Set.Icc p.1 p.2 | distInt (v * t + s) ≤ δ} ∪
              {t ∈ zslUnion ps | distInt (v * t + s) ≤ δ} := by
        intro t ⟨ht, hdist⟩
        rcases ht with htp | htps
        · exact Or.inl ⟨htp, hdist⟩
        · exact Or.inr ⟨htps, hdist⟩
      have hnn1 : 0 ≤ 2 * δ * ((p.2 - p.1) + 1 / v) := by
        have : 0 ≤ p.2 - p.1 := sub_nonneg.mpr hp
        positivity
      have hnn2 : 0 ≤ 2 * δ * zslLen ps + (2 * δ / v) * (ps.length : ℝ) := by
        have : 0 ≤ zslLen ps := zslLen_nonneg hps
        positivity
      calc
        volume {t ∈ zslUnion (p :: ps) | distInt (v * t + s) ≤ δ}
          ≤ volume {t ∈ Set.Icc p.1 p.2 | distInt (v * t + s) ≤ δ} +
              volume {t ∈ zslUnion ps | distInt (v * t + s) ≤ δ} :=
            le_trans (measure_mono hsub) (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (2 * δ * ((p.2 - p.1) + 1 / v)) +
              ENNReal.ofReal (2 * δ * zslLen ps + (2 * δ / v) * (ps.length : ℝ)) :=
            add_le_add (volume_Icc_real_bad_le hv hp hδ0 hδ_half) (ih hps)
        _ = ENNReal.ofReal (2 * δ * zslLen (p :: ps) + (2 * δ / v) * ((p :: ps).length : ℝ)) := by
            rw [← ENNReal.ofReal_add hnn1 hnn2]
            congr 1
            simp only [zslLen, List.length_cons, Nat.cast_add, Nat.cast_one]
            ring

private lemma zslLen_sub_le_of_subset {T v s δ : ℝ} {A B : List (ℝ × ℝ)}
    (hT : 0 < T) (hv : 0 < v) (hδ : 0 < δ) (h2δ : 2 * δ < 1)
    (hA : IsZslValid T A) (hB : IsZslValid T B) (hAB : zslUnion A ⊆ zslUnion B) :
    zslLen A - zslLen (zslSubdivideList v s δ A) ≤
      2 * δ * zslLen B + (2 * δ / v) * (B.length : ℝ) := by
  set A' := zslSubdivideList v s δ A
  rcases zslSubdivideList_exact hT hv hδ h2δ hA with ⟨hA', hA'_eq, _⟩
  have hcover : zslUnion A ⊆ zslUnion A' ∪ {t ∈ zslUnion B | distInt (v * t + s) ≤ δ} := by
    intro t htA
    by_cases hgood : δ ≤ distInt (v * t + s)
    · left
      rw [hA'_eq]
      exact ⟨htA, hgood⟩
    · right
      exact ⟨hAB htA, le_of_lt (not_le.mp hgood)⟩
  have hnnA' : 0 ≤ zslLen A' := zslLen_nonneg fun q hq ↦ (hA'.1 q hq).2.2
  have hnnB : 0 ≤ 2 * δ * zslLen B + (2 * δ / v) * (B.length : ℝ) := by
    have : 0 ≤ zslLen B := zslLen_nonneg fun q hq ↦ (hB.1 q hq).2.2
    positivity
  have hvol :
      ENNReal.ofReal (zslLen A) ≤
        ENNReal.ofReal (zslLen A' + (2 * δ * zslLen B + (2 * δ / v) * (B.length : ℝ))) := by
    calc
      ENNReal.ofReal (zslLen A) = volume (zslUnion A) := (volume_zslUnion_eq hA).symm
      _ ≤ volume (zslUnion A') + volume {t ∈ zslUnion B | distInt (v * t + s) ≤ δ} :=
          le_trans (measure_mono hcover) (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (zslLen A') +
            ENNReal.ofReal (2 * δ * zslLen B + (2 * δ / v) * (B.length : ℝ)) := by
          rw [volume_zslUnion_eq hA']
          exact add_le_add le_rfl
            (volume_zslUnion_bad_le hv (le_of_lt hδ) (by linarith) fun q hq ↦ (hB.1 q hq).2.2)
      _ = ENNReal.ofReal (zslLen A' + (2 * δ * zslLen B + (2 * δ / v) * (B.length : ℝ))) := by
          rw [ENNReal.ofReal_add hnnA' hnnB]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (add_nonneg hnnA' hnnB)).mp hvol
  linarith

private noncomputable def zslCumul (T : ℝ) (v s : ℕ → ℝ) (δ : ℝ) : ℕ → List (ℝ × ℝ)
  | 0 => [(1, T + 1)]
  | n + 1 => zslSubdivideList (v n) (s n) δ (zslCumul T v s δ n)

private lemma zslCumul_props {T δ : ℝ} {v s : ℕ → ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (h2δ : 2 * δ < 1) (hv : ∀ n : ℕ, 0 < v n) :
    ∀ n : ℕ,
      IsZslValid T (zslCumul T v s δ n) ∧
        zslUnion (zslCumul T v s δ n) =
          Set.Icc 1 (T + 1) ∩ {t : ℝ | ∀ i < n, δ ≤ distInt (v i * t + s i)} ∧
        ((zslCumul T v s δ n).length : ℝ) ≤
          1 + ∑ j ∈ Finset.range n, (v j * T + 3) := by
  intro n
  induction n with
  | zero =>
      refine ⟨⟨?_, by simp [zslCumul]⟩, ?_, by simp [zslCumul]⟩
      · intro p hp
        simp only [zslCumul, List.mem_singleton] at hp
        subst hp
        exact ⟨le_rfl, le_rfl, by linarith⟩
      · ext t
        simp [zslCumul, zslUnion]
  | succ n ih =>
      rcases ih with ⟨hval, hunion, hlen⟩
      rcases zslSubdivideList_exact hT (hv n) hδ h2δ hval with ⟨hval', hunion', hlen'⟩
      refine ⟨hval', ?_, ?_⟩
      · change zslUnion (zslSubdivideList (v n) (s n) δ (zslCumul T v s δ n)) = _
        rw [hunion', hunion]
        ext t
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨htI, hprev⟩, hcur⟩
          refine ⟨htI, fun i hi ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hprev i hlt
          · exact hcur
        · rintro ⟨htI, hall⟩
          exact ⟨⟨htI, fun i hi ↦ hall i (Nat.lt_succ_of_lt hi)⟩, hall n (Nat.lt_succ_self n)⟩
      · change ((zslSubdivideList (v n) (s n) δ (zslCumul T v s δ n)).length : ℝ) ≤ _
        rw [Finset.sum_range_succ]
        linarith

private lemma zslCumul_subset_of_le {T δ : ℝ} {v s : ℕ → ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (h2δ : 2 * δ < 1) (hv : ∀ n : ℕ, 0 < v n)
    {m n : ℕ} (hmn : m ≤ n) :
    zslUnion (zslCumul T v s δ n) ⊆ zslUnion (zslCumul T v s δ m) := by
  rw [(zslCumul_props hT hδ h2δ hv n).2.1, (zslCumul_props hT hδ h2δ hv m).2.1]
  exact fun t ⟨htI, hall⟩ ↦ ⟨htI, fun i hi ↦ hall i (lt_of_lt_of_le hi hmn)⟩

/-! ### Part II: Pascal-binomial adjoint weights and exact algebraic telescoping -/

/-- The `m`-th signed binomial summand `(-2 δ)^m * C(j - m (r - 1), m)` when `m * r ≤ j`. -/
def binomTerm (δ : ℝ) (r j m : ℕ) : ℝ :=
  if m * r ≤ j then (-2 * δ) ^ m * (Nat.choose (j - m * (r - 1)) m : ℝ) else 0

/-- Closed-form Pascal-binomial backward adjoint weight
`∑_{m : m r ≤ j} (-2 δ)^m C(j - m (r - 1), m)`. -/
def adjBinom (δ : ℝ) (r j : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (j + 1), binomTerm δ r j m

lemma adjBinom_zero (δ : ℝ) (r : ℕ) : adjBinom δ r 0 = 1 := by
  simp [adjBinom, binomTerm]

lemma adjBinom_eq_one_of_lt {δ : ℝ} {r j : ℕ} (hj : j < r) : adjBinom δ r j = 1 := by
  unfold adjBinom
  rw [Finset.sum_eq_single 0]
  · simp [binomTerm]
  · intro m _ hm0
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hgt : j < m * r := lt_of_lt_of_le hj (Nat.le_mul_of_pos_left r hm1)
    simp [binomTerm, not_le.mpr hgt]
  · simp

private lemma binomTerm_succ_sub {δ : ℝ} {r j m : ℕ} (hr : 1 ≤ r) (hjr : r ≤ j + 1) :
    binomTerm δ r (j + 1) (m + 1) - binomTerm δ r j (m + 1) =
      -2 * δ * binomTerm δ r (j + 1 - r) m := by
  by_cases h1 : j + 1 < (m + 1) * r
  · have h2 : j < (m + 1) * r := by omega
    have h3 : j + 1 - r < m * r := by
      have : (m + 1) * r = m * r + r := Nat.succ_mul m r
      omega
    simp [binomTerm, not_le.mpr h1, not_le.mpr h2, not_le.mpr h3]
  · have hle1 : (m + 1) * r ≤ j + 1 := not_lt.mp h1
    rcases eq_or_lt_of_le hle1 with heq | hlt
    · have h2 : j < (m + 1) * r := by omega
      have hmr_eq : m * r = j + 1 - r := by
        have : (m + 1) * r = m * r + r := Nat.succ_mul m r
        omega
      have hmr_le : m * r ≤ j + 1 - r := le_of_eq hmr_eq
      have htop1 : (j + 1) - (m + 1) * (r - 1) = m + 1 := by
        have hmul : (m + 1) * (r - 1) + (m + 1) = (m + 1) * r := by zify [hr]; ring
        omega
      have htop2 : (j + 1 - r) - m * (r - 1) = m := by
        have hmul : m * (r - 1) + m = m * r := by zify [hr]; ring
        omega
      simp only [binomTerm, hle1, not_le.mpr h2, hmr_le, ↓reduceIte, htop1, htop2,
        Nat.choose_self, Nat.cast_one, mul_one, sub_zero, pow_succ']
    · have hle_j : (m + 1) * r ≤ j := Nat.le_of_lt_succ hlt
      have hmr_le : m * r ≤ j + 1 - r := by
        have : (m + 1) * r = m * r + r := Nat.succ_mul m r
        omega
      set u : ℕ := j - (m + 1) * (r - 1)
      have hle_prod : (m + 1) * (r - 1) ≤ j :=
        le_trans (Nat.mul_le_mul_left (m + 1) (Nat.sub_le r 1)) hle_j
      have htop1 : (j + 1) - (m + 1) * (r - 1) = u + 1 := by
        dsimp [u]; omega
      have htop2 : (j + 1 - r) - m * (r - 1) = u := by
        have hmul : (m + 1) * (r - 1) = m * (r - 1) + (r - 1) := Nat.succ_mul m (r - 1)
        dsimp [u]; omega
      simp only [binomTerm, hle1, hle_j, hmr_le, ↓reduceIte, htop1, htop2]
      have hchoose : (Nat.choose (u + 1) (m + 1) : ℝ) =
          (Nat.choose u m : ℝ) + (Nat.choose u (m + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ u m
      rw [hchoose, pow_succ']
      ring

lemma adjBinom_succ_sub {δ : ℝ} {r j : ℕ} (hr : 1 ≤ r) (hjr : r ≤ j + 1) :
    adjBinom δ r (j + 1) - adjBinom δ r j = -2 * δ * adjBinom δ r (j + 1 - r) := by
  have hlhs1 : adjBinom δ r (j + 1) =
      1 + ∑ m ∈ Finset.range (j + 1), binomTerm δ r (j + 1) (m + 1) := by
    unfold adjBinom
    rw [Finset.sum_range_succ']
    simp [binomTerm, add_comm]
  have hlhs2 : adjBinom δ r j =
      1 + ∑ m ∈ Finset.range (j + 1), binomTerm δ r j (m + 1) := by
    unfold adjBinom
    have hext : ∑ m ∈ Finset.range (j + 1), binomTerm δ r j m =
        ∑ m ∈ Finset.range (j + 2), binomTerm δ r j m := by
      rw [Finset.sum_range_succ (fun m ↦ binomTerm δ r j m) (j + 1)]
      have hgt : j < (j + 1) * r := by
        have : j + 1 ≤ (j + 1) * r := Nat.le_mul_of_pos_right (j + 1) hr
        omega
      simp [binomTerm, not_le.mpr hgt]
    rw [hext, Finset.sum_range_succ']
    simp [binomTerm, add_comm]
  have hrhs : adjBinom δ r (j + 1 - r) =
      ∑ m ∈ Finset.range (j + 1), binomTerm δ r (j + 1 - r) m := by
    unfold adjBinom
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun m hm_in hm_not ↦ ?_
    rw [Finset.mem_range] at hm_in hm_not
    have hgt : j + 1 - r < m * r := by
      have : m ≤ m * r := Nat.le_mul_of_pos_right m hr
      omega
    simp [binomTerm, not_le.mpr hgt]
  rw [hlhs1, hlhs2, hrhs, Finset.mul_sum]
  have hdiff :
      (1 + ∑ m ∈ Finset.range (j + 1), binomTerm δ r (j + 1) (m + 1)) -
        (1 + ∑ m ∈ Finset.range (j + 1), binomTerm δ r j (m + 1)) =
      ∑ m ∈ Finset.range (j + 1),
        (binomTerm δ r (j + 1) (m + 1) - binomTerm δ r j (m + 1)) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [hdiff]
  exact Finset.sum_congr rfl fun m _ ↦ binomTerm_succ_sub hr hjr

/-- Pure algebraic adjoint telescoping identity for tail-lacunary measure sequences `M : ℕ → ℝ`
with `M 0 = 1`. -/
lemma tail_adjoint_telescoping {δ : ℝ} {k r m₀ : ℕ} (M : ℕ → ℝ)
    (hr : 1 ≤ r) (hmr : m₀ + r ≤ k) (hM0 : M 0 = 1) :
    let μ : ℕ → ℝ := fun n ↦
      if m₀ ≤ n then adjBinom δ r (k - 1 - n) else adjBinom δ r (k - 1 - m₀)
    (∑ n ∈ Finset.range (m₀ + r), μ n * (M n - M (n + 1) - 2 * δ * M 0)) +
      (∑ n ∈ Finset.Ico (m₀ + r) k, μ n * (M n - M (n + 1) - 2 * δ * M (n - r + 1))) =
    (adjBinom δ r ((k - m₀) + r - 1) - 2 * δ * (m₀ : ℝ) * adjBinom δ r (k - 1 - m₀)) - M k := by
  intro μ
  have hk_pos : 1 ≤ k := by omega
  have hsplit_diff :
      (∑ n ∈ Finset.range (m₀ + r), μ n * (M n - M (n + 1))) +
        (∑ n ∈ Finset.Ico (m₀ + r) k, μ n * (M n - M (n + 1))) =
      ∑ n ∈ Finset.range k, μ n * (M n - M (n + 1)) :=
    Finset.sum_range_add_sum_Ico (fun n ↦ μ n * (M n - M (n + 1))) hmr
  have hlin1 :
      ∑ n ∈ Finset.range (m₀ + r), μ n * (M n - M (n + 1) - 2 * δ * M 0) =
        (∑ n ∈ Finset.range (m₀ + r), μ n * (M n - M (n + 1))) -
          2 * δ * M 0 * (∑ n ∈ Finset.range (m₀ + r), μ n) := by
    have h1 : ∀ n, μ n * (M n - M (n + 1) - 2 * δ * M 0) =
        μ n * (M n - M (n + 1)) - 2 * δ * M 0 * μ n := fun _ ↦ by ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hlin2 :
      ∑ n ∈ Finset.Ico (m₀ + r) k, μ n * (M n - M (n + 1) - 2 * δ * M (n - r + 1)) =
        (∑ n ∈ Finset.Ico (m₀ + r) k, μ n * (M n - M (n + 1))) -
          ∑ n ∈ Finset.Ico (m₀ + r) k, 2 * δ * μ n * M (n - r + 1) := by
    have h1 : ∀ n, μ n * (M n - M (n + 1) - 2 * δ * M (n - r + 1)) =
        μ n * (M n - M (n + 1)) - 2 * δ * μ n * M (n - r + 1) := fun _ ↦ by ring
    simp_rw [h1, Finset.sum_sub_distrib]
  have htele_M :
      ∑ n ∈ Finset.range k, μ n * (M n - M (n + 1)) =
        μ 0 * M 0 + (∑ m ∈ Finset.Ico 1 k, (μ m - μ (m - 1)) * M m) - μ (k - 1) * M k := by
    have hsub : ∑ n ∈ Finset.range k, μ n * (M n - M (n + 1)) =
        (∑ n ∈ Finset.range k, μ n * M n) - ∑ n ∈ Finset.range k, μ n * M (n + 1) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hfirst : ∑ n ∈ Finset.range k, μ n * M n =
        μ 0 * M 0 + ∑ m ∈ Finset.Ico 1 k, μ m * M m := by
      have h0 := Finset.sum_range_add_sum_Ico (fun n ↦ μ n * M n) hk_pos
      simpa using h0.symm
    have hsecond : ∑ n ∈ Finset.range k, μ n * M (n + 1) =
        (∑ m ∈ Finset.Ico 1 k, μ (m - 1) * M m) + μ (k - 1) * M k := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
      rw [Finset.sum_range_succ]
      congr 1
      refine Finset.sum_bij (fun n _ ↦ n + 1) ?_ ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_range] at hn
        rw [Finset.mem_Ico]
        omega
      · intro a _ b _ h; omega
      · intro m hm
        rw [Finset.mem_Ico] at hm
        exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro n _; dsimp
    rw [hsub, hfirst, hsecond]
    have hcomb : (∑ m ∈ Finset.Ico 1 k, μ m * M m) - (∑ m ∈ Finset.Ico 1 k, μ (m - 1) * M m) =
        ∑ m ∈ Finset.Ico 1 k, (μ m - μ (m - 1)) * M m := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    linarith
  have hmid_cancel :
      ∑ m ∈ Finset.Ico 1 k, (μ m - μ (m - 1)) * M m =
        ∑ n ∈ Finset.Ico (m₀ + r) k, 2 * δ * μ n * M (n - r + 1) := by
    have hreidx :
        ∑ n ∈ Finset.Ico (m₀ + r) k, 2 * δ * μ n * M (n - r + 1) =
          ∑ m ∈ Finset.Ico (m₀ + 1) (k - r + 1), 2 * δ * μ (m + r - 1) * M m := by
      refine Finset.sum_bij (fun n _ ↦ n - r + 1) ?_ ?_ ?_ ?_
      · intro n hn
        rw [Finset.mem_Ico] at hn ⊢
        omega
      · intro a ha b hb h
        rw [Finset.mem_Ico] at ha hb
        omega
      · intro m hm
        rw [Finset.mem_Ico] at hm
        exact ⟨m + r - 1, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro n hn
        rw [Finset.mem_Ico] at hn
        have : n - r + 1 + r - 1 = n := by omega
        rw [this]
    rw [hreidx]
    have hsub_mid :
        ∑ m ∈ Finset.Ico (m₀ + 1) (k - r + 1), (μ m - μ (m - 1)) * M m =
          ∑ m ∈ Finset.Ico 1 k, (μ m - μ (m - 1)) * M m := by
      refine Finset.sum_subset (Finset.Ico_subset_Ico (by omega) (by omega)) ?_
      intro m hm_all hm_not
      rw [Finset.mem_Ico] at hm_all hm_not
      by_cases hm_le : m ≤ m₀
      · have hμ1 : μ m = adjBinom δ r (k - 1 - m₀) := by
          dsimp [μ]
          split_ifs with h
          · have : m = m₀ := by omega
            subst this; rfl
          · rfl
        have hμ2 : μ (m - 1) = adjBinom δ r (k - 1 - m₀) := by
          dsimp [μ]; split_ifs <;> first | rfl | omega
        rw [hμ1, hμ2, sub_self, zero_mul]
      · have hm_gt : k - r + 1 ≤ m := by omega
        have hμ1 : μ m = adjBinom δ r (k - 1 - m) := by
          dsimp [μ]; split_ifs <;> first | rfl | omega
        have hμ2 : μ (m - 1) = adjBinom δ r (k - m) := by
          dsimp [μ]; split_ifs with h
          · exact congrArg (adjBinom δ r) (by omega)
          · omega
        rw [hμ1, hμ2, adjBinom_eq_one_of_lt (by omega), adjBinom_eq_one_of_lt (by omega),
          sub_self, zero_mul]
    rw [← hsub_mid]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    have hμ1 : μ m = adjBinom δ r (k - 1 - m) := by
      dsimp [μ]; split_ifs <;> first | rfl | omega
    have hμ2 : μ (m - 1) = adjBinom δ r (k - m) := by
      dsimp [μ]; split_ifs with h
      · exact congrArg (adjBinom δ r) (by omega)
      · omega
    have hμ3 : μ (m + r - 1) = adjBinom δ r (k - m - r) := by
      dsimp [μ]; split_ifs with h
      · exact congrArg (adjBinom δ r) (by omega)
      · omega
    rw [hμ1, hμ2, hμ3]
    set j : ℕ := k - 1 - m
    have hkm : k - m = j + 1 := by dsimp [j]; omega
    rw [hkm]
    have hcoeff : adjBinom δ r j - adjBinom δ r (j + 1) = 2 * δ * adjBinom δ r (j + 1 - r) := by
      have hrec := adjBinom_succ_sub (δ := δ) hr (j := j) (by dsimp [j]; omega)
      linarith
    rw [hcoeff]
  have hc0_sum :
      μ 0 - 2 * δ * (∑ n ∈ Finset.range (m₀ + r), μ n) =
        adjBinom δ r ((k - m₀) + r - 1) - 2 * δ * (m₀ : ℝ) * adjBinom δ r (k - 1 - m₀) := by
    rw [← Finset.sum_range_add_sum_Ico μ (Nat.le_add_right m₀ r)]
    have hpart1 : ∑ n ∈ Finset.range m₀, μ n = (m₀ : ℝ) * adjBinom δ r (k - 1 - m₀) := by
      have hcongr : ∑ n ∈ Finset.range m₀, μ n =
          ∑ _n ∈ Finset.range m₀, adjBinom δ r (k - 1 - m₀) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [Finset.mem_range] at hn
        dsimp [μ]; split_ifs <;> first | rfl | omega
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpart2 :
        -2 * δ * (∑ n ∈ Finset.Ico m₀ (m₀ + r), μ n) =
          adjBinom δ r ((k - m₀) + r - 1) - adjBinom δ r (k - 1 - m₀) := by
      rw [Finset.mul_sum]
      have hbij :
          ∑ n ∈ Finset.Ico m₀ (m₀ + r), (-2 * δ * μ n) =
            ∑ i ∈ Finset.range r,
              (adjBinom δ r (k - m₀ + i) - adjBinom δ r (k - 1 - m₀ + i)) := by
        refine Finset.sum_bij (fun n _ ↦ m₀ + r - 1 - n) ?_ ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
        · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
        · intro i hi; rw [Finset.mem_range] at hi
          exact ⟨m₀ + r - 1 - i, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro n hn
          rw [Finset.mem_Ico] at hn
          have hμn : μ n = adjBinom δ r (k - 1 - n) := by dsimp [μ]; simp only [hn.1, ↓reduceIte]
          rw [hμn]
          set j : ℕ := k - 1 - m₀ + (m₀ + r - 1 - n)
          have hj1 : k - m₀ + (m₀ + r - 1 - n) = j + 1 := by dsimp [j]; omega
          have hjr_eq : j + 1 - r = k - 1 - n := by dsimp [j]; omega
          rw [hj1]
          have hrec := adjBinom_succ_sub (δ := δ) hr (j := j) (by dsimp [j]; omega)
          rw [hjr_eq] at hrec
          exact hrec.symm
      rw [hbij]
      have htele_r :
          ∀ t : ℕ,
            ∑ i ∈ Finset.range t,
              (adjBinom δ r (k - m₀ + i) - adjBinom δ r (k - 1 - m₀ + i)) =
            adjBinom δ r (k - 1 - m₀ + t) - adjBinom δ r (k - 1 - m₀) := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
            rw [Finset.sum_range_succ, ih]
            have : k - m₀ + t = k - 1 - m₀ + (t + 1) := by omega
            rw [this]
            ring
      rw [htele_r r]
      have : k - 1 - m₀ + r = (k - m₀) + r - 1 := by omega
      rw [this]
    have hμ0 : μ 0 = adjBinom δ r (k - 1 - m₀) := by
      dsimp [μ]
      split_ifs with h0
      · have : m₀ = 0 := by omega
        subst this; rfl
      · rfl
    rw [hμ0, hpart1]
    linarith [hpart2]
  have hμ_last : μ (k - 1) = 1 := by
    dsimp [μ]
    split_ifs with h
    · rw [show k - 1 - (k - 1) = 0 by omega, adjBinom_zero]
    · omega
  rw [hlin1, hlin2]
  rw [hM0, mul_one] at htele_M ⊢
  rw [hμ_last, one_mul] at htele_M
  linarith [hsplit_diff, htele_M, hmid_cancel, hc0_sum]

/-- Zero-extended speed ratio `v j / v n` when `j < k` and `n < k`, and `0` otherwise. -/
noncomputable def speedRatioAt {k : ℕ} (v : Fin k → ℝ) (j n : ℕ) : ℝ :=
  if hj : j < k then if hn : n < k then v ⟨j, hj⟩ / v ⟨n, hn⟩ else 0 else 0

lemma speedRatioAt_eq {k : ℕ} (v : Fin k → ℝ) {j n : ℕ} (hj : j < k) (hn : n < k) :
    speedRatioAt v j n = v ⟨j, hj⟩ / v ⟨n, hn⟩ := by
  simp [speedRatioAt, hj, hn]

/-- **Master Zero-Shave Connected-Component Tail-Adjoint Existence Engine**:
given positive real speeds `v : Fin k → ℝ`, arbitrary real shifts `s : Fin k → ℝ`, `0 < δ < 1 / 2`,
and `1 ≤ r`, `m₀ + r ≤ k` such that all adjoint weights `adjBinom δ r j` (`j < k - m₀`) are
nonnegative and the main adjoint constant strictly exceeds the weighted speed-ratio sum, there
exists `t ≥ 1 > 0` achieving `∀ i : Fin k, δ ≤ distInt (v i * t + s i)`. -/
theorem exists_positive_shifted_lonely_time_of_tail_adjoint {k r m₀ : ℕ} {δ : ℝ}
    {v s : Fin k → ℝ}
    (hr : 1 ≤ r) (hmr : m₀ + r ≤ k) (hδ : 0 < δ) (h2δ : 2 * δ < 1)
    (hv_pos : ∀ i : Fin k, 0 < v i)
    (hμ_nn : ∀ j : ℕ, j < k - m₀ → 0 ≤ adjBinom δ r j)
    (hgap :
      2 * δ *
        (∑ n ∈ Finset.Ico (m₀ + r) k,
          adjBinom δ r (k - 1 - n) *
            (∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n)) <
      adjBinom δ r ((k - m₀) + r - 1) - 2 * δ * (m₀ : ℝ) * adjBinom δ r (k - 1 - m₀)) :
    ∃ t : ℝ, 0 < t ∧ ∀ i : Fin k, δ ≤ distInt (v i * t + s i) := by
  have hk_pos : 0 < k := by omega
  let vExt : ℕ → ℝ := fun n ↦ if hn : n < k then v ⟨n, hn⟩ else 1
  let sExt : ℕ → ℝ := fun n ↦ if hn : n < k then s ⟨n, hn⟩ else 0
  have hvExt : ∀ n : ℕ, 0 < vExt n := by
    intro n
    dsimp [vExt]
    split_ifs with hn
    · exact hv_pos ⟨n, hn⟩
    · norm_num
  let μ : ℕ → ℝ := fun n ↦
    if m₀ ≤ n then adjBinom δ r (k - 1 - n) else adjBinom δ r (k - 1 - m₀)
  have hμ_all_nn : ∀ n < k, 0 ≤ μ n := by
    intro n hn
    dsimp [μ]
    split_ifs with hmn
    · exact hμ_nn (k - 1 - n) (by omega)
    · exact hμ_nn (k - 1 - m₀) (by omega)
  set MainGap : ℝ :=
    (adjBinom δ r ((k - m₀) + r - 1) - 2 * δ * (m₀ : ℝ) * adjBinom δ r (k - 1 - m₀)) -
      2 * δ *
        (∑ n ∈ Finset.Ico (m₀ + r) k,
          adjBinom δ r (k - 1 - n) *
            (∑ j ∈ Finset.range (n - r + 1), vExt j / vExt n))
  have hMainGap_pos : 0 < MainGap := by
    dsimp [MainGap]
    have hsum_eq :
        (∑ n ∈ Finset.Ico (m₀ + r) k,
          adjBinom δ r (k - 1 - n) *
            (∑ j ∈ Finset.range (n - r + 1), vExt j / vExt n)) =
        (∑ n ∈ Finset.Ico (m₀ + r) k,
          adjBinom δ r (k - 1 - n) *
            (∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n)) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnk : n < k := (Finset.mem_Ico.mp hn).2
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := by rw [Finset.mem_range] at hj; omega
      rw [speedRatioAt_eq v hjk hnk]
      simp [vExt, hjk, hnk]
    rw [hsum_eq]
    linarith
  set BndCoeff : ℝ :=
    (∑ n ∈ Finset.range (m₀ + r), μ n * (2 * δ / vExt n)) +
      (∑ n ∈ Finset.Ico (m₀ + r) k, μ n * (2 * δ * ((3 * ((n - r + 1 : ℕ) : ℝ) + 1) / vExt n)))
  have hBnd_nn : 0 ≤ BndCoeff := by
    dsimp [BndCoeff]
    refine add_nonneg (Finset.sum_nonneg fun n hn ↦ ?_) (Finset.sum_nonneg fun n hn ↦ ?_)
    · have hnk : n < k := lt_of_lt_of_le (Finset.mem_range.mp hn) hmr
      exact mul_nonneg (hμ_all_nn n hnk) (div_nonneg (by linarith) (le_of_lt (hvExt n)))
    · have hnk : n < k := (Finset.mem_Ico.mp hn).2
      have hpos_v : 0 < vExt n := hvExt n
      exact mul_nonneg (hμ_all_nn n hnk) (by positivity)
  set T : ℝ := (2 * BndCoeff + 1) / MainGap
  have hT_pos : 0 < T := div_pos (by linarith) hMainGap_pos
  let M : ℕ → ℝ := fun n ↦ zslLen (zslCumul T vExt sExt δ n) / T
  have hM0 : M 0 = 1 := by
    dsimp [M, zslCumul, zslLen]
    field_simp [ne_of_gt hT_pos]
    ring
  have hstep_init : ∀ n ∈ Finset.range (m₀ + r),
      M n - M (n + 1) - 2 * δ * M 0 ≤ (2 * δ / vExt n) / T := by
    intro n hn
    have hprops_n := zslCumul_props hT_pos hδ h2δ hvExt n (s := sExt)
    have hprops_0 := zslCumul_props hT_pos hδ h2δ hvExt 0 (s := sExt)
    have hsub0 := zslCumul_subset_of_le hT_pos hδ h2δ hvExt (Nat.zero_le n) (s := sExt)
    have hloss := zslLen_sub_le_of_subset hT_pos (hvExt n) hδ h2δ hprops_n.1 hprops_0.1 hsub0
      (s := sExt n)
    have hlen0 : ((zslCumul T vExt sExt δ 0).length : ℝ) = 1 := by simp [zslCumul]
    have hstep_def :
        zslSubdivideList (vExt n) (sExt n) δ (zslCumul T vExt sExt δ n) =
          zslCumul T vExt sExt δ (n + 1) := rfl
    rw [hlen0, mul_one, hstep_def] at hloss
    dsimp [M]
    have hdiv := (div_le_div_iff_of_pos_right hT_pos).mpr hloss
    have hrew1 : (zslLen (zslCumul T vExt sExt δ n) -
        zslLen (zslCumul T vExt sExt δ (n + 1))) / T =
        zslLen (zslCumul T vExt sExt δ n) / T -
          zslLen (zslCumul T vExt sExt δ (n + 1)) / T := sub_div _ _ _
    have hrew2 : (2 * δ * zslLen (zslCumul T vExt sExt δ 0) + 2 * δ / vExt n) / T =
        2 * δ * (zslLen (zslCumul T vExt sExt δ 0) / T) + (2 * δ / vExt n) / T := by
      rw [add_div, mul_div_assoc]
    linarith
  have hstep_tail : ∀ n ∈ Finset.Ico (m₀ + r) k,
      M n - M (n + 1) - 2 * δ * M (n - r + 1) ≤
        2 * δ * (∑ j ∈ Finset.range (n - r + 1), vExt j / vExt n) +
          (2 * δ * ((3 * ((n - r + 1 : ℕ) : ℝ) + 1) / vExt n)) / T := by
    intro n hn
    have hnr_le : n - r + 1 ≤ n := by rw [Finset.mem_Ico] at hn; omega
    have hprops_n := zslCumul_props hT_pos hδ h2δ hvExt n (s := sExt)
    have hprops_m := zslCumul_props hT_pos hδ h2δ hvExt (n - r + 1) (s := sExt)
    have hsub_m := zslCumul_subset_of_le hT_pos hδ h2δ hvExt hnr_le (s := sExt)
    have hloss := zslLen_sub_le_of_subset hT_pos (hvExt n) hδ h2δ hprops_n.1 hprops_m.1 hsub_m
      (s := sExt n)
    have hlen_m := hprops_m.2.2
    have hsum_split :
        1 + (∑ j ∈ Finset.range (n - r + 1), (vExt j * T + 3)) =
          T * (∑ j ∈ Finset.range (n - r + 1), vExt j) + (3 * ((n - r + 1 : ℕ) : ℝ) + 1) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      ring
    have hstep_def :
        zslSubdivideList (vExt n) (sExt n) δ (zslCumul T vExt sExt δ n) =
          zslCumul T vExt sExt δ (n + 1) := rfl
    rw [hstep_def] at hloss
    have hloss2 :
        zslLen (zslCumul T vExt sExt δ n) - zslLen (zslCumul T vExt sExt δ (n + 1)) ≤
          2 * δ * zslLen (zslCumul T vExt sExt δ (n - r + 1)) +
            (2 * δ / vExt n) *
              (T * (∑ j ∈ Finset.range (n - r + 1), vExt j) +
                (3 * ((n - r + 1 : ℕ) : ℝ) + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hlen_m
        (div_nonneg (by linarith : (0 : ℝ) ≤ 2 * δ) (le_of_lt (hvExt n)))
      rw [hsum_split] at hmul
      linarith
    dsimp [M]
    have hdiv := (div_le_div_iff_of_pos_right hT_pos).mpr hloss2
    have hvn_ne : vExt n ≠ 0 := ne_of_gt (hvExt n)
    have hT_ne : T ≠ 0 := ne_of_gt hT_pos
    have hrew :
        (2 * δ * zslLen (zslCumul T vExt sExt δ (n - r + 1)) +
          (2 * δ / vExt n) *
            (T * (∑ j ∈ Finset.range (n - r + 1), vExt j) +
              (3 * ((n - r + 1 : ℕ) : ℝ) + 1))) / T =
        2 * δ * (zslLen (zslCumul T vExt sExt δ (n - r + 1)) / T) +
          2 * δ * (∑ j ∈ Finset.range (n - r + 1), vExt j / vExt n) +
          (2 * δ * ((3 * ((n - r + 1 : ℕ) : ℝ) + 1) / vExt n)) / T := by
      have hsum_div : (∑ j ∈ Finset.range (n - r + 1), vExt j) / vExt n =
          ∑ j ∈ Finset.range (n - r + 1), vExt j / vExt n := Finset.sum_div _ _ _
      rw [← hsum_div]
      field_simp [hvn_ne, hT_ne]
      ring
    rw [sub_div, hrew] at hdiv
    linarith
  have htele := tail_adjoint_telescoping (δ := δ) M hr hmr hM0
  have hsum1 :
      ∑ n ∈ Finset.range (m₀ + r), μ n * (M n - M (n + 1) - 2 * δ * M 0) ≤
        (∑ n ∈ Finset.range (m₀ + r), μ n * (2 * δ / vExt n)) / T := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hnk : n < k := lt_of_lt_of_le (Finset.mem_range.mp hn) hmr
    have hm := mul_le_mul_of_nonneg_left (hstep_init n hn) (hμ_all_nn n hnk)
    calc
      μ n * (M n - M (n + 1) - 2 * δ * M 0) ≤ μ n * ((2 * δ / vExt n) / T) := hm
      _ = (μ n * (2 * δ / vExt n)) / T := by ring
  have hsum2 :
      ∑ n ∈ Finset.Ico (m₀ + r) k, μ n * (M n - M (n + 1) - 2 * δ * M (n - r + 1)) ≤
        2 * δ * (∑ n ∈ Finset.Ico (m₀ + r) k,
            adjBinom δ r (k - 1 - n) * (∑ j ∈ Finset.range (n - r + 1), vExt j / vExt n)) +
          (∑ n ∈ Finset.Ico (m₀ + r) k,
            μ n * (2 * δ * ((3 * ((n - r + 1 : ℕ) : ℝ) + 1) / vExt n))) / T := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hnk : n < k := (Finset.mem_Ico.mp hn).2
    have hm := mul_le_mul_of_nonneg_left (hstep_tail n hn) (hμ_all_nn n hnk)
    have hμ_eq : μ n = adjBinom δ r (k - 1 - n) := by
      have hmn : m₀ ≤ n := le_trans (Nat.le_add_right m₀ r) (Finset.mem_Ico.mp hn).1
      dsimp [μ]; simp only [hmn, ↓reduceIte]
    calc
      μ n * (M n - M (n + 1) - 2 * δ * M (n - r + 1))
        ≤ μ n * (2 * δ * (∑ j ∈ Finset.range (n - r + 1), vExt j / vExt n) +
            (2 * δ * ((3 * ((n - r + 1 : ℕ) : ℝ) + 1) / vExt n)) / T) := hm
      _ = 2 * δ * (adjBinom δ r (k - 1 - n) * (∑ j ∈ Finset.range (n - r + 1), vExt j / vExt n)) +
            (μ n * (2 * δ * ((3 * ((n - r + 1 : ℕ) : ℝ) + 1) / vExt n))) / T := by
          rw [mul_add, mul_div_assoc]
          rw [hμ_eq]
          ring
  have hMk_ge : MainGap - BndCoeff / T ≤ M k := by
    have htele' :
        (∑ n ∈ Finset.range (m₀ + r), μ n * (M n - M (n + 1) - 2 * δ * M 0)) +
          (∑ n ∈ Finset.Ico (m₀ + r) k, μ n * (M n - M (n + 1) - 2 * δ * M (n - r + 1))) =
        (adjBinom δ r ((k - m₀) + r - 1) - 2 * δ * (m₀ : ℝ) * adjBinom δ r (k - 1 - m₀)) - M k :=
      htele
    dsimp only [MainGap, BndCoeff]
    rw [add_div]
    linarith only [htele', hsum1, hsum2]
  have hBnd_div : BndCoeff / T < MainGap := by
    dsimp [T]
    have hden_pos : 0 < 2 * BndCoeff + 1 := by linarith
    rw [div_div_eq_mul_div, div_lt_iff₀ hden_pos]
    nlinarith
  have hMk_pos : 0 < M k := by linarith
  have hlen_pos : 0 < zslLen (zslCumul T vExt sExt δ k) := by
    dsimp [M] at hMk_pos
    exact (div_pos_iff_of_pos_right hT_pos).mp hMk_pos
  have hprops_k := zslCumul_props hT_pos hδ h2δ hvExt k (s := sExt)
  rcases exists_mem_zslUnion_of_pos hprops_k.1 hlen_pos with ⟨t, ht1, ht_mem⟩
  rw [hprops_k.2.1] at ht_mem
  refine ⟨t, lt_of_lt_of_le zero_lt_one ht1, fun i ↦ ?_⟩
  have hi := ht_mem.2 i.1 i.2
  simp only [vExt, sExt, i.2, ↓reduceDIte] at hi
  exact hi

/-! ### Part III: Alternating-series bounds and universal positivity of `adjBinom` -/

/-- Absolute value `(2 δ)^m * C(j - m (r - 1), m)` of the `m`-th binomial summand. -/
def binomTermAbs (δ : ℝ) (r j m : ℕ) : ℝ :=
  if m * r ≤ j then (2 * δ) ^ m * (Nat.choose (j - m * (r - 1)) m : ℝ) else 0

private lemma binomTerm_eq_signed_abs (δ : ℝ) (r j m : ℕ) :
    binomTerm δ r j m = (-1 : ℝ) ^ m * binomTermAbs δ r j m := by
  unfold binomTerm binomTermAbs
  split_ifs with h
  · have : (-2 * δ) ^ m = (-1 : ℝ) ^ m * (2 * δ) ^ m := by
      rw [← mul_pow]
      ring_nf
    rw [this, mul_assoc]
  · simp

private lemma binomTermAbs_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (r j m : ℕ) :
    0 ≤ binomTermAbs δ r j m := by
  unfold binomTermAbs
  split_ifs
  · positivity
  · norm_num

private lemma binomTermAbs_anti_at_lrc {k r j m : ℕ}
    (hr : 1 ≤ r) (hj : j ≤ k + r - 1) (hm : 1 ≤ m) :
    binomTermAbs (1 / ((k : ℝ) + 1)) r j (m + 1) ≤
      binomTermAbs (1 / ((k : ℝ) + 1)) r j m := by
  set δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  by_cases h1 : (m + 1) * r ≤ j
  · have hm_le : m * r ≤ j := le_trans (Nat.mul_le_mul_right r (Nat.le_succ m)) h1
    unfold binomTermAbs
    simp only [h1, hm_le, ↓reduceIte]
    set A : ℕ := j - (m + 1) * (r - 1)
    set B : ℕ := j - m * (r - 1)
    have hAB : A ≤ B := by
      dsimp [A, B]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right (r - 1) (Nat.le_succ m)) j
    have hch_mono : Nat.choose A (m + 1) ≤ Nat.choose B (m + 1) :=
      Nat.choose_le_choose (m + 1) hAB
    have hch_id : Nat.choose B (m + 1) * (m + 1) = Nat.choose B m * (B - m) := by
      have hB_ge_m : m ≤ B := by
        dsimp [B]
        have : m * (r - 1) + m = m * r := by zify [hr]; ring
        omega
      have hchoose_aux : ∀ (n q : ℕ), q ≤ n →
          Nat.choose n (q + 1) * (q + 1) = Nat.choose n q * (n - q) := by
        intro n
        induction n with
        | zero =>
            intro q hq
            have : q = 0 := Nat.le_zero.mp hq
            subst this; simp
        | succ n ih =>
            intro q hq
            cases q with
            | zero => simp [mul_comm]
            | succ q' =>
                have hq'_le : q' ≤ n := Nat.le_of_succ_le_succ hq
                rcases eq_or_lt_of_le hq'_le with rfl | hlt
                · simp
                · have ih1 := ih q' hq'_le
                  have ih2 := ih (q' + 1) hlt
                  rw [Nat.choose_succ_succ n (q' + 1), Nat.choose_succ_succ n q']
                  set d := n - (q' + 1)
                  have hsub1 : n + 1 - (q' + 1) = d + 1 := by dsimp [d]; omega
                  have hsub2 : n - q' = d + 1 := by dsimp [d]; omega
                  rw [hsub2] at ih1
                  rw [hsub1]
                  calc
                    (n.choose (q' + 1) + n.choose (q' + 1 + 1)) * (q' + 1 + 1)
                      = n.choose (q' + 1) * (q' + 1) + n.choose (q' + 1) +
                          n.choose (q' + 1 + 1) * (q' + 1 + 1) := by ring
                    _ = n.choose q' * (d + 1) + n.choose (q' + 1) + n.choose (q' + 1) * d := by
                        rw [ih1, ih2]
                    _ = (n.choose q' + n.choose (q' + 1)) * (d + 1) := by ring
      exact hchoose_aux B m hB_ge_m
    have hBm_le_k : B - m ≤ k := by
      dsimp [B]
      have : m * (r - 1) + m = m * r := by zify [hr]; ring
      have hmr_ge_r : r ≤ m * r := Nat.le_mul_of_pos_left r hm
      omega
    have hch_real :
        (Nat.choose A (m + 1) : ℝ) * ((m : ℝ) + 1) ≤ (Nat.choose B m : ℝ) * (k : ℝ) := by
      have hnat : Nat.choose A (m + 1) * (m + 1) ≤ Nat.choose B m * k :=
        le_trans (Nat.mul_le_mul_right (m + 1) hch_mono)
          (by rw [hch_id]; exact Nat.mul_le_mul_left _ hBm_le_k)
      exact_mod_cast hnat
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2_le_m1 : (2 : ℝ) ≤ (m : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hratio : (2 * δ) * (Nat.choose A (m + 1) : ℝ) ≤ (Nat.choose B m : ℝ) := by
      dsimp [δ]
      rw [mul_one_div, div_mul_eq_mul_div, div_le_iff₀ hk1_pos]
      have hstep : 2 * (Nat.choose A (m + 1) : ℝ) ≤
          (Nat.choose A (m + 1) : ℝ) * ((m : ℝ) + 1) := by nlinarith
      have hstep2 : (Nat.choose B m : ℝ) * (k : ℝ) ≤
          (Nat.choose B m : ℝ) * ((k : ℝ) + 1) := by nlinarith
      linarith
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hratio (pow_nonneg (by positivity : 0 ≤ 2 * δ) m)
  · unfold binomTermAbs
    simp only [h1, ↓reduceIte]
    exact binomTermAbs_nonneg hδ_nn r j m

private lemma alternating_tail_even_nonneg {a : ℕ → ℝ} {s N : ℕ}
    (hanti : ∀ m : ℕ, s ≤ m → a (m + 1) ≤ a m)
    (hnn : ∀ m : ℕ, 0 ≤ a m) :
    0 ≤ ∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * a (2 * s + i) := by
  induction N using Nat.strong_induction_on generalizing s with
  | h N ih =>
      rcases N with _ | _ | N'
      · simp
      · simp [hnn (2 * s)]
      · rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hsh :
            ∑ i ∈ Finset.range N', (-1 : ℝ) ^ (i + 1 + 1) * a (2 * s + (i + 1 + 1)) =
              ∑ i ∈ Finset.range N', (-1 : ℝ) ^ i * a (2 * (s + 1) + i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hp : (-1 : ℝ) ^ (i + 1 + 1) = (-1 : ℝ) ^ i := by
            rw [pow_succ, pow_succ]; ring
          have hi2 : 2 * s + (i + 1 + 1) = 2 * (s + 1) + i := by omega
          rw [hp, hi2]
        rw [hsh]
        simp only [pow_zero, one_mul, zero_add, Nat.add_zero, pow_one, neg_one_mul]
        have h1 : a (2 * s + 1) ≤ a (2 * s) := hanti (2 * s) (by omega)
        have h2 : 0 ≤ ∑ i ∈ Finset.range N', (-1 : ℝ) ^ i * a (2 * (s + 1) + i) :=
          ih N' (by omega) (fun m hm ↦ hanti m (by omega))
        linarith

/-- Five-term (`m = 0..4`) even partial sum upper bound on `adjBinom` and six-term (`m = 0..5`)
odd partial sum lower bound on `adjBinom` at LRC threshold `δ = 1 / (k + 1)`. -/
def adjUpper4 (δ : ℝ) (r j : ℕ) : ℝ :=
  ∑ m ∈ Finset.range 5, binomTerm δ r j m

def adjLower5 (δ : ℝ) (r j : ℕ) : ℝ :=
  ∑ m ∈ Finset.range 6, binomTerm δ r j m

lemma adjBinom_sandwich_at_lrc {k r j : ℕ} (hr : 1 ≤ r) (hj : j ≤ k + r - 1) :
    adjLower5 (1 / ((k : ℝ) + 1)) r j ≤ adjBinom (1 / ((k : ℝ) + 1)) r j ∧
      adjBinom (1 / ((k : ℝ) + 1)) r j ≤ adjUpper4 (1 / ((k : ℝ) + 1)) r j ∧
      adjBinom (1 / ((k : ℝ) + 1)) r j ≤ 1 := by
  set δ : ℝ := 1 / ((k : ℝ) + 1)
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  let a : ℕ → ℝ := binomTermAbs δ r j
  have ha_nn : ∀ m, 0 ≤ a m := binomTermAbs_nonneg hδ_nn r j
  have ha_anti : ∀ m, 1 ≤ m → a (m + 1) ≤ a m :=
    fun m hm ↦ binomTermAbs_anti_at_lrc hr hj hm
  let M : ℕ := max (j + 1) 6
  have hadj_M : adjBinom δ r j = ∑ m ∈ Finset.range M, binomTerm δ r j m := by
    unfold adjBinom
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun m _ hm_not ↦ ?_
    rw [Finset.mem_range] at hm_not
    have hgt : j < m * r := by
      have : m ≤ m * r := Nat.le_mul_of_pos_right m hr
      omega
    simp [binomTerm, not_le.mpr hgt]
  have hlow : adjLower5 δ r j ≤ adjBinom δ r j := by
    rw [hadj_M]
    unfold adjLower5
    have h6 : 6 ≤ M := le_max_right _ _
    rw [← Finset.sum_range_add_sum_Ico (fun m ↦ binomTerm δ r j m) h6]
    suffices htail : 0 ≤ ∑ m ∈ Finset.Ico 6 M, binomTerm δ r j m by linarith
    have hrew : ∑ m ∈ Finset.Ico 6 M, binomTerm δ r j m =
        ∑ i ∈ Finset.range (M - 6), (-1 : ℝ) ^ i * a (2 * 3 + i) := by
      refine Finset.sum_bij (fun m _ ↦ m - 6) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
      · intro x hx y hy h; rw [Finset.mem_Ico] at hx hy; omega
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨6 + i, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro m hm
        rw [Finset.mem_Ico] at hm
        rw [binomTerm_eq_signed_abs]
        have hm_eq : m = 6 + (m - 6) := by omega
        conv_lhs => rw [hm_eq]
        have hp : (-1 : ℝ) ^ (6 + (m - 6)) = (-1 : ℝ) ^ (m - 6) := by
          rw [pow_add]; norm_num
        rw [hp]
    rw [hrew]
    exact alternating_tail_even_nonneg (s := 3) (fun m hm ↦ ha_anti m (by omega)) ha_nn
  have hhigh4 : adjBinom δ r j ≤ adjUpper4 δ r j := by
    rw [hadj_M]
    unfold adjUpper4
    have h5 : 5 ≤ M := le_trans (by norm_num) (le_max_right _ _)
    rw [← Finset.sum_range_add_sum_Ico (fun m ↦ binomTerm δ r j m) h5]
    suffices htail : ∑ m ∈ Finset.Ico 5 M, binomTerm δ r j m ≤ 0 by linarith
    have hrew : ∑ m ∈ Finset.Ico 5 M, binomTerm δ r j m =
        -(∑ i ∈ Finset.range (M - 5), (-1 : ℝ) ^ i * a (5 + i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun m _ ↦ m - 5) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
      · intro x hx y hy h; rw [Finset.mem_Ico] at hx hy; omega
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨5 + i, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro m hm
        rw [Finset.mem_Ico] at hm
        rw [binomTerm_eq_signed_abs]
        have hm_eq : m = 5 + (m - 5) := by omega
        conv_lhs => rw [hm_eq]
        have hp : (-1 : ℝ) ^ (5 + (m - 5)) = -((-1 : ℝ) ^ (m - 5)) := by
          rw [pow_add]; norm_num
        rw [hp]
        ring
    rw [hrew]
    let b : ℕ → ℝ := fun n ↦ a (5 + n)
    have hb_eq : ∑ i ∈ Finset.range (M - 5), (-1 : ℝ) ^ i * a (5 + i) =
        ∑ i ∈ Finset.range (M - 5), (-1 : ℝ) ^ i * b (2 * 0 + i) := by
      simp [b]
    rw [hb_eq]
    have hnn_sum := alternating_tail_even_nonneg (a := b) (s := 0)
      (fun m _ ↦ ha_anti (5 + m) (by omega)) (fun m ↦ ha_nn (5 + m)) (N := M - 5)
    linarith
  have hhigh1 : adjBinom δ r j ≤ 1 := by
    rw [hadj_M]
    have h1 : 1 ≤ M := le_trans (by norm_num) (le_max_right _ _)
    rw [← Finset.sum_range_add_sum_Ico (fun m ↦ binomTerm δ r j m) h1]
    have hbase : ∑ m ∈ Finset.range 1, binomTerm δ r j m = 1 := by simp [binomTerm]
    rw [hbase]
    suffices htail : ∑ m ∈ Finset.Ico 1 M, binomTerm δ r j m ≤ 0 by linarith
    have hrew : ∑ m ∈ Finset.Ico 1 M, binomTerm δ r j m =
        -(∑ i ∈ Finset.range (M - 1), (-1 : ℝ) ^ i * a (1 + i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun m _ ↦ m - 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
      · intro x hx y hy h; rw [Finset.mem_Ico] at hx hy; omega
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨1 + i, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro m hm
        rw [Finset.mem_Ico] at hm
        rw [binomTerm_eq_signed_abs]
        have hm_eq : m = 1 + (m - 1) := by omega
        conv_lhs => rw [hm_eq]
        have hp : (-1 : ℝ) ^ (1 + (m - 1)) = -((-1 : ℝ) ^ (m - 1)) := by
          rw [pow_add]; norm_num
        rw [hp]
        ring
    rw [hrew]
    let b : ℕ → ℝ := fun n ↦ a (1 + n)
    have hb_eq : ∑ i ∈ Finset.range (M - 1), (-1 : ℝ) ^ i * a (1 + i) =
        ∑ i ∈ Finset.range (M - 1), (-1 : ℝ) ^ i * b (2 * 0 + i) := by
      simp [b]
    rw [hb_eq]
    have hnn_sum := alternating_tail_even_nonneg (a := b) (s := 0)
      (fun m _ ↦ ha_anti (1 + m) (by omega)) (fun m ↦ ha_nn (1 + m)) (N := M - 1)
    linarith
  exact ⟨hlow, hhigh4, hhigh1⟩

/-! ### Exact integer-scaled falling-factorial representations of `adjLower5` and `adjUpper4` -/

/-- Falling factorial `∏_{t < m} (n - t)` in `ℤ` for `m ≤ 5`. -/
def fallFacInt : ℕ → ℤ → ℤ
  | 0, _ => 1
  | 1, x => x
  | 2, x => x * (x - 1)
  | 3, x => x * (x - 1) * (x - 2)
  | 4, x => x * (x - 1) * (x - 2) * (x - 3)
  | m + 5, x => fallFacInt (m + 4) x * (x - ((m + 4 : ℕ) : ℤ))

private lemma choose_cast_mul_fac : ∀ m : ℕ, m ≤ 5 → ∀ n : ℕ,
    (Nat.factorial m : ℝ) * (Nat.choose n m : ℝ) = ((fallFacInt m (n : ℤ) : ℤ) : ℝ) := by
  intro m hm
  have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
  · intro n; simp [fallFacInt]
  · intro n; simp [fallFacInt]
  · intro n
    have h := Nat.descFactorial_eq_factorial_mul_choose n 2
    have hdesc : (Nat.descFactorial n 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      rcases n with _ | n'
      · simp
      · simp [Nat.descFactorial_succ]
        ring
    have hcast : ((Nat.factorial 2 * Nat.choose n 2 : ℕ) : ℝ) = (Nat.descFactorial n 2 : ℝ) := by
      exact_mod_cast h.symm
    push_cast [fallFacInt] at hcast ⊢
    linarith
  · intro n
    have h := Nat.descFactorial_eq_factorial_mul_choose n 3
    have hdesc : (Nat.descFactorial n 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
      rcases n with _ | _ | n'
      · simp
      · simp [Nat.descFactorial_succ]
      · simp [Nat.descFactorial_succ]
        ring
    have hcast : ((Nat.factorial 3 * Nat.choose n 3 : ℕ) : ℝ) = (Nat.descFactorial n 3 : ℝ) := by
      exact_mod_cast h.symm
    push_cast [fallFacInt] at hcast ⊢
    linarith
  · intro n
    have h := Nat.descFactorial_eq_factorial_mul_choose n 4
    have hdesc : (Nat.descFactorial n 4 : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
      rcases n with _ | _ | _ | n'
      · simp
      · simp [Nat.descFactorial_succ]
      · simp [Nat.descFactorial_succ]
      · simp [Nat.descFactorial_succ]
        ring
    have hcast : ((Nat.factorial 4 * Nat.choose n 4 : ℕ) : ℝ) = (Nat.descFactorial n 4 : ℝ) := by
      exact_mod_cast h.symm
    push_cast [fallFacInt] at hcast ⊢
    linarith
  · intro n
    have h := Nat.descFactorial_eq_factorial_mul_choose n 5
    have hdesc : (Nat.descFactorial n 5 : ℝ) =
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * ((n : ℝ) - 4) := by
      rcases n with _ | _ | _ | _ | n'
      · simp
      · simp [Nat.descFactorial_succ]
      · simp [Nat.descFactorial_succ]
      · simp [Nat.descFactorial_succ]
      · simp [Nat.descFactorial_succ]
        ring
    have hcast : ((Nat.factorial 5 * Nat.choose n 5 : ℕ) : ℝ) = (Nat.descFactorial n 5 : ℝ) := by
      exact_mod_cast h.symm
    push_cast [fallFacInt] at hcast ⊢
    linarith

/-- Exact integer polynomial `15 * (k + 1)^5 * adjLower5 (1 / (k + 1)) r j`. -/
def l5Int15 (k r j : ℕ) : ℤ :=
  15 * ((k : ℤ) + 1) ^ 5 +
    (if 1 * r ≤ j then -30 * fallFacInt 1 ((j - 1 * (r - 1) : ℕ) : ℤ) * ((k : ℤ) + 1) ^ 4 else 0) +
    (if 2 * r ≤ j then 30 * fallFacInt 2 ((j - 2 * (r - 1) : ℕ) : ℤ) * ((k : ℤ) + 1) ^ 3 else 0) +
    (if 3 * r ≤ j then -20 * fallFacInt 3 ((j - 3 * (r - 1) : ℕ) : ℤ) * ((k : ℤ) + 1) ^ 2 else 0) +
    (if 4 * r ≤ j then 10 * fallFacInt 4 ((j - 4 * (r - 1) : ℕ) : ℤ) * ((k : ℤ) + 1) else 0) +
    (if 5 * r ≤ j then -4 * fallFacInt 5 ((j - 5 * (r - 1) : ℕ) : ℤ) else 0)

/-- Exact integer polynomial `12 * (k + 1)^4 * adjUpper4 (1 / (k + 1)) r j`. -/
def s4Int12 (k r j : ℕ) : ℤ :=
  12 * ((k : ℤ) + 1) ^ 4 +
    (if 1 * r ≤ j then -24 * fallFacInt 1 ((j - 1 * (r - 1) : ℕ) : ℤ) * ((k : ℤ) + 1) ^ 3 else 0) +
    (if 2 * r ≤ j then 24 * fallFacInt 2 ((j - 2 * (r - 1) : ℕ) : ℤ) * ((k : ℤ) + 1) ^ 2 else 0) +
    (if 3 * r ≤ j then -16 * fallFacInt 3 ((j - 3 * (r - 1) : ℕ) : ℤ) * ((k : ℤ) + 1) else 0) +
    (if 4 * r ≤ j then 8 * fallFacInt 4 ((j - 4 * (r - 1) : ℕ) : ℤ) else 0)

lemma l5Int15_cast_eq (k r j : ℕ) :
    ((l5Int15 k r j : ℤ) : ℝ) =
      15 * ((k : ℝ) + 1) ^ 5 * adjLower5 (1 / ((k : ℝ) + 1)) r j := by
  set N : ℝ := (k : ℝ) + 1
  have hN_ne : N ≠ 0 := by dsimp [N]; positivity
  unfold adjLower5 l5Int15
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hc1 := choose_cast_mul_fac 1 (by norm_num) (j - 1 * (r - 1))
  have hc2 := choose_cast_mul_fac 2 (by norm_num) (j - 2 * (r - 1))
  have hc3 := choose_cast_mul_fac 3 (by norm_num) (j - 3 * (r - 1))
  have hc4 := choose_cast_mul_fac 4 (by norm_num) (j - 4 * (r - 1))
  have hc5 := choose_cast_mul_fac 5 (by norm_num) (j - 5 * (r - 1))
  simp only [Nat.factorial] at hc1 hc2 hc3 hc4 hc5
  unfold binomTerm
  simp only [zero_mul, Nat.zero_le, ↓reduceIte, pow_zero, Nat.sub_zero, Nat.choose_zero_right,
    Nat.cast_one, mul_one]
  push_cast
  change (15 * N ^ 5 +
    (if 1 * r ≤ j then -30 * ((fallFacInt 1 ↑(j - 1 * (r - 1)) : ℤ) : ℝ) * N ^ 4 else 0) +
    (if 2 * r ≤ j then 30 * ((fallFacInt 2 ↑(j - 2 * (r - 1)) : ℤ) : ℝ) * N ^ 3 else 0) +
    (if 3 * r ≤ j then -20 * ((fallFacInt 3 ↑(j - 3 * (r - 1)) : ℤ) : ℝ) * N ^ 2 else 0) +
    (if 4 * r ≤ j then 10 * ((fallFacInt 4 ↑(j - 4 * (r - 1)) : ℤ) : ℝ) * N else 0) +
    (if 5 * r ≤ j then -4 * ((fallFacInt 5 ↑(j - 5 * (r - 1)) : ℤ) : ℝ) else 0)) =
    15 * N ^ 5 * (1 +
      (if 1 * r ≤ j then (-2 * (1 / N)) ^ 1 * (Nat.choose (j - 1 * (r - 1)) 1 : ℝ) else 0) +
      (if 2 * r ≤ j then (-2 * (1 / N)) ^ 2 * (Nat.choose (j - 2 * (r - 1)) 2 : ℝ) else 0) +
      (if 3 * r ≤ j then (-2 * (1 / N)) ^ 3 * (Nat.choose (j - 3 * (r - 1)) 3 : ℝ) else 0) +
      (if 4 * r ≤ j then (-2 * (1 / N)) ^ 4 * (Nat.choose (j - 4 * (r - 1)) 4 : ℝ) else 0) +
      (if 5 * r ≤ j then (-2 * (1 / N)) ^ 5 * (Nat.choose (j - 5 * (r - 1)) 5 : ℝ) else 0))
  rw [← hc1, ← hc2, ← hc3, ← hc4, ← hc5]
  split_ifs <;> · field_simp [hN_ne]; ring

lemma s4Int12_cast_eq (k r j : ℕ) :
    ((s4Int12 k r j : ℤ) : ℝ) =
      12 * ((k : ℝ) + 1) ^ 4 * adjUpper4 (1 / ((k : ℝ) + 1)) r j := by
  set N : ℝ := (k : ℝ) + 1
  have hN_ne : N ≠ 0 := by dsimp [N]; positivity
  unfold adjUpper4 s4Int12
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have hc1 := choose_cast_mul_fac 1 (by norm_num) (j - 1 * (r - 1))
  have hc2 := choose_cast_mul_fac 2 (by norm_num) (j - 2 * (r - 1))
  have hc3 := choose_cast_mul_fac 3 (by norm_num) (j - 3 * (r - 1))
  have hc4 := choose_cast_mul_fac 4 (by norm_num) (j - 4 * (r - 1))
  simp only [Nat.factorial] at hc1 hc2 hc3 hc4
  unfold binomTerm
  simp only [zero_mul, Nat.zero_le, ↓reduceIte, pow_zero, Nat.sub_zero, Nat.choose_zero_right,
    Nat.cast_one, mul_one]
  push_cast
  change (12 * N ^ 4 +
    (if 1 * r ≤ j then -24 * ((fallFacInt 1 ↑(j - 1 * (r - 1)) : ℤ) : ℝ) * N ^ 3 else 0) +
    (if 2 * r ≤ j then 24 * ((fallFacInt 2 ↑(j - 2 * (r - 1)) : ℤ) : ℝ) * N ^ 2 else 0) +
    (if 3 * r ≤ j then -16 * ((fallFacInt 3 ↑(j - 3 * (r - 1)) : ℤ) : ℝ) * N else 0) +
    (if 4 * r ≤ j then 8 * ((fallFacInt 4 ↑(j - 4 * (r - 1)) : ℤ) : ℝ) else 0)) =
    12 * N ^ 4 * (1 +
      (if 1 * r ≤ j then (-2 * (1 / N)) ^ 1 * (Nat.choose (j - 1 * (r - 1)) 1 : ℝ) else 0) +
      (if 2 * r ≤ j then (-2 * (1 / N)) ^ 2 * (Nat.choose (j - 2 * (r - 1)) 2 : ℝ) else 0) +
      (if 3 * r ≤ j then (-2 * (1 / N)) ^ 3 * (Nat.choose (j - 3 * (r - 1)) 3 : ℝ) else 0) +
      (if 4 * r ≤ j then (-2 * (1 / N)) ^ 4 * (Nat.choose (j - 4 * (r - 1)) 4 : ℝ) else 0))
  rw [← hc1, ← hc2, ← hc3, ← hc4]
  split_ifs <;> · field_simp [hN_ne]; ring

private lemma l5_branch1_nonneg {d v w : ℝ} (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ 32 * (15 * ((9 * (1 + w + v) + d) / 2) ^ 5 +
      -30 * (1 * (1 + w + v) + w - 1 * (1 + w + v - 1)) * ((9 * (1 + w + v) + d) / 2) ^ 4) := by
  have hid : 32 * (15 * ((9 * (1 + w + v) + d) / 2) ^ 5 +
      -30 * (1 * (1 + w + v) + w - 1 * (1 + w + v - 1)) * ((9 * (1 + w + v) + d) / 2) ^ 4) =
      15*d ^ 5 + 675*d ^ 4*v + 615*d ^ 4*w + 615*d ^ 4 + 12150*d ^ 3*v ^ 2 + 22140*d ^ 3*v*w + 22140*d ^ 3*v + 9990*d ^ 3*w ^ 2 + 19980*d ^ 3*w + 9990*d ^ 3 + 109350*d ^ 2*v ^ 3 + 298890*d ^ 2*v ^ 2*w + 298890*d ^ 2*v ^ 2 + 269730*d ^ 2*v*w ^ 2 + 539460*d ^ 2*v*w + 269730*d ^ 2*v + 80190*d ^ 2*w ^ 3 + 240570*d ^ 2*w ^ 2 + 240570*d ^ 2*w + 80190*d ^ 2 + 492075*d*v ^ 4 + 1793340*d*v ^ 3*w + 1793340*d*v ^ 3 + 2427570*d*v ^ 2*w ^ 2 + 4855140*d*v ^ 2*w + 2427570*d*v ^ 2 + 1443420*d*v*w ^ 3 + 4330260*d*v*w ^ 2 + 4330260*d*v*w + 1443420*d*v + 317115*d*w ^ 4 + 1268460*d*w ^ 3 + 1902690*d*w ^ 2 + 1268460*d*w + 317115*d + 885735*v ^ 5 + 4035015*v ^ 4*w + 4035015*v ^ 4 + 7282710*v ^ 3*w ^ 2 + 14565420*v ^ 3*w + 7282710*v ^ 3 + 6495390*v ^ 2*w ^ 3 + 19486170*v ^ 2*w ^ 2 + 19486170*v ^ 2*w + 6495390*v ^ 2 + 2854035*v*w ^ 4 + 11416140*v*w ^ 3 + 17124210*v*w ^ 2 + 11416140*v*w + 2854035*v + 492075*w ^ 5 + 2460375*w ^ 4 + 4920750*w ^ 3 + 4920750*w ^ 2 + 2460375*w + 492075 := by ring
  rw [hid]; positivity

private lemma l5_branch2_nonneg {d v w : ℝ} (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ 32 * (15 * ((9 * (1 + w + v) + d) / 2) ^ 5 +
      -30 * (2 * (1 + w + v) + w - 1 * (1 + w + v - 1)) * ((9 * (1 + w + v) + d) / 2) ^ 4 +
      30 * ((2 * (1 + w + v) + w - 2 * (1 + w + v - 1)) *
        (2 * (1 + w + v) + w - 2 * (1 + w + v - 1) - 1)) *
        ((9 * (1 + w + v) + d) / 2) ^ 3) := by
  have hid : 32 * (15 * ((9 * (1 + w + v) + d) / 2) ^ 5 +
      -30 * (2 * (1 + w + v) + w - 1 * (1 + w + v - 1)) * ((9 * (1 + w + v) + d) / 2) ^ 4 +
      30 * ((2 * (1 + w + v) + w - 2 * (1 + w + v - 1)) *
        (2 * (1 + w + v) + w - 2 * (1 + w + v - 1) - 1)) *
        ((9 * (1 + w + v) + d) / 2) ^ 3) =
      15*d ^ 5 + 615*d ^ 4*v + 555*d ^ 4*w + 555*d ^ 4 + 9990*d ^ 3*v ^ 2 + 17820*d ^ 3*v*w + 17820*d ^ 3*v + 7950*d ^ 3*w ^ 2 + 16020*d ^ 3*w + 8070*d ^ 3 + 80190*d ^ 2*v ^ 3 + 211410*d ^ 2*v ^ 2*w + 211410*d ^ 2*v ^ 2 + 185490*d ^ 2*v*w ^ 2 + 374220*d ^ 2*v*w + 188730*d ^ 2*v + 54270*d ^ 2*w ^ 3 + 166050*d ^ 2*w ^ 2 + 169290*d ^ 2*w + 57510*d ^ 2 + 317115*d*v ^ 4 + 1093500*d*v ^ 3*w + 1093500*d*v ^ 3 + 1406970*d*v ^ 2*w ^ 2 + 2843100*d*v ^ 2*w + 1436130*d*v ^ 2 + 801900*d*v*w ^ 3 + 2464020*d*v*w ^ 2 + 2522340*d*v*w + 860220*d*v + 171315*d*w ^ 4 + 714420*d*w ^ 3 + 1115370*d*w ^ 2 + 772740*d*w + 200475*d + 492075*v ^ 5 + 2066715*v ^ 4*w + 2066715*v ^ 4 + 3433590*v ^ 3*w ^ 2 + 6954660*v ^ 3*w + 3521070*v ^ 3 + 2821230*v ^ 2*w ^ 3 + 8726130*v ^ 2*w ^ 2 + 8988570*v ^ 2*w + 3083670*v ^ 2 + 1148175*v*w ^ 4 + 4855140*v*w ^ 3 + 7676370*v*w ^ 2 + 5380020*v*w + 1410615*v + 185895*w ^ 5 + 1016955*w ^ 4 + 2208870*w ^ 3 + 2383830*w ^ 2 + 1279395*w + 273375 := by ring
  rw [hid]; positivity

private lemma l5_branch3_nonneg {d v w : ℝ} (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ 32 * (15 * ((9 * (1 + w + v) + d) / 2) ^ 5 +
      -30 * (3 * (1 + w + v) + w - 1 * (1 + w + v - 1)) * ((9 * (1 + w + v) + d) / 2) ^ 4 +
      30 * ((3 * (1 + w + v) + w - 2 * (1 + w + v - 1)) *
        (3 * (1 + w + v) + w - 2 * (1 + w + v - 1) - 1)) * ((9 * (1 + w + v) + d) / 2) ^ 3 +
      -20 * ((3 * (1 + w + v) + w - 3 * (1 + w + v - 1)) *
        (3 * (1 + w + v) + w - 3 * (1 + w + v - 1) - 1) *
        (3 * (1 + w + v) + w - 3 * (1 + w + v - 1) - 2)) * ((9 * (1 + w + v) + d) / 2) ^ 2) := by
  have hid : 32 * (15 * ((9 * (1 + w + v) + d) / 2) ^ 5 +
      -30 * (3 * (1 + w + v) + w - 1 * (1 + w + v - 1)) * ((9 * (1 + w + v) + d) / 2) ^ 4 +
      30 * ((3 * (1 + w + v) + w - 2 * (1 + w + v - 1)) *
        (3 * (1 + w + v) + w - 2 * (1 + w + v - 1) - 1)) * ((9 * (1 + w + v) + d) / 2) ^ 3 +
      -20 * ((3 * (1 + w + v) + w - 3 * (1 + w + v - 1)) *
        (3 * (1 + w + v) + w - 3 * (1 + w + v - 1) - 1) *
        (3 * (1 + w + v) + w - 3 * (1 + w + v - 1) - 2)) * ((9 * (1 + w + v) + d) / 2) ^ 2) =
      15*d ^ 5 + 555*d ^ 4*v + 495*d ^ 4*w + 495*d ^ 4 + 7950*d ^ 3*v ^ 2 + 13980*d ^ 3*v*w + 14100*d ^ 3*v + 6150*d ^ 3*w ^ 2 + 12540*d ^ 3*w + 6390*d ^ 3 + 54270*d ^ 2*v ^ 3 + 140130*d ^ 2*v ^ 2*w + 143370*d ^ 2*v ^ 2 + 120690*d ^ 2*v*w ^ 2 + 251100*d ^ 2*v*w + 130410*d ^ 2*v + 34670*d ^ 2*w ^ 3 + 110010*d ^ 2*w ^ 2 + 115690*d ^ 2*w + 40350*d ^ 2 + 171315*d*v ^ 4 + 568620*d*v ^ 3*w + 597780*d*v ^ 3 + 707130*d*v ^ 2*w ^ 2 + 1530900*d*v ^ 2*w + 823770*d*v ^ 2 + 390780*d*v*w ^ 3 + 1309500*d*v*w ^ 2 + 1440900*d*v*w + 522180*d*v + 80955*d*w ^ 4 + 373500*d*w ^ 3 + 629010*d*w ^ 2 + 461340*d*w + 124875*d + 185895*v ^ 5 + 710775*v ^ 4*w + 798255*v ^ 4 + 1071630*v ^ 3*w ^ 2 + 2580660*v ^ 3*w + 1509030*v ^ 3 + 796230*v ^ 2*w ^ 3 + 3137130*v ^ 2*w ^ 2 + 3859650*v ^ 2*w + 1518750*v ^ 2 + 291195*v*w ^ 4 + 1699380*v*w ^ 3 + 3299130*v*w ^ 2 + 2664900*v*w + 773955*v + 41715*w ^ 5 + 344655*w ^ 4 + 935550*w ^ 3 + 1155870*w ^ 2 + 675135*w + 151875 := by ring
  rw [hid]; positivity

private lemma l5_branch4a_nonneg {d v w : ℝ} (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ 32 * (15 * ((9 * (2 * w + 4 + v) + d) / 2) ^ 5 +
      -30 * (4 * (2 * w + 4 + v) + w - 1 * (2 * w + 4 + v - 1)) * ((9 * (2 * w + 4 + v) + d) / 2) ^ 4 +
      30 * ((4 * (2 * w + 4 + v) + w - 2 * (2 * w + 4 + v - 1)) *
        (4 * (2 * w + 4 + v) + w - 2 * (2 * w + 4 + v - 1) - 1)) * ((9 * (2 * w + 4 + v) + d) / 2) ^ 3 +
      -20 * ((4 * (2 * w + 4 + v) + w - 3 * (2 * w + 4 + v - 1)) *
        (4 * (2 * w + 4 + v) + w - 3 * (2 * w + 4 + v - 1) - 1) *
        (4 * (2 * w + 4 + v) + w - 3 * (2 * w + 4 + v - 1) - 2)) * ((9 * (2 * w + 4 + v) + d) / 2) ^ 2 +
      10 * ((4 * (2 * w + 4 + v) + w - 4 * (2 * w + 4 + v - 1)) *
        (4 * (2 * w + 4 + v) + w - 4 * (2 * w + 4 + v - 1) - 1) *
        (4 * (2 * w + 4 + v) + w - 4 * (2 * w + 4 + v - 1) - 2) *
        (4 * (2 * w + 4 + v) + w - 4 * (2 * w + 4 + v - 1) - 3)) * ((9 * (2 * w + 4 + v) + d) / 2)) := by
  have hid : 32 * (15 * ((9 * (2 * w + 4 + v) + d) / 2) ^ 5 +
      -30 * (4 * (2 * w + 4 + v) + w - 1 * (2 * w + 4 + v - 1)) * ((9 * (2 * w + 4 + v) + d) / 2) ^ 4 +
      30 * ((4 * (2 * w + 4 + v) + w - 2 * (2 * w + 4 + v - 1)) *
        (4 * (2 * w + 4 + v) + w - 2 * (2 * w + 4 + v - 1) - 1)) * ((9 * (2 * w + 4 + v) + d) / 2) ^ 3 +
      -20 * ((4 * (2 * w + 4 + v) + w - 3 * (2 * w + 4 + v - 1)) *
        (4 * (2 * w + 4 + v) + w - 3 * (2 * w + 4 + v - 1) - 1) *
        (4 * (2 * w + 4 + v) + w - 3 * (2 * w + 4 + v - 1) - 2)) * ((9 * (2 * w + 4 + v) + d) / 2) ^ 2 +
      10 * ((4 * (2 * w + 4 + v) + w - 4 * (2 * w + 4 + v - 1)) *
        (4 * (2 * w + 4 + v) + w - 4 * (2 * w + 4 + v - 1) - 1) *
        (4 * (2 * w + 4 + v) + w - 4 * (2 * w + 4 + v - 1) - 2) *
        (4 * (2 * w + 4 + v) + w - 4 * (2 * w + 4 + v - 1) - 3)) * ((9 * (2 * w + 4 + v) + d) / 2)) =
      15*d ^ 5 + 495*d ^ 4*v + 930*d ^ 4*w + 1920*d ^ 4 + 6150*d ^ 3*v ^ 2 + 22920*d ^ 3*v*w + 47760*d ^ 3*v + 21360*d ^ 3*w ^ 2 + 89160*d ^ 3*w + 92880*d ^ 3 + 34670*d ^ 2*v ^ 3 + 191340*d ^ 2*v ^ 2*w + 405360*d ^ 2*v ^ 2 + 352080*d ^ 2*v*w ^ 2 + 1495800*d ^ 2*v*w + 1583440*d ^ 2*v + 216000*d ^ 2*w ^ 3 + 1380240*d ^ 2*w ^ 2 + 2929440*d ^ 2*w + 2065920*d ^ 2 + 80955*d*v ^ 4 + 580680*d*v ^ 3*w + 1278000*d*v ^ 3 + 1561680*d*v ^ 2*w ^ 2 + 6917400*d*v ^ 2*w + 7590960*d*v ^ 2 + 1866240*d*v*w ^ 3 + 12480480*d*v*w ^ 2 + 27541440*d*v*w + 20090880*d*v + 836080*d*w ^ 4 + 7505440*d*w ^ 3 + 24983840*d*w ^ 2 + 36624320*d*w + 19979520*d + 41715*v ^ 5 + 334530*v ^ 4*w + 887760*v ^ 4 + 1056240*v ^ 3*w ^ 2 + 5887080*v ^ 3*w + 7562160*v ^ 3 + 1632960*v ^ 2*w ^ 3 + 14521680*v ^ 2*w ^ 2 + 38581920*v ^ 2*w + 32140800*v ^ 2 + 1226160*v*w ^ 4 + 15760800*v*w ^ 3 + 65342880*v*w ^ 2 + 111476160*v*w + 68048640*v + 352800*w ^ 5 + 6333120*w ^ 4 + 36705600*w ^ 3 + 96456960*w ^ 2 + 119796480*w + 57369600 := by ring
  rw [hid]; positivity

private lemma l5_branch4b_nonneg {d v2 z : ℝ} (hd : 0 ≤ d) (hv2 : 0 ≤ v2) (hz : 0 ≤ z) :
    0 ≤ 32 * (15 * ((4 * (4 + z) + (z + v2) / 2) + 2 + d) ^ 5 +
      -30 * ((4 * (4 + z) + (z + v2) / 2) - 1 * (4 + z - 1)) * ((4 * (4 + z) + (z + v2) / 2) + 2 + d) ^ 4 +
      30 * (((4 * (4 + z) + (z + v2) / 2) - 2 * (4 + z - 1)) *
        (((4 * (4 + z) + (z + v2) / 2) - 2 * (4 + z - 1)) - 1)) * ((4 * (4 + z) + (z + v2) / 2) + 2 + d) ^ 3 +
      -20 * (((4 * (4 + z) + (z + v2) / 2) - 3 * (4 + z - 1)) *
        (((4 * (4 + z) + (z + v2) / 2) - 3 * (4 + z - 1)) - 1) *
        (((4 * (4 + z) + (z + v2) / 2) - 3 * (4 + z - 1)) - 2)) * ((4 * (4 + z) + (z + v2) / 2) + 2 + d) ^ 2 +
      10 * (((4 * (4 + z) + (z + v2) / 2) - 4 * (4 + z - 1)) *
        (((4 * (4 + z) + (z + v2) / 2) - 4 * (4 + z - 1)) - 1) *
        (((4 * (4 + z) + (z + v2) / 2) - 4 * (4 + z - 1)) - 2) *
        (((4 * (4 + z) + (z + v2) / 2) - 4 * (4 + z - 1)) - 3)) * ((4 * (4 + z) + (z + v2) / 2) + 2 + d)) := by
  have hid : 32 * (15 * ((4 * (4 + z) + (z + v2) / 2) + 2 + d) ^ 5 +
      -30 * ((4 * (4 + z) + (z + v2) / 2) - 1 * (4 + z - 1)) * ((4 * (4 + z) + (z + v2) / 2) + 2 + d) ^ 4 +
      30 * (((4 * (4 + z) + (z + v2) / 2) - 2 * (4 + z - 1)) *
        (((4 * (4 + z) + (z + v2) / 2) - 2 * (4 + z - 1)) - 1)) * ((4 * (4 + z) + (z + v2) / 2) + 2 + d) ^ 3 +
      -20 * (((4 * (4 + z) + (z + v2) / 2) - 3 * (4 + z - 1)) *
        (((4 * (4 + z) + (z + v2) / 2) - 3 * (4 + z - 1)) - 1) *
        (((4 * (4 + z) + (z + v2) / 2) - 3 * (4 + z - 1)) - 2)) * ((4 * (4 + z) + (z + v2) / 2) + 2 + d) ^ 2 +
      10 * (((4 * (4 + z) + (z + v2) / 2) - 4 * (4 + z - 1)) *
        (((4 * (4 + z) + (z + v2) / 2) - 4 * (4 + z - 1)) - 1) *
        (((4 * (4 + z) + (z + v2) / 2) - 4 * (4 + z - 1)) - 2) *
        (((4 * (4 + z) + (z + v2) / 2) - 4 * (4 + z - 1)) - 3)) * ((4 * (4 + z) + (z + v2) / 2) + 2 + d)) =
      480*d ^ 5 + 720*d ^ 4*v2 + 7440*d ^ 4*z + 30720*d ^ 4 + 480*d ^ 3*v2 ^ 2 + 8640*d ^ 3*v2*z + 36000*d ^ 3*v2 + 42720*d ^ 3*z ^ 2 + 356640*d ^ 3*z + 743040*d ^ 3 + 160*d ^ 2*v2 ^ 3 + 4320*d ^ 2*v2 ^ 2*z + 18000*d ^ 2*v2 ^ 2 + 36000*d ^ 2*v2*z ^ 2 + 303840*d ^ 2*v2*z + 639680*d ^ 2*v2 + 108000*d ^ 2*z ^ 3 + 1380240*d ^ 2*z ^ 2 + 5858880*d ^ 2*z + 8263680*d ^ 2 + 30*d*v2 ^ 4 + 920*d*v2 ^ 3*z + 3880*d*v2 ^ 3 + 12180*d*v2 ^ 2*z ^ 2 + 102360*d*v2 ^ 2*z + 214800*d*v2 ^ 2 + 59480*d*v2*z ^ 3 + 769080*d*v2*z ^ 2 + 3301280*d*v2*z + 4706240*d*v2 + 104510*d*z ^ 4 + 1876360*d*z ^ 3 + 12491920*d*z ^ 2 + 36624320*d*z + 39959040*d + 5*v2 ^ 5 + 85*v2 ^ 4*z + 380*v2 ^ 4 + 1170*v2 ^ 3*z ^ 2 + 10080*v2 ^ 3*z + 21640*v2 ^ 3 + 10570*v2 ^ 2*z ^ 3 + 134520*v2 ^ 2*z ^ 2 + 570040*v2 ^ 2*z + 804160*v2 ^ 2 + 30745*v2*z ^ 4 + 551360*v2*z ^ 3 + 3674840*v2*z ^ 2 + 10802560*v2*z + 11829120*v2 + 11025*z ^ 5 + 395820*z ^ 4 + 4588200*z ^ 3 + 24114240*z ^ 2 + 59898240*z + 57369600 := by ring
  rw [hid]; positivity

private lemma l5_branch5_nonneg {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ 15 * (5 * (10 + z) + 2) ^ 5 +
      -30 * (5 * (10 + z) - 1 * (10 + z - 1)) * (5 * (10 + z) + 2) ^ 4 +
      30 * ((5 * (10 + z) - 2 * (10 + z - 1)) *
        (5 * (10 + z) - 2 * (10 + z - 1) - 1)) * (5 * (10 + z) + 2) ^ 3 +
      -20 * ((5 * (10 + z) - 3 * (10 + z - 1)) *
        (5 * (10 + z) - 3 * (10 + z - 1) - 1) *
        (5 * (10 + z) - 3 * (10 + z - 1) - 2)) * (5 * (10 + z) + 2) ^ 2 +
      10 * ((5 * (10 + z) - 4 * (10 + z - 1)) *
        (5 * (10 + z) - 4 * (10 + z - 1) - 1) *
        (5 * (10 + z) - 4 * (10 + z - 1) - 2) *
        (5 * (10 + z) - 4 * (10 + z - 1) - 3)) * (5 * (10 + z) + 2) +
      -4 * ((5 * (10 + z) - 5 * (10 + z - 1)) *
        (5 * (10 + z) - 5 * (10 + z - 1) - 1) *
        (5 * (10 + z) - 5 * (10 + z - 1) - 2) *
        (5 * (10 + z) - 5 * (10 + z - 1) - 3) *
        (5 * (10 + z) - 5 * (10 + z - 1) - 4)) := by
  have hid : 15 * (5 * (10 + z) + 2) ^ 5 +
      -30 * (5 * (10 + z) - 1 * (10 + z - 1)) * (5 * (10 + z) + 2) ^ 4 +
      30 * ((5 * (10 + z) - 2 * (10 + z - 1)) *
        (5 * (10 + z) - 2 * (10 + z - 1) - 1)) * (5 * (10 + z) + 2) ^ 3 +
      -20 * ((5 * (10 + z) - 3 * (10 + z - 1)) *
        (5 * (10 + z) - 3 * (10 + z - 1) - 1) *
        (5 * (10 + z) - 3 * (10 + z - 1) - 2)) * (5 * (10 + z) + 2) ^ 2 +
      10 * ((5 * (10 + z) - 4 * (10 + z - 1)) *
        (5 * (10 + z) - 4 * (10 + z - 1) - 1) *
        (5 * (10 + z) - 4 * (10 + z - 1) - 2) *
        (5 * (10 + z) - 4 * (10 + z - 1) - 3)) * (5 * (10 + z) + 2) +
      -4 * ((5 * (10 + z) - 5 * (10 + z - 1)) *
        (5 * (10 + z) - 5 * (10 + z - 1) - 1) *
        (5 * (10 + z) - 5 * (10 + z - 1) - 2) *
        (5 * (10 + z) - 5 * (10 + z - 1) - 3) *
        (5 * (10 + z) - 5 * (10 + z - 1) - 4)) =
      1675*z ^ 5 + 98320*z ^ 4 + 2275710*z ^ 3 + 26038940*z ^ 2 + 147598880*z + 332104800 := by ring
  rw [hid]; positivity

/-- Universal positivity `0 ≤ adjBinom (1 / (k + 1)) r j` for all `j < k` whenever `10 ≤ r`,
`9 * r ≤ 2 * (k + 1)`, and `k + 1 ≤ 5 * r + 2` (covering `r = (k + 3) / 5`, `r = (k + 5) / 5`,
and `r = ⌊(k + 1) / α⌋ + 1` for every `α ∈ [9 / 2, 5]`). -/
lemma adjBinom_nonneg_of_nine_mul_le {k r j : ℕ}
    (hr10 : 10 ≤ r) (h9 : 9 * r ≤ 2 * (k + 1)) (h5 : k + 1 ≤ 5 * r + 2) (hj : j < k) :
    0 ≤ adjBinom (1 / ((k : ℝ) + 1)) r j := by
  have hr1 : 1 ≤ r := by omega
  have hj_ub : j ≤ k + r - 1 := by omega
  have hlow := (adjBinom_sandwich_at_lrc hr1 hj_ub).1
  refine le_trans ?_ hlow
  have hN_pos : (0 : ℝ) < 15 * ((k : ℝ) + 1) ^ 5 := by positivity
  suffices hscaled : (0 : ℝ) ≤ ((l5Int15 k r j : ℤ) : ℝ) by
    rw [l5Int15_cast_eq] at hscaled
    exact nonneg_of_mul_nonneg_right hscaled hN_pos
  have hcast_sub : ∀ m : ℕ, m * r ≤ j →
      ((j - m * (r - 1) : ℕ) : ℝ) = (j : ℝ) - (m : ℝ) * ((r : ℝ) - 1) := by
    intro m hm
    have hle : m * (r - 1) ≤ j := le_trans (Nat.mul_le_mul_left m (Nat.sub_le r 1)) hm
    rw [Nat.cast_sub hle]
    push_cast [Nat.cast_sub hr1]
    ring
  set N : ℝ := (k : ℝ) + 1
  by_cases hlt1 : j < 1 * r
  · unfold l5Int15
    have hn2 : ¬ (2 * r ≤ j) := by omega
    have hn3 : ¬ (3 * r ≤ j) := by omega
    have hn4 : ¬ (4 * r ≤ j) := by omega
    have hn5 : ¬ (5 * r ≤ j) := by omega
    simp only [not_le.mpr hlt1, hn2, hn3, hn4, hn5, ↓reduceIte, add_zero]
    push_cast; positivity
  · have hge1 : 1 * r ≤ j := not_lt.mp hlt1
    by_cases hlt2 : j < 2 * r
    · unfold l5Int15
      have hn3 : ¬ (3 * r ≤ j) := by omega
      have hn4 : ¬ (4 * r ≤ j) := by omega
      have hn5 : ¬ (5 * r ≤ j) := by omega
      simp only [hge1, not_le.mpr hlt2, hn3, hn4, hn5, ↓reduceIte, add_zero]
      push_cast [fallFacInt]
      rw [hcast_sub 1 hge1]; push_cast
      set w : ℝ := (j : ℝ) - (r : ℝ)
      set v : ℝ := (r : ℝ) - 1 - w
      set d : ℝ := 2 * N - 9 * (r : ℝ)
      have hw : 0 ≤ w := by dsimp [w]; exact_mod_cast (show 0 ≤ (j : ℤ) - (r : ℤ) by omega)
      have hv : 0 ≤ v := by dsimp [v, w]; exact_mod_cast (show 0 ≤ (r : ℤ) - 1 - ((j : ℤ) - (r : ℤ)) by omega)
      have hd : 0 ≤ d := by dsimp [d, N]; exact_mod_cast (show 0 ≤ 2 * ((k : ℤ) + 1) - 9 * (r : ℤ) by omega)
      have hr_eq : (r : ℝ) = 1 + w + v := by dsimp [w, v]; ring
      have hj_eq : (j : ℝ) = 1 * (1 + w + v) + w := by dsimp [w, v]; ring
      have hN_eq : N = (9 * (1 + w + v) + d) / 2 := by dsimp [d, w, v]; ring
      suffices h32 : 0 ≤ 32 * (15 * ((k : ℝ) + 1) ^ 5 +
          -30 * ((j : ℝ) - 1 * ((r : ℝ) - 1)) * ((k : ℝ) + 1) ^ 4) by linarith
      change 0 ≤ 32 * (15 * N ^ 5 + -30 * ((j : ℝ) - 1 * ((r : ℝ) - 1)) * N ^ 4)
      rw [hj_eq, hr_eq, hN_eq]
      exact l5_branch1_nonneg hd hv hw
    · have hge2 : 2 * r ≤ j := not_lt.mp hlt2
      by_cases hlt3 : j < 3 * r
      · unfold l5Int15
        have hn4 : ¬ (4 * r ≤ j) := by omega
        have hn5 : ¬ (5 * r ≤ j) := by omega
        simp only [hge1, hge2, not_le.mpr hlt3, hn4, hn5, ↓reduceIte, add_zero]
        push_cast [fallFacInt]
        rw [hcast_sub 1 hge1, hcast_sub 2 hge2]; push_cast
        set w : ℝ := (j : ℝ) - 2 * (r : ℝ)
        set v : ℝ := (r : ℝ) - 1 - w
        set d : ℝ := 2 * N - 9 * (r : ℝ)
        have hw : 0 ≤ w := by dsimp [w]; exact_mod_cast (show 0 ≤ (j : ℤ) - 2 * (r : ℤ) by omega)
        have hv : 0 ≤ v := by dsimp [v, w]; exact_mod_cast (show 0 ≤ (r : ℤ) - 1 - ((j : ℤ) - 2 * (r : ℤ)) by omega)
        have hd : 0 ≤ d := by dsimp [d, N]; exact_mod_cast (show 0 ≤ 2 * ((k : ℤ) + 1) - 9 * (r : ℤ) by omega)
        have hr_eq : (r : ℝ) = 1 + w + v := by dsimp [w, v]; ring
        have hj_eq : (j : ℝ) = 2 * (1 + w + v) + w := by dsimp [w, v]; ring
        have hN_eq : N = (9 * (1 + w + v) + d) / 2 := by dsimp [d, w, v]; ring
        change 0 ≤ 15 * N ^ 5 + -30 * ((j : ℝ) - 1 * ((r : ℝ) - 1)) * N ^ 4 +
            30 * (((j : ℝ) - 2 * ((r : ℝ) - 1)) * ((j : ℝ) - 2 * ((r : ℝ) - 1) - 1)) * N ^ 3
        suffices h32 : 0 ≤ 32 * (15 * N ^ 5 + -30 * ((j : ℝ) - 1 * ((r : ℝ) - 1)) * N ^ 4 +
            30 * (((j : ℝ) - 2 * ((r : ℝ) - 1)) * ((j : ℝ) - 2 * ((r : ℝ) - 1) - 1)) * N ^ 3) by linarith
        rw [hj_eq, hr_eq, hN_eq]
        exact l5_branch2_nonneg hd hv hw
      · have hge3 : 3 * r ≤ j := not_lt.mp hlt3
        by_cases hlt4 : j < 4 * r
        · unfold l5Int15
          have hn5 : ¬ (5 * r ≤ j) := by omega
          simp only [hge1, hge2, hge3, not_le.mpr hlt4, hn5, ↓reduceIte, add_zero]
          push_cast [fallFacInt]
          rw [hcast_sub 1 hge1, hcast_sub 2 hge2, hcast_sub 3 hge3]; push_cast
          set w : ℝ := (j : ℝ) - 3 * (r : ℝ)
          set v : ℝ := (r : ℝ) - 1 - w
          set d : ℝ := 2 * N - 9 * (r : ℝ)
          have hw : 0 ≤ w := by dsimp [w]; exact_mod_cast (show 0 ≤ (j : ℤ) - 3 * (r : ℤ) by omega)
          have hv : 0 ≤ v := by dsimp [v, w]; exact_mod_cast (show 0 ≤ (r : ℤ) - 1 - ((j : ℤ) - 3 * (r : ℤ)) by omega)
          have hd : 0 ≤ d := by dsimp [d, N]; exact_mod_cast (show 0 ≤ 2 * ((k : ℤ) + 1) - 9 * (r : ℤ) by omega)
          have hr_eq : (r : ℝ) = 1 + w + v := by dsimp [w, v]; ring
          have hj_eq : (j : ℝ) = 3 * (1 + w + v) + w := by dsimp [w, v]; ring
          have hN_eq : N = (9 * (1 + w + v) + d) / 2 := by dsimp [d, w, v]; ring
          set t1 := (j : ℝ) - 1 * ((r : ℝ) - 1)
          set t2 := (j : ℝ) - 2 * ((r : ℝ) - 1)
          set t3 := (j : ℝ) - 3 * ((r : ℝ) - 1)
          change 0 ≤ 15 * N ^ 5 + -30 * t1 * N ^ 4 + 30 * (t2 * (t2 - 1)) * N ^ 3 +
              -20 * (t3 * (t3 - 1) * (t3 - 2)) * N ^ 2
          suffices h32 : 0 ≤ 32 * (15 * N ^ 5 + -30 * t1 * N ^ 4 + 30 * (t2 * (t2 - 1)) * N ^ 3 +
              -20 * (t3 * (t3 - 1) * (t3 - 2)) * N ^ 2) by linarith
          dsimp only [t1, t2, t3]
          rw [hj_eq, hr_eq, hN_eq]
          exact l5_branch3_nonneg hd hv hw
        · have hge4 : 4 * r ≤ j := not_lt.mp hlt4
          by_cases hlt5 : j < 5 * r
          · unfold l5Int15
            simp only [hge1, hge2, hge3, hge4, not_le.mpr hlt5, ↓reduceIte, add_zero]
            push_cast [fallFacInt]
            rw [hcast_sub 1 hge1, hcast_sub 2 hge2, hcast_sub 3 hge3, hcast_sub 4 hge4]; push_cast
            set t1 := (j : ℝ) - 1 * ((r : ℝ) - 1)
            set t2 := (j : ℝ) - 2 * ((r : ℝ) - 1)
            set t3 := (j : ℝ) - 3 * ((r : ℝ) - 1)
            set t4 := (j : ℝ) - 4 * ((r : ℝ) - 1)
            change 0 ≤ 15 * N ^ 5 + -30 * t1 * N ^ 4 + 30 * (t2 * (t2 - 1)) * N ^ 3 +
                -20 * (t3 * (t3 - 1) * (t3 - 2)) * N ^ 2 +
                10 * (t4 * (t4 - 1) * (t4 - 2) * (t4 - 3)) * N
            suffices h32 : 0 ≤ 32 * (15 * N ^ 5 + -30 * t1 * N ^ 4 + 30 * (t2 * (t2 - 1)) * N ^ 3 +
                -20 * (t3 * (t3 - 1) * (t3 - 2)) * N ^ 2 +
                10 * (t4 * (t4 - 1) * (t4 - 2) * (t4 - 3)) * N) by linarith
            set w : ℝ := (j : ℝ) - 4 * (r : ℝ)
            have hw : 0 ≤ w := by dsimp [w]; exact_mod_cast (show 0 ≤ (j : ℤ) - 4 * (r : ℤ) by omega)
            by_cases hsub4 : 2 * (j - 4 * r) + 4 ≤ r
            · set v : ℝ := (r : ℝ) - 2 * w - 4
              set d : ℝ := 2 * N - 9 * (r : ℝ)
              have hv : 0 ≤ v := by dsimp [v, w]; exact_mod_cast (show 0 ≤ (r : ℤ) - 2 * ((j : ℤ) - 4 * (r : ℤ)) - 4 by omega)
              have hd : 0 ≤ d := by dsimp [d, N]; exact_mod_cast (show 0 ≤ 2 * ((k : ℤ) + 1) - 9 * (r : ℤ) by omega)
              have hr_eq : (r : ℝ) = 2 * w + 4 + v := by dsimp [w, v]; ring
              have hj_eq : (j : ℝ) = 4 * (2 * w + 4 + v) + w := by dsimp [w, v]; ring
              have hN_eq : N = (9 * (2 * w + 4 + v) + d) / 2 := by dsimp [d, w, v]; ring
              dsimp only [t1, t2, t3, t4]
              rw [hj_eq, hr_eq, hN_eq]
              exact l5_branch4a_nonneg hd hv hw
            · set z : ℝ := (r : ℝ) - 4
              set v2 : ℝ := 2 * w - z
              set d : ℝ := N - (j : ℝ) - 2
              have hz : 0 ≤ z := by dsimp [z]; exact_mod_cast (show 0 ≤ (r : ℤ) - 4 by omega)
              have hv2 : 0 ≤ v2 := by dsimp [v2, z, w]; exact_mod_cast (show 0 ≤ 2 * ((j : ℤ) - 4 * (r : ℤ)) - ((r : ℤ) - 4) by omega)
              have hd : 0 ≤ d := by dsimp [d, N]; exact_mod_cast (show 0 ≤ ((k : ℤ) + 1) - (j : ℤ) - 2 by omega)
              have hr_eq : (r : ℝ) = 4 + z := by dsimp [z]; ring
              have hj_eq : (j : ℝ) = 4 * (4 + z) + (z + v2) / 2 := by dsimp [w, z, v2]; ring
              have hN_eq : N = (4 * (4 + z) + (z + v2) / 2) + 2 + d := by dsimp [d, w, z, v2]; ring
              dsimp only [t1, t2, t3, t4]
              rw [hj_eq, hr_eq, hN_eq]
              exact l5_branch4b_nonneg hd hv2 hz
          · have hge5 : 5 * r ≤ j := not_lt.mp hlt5
            have hj_eq_5r : j = 5 * r := by omega
            have hk_eq : k + 1 = 5 * r + 2 := by omega
            unfold l5Int15
            simp only [hge1, hge2, hge3, hge4, hge5, ↓reduceIte]
            push_cast [fallFacInt]
            rw [hcast_sub 1 hge1, hcast_sub 2 hge2, hcast_sub 3 hge3,
              hcast_sub 4 hge4, hcast_sub 5 hge5]; push_cast
            set z : ℝ := (r : ℝ) - 10
            have hz : 0 ≤ z := by dsimp [z]; exact_mod_cast (show 0 ≤ (r : ℤ) - 10 by omega)
            have hr_eq : (r : ℝ) = 10 + z := by dsimp [z]; ring
            have hj_r : (j : ℝ) = 5 * (10 + z) := by
              have : (j : ℝ) = 5 * (r : ℝ) := by exact_mod_cast hj_eq_5r
              rw [this, hr_eq]
            have hN_r : N = 5 * (10 + z) + 2 := by
              have : N = 5 * (r : ℝ) + 2 := by dsimp [N]; exact_mod_cast hk_eq
              rw [this, hr_eq]
            set t1 := (j : ℝ) - 1 * ((r : ℝ) - 1)
            set t2 := (j : ℝ) - 2 * ((r : ℝ) - 1)
            set t3 := (j : ℝ) - 3 * ((r : ℝ) - 1)
            set t4 := (j : ℝ) - 4 * ((r : ℝ) - 1)
            set t5 := (j : ℝ) - 5 * ((r : ℝ) - 1)
            change 0 ≤ 15 * N ^ 5 + -30 * t1 * N ^ 4 + 30 * (t2 * (t2 - 1)) * N ^ 3 +
                -20 * (t3 * (t3 - 1) * (t3 - 2)) * N ^ 2 +
                10 * (t4 * (t4 - 1) * (t4 - 2) * (t4 - 3)) * N +
                -4 * (t5 * (t5 - 1) * (t5 - 2) * (t5 - 3) * (t5 - 4))
            dsimp only [t1, t2, t3, t4, t5]
            rw [hj_r, hr_eq, hN_r]
            exact l5_branch5_nonneg hz

/-! ### Part IV-A: All-`k ≥ 1` Universal Shifted Lacunary Lonely Runner Theorem (`c = 37 / 5 < 3 e`) -/

private lemma exp_one_le_27183 : Real.exp 1 ≤ 27183 / 10000 := by
  have h := Real.exp_one_lt_d9
  linarith

private lemma compound_pow_le_exp {x : ℝ} (hx : 0 ≤ x) (M : ℕ) (hM : 0 < M) :
    (1 + x / (M : ℝ)) ^ M ≤ Real.exp x := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have h1 : 1 + x / (M : ℝ) ≤ Real.exp (x / (M : ℝ)) := by
    linarith [Real.add_one_le_exp (x / (M : ℝ))]
  have h2 : (1 + x / (M : ℝ)) ^ M ≤ (Real.exp (x / (M : ℝ))) ^ M :=
    pow_le_pow_left₀ (by positivity) h1 M
  rw [← Real.exp_nat_mul] at h2
  have hmul : (M : ℝ) * (x / (M : ℝ)) = x := mul_div_cancel₀ x (ne_of_gt hM_pos)
  rwa [hmul] at h2

private lemma geom_inv_sum_le {q : ℝ} (hq : 1 < q) (K : ℕ) :
    (q - 1) * (∑ t ∈ Finset.range K, (1 / q) ^ t) ≤ q := by
  have hq_pos : 0 < q := by linarith
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  suffices hexact : (q - 1) * (∑ t ∈ Finset.range K, (1 / q) ^ t) = q * (1 - (1 / q) ^ K) by
    rw [hexact]
    have hpow_nn : 0 ≤ (1 / q) ^ K := by positivity
    nlinarith
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
      field_simp [hq_ne]
      ring

private lemma lacunary_ratio_step_le {k : ℕ} {q : ℝ} {v : Fin k → ℝ}
    (hq : 1 < q) (hv_pos : ∀ i : Fin k, 0 < v i)
    (hv_lac : ∀ (i : ℕ) (hi : i + 1 < k), q * v ⟨i, by omega⟩ ≤ v ⟨i + 1, hi⟩) :
    ∀ {j n : ℕ} (hjn : j ≤ n) (hn : n < k),
      v ⟨j, by omega⟩ / v ⟨n, hn⟩ ≤ (1 / q) ^ (n - j) := by
  intro j n hjn hn
  have hq_pos : 0 < q := by linarith
  have hpow_step : ∀ (d : ℕ) {m : ℕ} (hm : m < k), m = j + d →
      q ^ d * v ⟨j, by omega⟩ ≤ v ⟨m, hm⟩ := by
    intro d
    induction d with
    | zero =>
        intro m hm hd
        have hfin : (⟨j, by omega⟩ : Fin k) = ⟨m, hm⟩ := Fin.ext hd.symm
        rw [hfin]; simp
    | succ d ih =>
        intro m hm hd
        have hmid_lt : j + d < k := by omega
        have h1 := ih hmid_lt rfl
        have h2 := hv_lac (j + d) (by omega)
        have hfin_eq : (⟨j + d + 1, by omega⟩ : Fin k) = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
        rw [hfin_eq] at h2
        rw [pow_succ']
        have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hq_pos)
        linarith
  have hpow_mul : q ^ (n - j) * v ⟨j, by omega⟩ ≤ v ⟨n, hn⟩ :=
    hpow_step (n - j) hn (Nat.add_sub_of_le hjn).symm
  have hvn_pos : 0 < v ⟨n, hn⟩ := hv_pos ⟨n, hn⟩
  have hpow_pos : 0 < q ^ (n - j) := pow_pos hq_pos _
  rw [one_div, inv_pow, div_le_iff₀ hvn_pos]
  calc
    v ⟨j, by omega⟩ = (q ^ (n - j))⁻¹ * (q ^ (n - j) * v ⟨j, by omega⟩) := by
      rw [inv_mul_cancel_left₀ (ne_of_gt hpow_pos)]
    _ ≤ (q ^ (n - j))⁻¹ * v ⟨n, hn⟩ :=
      mul_le_mul_of_nonneg_left hpow_mul (by positivity)

private lemma lacunary_ratio_sum_le {k r n : ℕ} {q : ℝ} {v : Fin k → ℝ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (hn : n < k) (hq : 1 < q)
    (hv_pos : ∀ i : Fin k, 0 < v i)
    (hv_lac : ∀ (i : ℕ) (hi : i + 1 < k), q * v ⟨i, by omega⟩ ≤ v ⟨i + 1, hi⟩) :
    ∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n ≤
      1 / (q ^ (r - 1) * (q - 1)) := by
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hterm :
      ∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n ≤
        ∑ j ∈ Finset.range (n - r + 1), (1 / q) ^ (n - j) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjk : j < k := by rw [Finset.mem_range] at hj; omega
    rw [speedRatioAt_eq v hjk hn]
    exact lacunary_ratio_step_le hq hv_pos hv_lac (by rw [Finset.mem_range] at hj; omega) hn
  have hreidx :
      ∑ j ∈ Finset.range (n - r + 1), (1 / q) ^ (n - j) =
        (1 / q) ^ r * ∑ t ∈ Finset.range (n - r + 1), (1 / q) ^ t := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ n - r - j) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
    · intro a ha b hb h; rw [Finset.mem_range] at ha hb; omega
    · intro t ht; rw [Finset.mem_range] at ht
      exact ⟨n - r - t, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [← pow_add]
      congr 1
      omega
  have hgeom := geom_inv_sum_le hq (n - r + 1)
  have hsum_ub : ∑ t ∈ Finset.range (n - r + 1), (1 / q) ^ t ≤ q / (q - 1) :=
    (le_div_iff₀ hq1_pos).mpr (by linarith)
  refine le_trans hterm ?_
  rw [hreidx]
  calc
    (1 / q) ^ r * (∑ t ∈ Finset.range (n - r + 1), (1 / q) ^ t)
      ≤ (1 / q) ^ r * (q / (q - 1)) := mul_le_mul_of_nonneg_left hsum_ub (by positivity)
    _ = 1 / (q ^ (r - 1) * (q - 1)) := by
        have hr_eq : r = (r - 1) + 1 := by omega
        rw [one_div_pow]
        conv_lhs => rw [hr_eq, pow_succ]
        field_simp [ne_of_gt hq_pos, ne_of_gt hq1_pos]

/-- Universal lower bound `421 / 46875 ≤ adjLower5 (1 / (k + 1)) ((k + 3) / 5) (k + r - 1)` for all
`k ≥ 12` via exact 5-residue-class polynomial expansion in `u = r - 3 ≥ 0`. -/
private lemma adjLower5_ge_421_over_46875 {k : ℕ} (hk : 12 ≤ k) :
    let r := (k + 3) / 5
    (421 : ℝ) / 46875 ≤ adjLower5 (1 / ((k : ℝ) + 1)) r (k + r - 1) := by
  intro r
  have hr3 : 3 ≤ r := by dsimp [r]; omega
  set N : ℝ := (k : ℝ) + 1
  have hN_pos : 0 < N := by dsimp [N]; positivity
  suffices hscaled : 421 * N ^ 5 ≤ 3125 * ((l5Int15 k r (k + r - 1) : ℤ) : ℝ) by
    rw [l5Int15_cast_eq] at hscaled
    have h46875 : (3125 : ℝ) * 15 = 46875 := by norm_num
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 46875)]
    have hden_pos : 0 < N ^ 5 := by positivity
    nlinarith
  set j : ℕ := k + r - 1
  have h1 : 1 * r ≤ j := by dsimp [j, r]; omega
  have h2 : 2 * r ≤ j := by dsimp [j, r]; omega
  have h3 : 3 * r ≤ j := by dsimp [j, r]; omega
  have h4 : 4 * r ≤ j := by dsimp [j, r]; omega
  have hcast_sub : ∀ m : ℕ, m * (r - 1) ≤ j →
      ((j - m * (r - 1) : ℕ) : ℝ) = (j : ℝ) - (m : ℝ) * ((r : ℝ) - 1) := by
    intro m hm
    rw [Nat.cast_sub hm]
    push_cast [Nat.cast_sub (by omega : 1 ≤ r)]
    ring
  have hj_cast : (j : ℝ) = (k : ℝ) + (r : ℝ) - 1 := by
    dsimp [j]
    rw [Nat.cast_sub (by omega : 1 ≤ k + r)]
    push_cast; ring
  set u : ℝ := (r : ℝ) - 3
  have hu : 0 ≤ u := by dsimp [u]; exact_mod_cast (show 0 ≤ (r : ℤ) - 3 by omega)
  have hr_u : (r : ℝ) = u + 3 := by dsimp [u]; ring
  have hrem_cases :
      k + 3 = 5 * r ∨ k + 3 = 5 * r + 1 ∨ k + 3 = 5 * r + 2 ∨
        k + 3 = 5 * r + 3 ∨ k + 3 = 5 * r + 4 := by
    dsimp [r]; omega
  have h5_unif :
      ((l5Int15 k r j : ℤ) : ℝ) =
        15 * N ^ 5 +
          -30 * ((j : ℝ) - 1 * ((r : ℝ) - 1)) * N ^ 4 +
          30 * (((j : ℝ) - 2 * ((r : ℝ) - 1)) * ((j : ℝ) - 2 * ((r : ℝ) - 1) - 1)) * N ^ 3 +
          -20 * (((j : ℝ) - 3 * ((r : ℝ) - 1)) * ((j : ℝ) - 3 * ((r : ℝ) - 1) - 1) *
            ((j : ℝ) - 3 * ((r : ℝ) - 1) - 2)) * N ^ 2 +
          10 * (((j : ℝ) - 4 * ((r : ℝ) - 1)) * ((j : ℝ) - 4 * ((r : ℝ) - 1) - 1) *
            ((j : ℝ) - 4 * ((r : ℝ) - 1) - 2) * ((j : ℝ) - 4 * ((r : ℝ) - 1) - 3)) * N +
          -4 * (((j : ℝ) - 5 * ((r : ℝ) - 1)) * ((j : ℝ) - 5 * ((r : ℝ) - 1) - 1) *
            ((j : ℝ) - 5 * ((r : ℝ) - 1) - 2) * ((j : ℝ) - 5 * ((r : ℝ) - 1) - 3) *
            ((j : ℝ) - 5 * ((r : ℝ) - 1) - 4)) := by
    unfold l5Int15
    by_cases h5 : 5 * r ≤ j
    · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
      push_cast [fallFacInt]
      rw [hcast_sub 1 (by omega), hcast_sub 2 (by omega), hcast_sub 3 (by omega),
        hcast_sub 4 (by omega), hcast_sub 5 (by omega)]
      push_cast; dsimp [N]
    · have hk12 : k = 12 := by dsimp [r, j] at *; omega
      subst hk12
      dsimp [r, j, N]
      norm_num [fallFacInt]
  rw [h5_unif, hj_cast]
  rcases hrem_cases with hs0 | hs1 | hs2 | hs3 | hs4
  · have hk_u : (k : ℝ) = 5 * (u + 3) - 3 := by
      have : (k : ℝ) + 3 = 5 * (r : ℝ) := by exact_mod_cast hs0
      linarith
    have hN_u : N = 5 * (u + 3) - 2 := by dsimp [N]; linarith
    rw [hk_u, hr_u, hN_u]
    suffices hdiff : 0 ≤ 3125 * (15 * (5 * (u + 3) - 2) ^ 5 +
        -30 * (5 * (u + 3) - 3 + (u + 3) - 1 - 1 * (u + 3 - 1)) * (5 * (u + 3) - 2) ^ 4 +
        30 * ((5 * (u + 3) - 3 + (u + 3) - 1 - 2 * (u + 3 - 1)) *
          (5 * (u + 3) - 3 + (u + 3) - 1 - 2 * (u + 3 - 1) - 1)) * (5 * (u + 3) - 2) ^ 3 +
        -20 * ((5 * (u + 3) - 3 + (u + 3) - 1 - 3 * (u + 3 - 1)) *
          (5 * (u + 3) - 3 + (u + 3) - 1 - 3 * (u + 3 - 1) - 1) *
          (5 * (u + 3) - 3 + (u + 3) - 1 - 3 * (u + 3 - 1) - 2)) * (5 * (u + 3) - 2) ^ 2 +
        10 * ((5 * (u + 3) - 3 + (u + 3) - 1 - 4 * (u + 3 - 1)) *
          (5 * (u + 3) - 3 + (u + 3) - 1 - 4 * (u + 3 - 1) - 1) *
          (5 * (u + 3) - 3 + (u + 3) - 1 - 4 * (u + 3 - 1) - 2) *
          (5 * (u + 3) - 3 + (u + 3) - 1 - 4 * (u + 3 - 1) - 3)) * (5 * (u + 3) - 2) +
        -4 * ((5 * (u + 3) - 3 + (u + 3) - 1 - 5 * (u + 3 - 1)) *
          (5 * (u + 3) - 3 + (u + 3) - 1 - 5 * (u + 3 - 1) - 1) *
          (5 * (u + 3) - 3 + (u + 3) - 1 - 5 * (u + 3 - 1) - 2) *
          (5 * (u + 3) - 3 + (u + 3) - 1 - 5 * (u + 3 - 1) - 3) *
          (5 * (u + 3) - 3 + (u + 3) - 1 - 5 * (u + 3 - 1) - 4))) -
        421 * (5 * (u + 3) - 2) ^ 5 by linarith
    have hid : 3125 * (15 * (5 * (u + 3) - 2) ^ 5 +
        -30 * (5 * (u + 3) - 3 + (u + 3) - 1 - 1 * (u + 3 - 1)) * (5 * (u + 3) - 2) ^ 4 +
        30 * ((5 * (u + 3) - 3 + (u + 3) - 1 - 2 * (u + 3 - 1)) *
          (5 * (u + 3) - 3 + (u + 3) - 1 - 2 * (u + 3 - 1) - 1)) * (5 * (u + 3) - 2) ^ 3 +
        -20 * ((5 * (u + 3) - 3 + (u + 3) - 1 - 3 * (u + 3 - 1)) *
          (5 * (u + 3) - 3 + (u + 3) - 1 - 3 * (u + 3 - 1) - 1) *
          (5 * (u + 3) - 3 + (u + 3) - 1 - 3 * (u + 3 - 1) - 2)) * (5 * (u + 3) - 2) ^ 2 +
        10 * ((5 * (u + 3) - 3 + (u + 3) - 1 - 4 * (u + 3 - 1)) *
          (5 * (u + 3) - 3 + (u + 3) - 1 - 4 * (u + 3 - 1) - 1) *
          (5 * (u + 3) - 3 + (u + 3) - 1 - 4 * (u + 3 - 1) - 2) *
          (5 * (u + 3) - 3 + (u + 3) - 1 - 4 * (u + 3 - 1) - 3)) * (5 * (u + 3) - 2) +
        -4 * ((5 * (u + 3) - 3 + (u + 3) - 1 - 5 * (u + 3 - 1)) *
          (5 * (u + 3) - 3 + (u + 3) - 1 - 5 * (u + 3 - 1) - 1) *
          (5 * (u + 3) - 3 + (u + 3) - 1 - 5 * (u + 3 - 1) - 2) *
          (5 * (u + 3) - 3 + (u + 3) - 1 - 5 * (u + 3 - 1) - 3) *
          (5 * (u + 3) - 3 + (u + 3) - 1 - 5 * (u + 3 - 1) - 4))) -
        421 * (5 * (u + 3) - 2) ^ 5 =
        4506250*u^4 + 49407500*u^3 + 202734500*u^2 + 368986100*u + 251357522 := by ring
    rw [hid]; positivity
  · have hk_u : (k : ℝ) = 5 * (u + 3) - 2 := by
      have : (k : ℝ) + 3 = 5 * (r : ℝ) + 1 := by exact_mod_cast hs1
      linarith
    have hN_u : N = 5 * (u + 3) - 1 := by dsimp [N]; linarith
    rw [hk_u, hr_u, hN_u]
    suffices hdiff : 0 ≤ 3125 * (15 * (5 * (u + 3) - 1) ^ 5 +
        -30 * (5 * (u + 3) - 2 + (u + 3) - 1 - 1 * (u + 3 - 1)) * (5 * (u + 3) - 1) ^ 4 +
        30 * ((5 * (u + 3) - 2 + (u + 3) - 1 - 2 * (u + 3 - 1)) *
          (5 * (u + 3) - 2 + (u + 3) - 1 - 2 * (u + 3 - 1) - 1)) * (5 * (u + 3) - 1) ^ 3 +
        -20 * ((5 * (u + 3) - 2 + (u + 3) - 1 - 3 * (u + 3 - 1)) *
          (5 * (u + 3) - 2 + (u + 3) - 1 - 3 * (u + 3 - 1) - 1) *
          (5 * (u + 3) - 2 + (u + 3) - 1 - 3 * (u + 3 - 1) - 2)) * (5 * (u + 3) - 1) ^ 2 +
        10 * ((5 * (u + 3) - 2 + (u + 3) - 1 - 4 * (u + 3 - 1)) *
          (5 * (u + 3) - 2 + (u + 3) - 1 - 4 * (u + 3 - 1) - 1) *
          (5 * (u + 3) - 2 + (u + 3) - 1 - 4 * (u + 3 - 1) - 2) *
          (5 * (u + 3) - 2 + (u + 3) - 1 - 4 * (u + 3 - 1) - 3)) * (5 * (u + 3) - 1) +
        -4 * ((5 * (u + 3) - 2 + (u + 3) - 1 - 5 * (u + 3 - 1)) *
          (5 * (u + 3) - 2 + (u + 3) - 1 - 5 * (u + 3 - 1) - 1) *
          (5 * (u + 3) - 2 + (u + 3) - 1 - 5 * (u + 3 - 1) - 2) *
          (5 * (u + 3) - 2 + (u + 3) - 1 - 5 * (u + 3 - 1) - 3) *
          (5 * (u + 3) - 2 + (u + 3) - 1 - 5 * (u + 3 - 1) - 4))) -
        421 * (5 * (u + 3) - 1) ^ 5 by linarith
    have hid : 3125 * (15 * (5 * (u + 3) - 1) ^ 5 +
        -30 * (5 * (u + 3) - 2 + (u + 3) - 1 - 1 * (u + 3 - 1)) * (5 * (u + 3) - 1) ^ 4 +
        30 * ((5 * (u + 3) - 2 + (u + 3) - 1 - 2 * (u + 3 - 1)) *
          (5 * (u + 3) - 2 + (u + 3) - 1 - 2 * (u + 3 - 1) - 1)) * (5 * (u + 3) - 1) ^ 3 +
        -20 * ((5 * (u + 3) - 2 + (u + 3) - 1 - 3 * (u + 3 - 1)) *
          (5 * (u + 3) - 2 + (u + 3) - 1 - 3 * (u + 3 - 1) - 1) *
          (5 * (u + 3) - 2 + (u + 3) - 1 - 3 * (u + 3 - 1) - 2)) * (5 * (u + 3) - 1) ^ 2 +
        10 * ((5 * (u + 3) - 2 + (u + 3) - 1 - 4 * (u + 3 - 1)) *
          (5 * (u + 3) - 2 + (u + 3) - 1 - 4 * (u + 3 - 1) - 1) *
          (5 * (u + 3) - 2 + (u + 3) - 1 - 4 * (u + 3 - 1) - 2) *
          (5 * (u + 3) - 2 + (u + 3) - 1 - 4 * (u + 3 - 1) - 3)) * (5 * (u + 3) - 1) +
        -4 * ((5 * (u + 3) - 2 + (u + 3) - 1 - 5 * (u + 3 - 1)) *
          (5 * (u + 3) - 2 + (u + 3) - 1 - 5 * (u + 3 - 1) - 1) *
          (5 * (u + 3) - 2 + (u + 3) - 1 - 5 * (u + 3 - 1) - 2) *
          (5 * (u + 3) - 2 + (u + 3) - 1 - 5 * (u + 3 - 1) - 3) *
          (5 * (u + 3) - 2 + (u + 3) - 1 - 5 * (u + 3 - 1) - 4))) -
        421 * (5 * (u + 3) - 1) ^ 5 =
        9331250*u^4 + 108292500*u^3 + 470381500*u^2 + 906496600*u + 654076096 := by ring
    rw [hid]; positivity
  · have hk_u : (k : ℝ) = 5 * (u + 3) - 1 := by
      have : (k : ℝ) + 3 = 5 * (r : ℝ) + 2 := by exact_mod_cast hs2
      linarith
    have hN_u : N = 5 * (u + 3) := by dsimp [N]; linarith
    rw [hk_u, hr_u, hN_u]
    suffices hdiff : 0 ≤ 3125 * (15 * (5 * (u + 3)) ^ 5 +
        -30 * (5 * (u + 3) - 1 + (u + 3) - 1 - 1 * (u + 3 - 1)) * (5 * (u + 3)) ^ 4 +
        30 * ((5 * (u + 3) - 1 + (u + 3) - 1 - 2 * (u + 3 - 1)) *
          (5 * (u + 3) - 1 + (u + 3) - 1 - 2 * (u + 3 - 1) - 1)) * (5 * (u + 3)) ^ 3 +
        -20 * ((5 * (u + 3) - 1 + (u + 3) - 1 - 3 * (u + 3 - 1)) *
          (5 * (u + 3) - 1 + (u + 3) - 1 - 3 * (u + 3 - 1) - 1) *
          (5 * (u + 3) - 1 + (u + 3) - 1 - 3 * (u + 3 - 1) - 2)) * (5 * (u + 3)) ^ 2 +
        10 * ((5 * (u + 3) - 1 + (u + 3) - 1 - 4 * (u + 3 - 1)) *
          (5 * (u + 3) - 1 + (u + 3) - 1 - 4 * (u + 3 - 1) - 1) *
          (5 * (u + 3) - 1 + (u + 3) - 1 - 4 * (u + 3 - 1) - 2) *
          (5 * (u + 3) - 1 + (u + 3) - 1 - 4 * (u + 3 - 1) - 3)) * (5 * (u + 3)) +
        -4 * ((5 * (u + 3) - 1 + (u + 3) - 1 - 5 * (u + 3 - 1)) *
          (5 * (u + 3) - 1 + (u + 3) - 1 - 5 * (u + 3 - 1) - 1) *
          (5 * (u + 3) - 1 + (u + 3) - 1 - 5 * (u + 3 - 1) - 2) *
          (5 * (u + 3) - 1 + (u + 3) - 1 - 5 * (u + 3 - 1) - 3) *
          (5 * (u + 3) - 1 + (u + 3) - 1 - 5 * (u + 3 - 1) - 4))) -
        421 * (5 * (u + 3)) ^ 5 by linarith
    have hid : 3125 * (15 * (5 * (u + 3)) ^ 5 +
        -30 * (5 * (u + 3) - 1 + (u + 3) - 1 - 1 * (u + 3 - 1)) * (5 * (u + 3)) ^ 4 +
        30 * ((5 * (u + 3) - 1 + (u + 3) - 1 - 2 * (u + 3 - 1)) *
          (5 * (u + 3) - 1 + (u + 3) - 1 - 2 * (u + 3 - 1) - 1)) * (5 * (u + 3)) ^ 3 +
        -20 * ((5 * (u + 3) - 1 + (u + 3) - 1 - 3 * (u + 3 - 1)) *
          (5 * (u + 3) - 1 + (u + 3) - 1 - 3 * (u + 3 - 1) - 1) *
          (5 * (u + 3) - 1 + (u + 3) - 1 - 3 * (u + 3 - 1) - 2)) * (5 * (u + 3)) ^ 2 +
        10 * ((5 * (u + 3) - 1 + (u + 3) - 1 - 4 * (u + 3 - 1)) *
          (5 * (u + 3) - 1 + (u + 3) - 1 - 4 * (u + 3 - 1) - 1) *
          (5 * (u + 3) - 1 + (u + 3) - 1 - 4 * (u + 3 - 1) - 2) *
          (5 * (u + 3) - 1 + (u + 3) - 1 - 4 * (u + 3 - 1) - 3)) * (5 * (u + 3)) +
        -4 * ((5 * (u + 3) - 1 + (u + 3) - 1 - 5 * (u + 3 - 1)) *
          (5 * (u + 3) - 1 + (u + 3) - 1 - 5 * (u + 3 - 1) - 1) *
          (5 * (u + 3) - 1 + (u + 3) - 1 - 5 * (u + 3 - 1) - 2) *
          (5 * (u + 3) - 1 + (u + 3) - 1 - 5 * (u + 3 - 1) - 3) *
          (5 * (u + 3) - 1 + (u + 3) - 1 - 5 * (u + 3 - 1) - 4))) -
        421 * (5 * (u + 3)) ^ 5 =
        14156250*u^4 + 173875000*u^3 + 799875000*u^2 + 1633575000*u + 1249818750 := by ring
    rw [hid]; positivity
  · have hk_u : (k : ℝ) = 5 * (u + 3) := by
      have : (k : ℝ) + 3 = 5 * (r : ℝ) + 3 := by exact_mod_cast hs3
      linarith
    have hN_u : N = 5 * (u + 3) + 1 := by dsimp [N]; linarith
    rw [hk_u, hr_u, hN_u]
    suffices hdiff : 0 ≤ 3125 * (15 * (5 * (u + 3) + 1) ^ 5 +
        -30 * (5 * (u + 3) + (u + 3) - 1 - 1 * (u + 3 - 1)) * (5 * (u + 3) + 1) ^ 4 +
        30 * ((5 * (u + 3) + (u + 3) - 1 - 2 * (u + 3 - 1)) *
          (5 * (u + 3) + (u + 3) - 1 - 2 * (u + 3 - 1) - 1)) * (5 * (u + 3) + 1) ^ 3 +
        -20 * ((5 * (u + 3) + (u + 3) - 1 - 3 * (u + 3 - 1)) *
          (5 * (u + 3) + (u + 3) - 1 - 3 * (u + 3 - 1) - 1) *
          (5 * (u + 3) + (u + 3) - 1 - 3 * (u + 3 - 1) - 2)) * (5 * (u + 3) + 1) ^ 2 +
        10 * ((5 * (u + 3) + (u + 3) - 1 - 4 * (u + 3 - 1)) *
          (5 * (u + 3) + (u + 3) - 1 - 4 * (u + 3 - 1) - 1) *
          (5 * (u + 3) + (u + 3) - 1 - 4 * (u + 3 - 1) - 2) *
          (5 * (u + 3) + (u + 3) - 1 - 4 * (u + 3 - 1) - 3)) * (5 * (u + 3) + 1) +
        -4 * ((5 * (u + 3) + (u + 3) - 1 - 5 * (u + 3 - 1)) *
          (5 * (u + 3) + (u + 3) - 1 - 5 * (u + 3 - 1) - 1) *
          (5 * (u + 3) + (u + 3) - 1 - 5 * (u + 3 - 1) - 2) *
          (5 * (u + 3) + (u + 3) - 1 - 5 * (u + 3 - 1) - 3) *
          (5 * (u + 3) + (u + 3) - 1 - 5 * (u + 3 - 1) - 4))) -
        421 * (5 * (u + 3) + 1) ^ 5 by linarith
    have hid : 3125 * (15 * (5 * (u + 3) + 1) ^ 5 +
        -30 * (5 * (u + 3) + (u + 3) - 1 - 1 * (u + 3 - 1)) * (5 * (u + 3) + 1) ^ 4 +
        30 * ((5 * (u + 3) + (u + 3) - 1 - 2 * (u + 3 - 1)) *
          (5 * (u + 3) + (u + 3) - 1 - 2 * (u + 3 - 1) - 1)) * (5 * (u + 3) + 1) ^ 3 +
        -20 * ((5 * (u + 3) + (u + 3) - 1 - 3 * (u + 3 - 1)) *
          (5 * (u + 3) + (u + 3) - 1 - 3 * (u + 3 - 1) - 1) *
          (5 * (u + 3) + (u + 3) - 1 - 3 * (u + 3 - 1) - 2)) * (5 * (u + 3) + 1) ^ 2 +
        10 * ((5 * (u + 3) + (u + 3) - 1 - 4 * (u + 3 - 1)) *
          (5 * (u + 3) + (u + 3) - 1 - 4 * (u + 3 - 1) - 1) *
          (5 * (u + 3) + (u + 3) - 1 - 4 * (u + 3 - 1) - 2) *
          (5 * (u + 3) + (u + 3) - 1 - 4 * (u + 3 - 1) - 3)) * (5 * (u + 3) + 1) +
        -4 * ((5 * (u + 3) + (u + 3) - 1 - 5 * (u + 3 - 1)) *
          (5 * (u + 3) + (u + 3) - 1 - 5 * (u + 3 - 1) - 1) *
          (5 * (u + 3) + (u + 3) - 1 - 5 * (u + 3 - 1) - 2) *
          (5 * (u + 3) + (u + 3) - 1 - 5 * (u + 3 - 1) - 3) *
          (5 * (u + 3) + (u + 3) - 1 - 5 * (u + 3 - 1) - 4))) -
        421 * (5 * (u + 3) + 1) ^ 5 =
        18981250*u^4 + 246155000*u^3 + 1196958500*u^2 + 2586308600*u + 2095049504 := by ring
    rw [hid]; positivity
  · have hk_u : (k : ℝ) = 5 * (u + 3) + 1 := by
      have : (k : ℝ) + 3 = 5 * (r : ℝ) + 4 := by exact_mod_cast hs4
      linarith
    have hN_u : N = 5 * (u + 3) + 2 := by dsimp [N]; linarith
    rw [hk_u, hr_u, hN_u]
    suffices hdiff : 0 ≤ 3125 * (15 * (5 * (u + 3) + 2) ^ 5 +
        -30 * (5 * (u + 3) + 1 + (u + 3) - 1 - 1 * (u + 3 - 1)) * (5 * (u + 3) + 2) ^ 4 +
        30 * ((5 * (u + 3) + 1 + (u + 3) - 1 - 2 * (u + 3 - 1)) *
          (5 * (u + 3) + 1 + (u + 3) - 1 - 2 * (u + 3 - 1) - 1)) * (5 * (u + 3) + 2) ^ 3 +
        -20 * ((5 * (u + 3) + 1 + (u + 3) - 1 - 3 * (u + 3 - 1)) *
          (5 * (u + 3) + 1 + (u + 3) - 1 - 3 * (u + 3 - 1) - 1) *
          (5 * (u + 3) + 1 + (u + 3) - 1 - 3 * (u + 3 - 1) - 2)) * (5 * (u + 3) + 2) ^ 2 +
        10 * ((5 * (u + 3) + 1 + (u + 3) - 1 - 4 * (u + 3 - 1)) *
          (5 * (u + 3) + 1 + (u + 3) - 1 - 4 * (u + 3 - 1) - 1) *
          (5 * (u + 3) + 1 + (u + 3) - 1 - 4 * (u + 3 - 1) - 2) *
          (5 * (u + 3) + 1 + (u + 3) - 1 - 4 * (u + 3 - 1) - 3)) * (5 * (u + 3) + 2) +
        -4 * ((5 * (u + 3) + 1 + (u + 3) - 1 - 5 * (u + 3 - 1)) *
          (5 * (u + 3) + 1 + (u + 3) - 1 - 5 * (u + 3 - 1) - 1) *
          (5 * (u + 3) + 1 + (u + 3) - 1 - 5 * (u + 3 - 1) - 2) *
          (5 * (u + 3) + 1 + (u + 3) - 1 - 5 * (u + 3 - 1) - 3) *
          (5 * (u + 3) + 1 + (u + 3) - 1 - 5 * (u + 3 - 1) - 4))) -
        421 * (5 * (u + 3) + 2) ^ 5 by linarith
    have hid : 3125 * (15 * (5 * (u + 3) + 2) ^ 5 +
        -30 * (5 * (u + 3) + 1 + (u + 3) - 1 - 1 * (u + 3 - 1)) * (5 * (u + 3) + 2) ^ 4 +
        30 * ((5 * (u + 3) + 1 + (u + 3) - 1 - 2 * (u + 3 - 1)) *
          (5 * (u + 3) + 1 + (u + 3) - 1 - 2 * (u + 3 - 1) - 1)) * (5 * (u + 3) + 2) ^ 3 +
        -20 * ((5 * (u + 3) + 1 + (u + 3) - 1 - 3 * (u + 3 - 1)) *
          (5 * (u + 3) + 1 + (u + 3) - 1 - 3 * (u + 3 - 1) - 1) *
          (5 * (u + 3) + 1 + (u + 3) - 1 - 3 * (u + 3 - 1) - 2)) * (5 * (u + 3) + 2) ^ 2 +
        10 * ((5 * (u + 3) + 1 + (u + 3) - 1 - 4 * (u + 3 - 1)) *
          (5 * (u + 3) + 1 + (u + 3) - 1 - 4 * (u + 3 - 1) - 1) *
          (5 * (u + 3) + 1 + (u + 3) - 1 - 4 * (u + 3 - 1) - 2) *
          (5 * (u + 3) + 1 + (u + 3) - 1 - 4 * (u + 3 - 1) - 3)) * (5 * (u + 3) + 2) +
        -4 * ((5 * (u + 3) + 1 + (u + 3) - 1 - 5 * (u + 3 - 1)) *
          (5 * (u + 3) + 1 + (u + 3) - 1 - 5 * (u + 3 - 1) - 1) *
          (5 * (u + 3) + 1 + (u + 3) - 1 - 5 * (u + 3 - 1) - 2) *
          (5 * (u + 3) + 1 + (u + 3) - 1 - 5 * (u + 3 - 1) - 3) *
          (5 * (u + 3) + 1 + (u + 3) - 1 - 5 * (u + 3 - 1) - 4))) -
        421 * (5 * (u + 3) + 2) ^ 5 =
        23806250*u^4 + 325132500*u^3 + 1667375500*u^2 + 3803907100*u + 3255599578 := by ring
    rw [hid]; positivity

private def zslLog16Table2D : Array (Array ℕ) :=
  #[
    #[17, 22, 25, 28, 31, 33, 35, 36, 38, 39, 41, 42, 43, 44, 45, 46],
    #[47, 47, 48, 49, 50, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56],
    #[56, 57, 57, 58, 58, 59, 59, 59, 60, 60, 60, 61, 61, 61, 62, 62],
    #[62, 63, 63, 63, 64, 64, 64, 64, 65, 65, 65, 66, 66, 66, 66, 67],
    #[67, 67, 67, 67, 68, 68, 68, 68, 69, 69, 69, 69, 69, 70, 70, 70],
    #[70, 70, 71, 71, 71, 71, 71, 71, 72, 72, 72, 72, 72, 73, 73, 73],
    #[73, 73, 73, 73, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 75, 75],
    #[75, 76, 76, 76, 76, 76, 76, 76, 76, 77, 77, 77, 77, 77, 77, 77],
    #[78, 78, 78, 78, 78, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79],
    #[79, 79, 80, 80, 80, 80, 80, 80, 80, 80, 80, 81, 81, 81, 81, 81],
    #[81, 81, 81, 81, 81, 81, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82],
    #[82, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 83, 84, 84, 84, 84],
    #[84, 84, 84, 84, 84, 84, 84, 84, 85, 85, 85, 85, 85, 85, 85, 85],
    #[85, 85, 85, 85, 85]
  ]

private def zslPTable2D : Array (Array ℕ) :=
  #[
    #[1304744, 1211565, 969588, 835397, 750915, 655304, 589321, 517433, 484578, 441825, 423032, 394588, 371465, 352331, 336255, 322574],
    #[310798, 293805, 285338, 277850, 271181, 260220, 255132, 250522, 242201, 238574, 231573, 228675, 222691, 220345, 215163, 213244],
    #[208705, 207121, 203107, 201789, 198208, 197107, 193888, 190870, 190049, 187309, 184728, 184115, 181751, 179513, 179058, 176994],
    #[175032, 174699, 172878, 171141, 170903, 169282, 167732, 166249, 166116, 164722, 163385, 163305, 162044, 160831, 159663, 159646],
    #[158540, 157473, 156443, 155450, 155493, 154546, 153630, 152744, 152820, 151972, 151151, 150355, 149583, 149692, 148951, 148231],
    #[147532, 146852, 146985, 146330, 145693, 145073, 144469, 143882, 144035, 143467, 142913, 142372, 141845, 142010, 141499, 141000],
    #[140513, 140037, 139572, 139117, 139294, 138852, 138420, 137997, 137583, 137178, 137361, 136966, 136579, 136201, 135830, 135466],
    #[135110, 135296, 134948, 134607, 134272, 133943, 133621, 133304, 132994, 133183, 132878, 132580, 132286, 131998, 131715, 131437],
    #[131625, 131352, 131083, 130819, 130560, 130305, 130054, 129807, 129564, 129751, 129512, 129277, 129045, 128818, 128593, 128372],
    #[128155, 127941, 128125, 127914, 127706, 127501, 127299, 127100, 126904, 126711, 126520, 126701, 126513, 126328, 126145, 125964],
    #[125786, 125611, 125438, 125267, 125098, 124932, 125109, 124944, 124782, 124622, 124463, 124307, 124153, 124001, 123850, 123702],
    #[123555, 123727, 123582, 123438, 123296, 123156, 123018, 122881, 122746, 122613, 122481, 122350, 122517, 122387, 122259, 122133],
    #[122008, 121885, 121762, 121641, 121522, 121404, 121287, 121171, 121332, 121217, 121104, 120991, 120880, 120770, 120661, 120554],
    #[120447, 120342, 120237, 120134, 120031]
  ]

private def zslLog16Lookup (idx : ℕ) : ℕ :=
  (zslLog16Table2D.getD (idx / 16) #[]).getD (idx % 16) 1

private def zslPLookup (idx : ℕ) : ℕ :=
  (zslPTable2D.getD (idx / 16) #[]).getD (idx % 16) 100001

private def zslLag (k : ℕ) : ℕ :=
  if k = 7 ∨ k = 8 then 2 else max 1 ((k + 3) / 5)

private def zslSmallErrScaled (k r P : ℕ) : ℤ :=
  (List.range (k - r)).foldl
    (fun acc idx ↦
      let n := r + idx
      let s4v := s4Int12 k r (k - 1 - n)
      let inner :=
        (List.range (n - r + 1)).foldl
          (fun acc2 j ↦
            let d := n - j
            acc2 + ((100000 ^ d * P ^ ((k - 1) - d) : ℕ) : ℤ))
          0
      acc + 2 * s4v * inner)
    0

private def checkSmallKCert (k : ℕ) : Bool :=
  let N := k + 1
  let r := zslLag k
  let a := zslLog16Lookup (k - 2)
  let P := zslPLookup (k - 2)
  let logOk := decide (27183 ^ a ≤ N ^ 16 * 10000 ^ a)
  let xNum := 37 * a
  let xDen := 80 * N
  let pOk := decide (100000 < P ∧ P * (64 * xDen) ^ 64 ≤ 100000 * (64 * xDen + xNum) ^ 64)
  let l5Ok :=
    if k ≤ 46 then (List.range k).all (fun u ↦ decide (0 ≤ l5Int15 k r u))
    else true
  let c0 := l5Int15 k r (k + r - 1)
  let gapOk :=
    if k ≤ 17 then
      decide (15 * zslSmallErrScaled k r P < 12 * c0 * ((P ^ (k - 1) : ℕ) : ℤ))
    else
      decide
        (15 * ((N : ℤ) ^ 4) * 2 * ((k - r : ℕ) : ℤ) * ((100000 ^ r : ℕ) : ℤ) <
          c0 * ((P ^ (r - 1) : ℕ) : ℤ) * ((P - 100000 : ℕ) : ℤ))
  logOk && pOk && l5Ok && gapOk

private lemma checkSmallKCert_b0 :
    (List.range 16).all (fun i ↦ checkSmallKCert (i + 2)) = true := by decide
private lemma checkSmallKCert_b1 :
    (List.range 16).all (fun i ↦ checkSmallKCert (i + 18)) = true := by decide
private lemma checkSmallKCert_b2 :
    (List.range 16).all (fun i ↦ checkSmallKCert (i + 34)) = true := by decide
private lemma checkSmallKCert_b3 :
    (List.range 16).all (fun i ↦ checkSmallKCert (i + 50)) = true := by decide
private lemma checkSmallKCert_b4 :
    (List.range 16).all (fun i ↦ checkSmallKCert (i + 66)) = true := by decide
private lemma checkSmallKCert_b5 :
    (List.range 16).all (fun i ↦ checkSmallKCert (i + 82)) = true := by decide
private lemma checkSmallKCert_b6 :
    (List.range 16).all (fun i ↦ checkSmallKCert (i + 98)) = true := by decide
private lemma checkSmallKCert_b7 :
    (List.range 16).all (fun i ↦ checkSmallKCert (i + 114)) = true := by decide
private lemma checkSmallKCert_b8 :
    (List.range 16).all (fun i ↦ checkSmallKCert (i + 130)) = true := by decide
private lemma checkSmallKCert_b9 :
    (List.range 16).all (fun i ↦ checkSmallKCert (i + 146)) = true := by decide
private lemma checkSmallKCert_b10 :
    (List.range 16).all (fun i ↦ checkSmallKCert (i + 162)) = true := by decide
private lemma checkSmallKCert_b11 :
    (List.range 16).all (fun i ↦ checkSmallKCert (i + 178)) = true := by decide
private lemma checkSmallKCert_b12 :
    (List.range 16).all (fun i ↦ checkSmallKCert (i + 194)) = true := by decide
private lemma checkSmallKCert_b13 :
    (List.range 5).all (fun i ↦ checkSmallKCert (i + 210)) = true := by decide

private lemma checkSmallKCert_of_le {k : ℕ} (hk2 : 2 ≤ k) (hk214 : k ≤ 214) :
    checkSmallKCert k = true := by
  by_cases h0 : k < 18
  · simpa [show k - 2 + 2 = k by omega] using (List.all_eq_true.mp checkSmallKCert_b0) (k - 2) (List.mem_range.mpr (by omega))
  · 
    by_cases h1 : k < 34
    · simpa [show k - 18 + 18 = k by omega] using (List.all_eq_true.mp checkSmallKCert_b1) (k - 18) (List.mem_range.mpr (by omega))
    · 
      by_cases h2 : k < 50
      · simpa [show k - 34 + 34 = k by omega] using (List.all_eq_true.mp checkSmallKCert_b2) (k - 34) (List.mem_range.mpr (by omega))
      · 
        by_cases h3 : k < 66
        · simpa [show k - 50 + 50 = k by omega] using (List.all_eq_true.mp checkSmallKCert_b3) (k - 50) (List.mem_range.mpr (by omega))
        · 
          by_cases h4 : k < 82
          · simpa [show k - 66 + 66 = k by omega] using (List.all_eq_true.mp checkSmallKCert_b4) (k - 66) (List.mem_range.mpr (by omega))
          · 
            by_cases h5 : k < 98
            · simpa [show k - 82 + 82 = k by omega] using (List.all_eq_true.mp checkSmallKCert_b5) (k - 82) (List.mem_range.mpr (by omega))
            · 
              by_cases h6 : k < 114
              · simpa [show k - 98 + 98 = k by omega] using (List.all_eq_true.mp checkSmallKCert_b6) (k - 98) (List.mem_range.mpr (by omega))
              · 
                by_cases h7 : k < 130
                · simpa [show k - 114 + 114 = k by omega] using (List.all_eq_true.mp checkSmallKCert_b7) (k - 114) (List.mem_range.mpr (by omega))
                · 
                  by_cases h8 : k < 146
                  · simpa [show k - 130 + 130 = k by omega] using (List.all_eq_true.mp checkSmallKCert_b8) (k - 130) (List.mem_range.mpr (by omega))
                  · 
                    by_cases h9 : k < 162
                    · simpa [show k - 146 + 146 = k by omega] using (List.all_eq_true.mp checkSmallKCert_b9) (k - 146) (List.mem_range.mpr (by omega))
                    · 
                      by_cases h10 : k < 178
                      · simpa [show k - 162 + 162 = k by omega] using (List.all_eq_true.mp checkSmallKCert_b10) (k - 162) (List.mem_range.mpr (by omega))
                      · 
                        by_cases h11 : k < 194
                        · simpa [show k - 178 + 178 = k by omega] using (List.all_eq_true.mp checkSmallKCert_b11) (k - 178) (List.mem_range.mpr (by omega))
                        · 
                          by_cases h12 : k < 210
                          · simpa [show k - 194 + 194 = k by omega] using (List.all_eq_true.mp checkSmallKCert_b12) (k - 194) (List.mem_range.mpr (by omega))
                          · simpa [show k - 210 + 210 = k by omega] using (List.all_eq_true.mp checkSmallKCert_b13) (k - 210) (List.mem_range.mpr (by omega))

private lemma foldl_add_eq_sum {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ (m : ℕ) (init : α),
      (List.range m).foldl (fun acc i ↦ acc + f i) init = init + ∑ i ∈ Finset.range m, f i := by
  intro m
  induction m with
  | zero => intro init; simp
  | succ m ih =>
      intro init
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.sum_range_succ, add_assoc]

/-- **Headline Theorem 4a (All-`k ≥ 1` Universal Shifted Lacunary Lonely Runner Theorem at
`c = 37 / 5 = 7.4 < 2.723 e < 3 e`)**:
for every `k ≥ 1`, every tuple of positive real speeds `v : Fin k → ℝ` satisfying
`(k + 1)^{(37 / 5) / (k + 1)} * v_i ≤ v_{i + 1}`, and every tuple of real starting shifts
`s : Fin k → ℝ`, there exists `t > 0` such that
`∀ i : Fin k, 1 / (k + 1) ≤ distInt (v i * t + s i)`, strictly beating Rosenfeld's unshifted
`3 e ≈ 8.1548` (`arXiv:2509.14111v2`, Corollary 10) for every `k ≥ 1` and extending to arbitrary
real starting positions. -/
theorem shifted_lacunary_lrc_all_k {k : ℕ} (hk : 1 ≤ k) {v s : Fin k → ℝ}
    (hv_pos : ∀ i : Fin k, 0 < v i)
    (hv_lac : ∀ (i : ℕ) (hi : i + 1 < k),
      (((k : ℝ) + 1) ^ ((37 / 5 : ℝ) / ((k : ℝ) + 1))) * v ⟨i, by omega⟩ ≤ v ⟨i + 1, hi⟩) :
    ∃ t : ℝ, 0 < t ∧ ∀ i : Fin k, (1 / ((k : ℝ) + 1)) ≤ distInt (v i * t + s i) := by
  rcases eq_or_lt_of_le hk with rfl | hk2_lt
  · let i0 : Fin 1 := ⟨0, by omega⟩
    have hv0 : 0 < v i0 := hv_pos i0
    set mℤ : ℤ := ⌈v i0 + s i0⌉
    set t : ℝ := ((mℤ : ℝ) + 1 / 2 - s i0) / v i0
    have hvt : v i0 * t + s i0 = (mℤ : ℝ) + 1 / 2 := by
      dsimp [t]
      rw [mul_div_cancel₀ _ (ne_of_gt hv0)]
      ring
    have ht_pos : 0 < t := by
      have hm_ge : v i0 + s i0 ≤ (mℤ : ℝ) := Int.le_ceil _
      have hvt_gt : v i0 < v i0 * t := by linarith
      nlinarith
    refine ⟨t, ht_pos, fun i ↦ ?_⟩
    have hi_eq : i = i0 := Fin.ext (by omega)
    rw [hi_eq, hvt]
    have hdist := distInt_ge_of_mem_Icc_int (m := mℤ) (δ := 1 / 2)
      (u := (mℤ : ℝ) + 1 / 2) (by linarith) (by linarith)
    norm_num
    exact hdist
  · have hk2 : 2 ≤ k := hk2_lt
    set N : ℝ := (k : ℝ) + 1
    have hN_pos : 0 < N := by dsimp [N]; positivity
    set δ : ℝ := 1 / N
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have h2δ_lt1 : 2 * δ < 1 := by
      dsimp [δ, N]
      rw [mul_one_div, div_lt_one hN_pos]
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    set q : ℝ := N ^ ((37 / 5 : ℝ) / N)
    have hN_gt1 : 1 < N := by
      dsimp [N]
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    have hlogN_pos : 0 < Real.log N := Real.log_pos hN_gt1
    have hq_exp : q = Real.exp ((37 / 5 : ℝ) * Real.log N / N) := by
      dsimp [q]
      rw [Real.rpow_def_of_pos hN_pos]
      congr 1; ring
    have hq_gt1 : 1 < q := by
      rw [hq_exp]
      exact Real.one_lt_exp_iff.mpr (by positivity)
    by_cases hk_small : k ≤ 214
    · have hcert_true : checkSmallKCert k = true := checkSmallKCert_of_le hk2 hk_small
      unfold checkSmallKCert at hcert_true
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert_true
      rcases hcert_true with ⟨⟨⟨hlog_nat, ⟨hP_gt, hP_pow64⟩⟩, hl5_bool⟩, hgap_bool⟩
      set r : ℕ := zslLag k
      have hr1 : 1 ≤ r := by
        dsimp only [r, zslLag]
        split_ifs <;> omega
      have hrk : r ≤ k := by
        dsimp only [r, zslLag]
        split_ifs <;> omega
      set a : ℕ := zslLog16Lookup (k - 2)
      set P : ℕ := zslPLookup (k - 2)
      have hlogN_ge : (a : ℝ) / 16 ≤ Real.log N := by
        have hnat_r : (27183 : ℝ) ^ a ≤ N ^ 16 * (10000 : ℝ) ^ a := by
          have : ((27183 ^ a : ℕ) : ℝ) ≤ (((k + 1) ^ 16 * 10000 ^ a : ℕ) : ℝ) := by
            exact_mod_cast hlog_nat
          dsimp [N]; push_cast at this ⊢; linarith
        have hexp_a : (Real.exp 1) ^ a ≤ (27183 / 10000 : ℝ) ^ a :=
          pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) exp_one_le_27183 a
        have hdiv_pow : (27183 / 10000 : ℝ) ^ a ≤ N ^ 16 := by
          rw [div_pow, div_le_iff₀ (by positivity)]
          exact hnat_r
        have hexp_le : Real.exp (a : ℝ) ≤ N ^ 16 := by
          rw [← Real.exp_nat_mul, mul_one] at hexp_a
          exact le_trans hexp_a hdiv_pow
        have hlog_le := Real.log_le_log (Real.exp_pos _) hexp_le
        rw [Real.log_exp, Real.log_pow] at hlog_le
        push_cast at hlog_le
        linarith
      clear hlog_nat
      set q0 : ℝ := (P : ℝ) / 100000
      have hq0_gt1 : 1 < q0 := by
        dsimp [q0]
        rw [one_lt_div (by norm_num)]
        exact_mod_cast hP_gt
      have hq0_le_q : q0 ≤ q := by
        set x : ℝ := (37 / 5 : ℝ) * ((a : ℝ) / 16) / N
        have hx_nn : 0 ≤ x := by dsimp [x]; positivity
        have hx_le : x ≤ (37 / 5 : ℝ) * Real.log N / N := by
          dsimp [x]
          exact (div_le_div_iff_of_pos_right hN_pos).mpr
            (mul_le_mul_of_nonneg_left hlogN_ge (by norm_num))
        have hcomp := compound_pow_le_exp hx_nn 64 (by norm_num)
        have hexp_mono : Real.exp x ≤ q := by
          rw [hq_exp]
          exact Real.exp_le_exp.mpr hx_le
        refine le_trans ?_ (le_trans hcomp hexp_mono)
        dsimp [q0, x]
        have hP_r : (P : ℝ) * ((64 * (80 * ((k : ℝ) + 1))) ^ 64) ≤
            100000 * ((64 * (80 * ((k : ℝ) + 1)) + 37 * (a : ℝ)) ^ 64) := by
          have hcast :
              ((P * (64 * (80 * (k + 1))) ^ 64 : ℕ) : ℝ) ≤
                ((100000 * (64 * (80 * (k + 1)) + 37 * a) ^ 64 : ℕ) : ℝ) := by
            exact_mod_cast hP_pow64
          push_cast at hcast
          exact hcast
        have hbase_eq : 1 + (37 / 5 : ℝ) * ((a : ℝ) / 16) / N / 64 =
            (64 * (80 * N) + 37 * (a : ℝ)) / (64 * (80 * N)) := by
          field_simp [ne_of_gt hN_pos]
          ring
        rw [hbase_eq, div_pow, div_le_div_iff₀ (by norm_num) (by positivity)]
        dsimp only [N]
        rw [mul_comm _ (100000 : ℝ)]
        exact hP_r
      clear hP_pow64
      have hμ_nn : ∀ j < k - 0, 0 ≤ adjBinom δ r j := by
        intro j hj
        by_cases hk46 : k ≤ 46
        · simp only [hk46, ↓reduceIte, List.all_eq_true, List.mem_range,
            decide_eq_true_eq] at hl5_bool
          have hl5_j := hl5_bool j (by omega)
          have hlow := (adjBinom_sandwich_at_lrc (k := k) hr1 (j := j) (by omega)).1
          have hcast : (0 : ℝ) ≤ ((l5Int15 k r j : ℤ) : ℝ) := by exact_mod_cast hl5_j
          rw [l5Int15_cast_eq] at hcast
          have hN5_pos : (0 : ℝ) < 15 * ((k : ℝ) + 1) ^ 5 := by positivity
          exact le_trans (nonneg_of_mul_nonneg_right hcast hN5_pos) hlow
        · have hk47 : 47 ≤ k := by omega
          have hr_eq : r = (k + 3) / 5 := by
            dsimp only [r, zslLag]
            split_ifs <;> omega
          dsimp only [δ, N]
          rw [hr_eq]
          exact adjBinom_nonneg_of_nine_mul_le (k := k) (by omega) (by omega) (by omega) (by omega)
      refine exists_positive_shifted_lonely_time_of_tail_adjoint (m₀ := 0) hr1 (by simpa using hrk)
        hδ_pos h2δ_lt1 hv_pos hμ_nn ?_
      simp only [Nat.sub_zero, zero_add, Nat.cast_zero, mul_zero]
      have hlow_c0 := (adjBinom_sandwich_at_lrc (k := k) hr1 (j := k + r - 1) (le_rfl)).1
      by_cases hk17 : k ≤ 17
      · simp only [hk17, ↓reduceIte, decide_eq_true_eq] at hgap_bool
        have hgap_r :
            15 * ((zslSmallErrScaled k r P : ℤ) : ℝ) <
              12 * ((l5Int15 k r (k + r - 1) : ℤ) : ℝ) * (q0 * 100000) ^ (k - 1) := by
          have hcast :
              (15 : ℝ) * ((zslSmallErrScaled k r P : ℤ) : ℝ) <
                12 * ((l5Int15 k r (k + r - 1) : ℤ) : ℝ) * (((P ^ (k - 1) : ℕ) : ℤ) : ℝ) := by
            exact_mod_cast hgap_bool
          have hP_eq : q0 * 100000 = (P : ℝ) := by dsimp [q0]; ring
          rw [hP_eq]
          push_cast at hcast
          exact hcast
        have herr_eval :
            ((zslSmallErrScaled k r P : ℤ) : ℝ) =
              12 * N ^ 4 * ((P : ℝ) ^ (k - 1)) *
                ∑ n ∈ Finset.Ico r k,
                  2 * adjUpper4 δ r (k - 1 - n) *
                    ∑ j ∈ Finset.range (n - r + 1), (1 / q0) ^ (n - j) := by
          unfold zslSmallErrScaled
          rw [foldl_add_eq_sum, zero_add]
          have hbij :
              (∑ idx ∈ Finset.range (k - r),
                ((2 * s4Int12 k r (k - 1 - (r + idx)) *
                  (List.range (r + idx - r + 1)).foldl
                    (fun acc2 j ↦ acc2 + ((100000 ^ (r + idx - j) * P ^ (k - 1 - (r + idx - j)) : ℕ) : ℤ))
                    0 : ℤ) : ℝ)) =
              ∑ n ∈ Finset.Ico r k,
                2 * (12 * N ^ 4 * adjUpper4 δ r (k - 1 - n)) *
                  ((P : ℝ) ^ (k - 1) * ∑ j ∈ Finset.range (n - r + 1), (1 / q0) ^ (n - j)) := by
            refine Finset.sum_bij (fun idx _ ↦ r + idx) ?_ ?_ ?_ ?_
            · intro idx hidx; rw [Finset.mem_range] at hidx; rw [Finset.mem_Ico]; omega
            · intro a _ b _ h; omega
            · intro n hn; rw [Finset.mem_Ico] at hn
              exact ⟨n - r, Finset.mem_range.mpr (by omega), by omega⟩
            · intro idx hidx
              rw [Finset.mem_range] at hidx
              set n := r + idx
              rw [foldl_add_eq_sum, zero_add]
              push_cast
              rw [s4Int12_cast_eq]
              dsimp [N, δ]
              congr 1
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [Finset.mem_range] at hj
              set d := n - j
              have hd_le : d ≤ k - 1 := by omega
              have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by linarith [hP_gt] : 0 < P)
              have h1q0 : (1 / q0) ^ d = (100000 : ℝ) ^ d / (P : ℝ) ^ d := by
                dsimp [q0]; rw [one_div_div, div_pow]
              rw [h1q0]
              have hpow_split : (P : ℝ) ^ (k - 1) = (P : ℝ) ^ d * (P : ℝ) ^ (k - 1 - d) := by
                rw [← pow_add, Nat.add_sub_of_le hd_le]
              rw [hpow_split]
              field_simp [ne_of_gt hP_pos]
          rw [Int.cast_sum, hbij]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ by ring
        have hsum_le :
            2 * δ * (∑ n ∈ Finset.Ico r k,
              adjBinom δ r (k - 1 - n) *
                (∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n)) ≤
            δ * ∑ n ∈ Finset.Ico r k,
              2 * adjUpper4 δ r (k - 1 - n) *
                ∑ j ∈ Finset.range (n - r + 1), (1 / q0) ^ (n - j) := by
          have h1 :
              ∑ n ∈ Finset.Ico r k,
                adjBinom δ r (k - 1 - n) *
                  (∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n) ≤
              ∑ n ∈ Finset.Ico r k,
                adjUpper4 δ r (k - 1 - n) *
                  ∑ j ∈ Finset.range (n - r + 1), (1 / q0) ^ (n - j) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hnk : n < k := (Finset.mem_Ico.mp hn).2
            have hub4 := (adjBinom_sandwich_at_lrc (k := k) hr1 (j := k - 1 - n) (by omega)).2.1
            have hμ_pos := hμ_nn (k - 1 - n) (by omega)
            have hrat_le :
                ∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n ≤
                ∑ j ∈ Finset.range (n - r + 1), (1 / q0) ^ (n - j) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjk : j < k := by rw [Finset.mem_range] at hj; omega
              rw [speedRatioAt_eq v hjk hnk]
              have hstep := lacunary_ratio_step_le hq_gt1 hv_pos hv_lac
                (j := j) (n := n) (by rw [Finset.mem_range] at hj; omega) hnk
              have hinv_le : 1 / q ≤ 1 / q0 :=
                one_div_le_one_div_of_le (by linarith) hq0_le_q
              exact le_trans hstep (pow_le_pow_left₀ (by positivity) hinv_le _)
            have hrat_nn : 0 ≤ ∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n := by
              refine Finset.sum_nonneg fun j hj ↦ ?_
              have hjk : j < k := by rw [Finset.mem_range] at hj; omega
              rw [speedRatioAt_eq v hjk hnk]
              exact div_nonneg (le_of_lt (hv_pos _)) (le_of_lt (hv_pos _))
            exact mul_le_mul hub4 hrat_le hrat_nn (le_trans hμ_pos hub4)
          have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * δ)
          have hrew : δ * ∑ n ∈ Finset.Ico r k,
              2 * adjUpper4 δ r (k - 1 - n) *
                ∑ j ∈ Finset.range (n - r + 1), (1 / q0) ^ (n - j) =
              2 * δ * ∑ n ∈ Finset.Ico r k,
                adjUpper4 δ r (k - 1 - n) *
                  ∑ j ∈ Finset.range (n - r + 1), (1 / q0) ^ (n - j) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun n _ ↦ by ring
          linarith
        have hP_pos : (0 : ℝ) < (P : ℝ) ^ (k - 1) :=
          pow_pos (by exact_mod_cast (by linarith [hP_gt] : 0 < P)) _
        have hP_eq : q0 * 100000 = (P : ℝ) := by dsimp [q0]; ring
        rw [hP_eq, herr_eval, l5Int15_cast_eq] at hgap_r
        dsimp [N, δ] at hgap_r hsum_le hlow_c0 ⊢
        have hscale_pos : (0 : ℝ) < 15 * (12 * ((k : ℝ) + 1) ^ 5 * (P : ℝ) ^ (k - 1)) := by
          positivity
        have hlt_core :
            (1 / ((k : ℝ) + 1)) * (∑ n ∈ Finset.Ico r k,
              2 * adjUpper4 (1 / ((k : ℝ) + 1)) r (k - 1 - n) *
                ∑ j ∈ Finset.range (n - r + 1), (1 / q0) ^ (n - j)) <
            adjLower5 (1 / ((k : ℝ) + 1)) r (k + r - 1) := by
          have hmul_lhs :
              15 * (12 * ((k : ℝ) + 1) ^ 5 * (P : ℝ) ^ (k - 1)) *
                ((1 / ((k : ℝ) + 1)) * (∑ n ∈ Finset.Ico r k,
                  2 * adjUpper4 (1 / ((k : ℝ) + 1)) r (k - 1 - n) *
                    ∑ j ∈ Finset.range (n - r + 1), (1 / q0) ^ (n - j))) =
              15 * (12 * ((k : ℝ) + 1) ^ 4 * (P : ℝ) ^ (k - 1) *
                ∑ n ∈ Finset.Ico r k,
                  2 * adjUpper4 (1 / ((k : ℝ) + 1)) r (k - 1 - n) *
                    ∑ j ∈ Finset.range (n - r + 1), (1 / q0) ^ (n - j)) := by
            field_simp [ne_of_gt hN_pos]
          have hmul_rhs :
              15 * (12 * ((k : ℝ) + 1) ^ 5 * (P : ℝ) ^ (k - 1)) *
                adjLower5 (1 / ((k : ℝ) + 1)) r (k + r - 1) =
              12 * (15 * ((k : ℝ) + 1) ^ 5 * adjLower5 (1 / ((k : ℝ) + 1)) r (k + r - 1)) *
                (P : ℝ) ^ (k - 1) := by ring
          nlinarith
        linarith
      · simp only [hk17, ↓reduceIte, decide_eq_true_eq] at hgap_bool
        have hgap_r :
            15 * N ^ 4 * 2 * ((k - r : ℕ) : ℝ) * (100000 : ℝ) ^ r <
              ((l5Int15 k r (k + r - 1) : ℤ) : ℝ) * (P : ℝ) ^ (r - 1) * ((P : ℝ) - 100000) := by
          have hcast :
              (15 : ℝ) * (((k + 1 : ℕ) : ℤ) : ℝ) ^ 4 * 2 * (((k - r : ℕ) : ℤ) : ℝ) *
                  (((100000 ^ r : ℕ) : ℤ) : ℝ) <
                ((l5Int15 k r (k + r - 1) : ℤ) : ℝ) * (((P ^ (r - 1) : ℕ) : ℤ) : ℝ) *
                  (((P - 100000 : ℕ) : ℤ) : ℝ) := by
            exact_mod_cast hgap_bool
          have hP_sub : (((P - 100000 : ℕ) : ℤ) : ℝ) = (P : ℝ) - 100000 := by
            push_cast [Nat.cast_sub (le_of_lt hP_gt)]
            norm_num
          rw [hP_sub] at hcast
          dsimp [N]
          push_cast at hcast ⊢
          linarith
        rw [l5Int15_cast_eq] at hgap_r
        have hq_denom : (P : ℝ) ^ (r - 1) * ((P : ℝ) - 100000) / (100000 : ℝ) ^ r ≤
            q ^ (r - 1) * (q - 1) := by
          have h1 : (P : ℝ) ^ (r - 1) * ((P : ℝ) - 100000) / (100000 : ℝ) ^ r =
              q0 ^ (r - 1) * (q0 - 1) := by
            dsimp [q0]
            have hr_eq : r = (r - 1) + 1 := by omega
            have h10_pow : (100000 : ℝ) ^ r = (100000 : ℝ) ^ (r - 1) * 100000 := by
              conv_lhs => rw [hr_eq, pow_succ]
            rw [h10_pow, div_pow]
            field_simp
          rw [h1]
          exact mul_le_mul (pow_le_pow_left₀ (by linarith) hq0_le_q _)
            (by linarith) (by linarith) (by positivity)
        have hsum_ub :
            2 * δ * (∑ n ∈ Finset.Ico r k,
              adjBinom δ r (k - 1 - n) *
                (∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n)) ≤
            2 * ((k - r : ℕ) : ℝ) / (N * (q ^ (r - 1) * (q - 1))) := by
          have h1 :
              ∑ n ∈ Finset.Ico r k,
                adjBinom δ r (k - 1 - n) *
                  (∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n) ≤
              ∑ _n ∈ Finset.Ico r k, 1 / (q ^ (r - 1) * (q - 1)) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            rcases Finset.mem_Ico.mp hn with ⟨hrn, hnk⟩
            have hμ1 := (adjBinom_sandwich_at_lrc (k := k) hr1 (j := k - 1 - n) (by omega)).2.2
            have hrat := lacunary_ratio_sum_le hr1 hrn hnk hq_gt1 hv_pos hv_lac
            have hrat_nn : 0 ≤ ∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n := by
              refine Finset.sum_nonneg fun j hj ↦ ?_
              have hjk : j < k := by rw [Finset.mem_range] at hj; omega
              rw [speedRatioAt_eq v hjk hnk]
              exact div_nonneg (le_of_lt (hv_pos _)) (le_of_lt (hv_pos _))
            calc
              adjBinom δ r (k - 1 - n) * (∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n)
                ≤ 1 * (1 / (q ^ (r - 1) * (q - 1))) :=
                  mul_le_mul hμ1 hrat hrat_nn zero_le_one
              _ = 1 / (q ^ (r - 1) * (q - 1)) := one_mul _
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * δ)
          dsimp [δ] at h2 ⊢
          have hqp_ne : q ^ (r - 1) * (q - 1) ≠ 0 := by
            have : 0 < q - 1 := by linarith
            positivity
          have hrew : 2 * (1 / N) * (((k - r : ℕ) : ℝ) * (1 / (q ^ (r - 1) * (q - 1)))) =
              2 * ((k - r : ℕ) : ℝ) / (N * (q ^ (r - 1) * (q - 1))) := by
            field_simp [ne_of_gt hN_pos, hqp_ne]
          linarith
        have hP_pos : 0 < (P : ℝ) ^ (r - 1) * ((P : ℝ) - 100000) := by
          have : (100000 : ℝ) < (P : ℝ) := by exact_mod_cast hP_gt
          positivity
        have hq_prod_pos : 0 < q ^ (r - 1) * (q - 1) := by
          have : 0 < q - 1 := by linarith
          positivity
        have hstep1 :
            2 * ((k - r : ℕ) : ℝ) / (N * (q ^ (r - 1) * (q - 1))) ≤
              2 * ((k - r : ℕ) : ℝ) * (100000 : ℝ) ^ r /
                (N * ((P : ℝ) ^ (r - 1) * ((P : ℝ) - 100000))) := by
          have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * ((k - r : ℕ) : ℝ))
            (mul_pos hN_pos (div_pos hP_pos (by positivity)))
            (mul_le_mul_of_nonneg_left hq_denom (le_of_lt hN_pos))
          have hrew : 2 * ((k - r : ℕ) : ℝ) /
              (N * ((P : ℝ) ^ (r - 1) * ((P : ℝ) - 100000) / (100000 : ℝ) ^ r)) =
              2 * ((k - r : ℕ) : ℝ) * (100000 : ℝ) ^ r /
                (N * ((P : ℝ) ^ (r - 1) * ((P : ℝ) - 100000))) := by
            field_simp [ne_of_gt hN_pos, ne_of_gt hP_pos]
          rwa [hrew] at hdiv
        have hstep2 :
            2 * ((k - r : ℕ) : ℝ) * (100000 : ℝ) ^ r /
              (N * ((P : ℝ) ^ (r - 1) * ((P : ℝ) - 100000))) <
            adjLower5 δ r (k + r - 1) := by
          rw [div_lt_iff₀ (mul_pos hN_pos hP_pos)]
          dsimp only [δ, N] at hgap_r ⊢
          have hfac_lhs :
              15 * ((k : ℝ) + 1) ^ 4 * (2 * ((k - r : ℕ) : ℝ) * (100000 : ℝ) ^ r) =
                15 * ((k : ℝ) + 1) ^ 4 * 2 * ((k - r : ℕ) : ℝ) * (100000 : ℝ) ^ r := by ring
          have hfac_rhs :
              15 * ((k : ℝ) + 1) ^ 4 *
                (adjLower5 (1 / ((k : ℝ) + 1)) r (k + r - 1) *
                  (((k : ℝ) + 1) * ((P : ℝ) ^ (r - 1) * ((P : ℝ) - 100000)))) =
                15 * ((k : ℝ) + 1) ^ 5 * adjLower5 (1 / ((k : ℝ) + 1)) r (k + r - 1) *
                  (P : ℝ) ^ (r - 1) * ((P : ℝ) - 100000) := by ring
          rw [← hfac_lhs, ← hfac_rhs] at hgap_r
          exact lt_of_mul_lt_mul_left hgap_r (by positivity)
        linarith
    · have hk215 : 215 ≤ k := by omega
      set r : ℕ := (k + 3) / 5
      have hr43 : 43 ≤ r := by dsimp [r]; omega
      have hr1 : 1 ≤ r := by omega
      have hrk : r ≤ k := by dsimp [r]; omega
      have hμ_nn : ∀ j < k - 0, 0 ≤ adjBinom δ r j := fun j hj ↦ by
        dsimp only [δ, N]
        exact adjBinom_nonneg_of_nine_mul_le (k := k) (by omega) (by dsimp [r]; omega)
          (by dsimp [r]; omega) (by omega)
      refine exists_positive_shifted_lonely_time_of_tail_adjoint (m₀ := 0) hr1 (by simpa using hrk)
        hδ_pos h2δ_lt1 hv_pos hμ_nn ?_
      simp only [Nat.sub_zero, zero_add, Nat.cast_zero, mul_zero]
      have hc0_ge : (421 : ℝ) / 46875 ≤ adjBinom δ r (k + r - 1) :=
        le_trans (adjLower5_ge_421_over_46875 (by omega))
          (adjBinom_sandwich_at_lrc (k := k) hr1 (j := k + r - 1) le_rfl).1
      have hN216 : (216 : ℝ) ≤ N := by
        dsimp [N]
        have : (215 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk215
        linarith
      have hlogN_ge5 : (5 : ℝ) ≤ Real.log N := by
        have hexp5 : Real.exp 5 ≤ 216 := by
          have h1 : Real.exp 5 = (Real.exp 1) ^ (5 : ℕ) := by
            rw [← Real.exp_nat_mul]; norm_num
          rw [h1]
          calc
            (Real.exp 1) ^ (5 : ℕ) ≤ (27183 / 10000 : ℝ) ^ (5 : ℕ) :=
              pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) exp_one_le_27183 5
            _ ≤ 216 := by norm_num
        have hlog := Real.log_le_log (Real.exp_pos 5) (le_trans hexp5 hN216)
        rwa [Real.log_exp] at hlog
      have hqr1_ge : 6 * N ≤ q ^ (r - 1) := by
        rw [hq_exp, ← Real.exp_nat_mul]
        have hexp_ge : (4 / 3 : ℝ) * Real.log N ≤
            ((r - 1 : ℕ) : ℝ) * ((37 / 5 : ℝ) * Real.log N / N) := by
          have hr_sub : 5 * ((r - 1 : ℕ) : ℝ) ≥ N - 7 := by
            have hnat : 5 * (r - 1) + 6 ≥ k := by dsimp [r]; omega
            have hr_c : 5 * ((r - 1 : ℕ) : ℝ) + 6 ≥ (k : ℝ) := by exact_mod_cast hnat
            dsimp [N]; linarith
          have hfrac : (4 / 3 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) * (37 / 5 : ℝ) / N := by
            rw [le_div_iff₀ hN_pos]
            linarith
          have hm := mul_le_mul_of_nonneg_right hfrac (le_of_lt hlogN_pos)
          calc
            (4 / 3 : ℝ) * Real.log N ≤ (((r - 1 : ℕ) : ℝ) * (37 / 5 : ℝ) / N) * Real.log N := hm
            _ = ((r - 1 : ℕ) : ℝ) * ((37 / 5 : ℝ) * Real.log N / N) := by ring
        have hlog6 : Real.log 6 ≤ (1 / 3 : ℝ) * Real.log N := by
          have h63 : (6 : ℝ) ^ (3 : ℕ) ≤ N := by norm_num; exact hN216
          have hl := Real.log_le_log (by norm_num) h63
          rw [Real.log_pow] at hl
          push_cast at hl
          linarith
        have h6N_eq : 6 * N = Real.exp (Real.log 6 + Real.log N) := by
          rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hN_pos]
        rw [h6N_eq]
        exact Real.exp_le_exp.mpr (by linarith)
      have hqm1_ge : (37 : ℝ) / N ≤ q - 1 := by
        rw [hq_exp]
        have h1 : 1 + (37 / 5 : ℝ) * Real.log N / N ≤ Real.exp ((37 / 5 : ℝ) * Real.log N / N) := by
          linarith [Real.add_one_le_exp ((37 / 5 : ℝ) * Real.log N / N)]
        have h2 : (37 : ℝ) / N ≤ (37 / 5 : ℝ) * Real.log N / N :=
          (div_le_div_iff_of_pos_right hN_pos).mpr (by linarith)
        linarith
      have hprod_ge : (222 : ℝ) ≤ q ^ (r - 1) * (q - 1) := by
        have hmul := mul_le_mul hqr1_ge hqm1_ge (by positivity) (by positivity)
        have hsimp : (6 * N) * (37 / N) = 222 := by field_simp [ne_of_gt hN_pos]; ring
        rwa [hsimp] at hmul
      have hsum_ub :
          2 * δ * (∑ n ∈ Finset.Ico r k,
            adjBinom δ r (k - 1 - n) *
              (∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n)) ≤
          2 * ((k - r : ℕ) : ℝ) / (N * 222) := by
        have h1 :
            ∑ n ∈ Finset.Ico r k,
              adjBinom δ r (k - 1 - n) *
                (∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n) ≤
            ∑ _n ∈ Finset.Ico r k, (1 : ℝ) / 222 := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rcases Finset.mem_Ico.mp hn with ⟨hrn, hnk⟩
          have hμ1 := (adjBinom_sandwich_at_lrc (k := k) hr1 (j := k - 1 - n) (by omega)).2.2
          have hrat := le_trans (lacunary_ratio_sum_le hr1 hrn hnk hq_gt1 hv_pos hv_lac)
            (one_div_le_one_div_of_le (by norm_num) hprod_ge)
          have hrat_nn : 0 ≤ ∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n := by
            refine Finset.sum_nonneg fun j hj ↦ ?_
            have hjk : j < k := by rw [Finset.mem_range] at hj; omega
            rw [speedRatioAt_eq v hjk hnk]
            exact div_nonneg (le_of_lt (hv_pos _)) (le_of_lt (hv_pos _))
          calc
            adjBinom δ r (k - 1 - n) * (∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n)
              ≤ 1 * (1 / 222) := mul_le_mul hμ1 hrat hrat_nn zero_le_one
            _ = 1 / 222 := one_mul _
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * δ)
        dsimp [δ] at h2 ⊢
        have hrew : 2 * (1 / N) * (((k - r : ℕ) : ℝ) * (1 / 222)) =
            2 * ((k - r : ℕ) : ℝ) / (N * 222) := by
          field_simp [ne_of_gt hN_pos]
        linarith
      have hkr_le : ((k - r : ℕ) : ℝ) ≤ (5 / 6 : ℝ) * N := by
        have hnat : 6 * (k - r) ≤ 5 * (k + 1) := by dsimp [r]; omega
        have hr_c : 6 * ((k - r : ℕ) : ℝ) ≤ 5 * ((k : ℝ) + 1) := by
          have : ((6 * (k - r) : ℕ) : ℝ) ≤ ((5 * (k + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at this; linarith
        dsimp [N]; linarith
      have herr_lt : 2 * ((k - r : ℕ) : ℝ) / (N * 222) < 421 / 46875 := by
        have hle : 2 * ((k - r : ℕ) : ℝ) / (N * 222) ≤ (5 : ℝ) / 666 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        exact lt_of_le_of_lt hle (by norm_num)
      linarith

/-! ### Part IV-B: Sub-`2 e` Degree-`5` Algebraic Threshold (`c > 19 / 4 = 4.75`) and Shifted Tail-Lacunary LRC (`m₀ ≤ (k + 1) / 7`, `c > 5`) -/

/-- Exact degree-`5` delay-differential polynomial
`P_5(τ) = -1 + 2(1 - τ)² - (4/3)(1 - 2τ)³ + (2/3)(1 - 3τ)⁴ - (4/15)(1 - 4τ)⁵`,
whose unique root `τ_* = 1 / c_* ∈ (1 / 5, 4 / 19)` determines the critical constant
`c_* ≈ 4.748496 ≈ 1.746874 e < 2 e`. -/
noncomputable def delayPoly5 (τ : ℝ) : ℝ :=
  -1 + 2 * (1 - τ) ^ 2 - (4 / 3 : ℝ) * (1 - 2 * τ) ^ 3 +
    (2 / 3 : ℝ) * (1 - 3 * τ) ^ 4 - (4 / 15 : ℝ) * (1 - 4 * τ) ^ 5

lemma delayPoly5_four_nineteenths : delayPoly5 (4 / 19 : ℝ) = 721 / 12380495 := by
  unfold delayPoly5
  norm_num

private lemma delayPoly5_lipschitz {t₁ t₂ : ℝ}
    (h10 : 0 ≤ t₁) (h11 : t₁ ≤ 1) (h20 : 0 ≤ t₂) (h21 : t₂ ≤ 1) :
    |delayPoly5 t₁ - delayPoly5 t₂| ≤ 4000 * |t₁ - t₂| := by
  set Q : ℝ :=
    4096 * t₁ ^ 4 + 4096 * t₁ ^ 3 * t₂ - 4310 * t₁ ^ 3 + 4096 * t₁ ^ 2 * t₂ ^ 2 -
      4310 * t₁ ^ 2 * t₂ + 1640 * t₁ ^ 2 + 4096 * t₁ * t₂ ^ 3 - 4310 * t₁ * t₂ ^ 2 +
      1640 * t₁ * t₂ - 310 * t₁ + 4096 * t₂ ^ 4 - 4310 * t₂ ^ 3 + 1640 * t₂ ^ 2 - 310 * t₂ + 20
  have hfac : delayPoly5 t₁ - delayPoly5 t₂ = (t₁ - t₂) * (Q / 15) := by
    dsimp [Q]; unfold delayPoly5; ring
  have hpow_le : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → ∀ n : ℕ, 0 ≤ x ^ n ∧ x ^ n ≤ 1 := by
    intro x hx0 hx1 n
    refine ⟨pow_nonneg hx0 n, ?_⟩
    calc
      x ^ n ≤ (1 : ℝ) ^ n := pow_le_pow_left₀ hx0 hx1 n
      _ = 1 := one_pow n
  have h1_2 := hpow_le h10 h11 2
  have h1_3 := hpow_le h10 h11 3
  have h1_4 := hpow_le h10 h11 4
  have h2_2 := hpow_le h20 h21 2
  have h2_3 := hpow_le h20 h21 3
  have h2_4 := hpow_le h20 h21 4
  have hQ_abs : |Q / 15| ≤ 4000 := by
    rw [abs_le]
    have hm1 : 0 ≤ t₁ ^ 3 * t₂ ∧ t₁ ^ 3 * t₂ ≤ 1 := ⟨by positivity, by nlinarith⟩
    have hm2 : 0 ≤ t₁ ^ 2 * t₂ ^ 2 ∧ t₁ ^ 2 * t₂ ^ 2 ≤ 1 := ⟨by positivity, by nlinarith⟩
    have hm3 : 0 ≤ t₁ ^ 2 * t₂ ∧ t₁ ^ 2 * t₂ ≤ 1 := ⟨by positivity, by nlinarith⟩
    have hm4 : 0 ≤ t₁ * t₂ ^ 3 ∧ t₁ * t₂ ^ 3 ≤ 1 := ⟨by positivity, by nlinarith⟩
    have hm5 : 0 ≤ t₁ * t₂ ^ 2 ∧ t₁ * t₂ ^ 2 ≤ 1 := ⟨by positivity, by nlinarith⟩
    have hm6 : 0 ≤ t₁ * t₂ ∧ t₁ * t₂ ≤ 1 := ⟨by positivity, by nlinarith⟩
    dsimp [Q]
    constructor <;> linarith
  rw [hfac, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hQ_abs (abs_nonneg _)

private lemma adjLower5_ge_delayPoly5_sub {k r : ℕ}
    (hr4 : 4 ≤ r) (h9 : 9 * r ≤ 2 * (k + 1)) (h5 : k + 1 ≤ 5 * r) :
    delayPoly5 ((r : ℝ) / ((k : ℝ) + 1)) - 1000 / ((k : ℝ) + 1) ≤
      adjLower5 (1 / ((k : ℝ) + 1)) r (k + r - 1) := by
  set N : ℝ := (k : ℝ) + 1
  have hN_pos : 0 < N := by dsimp [N]; positivity
  set j : ℕ := k + r - 1
  have h1 : 1 * r ≤ j := by dsimp [j]; omega
  have h2 : 2 * r ≤ j := by dsimp [j]; omega
  have h3 : 3 * r ≤ j := by dsimp [j]; omega
  have h4 : 4 * r ≤ j := by dsimp [j]; omega
  have h5j : 5 * r ≤ j := by dsimp [j]; omega
  have hcast_sub : ∀ m : ℕ, m * (r - 1) ≤ j →
      ((j - m * (r - 1) : ℕ) : ℝ) = (j : ℝ) - (m : ℝ) * ((r : ℝ) - 1) := by
    intro m hm
    rw [Nat.cast_sub hm]
    push_cast [Nat.cast_sub (by omega : 1 ≤ r)]
    ring
  have hj_cast : (j : ℝ) = N + (r : ℝ) - 2 := by
    dsimp [j, N]
    rw [Nat.cast_sub (by omega : 1 ≤ k + r)]
    push_cast; ring
  have hl5_eq :
      15 * N ^ 5 * adjLower5 (1 / N) r j =
        ((l5Int15 k r j : ℤ) : ℝ) := (l5Int15_cast_eq k r j).symm
  have hexpand :
      ((l5Int15 k r j : ℤ) : ℝ) - 15 * N ^ 5 * delayPoly5 ((r : ℝ) / N) =
        170 * N ^ 3 * (r : ℝ) - 10 * N ^ 3 - 1380 * N ^ 2 * (r : ℝ) ^ 2 +
          260 * N ^ 2 * (r : ℝ) + 4580 * N * (r : ℝ) ^ 3 - 1050 * N * (r : ℝ) ^ 2 -
          100 * N * (r : ℝ) + 24 * N - 5120 * (r : ℝ) ^ 4 + 1280 * (r : ℝ) ^ 3 +
          320 * (r : ℝ) ^ 2 - 96 * (r : ℝ) := by
    unfold l5Int15 delayPoly5
    simp only [h1, h2, h3, h4, h5j, ↓reduceIte]
    push_cast [fallFacInt]
    rw [hcast_sub 1 (by omega), hcast_sub 2 (by omega), hcast_sub 3 (by omega),
      hcast_sub 4 (by omega), hcast_sub 5 (by omega), hj_cast]
    push_cast
    change (15 * N ^ 5 +
      -30 * (N + (r : ℝ) - 2 - 1 * ((r : ℝ) - 1)) * N ^ 4 +
      30 * ((N + (r : ℝ) - 2 - 2 * ((r : ℝ) - 1)) *
        (N + (r : ℝ) - 2 - 2 * ((r : ℝ) - 1) - 1)) * N ^ 3 +
      -20 * ((N + (r : ℝ) - 2 - 3 * ((r : ℝ) - 1)) *
        (N + (r : ℝ) - 2 - 3 * ((r : ℝ) - 1) - 1) *
        (N + (r : ℝ) - 2 - 3 * ((r : ℝ) - 1) - 2)) * N ^ 2 +
      10 * ((N + (r : ℝ) - 2 - 4 * ((r : ℝ) - 1)) *
        (N + (r : ℝ) - 2 - 4 * ((r : ℝ) - 1) - 1) *
        (N + (r : ℝ) - 2 - 4 * ((r : ℝ) - 1) - 2) *
        (N + (r : ℝ) - 2 - 4 * ((r : ℝ) - 1) - 3)) * N +
      -4 * ((N + (r : ℝ) - 2 - 5 * ((r : ℝ) - 1)) *
        (N + (r : ℝ) - 2 - 5 * ((r : ℝ) - 1) - 1) *
        (N + (r : ℝ) - 2 - 5 * ((r : ℝ) - 1) - 2) *
        (N + (r : ℝ) - 2 - 5 * ((r : ℝ) - 1) - 3) *
        (N + (r : ℝ) - 2 - 5 * ((r : ℝ) - 1) - 4))) -
      15 * N ^ 5 * (-1 + 2 * (1 - (r : ℝ) / N) ^ 2 - (4 / 3 : ℝ) * (1 - 2 * ((r : ℝ) / N)) ^ 3 +
        (2 / 3 : ℝ) * (1 - 3 * ((r : ℝ) / N)) ^ 4 - (4 / 15 : ℝ) * (1 - 4 * ((r : ℝ) / N)) ^ 5) = _
    field_simp [ne_of_gt hN_pos]
    ring
  have hr_le_N : (r : ℝ) ≤ N := by
    have : r ≤ k + 1 := by omega
    dsimp only [N]
    exact_mod_cast this
  have hN_ge1 : (1 : ℝ) ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hN3_le : N ^ 3 ≤ N ^ 4 := by nlinarith [show 0 ≤ N ^ 3 by positivity]
  have hN2r2 : N ^ 2 * (r : ℝ) ^ 2 ≤ N ^ 4 := by
    have hr2 : (r : ℝ) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hr_nn hr_le_N 2
    nlinarith [show 0 ≤ N ^ 2 by positivity]
  have hNr2 : N * (r : ℝ) ^ 2 ≤ N ^ 4 := by
    have hr2 : (r : ℝ) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ hr_nn hr_le_N 2
    nlinarith [show 0 ≤ N ^ 2 by positivity]
  have hNr : N * (r : ℝ) ≤ N ^ 4 := by
    have : N * (r : ℝ) ≤ N ^ 2 := by nlinarith
    have : N ^ 2 ≤ N ^ 3 := by nlinarith
    linarith
  have hr4_le : (r : ℝ) ^ 4 ≤ N ^ 4 := pow_le_pow_left₀ hr_nn hr_le_N 4
  have hr1_le : (r : ℝ) ≤ N ^ 4 := le_trans hr_le_N (by nlinarith [show 1 ≤ N ^ 2 by nlinarith])
  have hnonneg_pos : 0 ≤ 170 * N ^ 3 * (r : ℝ) + 260 * N ^ 2 * (r : ℝ) + 4580 * N * (r : ℝ) ^ 3 +
      24 * N + 1280 * (r : ℝ) ^ 3 + 320 * (r : ℝ) ^ 2 := by positivity
  have hrem_ge : -15000 * N ^ 4 ≤
      ((l5Int15 k r j : ℤ) : ℝ) - 15 * N ^ 5 * delayPoly5 ((r : ℝ) / N) := by
    rw [hexpand]
    linarith
  rw [← hl5_eq] at hrem_ge
  have h15N5_pos : 0 < 15 * N ^ 5 := by positivity
  have hrew : 15 * N ^ 5 * (delayPoly5 ((r : ℝ) / N) - 1000 / N) =
      15 * N ^ 5 * delayPoly5 ((r : ℝ) / N) - 15000 * N ^ 4 := by
    field_simp [ne_of_gt hN_pos]; ring
  nlinarith

private lemma div_add_one_le_log {y : ℝ} (hy : 0 ≤ y) : y / (1 + y) ≤ Real.log (1 + y) := by
  have hy1_pos : 0 < 1 + y := by linarith
  have h1 : 1 - y / (1 + y) ≤ Real.exp (-(y / (1 + y))) := by
    linarith [Real.add_one_le_exp (-(y / (1 + y)))]
  have h2 : 1 - y / (1 + y) = (1 + y)⁻¹ := by
    field_simp [ne_of_gt hy1_pos]; ring
  rw [h2, Real.exp_neg] at h1
  have h3 : Real.exp (y / (1 + y)) ≤ 1 + y := by
    have hinv := inv_anti₀ (by positivity) h1
    simpa using hinv
  have hlog := Real.log_le_log (Real.exp_pos _) h3
  rwa [Real.log_exp] at hlog

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 : 1 + Real.sqrt x ≤ Real.exp (Real.sqrt x) := by
    linarith [Real.add_one_le_exp (Real.sqrt x)]
  have h2 : x ≤ (1 + Real.sqrt x) ^ 2 := by
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
    have hrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    nlinarith
  have h3 : (1 + Real.sqrt x) ^ 2 ≤ Real.exp (2 * Real.sqrt x) := by
    calc
      (1 + Real.sqrt x) ^ 2 ≤ (Real.exp (Real.sqrt x)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp (2 * Real.sqrt x) := by
        rw [← Real.exp_nat_mul]; push_cast; ring
  have hlog := Real.log_le_log hx (le_trans h2 h3)
  rwa [Real.log_exp] at hlog

private lemma linear_growth_denom_ge {α c N : ℝ} {r : ℕ}
    (hα : 4 ≤ α) (hαc : α < c) (hN : 1 < N)
    (hN_sqrt : (2 * c / (c / α - 1)) ^ 2 ≤ N)
    (hr : N / α ≤ (r : ℝ)) :
    let q := 1 + c * Real.log N / N
    1 < q ∧ α * Real.log N ≤ q ^ (r - 1) * (q - 1) := by
  intro q
  have hα_pos : 0 < α := by linarith
  have hc_pos : 0 < c := by linarith
  have hN_pos : 0 < N := by linarith
  have hlogN_pos : 0 < Real.log N := Real.log_pos hN
  set η₀ : ℝ := c / α - 1
  have hη₀_pos : 0 < η₀ := by
    dsimp [η₀]
    rw [sub_pos, one_lt_div hα_pos]
    exact hαc
  set y : ℝ := c * Real.log N / N
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hq_gt1 : 1 < q := by dsimp [q]; linarith
  refine ⟨hq_gt1, ?_⟩
  have hrtN_ge : 2 * c / η₀ ≤ Real.sqrt N := by
    have h1 := Real.sqrt_le_sqrt hN_sqrt
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hy_le_η : y ≤ η₀ := by
    have hlog_ub := log_le_two_sqrt hN_pos
    have h1 : y ≤ 2 * c * Real.sqrt N / N := by
      dsimp [y]
      rw [div_le_div_iff_of_pos_right hN_pos]
      linarith [mul_le_mul_of_nonneg_left hlog_ub (le_of_lt hc_pos)]
    have h2 : 2 * c * Real.sqrt N / N = 2 * c / Real.sqrt N := by
      have hrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
      have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (le_of_lt hN_pos)
      rw [div_eq_div_iff (ne_of_gt hN_pos) (ne_of_gt hrt_pos)]
      nlinarith
    rw [h2] at h1
    have h3 : 2 * c / Real.sqrt N ≤ η₀ := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hN_pos)]
      have hm := (div_le_iff₀ hη₀_pos).mp hrtN_ge
      linarith
    exact le_trans h1 h3
  have h1y_le : 1 + y ≤ c / α := by dsimp [η₀] at hy_le_η; linarith
  have hlogq_ge : α * Real.log N / N ≤ Real.log q := by
    have h1 := div_add_one_le_log (le_of_lt hy_pos)
    have h2 : y / (c / α) ≤ y / (1 + y) :=
      div_le_div_of_nonneg_left (le_of_lt hy_pos) (by linarith) h1y_le
    have h3 : y / (c / α) = α * Real.log N / N := by
      dsimp [y]
      field_simp [ne_of_gt hc_pos, ne_of_gt hα_pos, ne_of_gt hN_pos]
    rw [h3] at h2
    exact le_trans h2 h1
  have hr_pos : 1 ≤ r := by
    have : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (div_pos hN_pos hα_pos) hr
    have : 0 < r := Nat.cast_pos.mp this
    omega
  have hqr_ge : N ≤ q ^ r := by
    have hmul : Real.log N ≤ (r : ℝ) * Real.log q := by
      calc
        Real.log N = (N / α) * (α * Real.log N / N) := by
          field_simp [ne_of_gt hα_pos, ne_of_gt hN_pos]
        _ ≤ (r : ℝ) * Real.log q :=
          mul_le_mul hr hlogq_ge (by positivity) (le_trans (by positivity) hr)
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log hN_pos, Real.exp_nat_mul, Real.exp_log (by linarith)] at hexp
    exact hexp
  have hprod_eq : q ^ (r - 1) * (q - 1) = q ^ r * y / (1 + y) := by
    have hr_eq : r = (r - 1) + 1 := by omega
    have hqy : q = 1 + y := rfl
    have hqm1 : q - 1 = y := by dsimp [q, y]; ring
    have hqr_split : q ^ r = q ^ (r - 1) * (1 + y) := by
      conv_lhs => rw [hr_eq, pow_succ]
    rw [hqm1, hqr_split]
    field_simp [show 1 + y ≠ 0 by linarith]
  rw [hprod_eq]
  have hnum_ge : N * y ≤ q ^ r * y := mul_le_mul_of_nonneg_right hqr_ge (le_of_lt hy_pos)
  calc
    α * Real.log N = (N * y) / (c / α) := by
      dsimp [y]
      field_simp [ne_of_gt hc_pos, ne_of_gt hα_pos, ne_of_gt hN_pos]
    _ ≤ (q ^ r * y) / (c / α) := (div_le_div_iff_of_pos_right (by positivity)).mpr hnum_ge
    _ ≤ (q ^ r * y) / (1 + y) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) h1y_le

/-- **Headline Theorem 4b (General Sub-`2 e` `delayPoly5` Shifted Lacunary Lonely Runner Theorem)**:
for every `α ∈ [37 / 8, 5]` with `0 < delayPoly5 (1 / α)` and every `c > α`, there exists `k₀ ≥ 1`
such that for all `k ≥ k₀`, every tuple of positive real speeds `v : Fin k → ℝ` satisfying
Dubickas's linear condition `(1 + c * log (k + 1) / (k + 1)) * v_i ≤ v_{i + 1}` and every tuple of
real starting shifts `s : Fin k → ℝ` admits `t > 0` achieving
`∀ i : Fin k, 1 / (k + 1) ≤ distInt (v i * t + s i)`. -/
theorem shifted_lacunary_lrc_above_delayPoly5 {α c : ℝ}
    (hα_lo : (37 / 8 : ℝ) ≤ α) (hα_hi : α ≤ 5) (hαc : α < c)
    (hpoly : 0 < delayPoly5 (1 / α)) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ {k : ℕ}, k₀ ≤ k →
      ∀ {v s : Fin k → ℝ},
        (∀ i : Fin k, 0 < v i) →
        (∀ (i : ℕ) (hi : i + 1 < k),
          (1 + c * Real.log ((k : ℝ) + 1) / ((k : ℝ) + 1)) * v ⟨i, by omega⟩ ≤ v ⟨i + 1, hi⟩) →
        ∃ t : ℝ, 0 < t ∧ ∀ i : Fin k, (1 / ((k : ℝ) + 1)) ≤ distInt (v i * t + s i) := by
  set P₀ : ℝ := delayPoly5 (1 / α)
  set η₀ : ℝ := c / α - 1
  have hα_pos : 0 < α := by linarith
  have hη₀_pos : 0 < η₀ := by
    dsimp [η₀]; rw [sub_pos, one_lt_div hα_pos]; exact hαc
  set K_lin : ℕ := ⌈max 250 (max ((2 * c / η₀) ^ 2 + 2) (15000 / P₀ + 2))⌉.toNat + 10
  set M_exp : ℕ := ⌈4 / P₀⌉.toNat + 2
  obtain ⟨k₀, hk₀_def⟩ : ∃ k₀ : ℕ, k₀ = max K_lin (3 ^ M_exp) := ⟨_, rfl⟩
  have hk₀_ge1 : 1 ≤ k₀ := by
    have : 1 ≤ K_lin := by dsimp [K_lin]; omega
    have : K_lin ≤ k₀ := by rw [hk₀_def]; exact le_max_left _ _
    omega
  refine ⟨k₀, hk₀_ge1, fun {k} hk {v s} hv_pos hv_lac ↦ ?_⟩
  have hk_Klin : K_lin ≤ k := le_trans (by rw [hk₀_def]; exact le_max_left _ _) hk
  have hk_3pow : 3 ^ M_exp ≤ k := le_trans (by rw [hk₀_def]; exact le_max_right _ _) hk
  have hKlin_gt :
      max (250 : ℝ) (max ((2 * c / η₀) ^ 2 + 2) (15000 / P₀ + 2)) < (k : ℝ) := by
    set X := max (250 : ℝ) (max ((2 * c / η₀) ^ 2 + 2) (15000 / P₀ + 2))
    have hX_nn : 0 ≤ X := le_trans (by norm_num) (le_max_left _ _)
    have hceil : X ≤ (⌈X⌉ : ℝ) := Int.le_ceil X
    have hcast : ((⌈X⌉.toNat : ℕ) : ℝ) = (⌈X⌉ : ℝ) := by
      have hz := Int.toNat_of_nonneg (Int.ceil_nonneg hX_nn)
      exact_mod_cast hz
    have hk_r : (K_lin : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_Klin
    dsimp [K_lin] at hk_r
    push_cast at hk_r
    linarith
  have hk250 : (250 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hKlin_gt
  have hk_sqrt_cond : (2 * c / η₀) ^ 2 + 2 < (k : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hKlin_gt
  have hk_P0_cond : 15000 / P₀ + 2 < (k : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hKlin_gt
  set N : ℝ := (k : ℝ) + 1
  have hN_pos : 0 < N := by dsimp [N]; linarith
  set δ : ℝ := 1 / N
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have h2δ_lt1 : 2 * δ < 1 := by
    dsimp [δ]; rw [mul_one_div, div_lt_one hN_pos]; dsimp [N]; linarith
  set r : ℕ := ⌊N / α⌋.toNat + 1
  have hNα_nn : 0 ≤ N / α := by positivity
  have hr_bounds : N / α < (r : ℝ) ∧ (r : ℝ) ≤ N / α + 1 := by
    have hfl_nn : 0 ≤ ⌊N / α⌋ := Int.floor_nonneg.mpr hNα_nn
    have hcast : ((⌊N / α⌋.toNat : ℕ) : ℝ) = (⌊N / α⌋ : ℝ) := by
      have hz := Int.toNat_of_nonneg hfl_nn
      exact_mod_cast hz
    dsimp [r]; push_cast
    exact ⟨by linarith [Int.lt_floor_add_one (N / α)], by linarith [Int.floor_le (N / α)]⟩
  have hr10 : 10 ≤ r := by
    have h1 : N / 5 ≤ N / α := div_le_div_of_nonneg_left (le_of_lt hN_pos) hα_pos hα_hi
    have h2 : (40 : ℝ) < (r : ℝ) := by dsimp [N] at h1 hr_bounds; linarith
    have : 40 < r := by exact_mod_cast h2
    omega
  have h9r : 9 * r ≤ 2 * (k + 1) := by
    have h1 : N / α ≤ N / (37 / 8 : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hN_pos) (by norm_num) hα_lo
    have h2 : 9 * (r : ℝ) ≤ 2 * ((k : ℝ) + 1) := by
      dsimp [N] at h1 hr_bounds
      linarith
    exact_mod_cast h2
  have h5r : k + 1 ≤ 5 * r := by
    have h1 : N / 5 ≤ N / α := div_le_div_of_nonneg_left (le_of_lt hN_pos) hα_pos hα_hi
    have h2 : ((k : ℝ) + 1) < 5 * (r : ℝ) := by dsimp [N] at h1 hr_bounds; linarith
    have : k + 1 < 5 * r := by exact_mod_cast h2
    omega
  have hr1 : 1 ≤ r := by omega
  have hrk : r ≤ k := by omega
  have hμ_nn : ∀ j < k - 0, 0 ≤ adjBinom δ r j := fun j hj ↦ by
    dsimp only [δ, N]
    exact adjBinom_nonneg_of_nine_mul_le (k := k) hr10 h9r (by omega) (by omega)
  refine exists_positive_shifted_lonely_time_of_tail_adjoint (m₀ := 0) hr1 (by simpa using hrk)
    hδ_pos h2δ_lt1 hv_pos hμ_nn ?_
  simp only [Nat.sub_zero, zero_add, Nat.cast_zero, mul_zero]
  have hc0_gt : P₀ / 2 < adjBinom δ r (k + r - 1) := by
    have hlow := (adjBinom_sandwich_at_lrc (k := k) hr1 (j := k + r - 1) le_rfl).1
    have hdisc := adjLower5_ge_delayPoly5_sub (by omega) h9r h5r
    have hrN_0 : 0 ≤ (r : ℝ) / N := by positivity
    have hrN_1 : (r : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (by dsimp only [N]; exact_mod_cast (show r ≤ k + 1 by omega))
    have h1α_0 : 0 ≤ 1 / α := by positivity
    have h1α_1 : 1 / α ≤ 1 := (div_le_one hα_pos).mpr (by linarith)
    have hlip := delayPoly5_lipschitz hrN_0 hrN_1 h1α_0 h1α_1
    have htau_diff : |(r : ℝ) / N - 1 / α| ≤ 1 / N := by
      rw [abs_le]
      have hlo : 1 / α < (r : ℝ) / N := by
        have := (div_lt_div_iff_of_pos_right hN_pos).mpr hr_bounds.1
        have hrew : N / α / N = 1 / α := by field_simp [ne_of_gt hN_pos, ne_of_gt hα_pos]
        rwa [hrew] at this
      have hhi : (r : ℝ) / N ≤ 1 / α + 1 / N := by
        have := (div_le_div_iff_of_pos_right hN_pos).mpr hr_bounds.2
        have hrew : (N / α + 1) / N = 1 / α + 1 / N := by
          rw [add_div]; congr 1; field_simp [ne_of_gt hN_pos, ne_of_gt hα_pos]
        rwa [hrew] at this
      constructor <;> linarith
    have hdp_diff : P₀ - 4000 / N ≤ delayPoly5 ((r : ℝ) / N) := by
      have h1 : |delayPoly5 ((r : ℝ) / N) - P₀| ≤ 4000 * (1 / N) :=
        le_trans hlip (mul_le_mul_of_nonneg_left htau_diff (by norm_num))
      rw [abs_le] at h1
      have hrew : 4000 * (1 / N) = 4000 / N := by ring
      linarith
    have h5000 : 5000 / N < P₀ / 2 := by
      rw [div_lt_iff₀ hN_pos]
      have hm : 15000 < P₀ * N := by
        have h1 : 15000 / P₀ < N := by dsimp [N]; linarith
        have := (div_lt_iff₀ hpoly).mp h1
        linarith
      linarith
    dsimp only [δ, N] at hlow hdisc hdp_diff h5000 ⊢
    have hsum_div_k :
        4000 / ((k : ℝ) + 1) + 1000 / ((k : ℝ) + 1) = 5000 / ((k : ℝ) + 1) := by ring
    linarith only [hlow, hdisc, hdp_diff, h5000, hsum_div_k]
  rcases linear_growth_denom_ge (by linarith : 4 ≤ α) hαc (by dsimp [N]; linarith)
      (by dsimp [N, η₀] at hk_sqrt_cond ⊢; linarith) (le_of_lt hr_bounds.1) with ⟨hq_gt1, hq_prod⟩
  set q : ℝ := 1 + c * Real.log N / N
  have hlogN_ge : 4 / P₀ + 1 ≤ Real.log N := by
    have h3_gt_e : Real.exp 1 < 3 := lt_of_le_of_lt exp_one_le_27183 (by norm_num)
    have hlog3_gt1 : 1 < Real.log 3 := by
      have h := Real.log_lt_log (Real.exp_pos 1) h3_gt_e
      rwa [Real.log_exp] at h
    have hpow_le : (3 : ℝ) ^ M_exp < N := by
      have : ((3 ^ M_exp : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_3pow
      push_cast at this; dsimp [N]; linarith
    have hlog_pow := Real.log_lt_log (by positivity) hpow_le
    rw [Real.log_pow] at hlog_pow
    have hM_ge : 4 / P₀ + 1 ≤ (M_exp : ℝ) := by
      have hceil : 4 / P₀ ≤ (⌈4 / P₀⌉ : ℝ) := Int.le_ceil _
      have hcast : ((⌈4 / P₀⌉.toNat : ℕ) : ℝ) = (⌈4 / P₀⌉ : ℝ) := by
        have h4P_nn : (0 : ℝ) ≤ 4 / P₀ := by positivity
        have hz := Int.toNat_of_nonneg (Int.ceil_nonneg h4P_nn)
        exact_mod_cast hz
      dsimp [M_exp]; push_cast; linarith
    nlinarith [show (0 : ℝ) ≤ (M_exp : ℝ) by positivity]
  have hq_prod_gt : 16 / P₀ < q ^ (r - 1) * (q - 1) := by
    have hlog_pos : 0 < Real.log N := lt_of_lt_of_le (by positivity) hlogN_ge
    have h1 : 4 * (4 / P₀ + 1) ≤ α * Real.log N := by nlinarith
    have h2 : 16 / P₀ < 4 * (4 / P₀ + 1) := by
      have : 4 * (4 / P₀ + 1) = 16 / P₀ + 4 := by ring
      linarith
    linarith
  have hsum_ub :
      2 * δ * (∑ n ∈ Finset.Ico r k,
        adjBinom δ r (k - 1 - n) *
          (∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n)) ≤
      2 * ((k - r : ℕ) : ℝ) / (N * (q ^ (r - 1) * (q - 1))) := by
    have h1 :
        ∑ n ∈ Finset.Ico r k,
          adjBinom δ r (k - 1 - n) *
            (∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n) ≤
        ∑ _n ∈ Finset.Ico r k, 1 / (q ^ (r - 1) * (q - 1)) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rcases Finset.mem_Ico.mp hn with ⟨hrn, hnk⟩
      have hμ1 := (adjBinom_sandwich_at_lrc (k := k) hr1 (j := k - 1 - n) (by omega)).2.2
      have hrat := lacunary_ratio_sum_le hr1 hrn hnk hq_gt1 hv_pos hv_lac
      have hrat_nn : 0 ≤ ∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n := by
        refine Finset.sum_nonneg fun j hj ↦ ?_
        have hjk : j < k := by rw [Finset.mem_range] at hj; omega
        rw [speedRatioAt_eq v hjk hnk]
        exact div_nonneg (le_of_lt (hv_pos _)) (le_of_lt (hv_pos _))
      calc
        adjBinom δ r (k - 1 - n) * (∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n)
          ≤ 1 * (1 / (q ^ (r - 1) * (q - 1))) := mul_le_mul hμ1 hrat hrat_nn zero_le_one
        _ = 1 / (q ^ (r - 1) * (q - 1)) := one_mul _
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * δ)
    dsimp [δ] at h2 ⊢
    have hqp_ne : q ^ (r - 1) * (q - 1) ≠ 0 := ne_of_gt (lt_trans (by positivity) hq_prod_gt)
    have hrew : 2 * (1 / N) * (((k - r : ℕ) : ℝ) * (1 / (q ^ (r - 1) * (q - 1)))) =
        2 * ((k - r : ℕ) : ℝ) / (N * (q ^ (r - 1) * (q - 1))) := by
      field_simp [ne_of_gt hN_pos, hqp_ne]
    linarith
  have herr_lt : 2 * ((k - r : ℕ) : ℝ) / (N * (q ^ (r - 1) * (q - 1))) < P₀ / 2 := by
    have hkr_lt : ((k - r : ℕ) : ℝ) ≤ N := by
      dsimp [N]
      have : k - r ≤ k + 1 := by omega
      exact_mod_cast this
    have hqp_pos : 0 < q ^ (r - 1) * (q - 1) := lt_trans (by positivity) hq_prod_gt
    have h1 : 2 * ((k - r : ℕ) : ℝ) / (N * (q ^ (r - 1) * (q - 1))) ≤
        2 / (q ^ (r - 1) * (q - 1)) := by
      rw [div_le_div_iff₀ (mul_pos hN_pos hqp_pos) hqp_pos]
      nlinarith
    have h2 : 2 / (q ^ (r - 1) * (q - 1)) < 2 / (16 / P₀) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) hq_prod_gt
    have h3 : 2 / (16 / P₀) = P₀ / 8 := by field_simp [ne_of_gt hpoly]; ring
    linarith
  linarith

/-- **Corollary 4c (Explicit Sub-`2 e` Shifted Lacunary Lonely Runner Theorem for Every
`c > 19 / 4 = 4.75 < 1.748 e < 2 e`)**:
for every `c > 19 / 4 = 4.75` (strictly below `2 e ≈ 5.4366`, Rosenfeld's `3 e ≈ 8.1548`, and
Dubickas's `8 e ≈ 21.746`), there exists `k₀ ≥ 1` such that for all `k ≥ k₀`, every tuple of
positive real speeds satisfying `(1 + c * log (k + 1) / (k + 1)) * v_i ≤ v_{i + 1}` and every
tuple of real phase shifts `s : Fin k → ℝ` admits `t > 0` with
`∀ i : Fin k, 1 / (k + 1) ≤ distInt (v i * t + s i)`. -/
theorem shifted_lacunary_lrc_sub_two_e {c : ℝ} (hc : (19 / 4 : ℝ) < c) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ {k : ℕ}, k₀ ≤ k →
      ∀ {v s : Fin k → ℝ},
        (∀ i : Fin k, 0 < v i) →
        (∀ (i : ℕ) (hi : i + 1 < k),
          (1 + c * Real.log ((k : ℝ) + 1) / ((k : ℝ) + 1)) * v ⟨i, by omega⟩ ≤ v ⟨i + 1, hi⟩) →
        ∃ t : ℝ, 0 < t ∧ ∀ i : Fin k, (1 / ((k : ℝ) + 1)) ≤ distInt (v i * t + s i) := by
  have hdp : 0 < delayPoly5 (1 / (19 / 4 : ℝ)) := by
    have : (1 : ℝ) / (19 / 4 : ℝ) = 4 / 19 := by norm_num
    rw [this, delayPoly5_four_nineteenths]
    norm_num
  exact shifted_lacunary_lrc_above_delayPoly5 (by norm_num) (by norm_num) hc hdp

private lemma tail_c0_ge_one_thousandth {k : ℕ} (hk : 7000 ≤ k) :
    let r := (k + 1) / 5 + 1
    let M₀ := (k + 1) / 7
    let δ := 1 / ((k : ℝ) + 1)
    (1 / 1000 : ℝ) ≤
      adjBinom δ r ((k - M₀) + r - 1) - 2 * δ * (M₀ : ℝ) * adjBinom δ r (k - 1 - M₀) := by
  intro r M₀ δ
  have hr1 : 1 ≤ r := by dsimp [r]; omega
  set j₁ : ℕ := (k - M₀) + r - 1
  set j₂ : ℕ := k - 1 - M₀
  have hlow1 := (adjBinom_sandwich_at_lrc (k := k) hr1 (j := j₁) (by dsimp [j₁]; omega)).1
  have hhigh2 := (adjBinom_sandwich_at_lrc (k := k) hr1 (j := j₂) (by dsimp [j₂]; omega)).2.1
  have h2δM_nn : 0 ≤ 2 * δ * (M₀ : ℝ) := by dsimp [δ]; positivity
  suffices hpoly_ge :
      (1 / 1000 : ℝ) ≤ adjLower5 δ r j₁ - 2 * δ * (M₀ : ℝ) * adjUpper4 δ r j₂ by
    linarith [mul_le_mul_of_nonneg_left hhigh2 h2δM_nn]
  set N : ℝ := (k : ℝ) + 1
  have hN_pos : 0 < N := by dsimp [N]; positivity
  set a5n : ℕ := 5 * r - (k + 2)
  set a7n : ℕ := (k + 1) - 7 * M₀
  have ha5_le : a5n ≤ 4 := by dsimp [a5n, r]; omega
  have ha7_le : a7n ≤ 6 := by dsimp [a7n, M₀]; omega
  have hr_nat : 5 * r = (k + 1) + 1 + a5n := by dsimp [a5n, r]; omega
  have hM_nat : 7 * M₀ + a7n = k + 1 := by dsimp [a7n, M₀]; omega
  set a5 : ℝ := (a5n : ℝ)
  set a7 : ℝ := (a7n : ℝ)
  set z : ℝ := N - 2000 - 400 * a5 - 400 * a7
  have ha5 : 0 ≤ a5 := Nat.cast_nonneg _
  have ha7 : 0 ≤ a7 := Nat.cast_nonneg _
  have hz : 0 ≤ z := by
    have ha5_r : a5 ≤ 4 := by dsimp only [a5]; exact_mod_cast ha5_le
    have ha7_r : a7 ≤ 6 := by dsimp only [a7]; exact_mod_cast ha7_le
    have hk_r : (7000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hN_7001 : (7001 : ℝ) ≤ N := by dsimp only [N]; linarith
    dsimp only [z]; linarith
  have hN_sub : N = 2000 + 400 * a5 + 400 * a7 + z := by dsimp [z]; ring
  have hr_sub : (r : ℝ) = (N + 1 + a5) / 5 := by
    have : 5 * (r : ℝ) = N + 1 + a5 := by
      dsimp [N, a5]; exact_mod_cast hr_nat
    linarith
  have hM_sub : (M₀ : ℝ) = (N - a7) / 7 := by
    have : 7 * (M₀ : ℝ) + a7 = N := by
      dsimp [N, a7]; exact_mod_cast hM_nat
    linarith
  have hj1_5 : 5 * r ≤ j₁ := by dsimp [j₁, r, M₀]; omega
  have hj2_4 : 4 * r ≤ j₂ := by dsimp [j₂, r, M₀]; omega
  have hcast_sub1 : ∀ m : ℕ, m ≤ 5 →
      ((j₁ - m * (r - 1) : ℕ) : ℝ) = (j₁ : ℝ) - (m : ℝ) * ((r : ℝ) - 1) := by
    intro m hm
    have hle : m * (r - 1) ≤ j₁ :=
      le_trans (Nat.mul_le_mul hm (Nat.sub_le r 1)) hj1_5
    rw [Nat.cast_sub hle]
    push_cast [Nat.cast_sub hr1]; ring
  have hcast_sub2 : ∀ m : ℕ, m ≤ 4 →
      ((j₂ - m * (r - 1) : ℕ) : ℝ) = (j₂ : ℝ) - (m : ℝ) * ((r : ℝ) - 1) := by
    intro m hm
    have hle : m * (r - 1) ≤ j₂ :=
      le_trans (Nat.mul_le_mul hm (Nat.sub_le r 1)) hj2_4
    rw [Nat.cast_sub hle]
    push_cast [Nat.cast_sub hr1]; ring
  have hj1_cast : (j₁ : ℝ) = N - (M₀ : ℝ) + (r : ℝ) - 2 := by
    dsimp [j₁, N]
    rw [Nat.cast_sub (by dsimp [r, M₀]; omega : 1 ≤ (k - M₀) + r),
      Nat.cast_add, Nat.cast_sub (by dsimp [M₀]; omega : M₀ ≤ k)]
    push_cast; ring
  have hj2_cast : (j₂ : ℝ) = N - 2 - (M₀ : ℝ) := by
    dsimp [j₂, N]
    rw [Nat.cast_sub (by dsimp [M₀]; omega : M₀ ≤ k - 1),
      Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast; ring
  have hl5_val : 15 * N ^ 5 * adjLower5 δ r j₁ = ((l5Int15 k r j₁ : ℤ) : ℝ) :=
    (l5Int15_cast_eq k r j₁).symm
  have hs4_val : 12 * N ^ 4 * adjUpper4 δ r j₂ = ((s4Int12 k r j₂ : ℤ) : ℝ) :=
    (s4Int12_cast_eq k r j₂).symm
  suffices hbig :
      0 ≤ (7 : ℝ) ^ 5 * (5 : ℝ) ^ 5 *
        (1000 * (((l5Int15 k r j₁ : ℤ) : ℝ) - (5 / 2 : ℝ) * (M₀ : ℝ) * ((s4Int12 k r j₂ : ℤ) : ℝ)) -
          15 * N ^ 5) by
    rw [← hl5_val, ← hs4_val] at hbig
    have hscale_pos : (0 : ℝ) < (7 : ℝ) ^ 5 * (5 : ℝ) ^ 5 * (1000 * (15 * N ^ 5)) := by positivity
    have hrew : (7 : ℝ) ^ 5 * (5 : ℝ) ^ 5 *
        (1000 * (15 * N ^ 5 * adjLower5 δ r j₁ - (5 / 2 : ℝ) * (M₀ : ℝ) * (12 * N ^ 4 * adjUpper4 δ r j₂)) -
          15 * N ^ 5) =
        (7 : ℝ) ^ 5 * (5 : ℝ) ^ 5 * (1000 * (15 * N ^ 5)) *
          ((adjLower5 δ r j₁ - 2 * δ * (M₀ : ℝ) * adjUpper4 δ r j₂) - 1 / 1000) := by
      dsimp [δ]
      field_simp [ne_of_gt hN_pos]
      ring
    rw [hrew] at hbig
    have := nonneg_of_mul_nonneg_right hbig hscale_pos
    linarith
  unfold l5Int15 s4Int12
  have hj1_1 : 1 * r ≤ j₁ := by omega
  have hj1_2 : 2 * r ≤ j₁ := by omega
  have hj1_3 : 3 * r ≤ j₁ := by omega
  have hj1_4 : 4 * r ≤ j₁ := by omega
  have hj2_1 : 1 * r ≤ j₂ := by omega
  have hj2_2 : 2 * r ≤ j₂ := by omega
  have hj2_3 : 3 * r ≤ j₂ := by omega
  simp only [hj1_1, hj1_2, hj1_3, hj1_4, hj1_5, hj2_1, hj2_2, hj2_3, hj2_4, ↓reduceIte]
  push_cast [fallFacInt]
  rw [hcast_sub1 1 (by norm_num), hcast_sub1 2 (by norm_num), hcast_sub1 3 (by norm_num),
    hcast_sub1 4 (by norm_num), hcast_sub1 5 (by norm_num),
    hcast_sub2 1 (by norm_num), hcast_sub2 2 (by norm_num), hcast_sub2 3 (by norm_num),
    hcast_sub2 4 (by norm_num), hj1_cast, hj2_cast]
  push_cast
  change 0 ≤ (7 : ℝ) ^ 5 * (5 : ℝ) ^ 5 *
    (1000 * ((15 * N ^ 5 +
      -30 * (N - (M₀ : ℝ) + (r : ℝ) - 2 - 1 * ((r : ℝ) - 1)) * N ^ 4 +
      30 * ((N - (M₀ : ℝ) + (r : ℝ) - 2 - 2 * ((r : ℝ) - 1)) *
        (N - (M₀ : ℝ) + (r : ℝ) - 2 - 2 * ((r : ℝ) - 1) - 1)) * N ^ 3 +
      -20 * ((N - (M₀ : ℝ) + (r : ℝ) - 2 - 3 * ((r : ℝ) - 1)) *
        (N - (M₀ : ℝ) + (r : ℝ) - 2 - 3 * ((r : ℝ) - 1) - 1) *
        (N - (M₀ : ℝ) + (r : ℝ) - 2 - 3 * ((r : ℝ) - 1) - 2)) * N ^ 2 +
      10 * ((N - (M₀ : ℝ) + (r : ℝ) - 2 - 4 * ((r : ℝ) - 1)) *
        (N - (M₀ : ℝ) + (r : ℝ) - 2 - 4 * ((r : ℝ) - 1) - 1) *
        (N - (M₀ : ℝ) + (r : ℝ) - 2 - 4 * ((r : ℝ) - 1) - 2) *
        (N - (M₀ : ℝ) + (r : ℝ) - 2 - 4 * ((r : ℝ) - 1) - 3)) * N +
      -4 * ((N - (M₀ : ℝ) + (r : ℝ) - 2 - 5 * ((r : ℝ) - 1)) *
        (N - (M₀ : ℝ) + (r : ℝ) - 2 - 5 * ((r : ℝ) - 1) - 1) *
        (N - (M₀ : ℝ) + (r : ℝ) - 2 - 5 * ((r : ℝ) - 1) - 2) *
        (N - (M₀ : ℝ) + (r : ℝ) - 2 - 5 * ((r : ℝ) - 1) - 3) *
        (N - (M₀ : ℝ) + (r : ℝ) - 2 - 5 * ((r : ℝ) - 1) - 4))) -
      (5 / 2 : ℝ) * (M₀ : ℝ) *
        (12 * N ^ 4 +
          -24 * (N - 2 - (M₀ : ℝ) - 1 * ((r : ℝ) - 1)) * N ^ 3 +
          24 * ((N - 2 - (M₀ : ℝ) - 2 * ((r : ℝ) - 1)) *
            (N - 2 - (M₀ : ℝ) - 2 * ((r : ℝ) - 1) - 1)) * N ^ 2 +
          -16 * ((N - 2 - (M₀ : ℝ) - 3 * ((r : ℝ) - 1)) *
            (N - 2 - (M₀ : ℝ) - 3 * ((r : ℝ) - 1) - 1) *
            (N - 2 - (M₀ : ℝ) - 3 * ((r : ℝ) - 1) - 2)) * N +
          8 * ((N - 2 - (M₀ : ℝ) - 4 * ((r : ℝ) - 1)) *
            (N - 2 - (M₀ : ℝ) - 4 * ((r : ℝ) - 1) - 1) *
            (N - 2 - (M₀ : ℝ) - 4 * ((r : ℝ) - 1) - 2) *
            (N - 2 - (M₀ : ℝ) - 4 * ((r : ℝ) - 1) - 3)))) -
      15 * N ^ 5)
  rw [hr_sub, hM_sub, hN_sub]
  have hid :
      (7 : ℝ) ^ 5 * (5 : ℝ) ^ 5 *
        (1000 * ((15 * (2000 + 400 * a5 + 400 * a7 + z) ^ 5 +
          -30 * ((2000 + 400 * a5 + 400 * a7 + z) - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 + ((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 2 - 1 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1)) * (2000 + 400 * a5 + 400 * a7 + z) ^ 4 +
          30 * (((2000 + 400 * a5 + 400 * a7 + z) - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 + ((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 2 - 2 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1)) *
            ((2000 + 400 * a5 + 400 * a7 + z) - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 + ((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 2 - 2 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1) - 1)) * (2000 + 400 * a5 + 400 * a7 + z) ^ 3 +
          -20 * (((2000 + 400 * a5 + 400 * a7 + z) - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 + ((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 2 - 3 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1)) *
            ((2000 + 400 * a5 + 400 * a7 + z) - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 + ((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 2 - 3 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1) - 1) *
            ((2000 + 400 * a5 + 400 * a7 + z) - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 + ((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 2 - 3 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1) - 2)) * (2000 + 400 * a5 + 400 * a7 + z) ^ 2 +
          10 * (((2000 + 400 * a5 + 400 * a7 + z) - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 + ((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 2 - 4 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1)) *
            ((2000 + 400 * a5 + 400 * a7 + z) - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 + ((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 2 - 4 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1) - 1) *
            ((2000 + 400 * a5 + 400 * a7 + z) - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 + ((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 2 - 4 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1) - 2) *
            ((2000 + 400 * a5 + 400 * a7 + z) - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 + ((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 2 - 4 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1) - 3)) * (2000 + 400 * a5 + 400 * a7 + z) +
          -4 * (((2000 + 400 * a5 + 400 * a7 + z) - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 + ((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 2 - 5 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1)) *
            ((2000 + 400 * a5 + 400 * a7 + z) - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 + ((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 2 - 5 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1) - 1) *
            ((2000 + 400 * a5 + 400 * a7 + z) - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 + ((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 2 - 5 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1) - 2) *
            ((2000 + 400 * a5 + 400 * a7 + z) - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 + ((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 2 - 5 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1) - 3) *
            ((2000 + 400 * a5 + 400 * a7 + z) - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 + ((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 2 - 5 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1) - 4))) -
          (5 / 2 : ℝ) * (((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7) *
            (12 * (2000 + 400 * a5 + 400 * a7 + z) ^ 4 +
              -24 * ((2000 + 400 * a5 + 400 * a7 + z) - 2 - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 - 1 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1)) * (2000 + 400 * a5 + 400 * a7 + z) ^ 3 +
              24 * (((2000 + 400 * a5 + 400 * a7 + z) - 2 - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 - 2 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1)) *
                ((2000 + 400 * a5 + 400 * a7 + z) - 2 - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 - 2 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1) - 1)) * (2000 + 400 * a5 + 400 * a7 + z) ^ 2 +
              -16 * (((2000 + 400 * a5 + 400 * a7 + z) - 2 - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 - 3 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1)) *
                ((2000 + 400 * a5 + 400 * a7 + z) - 2 - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 - 3 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1) - 1) *
                ((2000 + 400 * a5 + 400 * a7 + z) - 2 - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 - 3 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1) - 2)) * (2000 + 400 * a5 + 400 * a7 + z) +
              8 * (((2000 + 400 * a5 + 400 * a7 + z) - 2 - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 - 4 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1)) *
                ((2000 + 400 * a5 + 400 * a7 + z) - 2 - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 - 4 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1) - 1) *
                ((2000 + 400 * a5 + 400 * a7 + z) - 2 - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 - 4 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1) - 2) *
                ((2000 + 400 * a5 + 400 * a7 + z) - 2 - ((2000 + 400 * a5 + 400 * a7 + z) - a7) / 7 - 4 * (((2000 + 400 * a5 + 400 * a7 + z) + 1 + a5) / 5 - 1) - 3)))) -
          15 * (2000 + 400 * a5 + 400 * a7 + z) ^ 5) =
      2866118510366645472000*a5 ^ 5 + 18110482364550604000000*a5 ^ 4*a7 + 44378105988672510000*a5 ^ 4*z + 93365382697527264160000*a5 ^ 4 + 43773822847587448000000*a5 ^ 3*a7 ^ 2 + 215282433265760000000*a5 ^ 3*a7*z + 449019427835236160000000*a5 ^ 3*a7 + 264615065430320000*a5 ^ 3*z ^ 2 + 1104576560415254740000*a5 ^ 3*z + 1150711972851670045920000*a5 ^ 3 + 51319783481056440000000*a5 ^ 2*a7 ^ 3 + 379526900696191500000*a5 ^ 2*a7 ^ 2*z + 786762424382849544000000*a5 ^ 2*a7 ^ 2 + 935374715541000000*a5 ^ 2*a7*z ^ 2 + 3879981767082739500000*a5 ^ 2*a7*z + 4018522031082538196000000*a5 ^ 2*a7 + 768265266870000*a5 ^ 2*z ^ 3 + 4782619905229260000*a5 ^ 2*z ^ 2 + 9911439720650002410000*a5 ^ 2*z + 6838521926422143487520000*a5 ^ 2 + 29429435285833450000000*a5*a7 ^ 4 + 290719045390830000000*a5*a7 ^ 3*z + 599928335851215980000000*a5*a7 ^ 3 + 1076775196539000000*a5*a7 ^ 2*z ^ 2 + 4445717517426895500000*a5*a7 ^ 2*z + 4584391625491776994000000*a5*a7 ^ 2 + 1772233568000000*a5*a7*z ^ 3 + 10979792840394000000*a5*a7*z ^ 2 + 22652655238692741500000*a5*a7*z + 15564007601950492328000000*a5*a7 + 1093636710000*a5*z ^ 4 + 9037627769690000*a5*z ^ 3 + 27978843705907060000*a5*z ^ 2 + 38460216162787453140000*a5*z + 19807892299543072246560000*a5 + 6639110798142550000000*a7 ^ 5 + 82096471871356250000*a7 ^ 4*z + 168819956405018887500000*a7 ^ 4 + 406015695890000000*a7 ^ 3*z ^ 2 + 1670312908901367500000*a7 ^ 3*z + 1716582165698650915000000*a7 ^ 3 + 1003861076750000*a7 ^ 2*z ^ 3 + 6196529361414000000*a7 ^ 2*z ^ 2 + 12739927915251797750000*a7 ^ 2*z + 8724626969910168460500000*a7 ^ 2 + 1240839250000*a7*z ^ 4 + 10215526945750000*a7*z ^ 3 + 31513377912618000000*a7*z ^ 2 + 43174044156870574500000*a7*z + 22165364229344931763000000*a7 + 613418875*z ^ 5 + 6314618510000*z ^ 4 + 25980491413070000*z ^ 3 + 53405614057775620000*z ^ 2 + 54850841594452062960000*z + 22518666102361486186272000 := by ring
  rw [hid]; positivity

/-- **Headline Theorem 4d (Shifted Tail-Lacunary Lonely Runner Theorem with Arbitrary Slowest
`⌊(k + 1) / 7⌋` Runners at Sub-`2 e` Constant `c > 5`)**:
for every `c > 5` (`< 1.840 e < 2 e`), there exists `k₀ ≥ 1` such that for all `k ≥ k₀`, every
`m₀ ≤ (k + 1) / 7`, every nondecreasing tuple of positive real speeds `v : Fin k → ℝ` satisfying
`(1 + c * log (k + 1) / (k + 1)) * v_j ≤ v_{j + 1}` only on the tail `j ≥ m₀ - 1` (with the slowest
`m₀` speeds completely arbitrary), and every tuple of real starting shifts `s : Fin k → ℝ`, there
exists `t > 0` achieving `∀ i : Fin k, 1 / (k + 1) ≤ distInt (v i * t + s i)`, simultaneously
improving Czerwinski (`Discrete Math. 341 (2018), 1301–1306`, Theorem 4) in unconstrained prefix
fraction (`1 / 7` vs `1 / (8 e)`), growth constant (`c > 5 < 2 e` vs `c > 8 e`), and arbitrary
real starting shifts. -/
theorem shifted_tail_lacunary_lrc_seventh_prefix {c : ℝ} (hc : 5 < c) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ {k m₀ : ℕ}, k₀ ≤ k → m₀ ≤ (k + 1) / 7 →
      ∀ {v s : Fin k → ℝ},
        (∀ i : Fin k, 0 < v i) →
        Monotone v →
        (∀ (j : ℕ) (hj : j + 1 < k), m₀ - 1 ≤ j →
          (1 + c * Real.log ((k : ℝ) + 1) / ((k : ℝ) + 1)) * v ⟨j, by omega⟩ ≤ v ⟨j + 1, hj⟩) →
        ∃ t : ℝ, 0 < t ∧ ∀ i : Fin k, (1 / ((k : ℝ) + 1)) ≤ distInt (v i * t + s i) := by
  set η₀ : ℝ := c / 5 - 1
  have hη₀_pos : 0 < η₀ := by dsimp [η₀]; linarith
  set K_lin : ℕ := max 7000 (⌈(2 * c / η₀) ^ 2 + 2⌉.toNat + 10)
  obtain ⟨k₀, hk₀_def⟩ : ∃ k₀ : ℕ, k₀ = max K_lin (55 ^ 250) := ⟨_, rfl⟩
  have hk₀_ge1 : 1 ≤ k₀ := by
    have : 7000 ≤ K_lin := le_max_left _ _
    have : K_lin ≤ k₀ := by rw [hk₀_def]; exact le_max_left _ _
    omega
  refine ⟨k₀, hk₀_ge1, fun {k m₀} hk hm₀ {v s} hv_pos hv_mono hv_tail ↦ ?_⟩
  have hk_Klin : K_lin ≤ k := le_trans (by rw [hk₀_def]; exact le_max_left _ _) hk
  have hk_55pow : 55 ^ 250 ≤ k := le_trans (by rw [hk₀_def]; exact le_max_right _ _) hk
  have hk7000 : 7000 ≤ k := le_trans (le_max_left _ _) hk_Klin
  have hk_sqrt : (2 * c / η₀) ^ 2 < ((k : ℝ) + 1) := by
    have h1 : ⌈(2 * c / η₀) ^ 2 + 2⌉.toNat + 10 ≤ k := le_trans (le_max_right _ _) hk_Klin
    have hceil : (2 * c / η₀) ^ 2 + 2 ≤ (⌈(2 * c / η₀) ^ 2 + 2⌉ : ℝ) := Int.le_ceil _
    have hcast : ((⌈(2 * c / η₀) ^ 2 + 2⌉.toNat : ℕ) : ℝ) = (⌈(2 * c / η₀) ^ 2 + 2⌉ : ℝ) := by
      have hX_nn : (0 : ℝ) ≤ (2 * c / η₀) ^ 2 + 2 := by positivity
      have hz := Int.toNat_of_nonneg (Int.ceil_nonneg hX_nn)
      exact_mod_cast hz
    have hkr : ((⌈(2 * c / η₀) ^ 2 + 2⌉.toNat + 10 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
    push_cast at hkr
    linarith
  set N : ℝ := (k : ℝ) + 1
  have hN_pos : 0 < N := by dsimp [N]; positivity
  set δ : ℝ := 1 / N
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have h2δ_lt1 : 2 * δ < 1 := by
    dsimp [δ, N]; rw [mul_one_div, div_lt_one hN_pos]
    have : (7000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7000
    linarith
  set r : ℕ := (k + 1) / 5 + 1
  set M₀ : ℕ := (k + 1) / 7
  have hM₀_ge1 : 1 ≤ M₀ := by dsimp [M₀]; omega
  have hr10 : 10 ≤ r := by dsimp [r]; omega
  have hr1 : 1 ≤ r := by omega
  have hMr_le : M₀ + r ≤ k := by dsimp [M₀, r]; omega
  have h9r : 9 * r ≤ 2 * (k + 1) := by dsimp [r]; omega
  have h5r2 : k + 1 ≤ 5 * r + 2 := by dsimp [r]; omega
  have hμ_nn : ∀ j < k - M₀, 0 ≤ adjBinom δ r j := fun j hj ↦ by
    dsimp only [δ, N]
    exact adjBinom_nonneg_of_nine_mul_le (k := k) hr10 h9r h5r2 (by omega)
  refine exists_positive_shifted_lonely_time_of_tail_adjoint (m₀ := M₀) hr1 hMr_le hδ_pos h2δ_lt1
    hv_pos hμ_nn ?_
  have hc0_ge : (1 / 1000 : ℝ) ≤
      adjBinom δ r ((k - M₀) + r - 1) - 2 * δ * (M₀ : ℝ) * adjBinom δ r (k - 1 - M₀) :=
    tail_c0_ge_one_thousandth hk7000
  have hr_ge_N5 : N / 5 ≤ (r : ℝ) := by
    have hnat : k + 1 ≤ 5 * r := by dsimp [r]; omega
    have hr_c : ((k : ℝ) + 1) ≤ 5 * (r : ℝ) := by exact_mod_cast hnat
    dsimp [N]; linarith
  have hN_gt1_tail : 1 < N := by
    have hk_r : (7000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7000
    dsimp only [N]; linarith
  rcases linear_growth_denom_ge (α := 5) (c := c) (by norm_num) hc
      hN_gt1_tail (le_of_lt hk_sqrt) hr_ge_N5 with ⟨hq_gt1, hq_prod⟩
  set q : ℝ := 1 + c * Real.log N / N
  have hq_pos : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hlogN_ge1000 : (1000 : ℝ) ≤ Real.log N := by
    have hexp4_lt_55 : Real.exp 4 < 55 := by
      have h1 : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h1]
      exact lt_of_le_of_lt (pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) exp_one_le_27183 4)
        (by norm_num)
    have hlog55_gt4 : 4 < Real.log 55 := by
      have h := Real.log_lt_log (Real.exp_pos 4) hexp4_lt_55
      rwa [Real.log_exp] at h
    have hpow_lt : (55 : ℝ) ^ (250 : ℕ) < N := by
      have h1 : ((55 ^ 250 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_55pow
      push_cast at h1; dsimp only [N]; linarith
    have hl := Real.log_lt_log (by positivity) hpow_lt
    rw [Real.log_pow] at hl
    push_cast at hl
    linarith
  clear hk_55pow hk₀_def
  have hq_prod_5000 : (5000 : ℝ) ≤ q ^ (r - 1) * (q - 1) := by linarith
  have htail_step : ∀ {j n : ℕ} (hj_lo : M₀ - 1 ≤ j) (hjn : j ≤ n) (hn : n < k),
      v ⟨j, by omega⟩ / v ⟨n, hn⟩ ≤ (1 / q) ^ (n - j) := by
    intro j n hj_lo hjn hn
    have hpow_step : ∀ (d : ℕ) {m : ℕ} (hm : m < k), m = j + d →
        q ^ d * v ⟨j, by omega⟩ ≤ v ⟨m, hm⟩ := by
      intro d
      induction d with
      | zero =>
          intro m hm hd
          have hfin : (⟨j, by omega⟩ : Fin k) = ⟨m, hm⟩ := Fin.ext hd.symm
          rw [hfin]; simp
      | succ d ih =>
          intro m hm hd
          have hmid_lt : j + d < k := by omega
          have h1 := ih hmid_lt rfl
          have h2 := hv_tail (j + d) (by omega) (by omega)
          have hfin_eq : (⟨j + d + 1, by omega⟩ : Fin k) = ⟨m, hm⟩ := Fin.ext (by dsimp; omega)
          rw [hfin_eq] at h2
          rw [pow_succ']
          have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt hq_pos)
          linarith
    have hpow_mul : q ^ (n - j) * v ⟨j, by omega⟩ ≤ v ⟨n, hn⟩ :=
      hpow_step (n - j) hn (Nat.add_sub_of_le hjn).symm
    have hvn_pos : 0 < v ⟨n, hn⟩ := hv_pos ⟨n, hn⟩
    have hpow_pos : 0 < q ^ (n - j) := pow_pos hq_pos _
    rw [one_div, inv_pow, div_le_iff₀ hvn_pos]
    calc
      v ⟨j, by omega⟩ = (q ^ (n - j))⁻¹ * (q ^ (n - j) * v ⟨j, by omega⟩) := by
        rw [inv_mul_cancel_left₀ (ne_of_gt hpow_pos)]
      _ ≤ (q ^ (n - j))⁻¹ * v ⟨n, hn⟩ :=
        mul_le_mul_of_nonneg_left hpow_mul (by positivity)
  have hper_n : ∀ n ∈ Finset.Ico (M₀ + r) k,
      ∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n ≤
      (M₀ : ℝ) * (1 / q) ^ (n + 1 - M₀) + 1 / (q ^ (r - 1) * (q - 1)) := by
    intro n hn
    rcases Finset.mem_Ico.mp hn with ⟨hMrn, hnk⟩
    have hM_le_nr : M₀ ≤ n - r + 1 := by omega
    rw [← Finset.sum_range_add_sum_Ico (fun j ↦ speedRatioAt v j n) hM_le_nr]
    have hp1 :
        ∑ j ∈ Finset.range M₀, speedRatioAt v j n ≤
          (M₀ : ℝ) * (1 / q) ^ (n + 1 - M₀) := by
      have hle_each :
          ∑ j ∈ Finset.range M₀, speedRatioAt v j n ≤
            ∑ _j ∈ Finset.range M₀, (1 / q) ^ (n + 1 - M₀) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hjk : j < k := by omega
        rw [speedRatioAt_eq v hjk hnk]
        have hv_le : v ⟨j, hjk⟩ ≤ v ⟨M₀ - 1, by omega⟩ :=
          hv_mono (show (⟨j, hjk⟩ : Fin k) ≤ ⟨M₀ - 1, by omega⟩ from by change j ≤ M₀ - 1; omega)
        have hdiv_le : v ⟨j, hjk⟩ / v ⟨n, hnk⟩ ≤ v ⟨M₀ - 1, by omega⟩ / v ⟨n, hnk⟩ :=
          (div_le_div_iff_of_pos_right (hv_pos _)).mpr hv_le
        have htail := htail_step le_rfl (by omega : M₀ - 1 ≤ n) hnk
        have hsub_eq : n - (M₀ - 1) = n + 1 - M₀ := by omega
        rw [hsub_eq] at htail
        exact le_trans hdiv_le htail
      rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle_each
    have hp2 :
        ∑ j ∈ Finset.Ico M₀ (n - r + 1), speedRatioAt v j n ≤
          1 / (q ^ (r - 1) * (q - 1)) := by
      have hterm :
          ∑ j ∈ Finset.Ico M₀ (n - r + 1), speedRatioAt v j n ≤
            ∑ j ∈ Finset.Ico M₀ (n - r + 1), (1 / q) ^ (n - j) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        have hjk : j < k := by omega
        rw [speedRatioAt_eq v hjk hnk]
        exact htail_step (by omega) (by omega) hnk
      have hreidx :
          ∑ j ∈ Finset.Ico M₀ (n - r + 1), (1 / q) ^ (n - j) =
            (1 / q) ^ r * ∑ t ∈ Finset.range (n - r + 1 - M₀), (1 / q) ^ t := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ ↦ n - r - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
        · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
        · intro t ht; rw [Finset.mem_range] at ht
          exact ⟨n - r - t, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro j hj; rw [Finset.mem_Ico] at hj; rw [← pow_add]; congr 1; omega
      have hgeom : ∑ t ∈ Finset.range (n - r + 1 - M₀), (1 / q) ^ t ≤ q / (q - 1) :=
        (le_div_iff₀ hq1_pos).mpr (by linarith [geom_inv_sum_le hq_gt1 (n - r + 1 - M₀)])
      refine le_trans hterm ?_
      rw [hreidx]
      calc
        (1 / q) ^ r * ∑ t ∈ Finset.range (n - r + 1 - M₀), (1 / q) ^ t
          ≤ (1 / q) ^ r * (q / (q - 1)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 1 / (q ^ (r - 1) * (q - 1)) := by
            have hr_eq : r = (r - 1) + 1 := by omega
            rw [one_div_pow]
            conv_lhs => rw [hr_eq, pow_succ]
            field_simp [ne_of_gt hq_pos, ne_of_gt hq1_pos]
    exact add_le_add hp1 hp2
  have hsum_all :
      ∑ n ∈ Finset.Ico (M₀ + r) k,
        adjBinom δ r (k - 1 - n) *
          (∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n) ≤
      ((M₀ : ℝ) + ((k - (M₀ + r) : ℕ) : ℝ)) / (q ^ (r - 1) * (q - 1)) := by
    have h1 :
        ∑ n ∈ Finset.Ico (M₀ + r) k,
          adjBinom δ r (k - 1 - n) *
            (∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n) ≤
        ∑ n ∈ Finset.Ico (M₀ + r) k,
          ((M₀ : ℝ) * (1 / q) ^ (n + 1 - M₀) + 1 / (q ^ (r - 1) * (q - 1))) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hnk : n < k := (Finset.mem_Ico.mp hn).2
      have hμ1 := (adjBinom_sandwich_at_lrc (k := k) hr1 (j := k - 1 - n) (by omega)).2.2
      have hrat_nn : 0 ≤ ∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n := by
        refine Finset.sum_nonneg fun j hj ↦ ?_
        have hjk : j < k := by rw [Finset.mem_range] at hj; omega
        rw [speedRatioAt_eq v hjk hnk]
        exact div_nonneg (le_of_lt (hv_pos _)) (le_of_lt (hv_pos _))
      calc
        adjBinom δ r (k - 1 - n) * (∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n)
          ≤ 1 * ((M₀ : ℝ) * (1 / q) ^ (n + 1 - M₀) + 1 / (q ^ (r - 1) * (q - 1))) :=
            mul_le_mul hμ1 (hper_n n hn) hrat_nn zero_le_one
        _ = (M₀ : ℝ) * (1 / q) ^ (n + 1 - M₀) + 1 / (q ^ (r - 1) * (q - 1)) := one_mul _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul] at h1
    have hgeom_n :
        ∑ n ∈ Finset.Ico (M₀ + r) k, (1 / q) ^ (n + 1 - M₀) ≤ 1 / (q ^ (r - 1) * (q - 1)) := by
      have hreidx :
          ∑ n ∈ Finset.Ico (M₀ + r) k, (1 / q) ^ (n + 1 - M₀) =
            (1 / q) ^ (r + 1) * ∑ t ∈ Finset.range (k - (M₀ + r)), (1 / q) ^ t := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun n _ ↦ n - (M₀ + r)) ?_ ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
        · intro a ha b hb h; rw [Finset.mem_Ico] at ha hb; omega
        · intro t ht; rw [Finset.mem_range] at ht
          exact ⟨M₀ + r + t, Finset.mem_Ico.mpr (by omega), by omega⟩
        · intro n hn; rw [Finset.mem_Ico] at hn; rw [← pow_add]; congr 1; omega
      rw [hreidx]
      have hgeom : ∑ t ∈ Finset.range (k - (M₀ + r)), (1 / q) ^ t ≤ q / (q - 1) :=
        (le_div_iff₀ hq1_pos).mpr (by linarith [geom_inv_sum_le hq_gt1 (k - (M₀ + r))])
      have hstep : (1 / q) ^ (r + 1) ≤ (1 / q) ^ r := by
        rw [pow_succ]
        have : 1 / q ≤ 1 := (div_le_one hq_pos).mpr (le_of_lt hq_gt1)
        exact mul_le_of_le_one_right (by positivity) this
      calc
        (1 / q) ^ (r + 1) * ∑ t ∈ Finset.range (k - (M₀ + r)), (1 / q) ^ t
          ≤ (1 / q) ^ r * (q / (q - 1)) :=
            mul_le_mul hstep hgeom (by positivity) (by positivity)
        _ = 1 / (q ^ (r - 1) * (q - 1)) := by
            have hr_eq : r = (r - 1) + 1 := by omega
            rw [one_div_pow]
            conv_lhs => rw [hr_eq, pow_succ]
            field_simp [ne_of_gt hq_pos, ne_of_gt hq1_pos]
    have hmul_M0 := mul_le_mul_of_nonneg_left hgeom_n (Nat.cast_nonneg M₀)
    have hcomb :
        (M₀ : ℝ) * (1 / (q ^ (r - 1) * (q - 1))) +
          ((k - (M₀ + r) : ℕ) : ℝ) * (1 / (q ^ (r - 1) * (q - 1))) =
        ((M₀ : ℝ) + ((k - (M₀ + r) : ℕ) : ℝ)) / (q ^ (r - 1) * (q - 1)) := by ring
    linarith
  have herr_lt :
      2 * δ * (∑ n ∈ Finset.Ico (M₀ + r) k,
        adjBinom δ r (k - 1 - n) *
          (∑ j ∈ Finset.range (n - r + 1), speedRatioAt v j n)) <
      1 / 1000 := by
    have h1 := mul_le_mul_of_nonneg_left hsum_all (by linarith : 0 ≤ 2 * δ)
    have hnum_le : (M₀ : ℝ) + ((k - (M₀ + r) : ℕ) : ℝ) ≤ N := by
      dsimp [N]
      have hnat : M₀ + (k - (M₀ + r)) ≤ k + 1 := by omega
      exact_mod_cast hnat
    have hqp_pos : 0 < q ^ (r - 1) * (q - 1) := lt_of_lt_of_le (by norm_num) hq_prod_5000
    have h2 :
        2 * δ * (((M₀ : ℝ) + ((k - (M₀ + r) : ℕ) : ℝ)) / (q ^ (r - 1) * (q - 1))) ≤
          2 / (q ^ (r - 1) * (q - 1)) := by
      dsimp [δ]
      have hrew_lhs : 2 * (1 / N) * (((M₀ : ℝ) + ((k - (M₀ + r) : ℕ) : ℝ)) / (q ^ (r - 1) * (q - 1))) =
          (2 * ((M₀ : ℝ) + ((k - (M₀ + r) : ℕ) : ℝ))) / (N * (q ^ (r - 1) * (q - 1))) := by
        field_simp [ne_of_gt hN_pos, ne_of_gt hqp_pos]
      rw [hrew_lhs, div_le_div_iff₀ (mul_pos hN_pos hqp_pos) hqp_pos]
      nlinarith
    have h3 : 2 / (q ^ (r - 1) * (q - 1)) ≤ 2 / 5000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq_prod_5000
    linarith
  linarith

end TruthMines.LonelyRunnerShiftedLacunary

