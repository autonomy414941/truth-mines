module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public import TruthMines.Core.Geometry.UnitCircleDistance

public import Mathlib.Data.Set.Card
public import TruthMines.Results.LonelyRunnerShiftedLacunary.NonDyadicLacunaryMeasure

open TruthMines.Core.Geometry.UnitCircleDistance

set_option autoImplicit false

/-!
# Shifted `C = 1` Per-Dyadic-Block Lonely Runner Bound (`|T ∩ (2^j, 2^{j+1}]| ≤ 1`)

Machine-checked improvement over the `C = 1` per-dyadic-block Lonely Runner bound of
M. Rosenfeld and A. Shen, *Local obstructions in sequences revisited*
(`arXiv:2503.20529v1`, Mar 2025, Section 7, Theorem 9 worked example at `C = 1, k = 6`, p. 12),
under their **exact per-dyadic-block multiplicity hypothesis**
`∀ j : ℤ, |T ∩ (2^j, 2^{j+1}]| ≤ 1`, extended simultaneously to **arbitrary real phase shifts**
`s_v ∈ ℝ`:

- **Shifted `C = 1` Base-`8` Multi-Cut Nested-Interval Bound (`δ = 3 / 125 = 0.024 > 1 / 64`,
  `per_dyadic_block_1_real_shifted_loneliness`, `per_dyadic_block_1_int_shifted_loneliness`)**:
  Under `∀ j : ℤ, |T ∩ (2^j, 2^{j+1}]| ≤ 1`, Rosenfeld and Shen (`arXiv:2503.20529v1`,
  Theorem 9 worked example at `C = 1, k = 6`, p. 12) establish unshifted `δ = 1 / 64 = 0.015625`
  (and Theorem 8's `β`-condition does not hold at `k = 5`). Grouping three consecutive dyadic
  blocks into base-`8` superblocks of scaled window `L = (1 + δ) / 4 = 32 / 125` limits strictly
  interior cuts to at most `1 + 1 + 2 = 4` (`≤ 5` surviving pieces) and total bad-set measure
  loss to `< 4 δ`, leaving a closed good subinterval of length `≥ L / 8` at every scale and
  establishing **`δ = 3 / 125 = 0.024`** (`192 / 125 = 1.536×` larger than `1 / 64`) uniformly
  over all real shifts `s` for arbitrary (finite or infinite) `T ⊆ [t₀, ∞) ⊂ ℝ_{>0}` (`t₀ > 0`)
  and arbitrary `T ⊆ ℤ_{>0}` (`θ ∈ [0, 1)`).
-/

@[expose] public section

namespace TruthMines.LonelyRunnerShiftedLacunary

open scoped BigOperators
open MeasureTheory Set

/-! ### Base-`8` Multi-Cut Nested-Interval Engine for `C = 1` (`δ = 3 / 125`) -/

private def pdUnion : List (ℝ × ℝ) → Set ℝ
  | [] => ∅
  | p :: ps => Set.Icc p.1 p.2 ∪ pdUnion ps

private def pdLen : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p :: ps => (p.2 - p.1) + pdLen ps

private lemma mem_pdUnion {t : ℝ} {L : List (ℝ × ℝ)} :
    t ∈ pdUnion L ↔ ∃ p ∈ L, t ∈ Set.Icc p.1 p.2 := by
  induction L with
  | nil => simp [pdUnion]
  | cons p ps ih =>
      simp only [pdUnion, Set.mem_union, ih, List.mem_cons]
      constructor
      · rintro (hp | ⟨q, hq, htq⟩)
        · exact ⟨p, Or.inl rfl, hp⟩
        · exact ⟨q, Or.inr hq, htq⟩
      · rintro ⟨q, rfl | hq, htq⟩
        · exact Or.inl htq
        · exact Or.inr ⟨q, hq, htq⟩

private lemma measurableSet_pdUnion (L : List (ℝ × ℝ)) : MeasurableSet (pdUnion L) := by
  induction L with
  | nil => exact MeasurableSet.empty
  | cons _ ps ih => exact measurableSet_Icc.union ih

private lemma pdLen_nonneg {L : List (ℝ × ℝ)} (h : ∀ p ∈ L, p.1 ≤ p.2) : 0 ≤ pdLen L := by
  induction L with
  | nil => simp [pdLen]
  | cons p ps ih =>
      simp only [pdLen]
      exact add_nonneg (sub_nonneg.mpr (h p List.mem_cons_self))
        (ih fun q hq ↦ h q (List.mem_cons_of_mem p hq))

private lemma volume_pdUnion_eq {L : List (ℝ × ℝ)}
    (hle : ∀ p ∈ L, p.1 ≤ p.2)
    (hpair : L.Pairwise (fun p q ↦ Disjoint (Set.Icc p.1 p.2) (Set.Icc q.1 q.2))) :
    volume (pdUnion L) = ENNReal.ofReal (pdLen L) := by
  induction L with
  | nil => simp [pdUnion, pdLen]
  | cons p ps ih =>
      rcases List.pairwise_cons.mp hpair with ⟨hd_head, hp_tail⟩
      have hle_tail : ∀ q ∈ ps, q.1 ≤ q.2 := fun q hq ↦ hle q (List.mem_cons_of_mem p hq)
      have hdisj : Disjoint (Set.Icc p.1 p.2) (pdUnion ps) := by
        rw [Set.disjoint_left]
        intro t htp htps
        rcases mem_pdUnion.mp htps with ⟨q, hq, htq⟩
        exact Set.disjoint_left.mp (hd_head q hq) htp htq
      simp only [pdUnion, pdLen]
      rw [measure_union hdisj (measurableSet_pdUnion ps), Real.volume_Icc, ih hle_tail hp_tail,
        ENNReal.ofReal_add (sub_nonneg.mpr (hle p List.mem_cons_self)) (pdLen_nonneg hle_tail)]

/-- Non-degenerate pairwise-disjoint closed subintervals of `[a, b]`. -/
private def IsSubIntervalList (a b : ℝ) (L : List (ℝ × ℝ)) : Prop :=
  (∀ p ∈ L, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b) ∧
    L.Pairwise (fun p q ↦ Disjoint (Set.Icc p.1 p.2) (Set.Icc q.1 q.2))

private noncomputable def punchOpenOne (l r : ℝ) (p : ℝ × ℝ) : List (ℝ × ℝ) := by
  classical
  exact (if p.1 < min p.2 l then [(p.1, min p.2 l)] else []) ++
    (if max p.1 r < p.2 then [(max p.1 r, p.2)] else [])

private noncomputable def punchOpenList (l r : ℝ) (L : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  L.flatMap (punchOpenOne l r)

private lemma punchOpenOne_props {a b l r : ℝ} {p : ℝ × ℝ}
    (hlr : l < r) (hp : a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b) :
    (∀ q ∈ punchOpenOne l r p,
      a ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ b ∧ Set.Icc q.1 q.2 ⊆ Set.Icc p.1 p.2 ∧
        Disjoint (Set.Icc q.1 q.2) (Set.Ioo l r)) ∧
      (punchOpenOne l r p).Pairwise (fun q₁ q₂ ↦ Disjoint (Set.Icc q₁.1 q₁.2) (Set.Icc q₂.1 q₂.2)) ∧
      (∀ t ∈ Set.Icc p.1 p.2, t ∉ pdUnion (punchOpenOne l r p) → t ∈ Set.Icc l r) ∧
      ((punchOpenOne l r p).length ≤ 1 ∨
        ((punchOpenOne l r p).length = 2 ∧ p.1 < l ∧ r < p.2)) := by
  classical
  dsimp [punchOpenOne]
  by_cases h1 : p.1 < min p.2 l <;> by_cases h2 : max p.1 r < p.2 <;>
    simp only [h1, h2, ↓reduceIte]
  · simp only [List.singleton_append]
    have hpl : p.1 < l := lt_of_lt_of_le h1 (min_le_right _ _)
    have hrp : r < p.2 := lt_of_le_of_lt (le_max_right _ _) h2
    have hmin_eq : min p.2 l = l := min_eq_right (le_of_lt (lt_trans hlr hrp))
    have hmax_eq : max p.1 r = r := max_eq_right (le_of_lt (lt_trans hpl hlr))
    refine ⟨?_, ?_, ?_, Or.inr ⟨rfl, hpl, hrp⟩⟩
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · refine ⟨hp.1, h1, le_trans (min_le_left _ _) hp.2.2,
          fun t ht ↦ ⟨ht.1, le_trans ht.2 (min_le_left _ _)⟩, ?_⟩
        rw [Set.disjoint_left]
        intro t ht htoo
        linarith [ht.2, min_le_right p.2 l, htoo.1]
      · refine ⟨le_trans hp.1 (le_max_left _ _), h2, hp.2.2,
          fun t ht ↦ ⟨le_trans (le_max_left _ _) ht.1, ht.2⟩, ?_⟩
        rw [Set.disjoint_left]
        intro t ht htoo
        linarith [ht.1, le_max_right p.1 r, htoo.2]
    · rw [List.pairwise_cons]
      refine ⟨fun q hq ↦ ?_, List.pairwise_singleton _ _⟩
      simp only [List.mem_singleton] at hq
      subst hq
      rw [Set.disjoint_left]
      intro t ht1 ht2
      linarith [ht1.2, min_le_right p.2 l, ht2.1, le_max_right p.1 r]
    · intro t htp hnot
      simp only [pdUnion, Set.mem_union, Set.mem_empty_iff_false, or_false,
        hmin_eq, hmax_eq, Set.mem_Icc, not_or, not_and_or, not_le] at hnot
      refine ⟨?_, ?_⟩
      · rcases hnot.1 with hlt | hgt
        · exfalso; linarith [htp.1]
        · exact le_of_lt hgt
      · rcases hnot.2 with hlt | hgt
        · exact le_of_lt hlt
        · exfalso; linarith [htp.2]
  · simp only [List.append_nil]
    have hp2_le_r : p.2 ≤ r := by
      by_contra hgt
      exact h2 (max_lt hp.2.1 (not_le.mp hgt))
    refine ⟨?_, List.pairwise_singleton _ _, ?_, Or.inl (by simp)⟩
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      refine ⟨hp.1, h1, le_trans (min_le_left _ _) hp.2.2,
        fun t ht ↦ ⟨ht.1, le_trans ht.2 (min_le_left _ _)⟩, ?_⟩
      rw [Set.disjoint_left]
      intro t ht htoo
      linarith [ht.2, min_le_right p.2 l, htoo.1]
    · intro t htp hnot
      simp only [pdUnion, Set.mem_union, Set.mem_empty_iff_false, or_false,
        Set.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with hlt | hgt
      · exfalso; linarith [htp.1]
      · by_cases hpl : p.2 ≤ l
        · rw [min_eq_left hpl] at hgt
          exfalso; linarith [htp.2]
        · rw [min_eq_right (le_of_lt (not_le.mp hpl))] at hgt
          exact ⟨le_of_lt hgt, le_trans htp.2 hp2_le_r⟩
  · simp only [List.nil_append]
    have hl_le_p1 : l ≤ p.1 := by
      by_contra hlt
      exact h1 (lt_min hp.2.1 (not_le.mp hlt))
    refine ⟨?_, List.pairwise_singleton _ _, ?_, Or.inl (by simp)⟩
    · intro q hq
      simp only [List.mem_singleton] at hq
      subst hq
      refine ⟨le_trans hp.1 (le_max_left _ _), h2, hp.2.2,
        fun t ht ↦ ⟨le_trans (le_max_left _ _) ht.1, ht.2⟩, ?_⟩
      rw [Set.disjoint_left]
      intro t ht htoo
      linarith [ht.1, le_max_right p.1 r, htoo.2]
    · intro t htp hnot
      simp only [pdUnion, Set.mem_union, Set.mem_empty_iff_false, or_false,
        Set.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with hlt | hgt
      · by_cases hrp : p.1 ≤ r
        · rw [max_eq_right hrp] at hlt
          exact ⟨le_trans hl_le_p1 htp.1, le_of_lt hlt⟩
        · rw [max_eq_left (le_of_lt (not_le.mp hrp))] at hlt
          exfalso; linarith [htp.1]
      · exfalso; linarith [htp.2]
  · simp only [List.append_nil]
    have hl_le_p1 : l ≤ p.1 := by
      by_contra hlt
      exact h1 (lt_min hp.2.1 (not_le.mp hlt))
    have hp2_le_r : p.2 ≤ r := by
      by_contra hgt
      exact h2 (max_lt hp.2.1 (not_le.mp hgt))
    refine ⟨by simp, List.Pairwise.nil, ?_, Or.inl (by simp)⟩
    intro t htp _
    exact ⟨le_trans hl_le_p1 htp.1, le_trans htp.2 hp2_le_r⟩
private lemma mem_pdUnion_flatMap {t : ℝ} {L : List (ℝ × ℝ)} {f : ℝ × ℝ → List (ℝ × ℝ)} :
    t ∈ pdUnion (L.flatMap f) ↔ ∃ p ∈ L, t ∈ pdUnion (f p) := by
  simp only [mem_pdUnion, List.mem_flatMap]
  constructor
  · rintro ⟨q, ⟨p, hp, hqp⟩, htq⟩
    exact ⟨p, hp, q, hqp, htq⟩
  · rintro ⟨p, hp, q, hqp, htq⟩
    exact ⟨q, ⟨p, hp, hqp⟩, htq⟩

private lemma punchOpenList_props {a b l r : ℝ} {L : List (ℝ × ℝ)}
    (hlr : l < r) (hL : IsSubIntervalList a b L) :
    IsSubIntervalList a b (punchOpenList l r L) ∧
      pdUnion (punchOpenList l r L) ⊆ pdUnion L ∧
      (∀ t ∈ pdUnion (punchOpenList l r L), t ∉ Set.Ioo l r) ∧
      (∀ t ∈ pdUnion L, t ∉ pdUnion (punchOpenList l r L) → t ∈ Set.Icc l r) ∧
      (punchOpenList l r L).length ≤ L.length + (if a < l ∧ r < b then 1 else 0) := by
  rcases hL with ⟨hbnd, hpair⟩
  have hone := fun p (hp : p ∈ L) ↦ punchOpenOne_props hlr (hbnd p hp)
  have hvalid : IsSubIntervalList a b (punchOpenList l r L) := by
    refine ⟨?_, ?_⟩
    · intro q hq
      simp only [punchOpenList, List.mem_flatMap] at hq
      rcases hq with ⟨p, hp, hqp⟩
      have hq_pr := (hone p hp).1 q hqp
      exact ⟨hq_pr.1, hq_pr.2.1, hq_pr.2.2.1⟩
    · simp only [punchOpenList]
      induction L with
      | nil => simp
      | cons p ps ih =>
          rcases List.pairwise_cons.mp hpair with ⟨hdisj_p, hpair_ps⟩
          have hbnd_ps := fun q hq ↦ hbnd q (List.mem_cons_of_mem p hq)
          have hone_ps := fun q hq ↦ hone q (List.mem_cons_of_mem p hq)
          rw [List.flatMap_cons, List.pairwise_append]
          refine ⟨(hone p List.mem_cons_self).2.1, ih hbnd_ps hpair_ps hone_ps, ?_⟩
          intro q₁ hq1 q₂ hq2
          rw [List.mem_flatMap] at hq2
          rcases hq2 with ⟨p₂, hp2, hqp2⟩
          exact Disjoint.mono
            ((hone p List.mem_cons_self).1 q₁ hq1).2.2.2.1
            ((hone_ps p₂ hp2).1 q₂ hqp2).2.2.2.1
            (hdisj_p p₂ hp2)
  have htail_aux : ∀ (M : List (ℝ × ℝ)),
      (∀ q ∈ M, a ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ b) →
      (∀ q ∈ M, ¬ (q.1 < l ∧ r < q.2)) →
      (M.flatMap (punchOpenOne l r)).length ≤ M.length := by
    intro M hMb hMnot
    induction M with
    | nil => simp
    | cons q qs ihM =>
        have hq_one := punchOpenOne_props hlr (hMb q List.mem_cons_self)
        have hq_le1 : (punchOpenOne l r q).length ≤ 1 := by
          rcases hq_one.2.2.2 with h1 | ⟨_, h2, h3⟩
          · exact h1
          · exact False.elim (hMnot q List.mem_cons_self ⟨h2, h3⟩)
        have hihM := ihM
          (fun u hu ↦ hMb u (List.mem_cons_of_mem q hu))
          (fun u hu ↦ hMnot u (List.mem_cons_of_mem q hu))
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        omega
  have hlen_le :
      (punchOpenList l r L).length ≤ L.length + (if a < l ∧ r < b then 1 else 0) := by
    simp only [punchOpenList]
    clear hvalid hone
    induction L with
    | nil => simp
    | cons p ps ih =>
        rcases List.pairwise_cons.mp hpair with ⟨hdisj_p, hpair_ps⟩
        have hbnd_ps : ∀ q ∈ ps, a ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ b :=
          fun q hq ↦ hbnd q (List.mem_cons_of_mem p hq)
        have hp_one := punchOpenOne_props hlr (hbnd p List.mem_cons_self)
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        rcases hp_one.2.2.2 with hle1 | ⟨heq2, hpl, hrp⟩
        · have hih := ih hbnd_ps hpair_ps
          omega
        · have hal : a < l := lt_of_le_of_lt (hbnd p List.mem_cons_self).1 hpl
          have hrb : r < b := lt_of_lt_of_le hrp (hbnd p List.mem_cons_self).2.2
          have hnot_ps : ∀ q ∈ ps, ¬ (q.1 < l ∧ r < q.2) := by
            intro q hq ⟨hql, hrq⟩
            have hlp : l ∈ Set.Icc p.1 p.2 := ⟨le_of_lt hpl, le_of_lt (lt_trans hlr hrp)⟩
            have hlq : l ∈ Set.Icc q.1 q.2 := ⟨le_of_lt hql, le_of_lt (lt_trans hlr hrq)⟩
            exact Set.disjoint_left.mp (hdisj_p q hq) hlp hlq
          have htail := htail_aux ps hbnd_ps hnot_ps
          rw [heq2]
          simp only [hal, hrb, and_self, ↓reduceIte]
          omega
  refine ⟨hvalid, ?_, ?_, ?_, hlen_le⟩
  · intro t ht
    rw [punchOpenList, mem_pdUnion_flatMap] at ht
    rcases ht with ⟨p, hp, htp⟩
    rw [mem_pdUnion] at htp ⊢
    rcases htp with ⟨q, hqp, htq⟩
    exact ⟨p, hp, ((hone p hp).1 q hqp).2.2.2.1 htq⟩
  · intro t ht hmem_oo
    rw [punchOpenList, mem_pdUnion_flatMap] at ht
    rcases ht with ⟨p, hp, htp⟩
    rw [mem_pdUnion] at htp
    rcases htp with ⟨q, hqp, htq⟩
    exact Set.disjoint_left.mp ((hone p hp).1 q hqp).2.2.2.2 htq hmem_oo
  · intro t htL hnot
    rw [mem_pdUnion] at htL
    rcases htL with ⟨p, hp, htp⟩
    apply (hone p hp).2.2.1 t htp
    intro hmem_p
    apply hnot
    rw [punchOpenList, mem_pdUnion_flatMap]
    exact ⟨p, hp, hmem_p⟩

private noncomputable def punchIntList (v s δ : ℝ) : List ℤ → List (ℝ × ℝ) → List (ℝ × ℝ)
  | [], L => L
  | m :: ms, L =>
      punchIntList v s δ ms
        (punchOpenList (((m : ℝ) - δ - s) / v) (((m : ℝ) + δ - s) / v) L)

private lemma punchIntList_props {a b v s δ : ℝ} (hv : 0 < v) (hδ : 0 < δ)
    (ms : List ℤ) {L : List (ℝ × ℝ)} (hL : IsSubIntervalList a b L) :
    IsSubIntervalList a b (punchIntList v s δ ms L) ∧
      pdUnion (punchIntList v s δ ms L) ⊆ pdUnion L ∧
      (∀ m ∈ ms, ∀ t ∈ pdUnion (punchIntList v s δ ms L),
        t ∉ Set.Ioo (((m : ℝ) - δ - s) / v) (((m : ℝ) + δ - s) / v)) ∧
      (∀ t ∈ pdUnion L, t ∉ pdUnion (punchIntList v s δ ms L) →
        distInt (v * t + s) ≤ δ) ∧
      (punchIntList v s δ ms L).length ≤ L.length +
        (ms.filter fun m : ℤ ↦
          decide (a < ((m : ℝ) - δ - s) / v ∧ ((m : ℝ) + δ - s) / v < b)).length := by
  induction ms generalizing L with
  | nil =>
      refine ⟨hL, Set.Subset.rfl, by simp, ?_, by simp [punchIntList]⟩
      intro t ht hnot
      exact False.elim (hnot ht)
  | cons m ms ih =>
      set l := ((m : ℝ) - δ - s) / v
      set r := ((m : ℝ) + δ - s) / v
      have hlr : l < r := (div_lt_div_iff_of_pos_right hv).mpr (by linarith)
      rcases punchOpenList_props hlr hL with ⟨hL1, hsub1, hdisj1, hrem1, hlen1⟩
      rcases ih hL1 with ⟨hL2, hsub2, hdisj2, hrem2, hlen2⟩
      simp only [punchIntList]
      refine ⟨hL2, Set.Subset.trans hsub2 hsub1, ?_, ?_, ?_⟩
      · intro m' hm' t ht
        rcases List.mem_cons.mp hm' with rfl | htail
        · exact hdisj1 t (hsub2 ht)
        · exact hdisj2 m' htail t ht
      · intro t htL hnot2
        by_cases ht1 : t ∈ pdUnion (punchOpenList l r L)
        · exact hrem2 t ht1 hnot2
        · have hIcc := hrem1 t htL ht1
          have hlow : (m : ℝ) - δ - s ≤ v * t := by
            have h1 : l ≤ t := hIcc.1
            rwa [div_le_iff₀ hv, mul_comm] at h1
          have hhigh : v * t ≤ (m : ℝ) + δ - s := by
            have h2 : t ≤ r := hIcc.2
            rwa [le_div_iff₀ hv, mul_comm] at h2
          refine le_trans (distInt_le_abs_sub_int (v * t + s) m) ?_
          rw [abs_le]
          constructor <;> linarith
      · rw [List.filter_cons]
        change (punchIntList v s δ ms (punchOpenList l r L)).length ≤
          L.length +
            (if decide (a < l ∧ r < b) = true then
              m :: ms.filter (fun m' : ℤ ↦ decide (a < ((m' : ℝ) - δ - s) / v ∧ ((m' : ℝ) + δ - s) / v < b))
            else
              ms.filter (fun m' : ℤ ↦ decide (a < ((m' : ℝ) - δ - s) / v ∧ ((m' : ℝ) + δ - s) / v < b))).length
        by_cases hcond : a < l ∧ r < b
        · have hd : decide (a < l ∧ r < b) = true := decide_eq_true hcond
          simp only [hcond, and_self, ↓reduceIte] at hlen1
          simp only [hd, ↓reduceIte, List.length_cons]
          omega
        · have hd : decide (a < l ∧ r < b) = false := decide_eq_false hcond
          simp only [hcond, ↓reduceIte] at hlen1
          simp only [hd, Bool.false_eq_true, ↓reduceIte]
          omega

private noncomputable def punchRunner (a b v s δ : ℝ) (L : List (ℝ × ℝ)) : List (ℝ × ℝ) := by
  classical
  exact punchIntList v s δ
    (Finset.Icc ⌊v * a + s - δ⌋ ⌈v * b + s + δ⌉).toList L

private lemma punchRunner_props {a b v s δ : ℝ} {L : List (ℝ × ℝ)}
    (hv : 0 < v) (hδ : 0 < δ) (hL : IsSubIntervalList a b L) :
    IsSubIntervalList a b (punchRunner a b v s δ L) ∧
      pdUnion (punchRunner a b v s δ L) ⊆ pdUnion L ∧
      (∀ t ∈ pdUnion (punchRunner a b v s δ L), δ ≤ distInt (v * t + s)) ∧
      (∀ t ∈ pdUnion L, t ∉ pdUnion (punchRunner a b v s δ L) →
        distInt (v * t + s) ≤ δ) ∧
      (punchRunner a b v s δ L).length ≤ L.length +
        ((Finset.Icc ⌊v * a + s - δ⌋ ⌈v * b + s + δ⌉).filter fun m : ℤ ↦
          a < ((m : ℝ) - δ - s) / v ∧ ((m : ℝ) + δ - s) / v < b).card := by
  classical
  set S := Finset.Icc ⌊v * a + s - δ⌋ ⌈v * b + s + δ⌉
  rcases punchIntList_props hv hδ S.toList hL with ⟨hvalid, hsub, hno_oo, hrem, hlen⟩
  refine ⟨hvalid, hsub, ?_, hrem, ?_⟩
  · intro t ht
    have htab : t ∈ Set.Icc a b := by
      rcases mem_pdUnion.mp ht with ⟨q, hq, htq⟩
      have hqb := hvalid.1 q hq
      exact ⟨le_trans hqb.1 htq.1, le_trans htq.2 hqb.2.2⟩
    rw [le_distInt_iff_forall_int]
    intro z
    by_cases hzS : z ∈ S
    · have hnot_oo := hno_oo z (Finset.mem_toList.mpr hzS) t ht
      by_contra hlt_abs
      have habs : |(v * t + s) - (z : ℝ)| < δ := not_le.mp hlt_abs
      rw [abs_lt] at habs
      apply hnot_oo
      refine ⟨?_, ?_⟩
      · rw [div_lt_iff₀ hv]; linarith
      · rw [lt_div_iff₀ hv]; linarith
    · simp only [S, Finset.mem_Icc, not_and_or, not_le] at hzS
      rcases hzS with hlt_fl | hgt_cl
      · have hz_le : (z : ℝ) ≤ (⌊v * a + s - δ⌋ : ℝ) - 1 := by
          have hz1 : z + 1 ≤ ⌊v * a + s - δ⌋ := by omega
          have hzr : (z : ℝ) + 1 ≤ (⌊v * a + s - δ⌋ : ℝ) := by exact_mod_cast hz1
          linarith
        have hfl_le : (⌊v * a + s - δ⌋ : ℝ) ≤ v * a + s - δ := Int.floor_le _
        have hvat : v * a ≤ v * t := mul_le_mul_of_nonneg_left htab.1 (le_of_lt hv)
        exact le_trans (by linarith) (le_abs_self ((v * t + s) - (z : ℝ)))
      · have hz_ge : (⌈v * b + s + δ⌉ : ℝ) + 1 ≤ (z : ℝ) := by
          have hz1 : ⌈v * b + s + δ⌉ + 1 ≤ z := by omega
          exact_mod_cast hz1
        have hcl_ge : v * b + s + δ ≤ (⌈v * b + s + δ⌉ : ℝ) := Int.le_ceil _
        have hvtb : v * t ≤ v * b := mul_le_mul_of_nonneg_left htab.2 (le_of_lt hv)
        rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self ((z : ℝ) - (v * t + s)))
  · have hcard :
        (S.toList.filter fun m : ℤ ↦
          decide (a < ((m : ℝ) - δ - s) / v ∧ ((m : ℝ) + δ - s) / v < b)).length ≤
        (S.filter fun m : ℤ ↦
          a < ((m : ℝ) - δ - s) / v ∧ ((m : ℝ) + δ - s) / v < b).card := by
      have hnd : (S.toList.filter fun m : ℤ ↦
          decide (a < ((m : ℝ) - δ - s) / v ∧ ((m : ℝ) + δ - s) / v < b)).Nodup :=
        (Finset.nodup_toList S).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      apply Finset.card_le_card
      intro m hm
      rw [List.mem_toFinset, List.mem_filter, Finset.mem_toList, decide_eq_true_eq] at hm
      exact Finset.mem_filter.mpr hm
    dsimp only [punchRunner, S] at hlen hcard ⊢
    omega

private lemma interior_cuts_card_le_one {a b v s δ : ℝ}
    (hv : 0 < v) (hspan : v * (b - a) - 2 * δ ≤ 1) :
    ((Finset.Icc ⌊v * a + s - δ⌋ ⌈v * b + s + δ⌉).filter fun m : ℤ ↦
      a < ((m : ℝ) - δ - s) / v ∧ ((m : ℝ) + δ - s) / v < b).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
  simp only [Finset.mem_filter] at hm₁ hm₂
  have h1l : v * a + s + δ < (m₁ : ℝ) := by
    have h := (lt_div_iff₀ hv).mp hm₁.2.1; linarith
  have h1r : (m₁ : ℝ) < v * b + s - δ := by
    have h := (div_lt_iff₀ hv).mp hm₁.2.2; linarith
  have h2l : v * a + s + δ < (m₂ : ℝ) := by
    have h := (lt_div_iff₀ hv).mp hm₂.2.1; linarith
  have h2r : (m₂ : ℝ) < v * b + s - δ := by
    have h := (div_lt_iff₀ hv).mp hm₂.2.2; linarith
  have hdiff1 : ((m₁ - m₂ : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
  have hdiff2 : ((m₂ - m₁ : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
  have hi1 : m₁ - m₂ < 1 := Int.cast_lt.mp hdiff1
  have hi2 : m₂ - m₁ < 1 := Int.cast_lt.mp hdiff2
  omega

private lemma interior_cuts_card_le_two {a b v s δ : ℝ}
    (hv : 0 < v) (hspan : v * (b - a) - 2 * δ ≤ 2) :
    ((Finset.Icc ⌊v * a + s - δ⌋ ⌈v * b + s + δ⌉).filter fun m : ℤ ↦
      a < ((m : ℝ) - δ - s) / v ∧ ((m : ℝ) + δ - s) / v < b).card ≤ 2 := by
  set F := (Finset.Icc ⌊v * a + s - δ⌋ ⌈v * b + s + δ⌉).filter fun m : ℤ ↦
    a < ((m : ℝ) - δ - s) / v ∧ ((m : ℝ) + δ - s) / v < b
  by_cases hne : F.Nonempty
  · set m_min := F.min' hne
    set m_max := F.max' hne
    have hmin_mem : m_min ∈ F := Finset.min'_mem F hne
    have hmax_mem : m_max ∈ F := Finset.max'_mem F hne
    simp only [F, Finset.mem_filter] at hmin_mem hmax_mem
    have hmin_l : v * a + s + δ < (m_min : ℝ) := by
      have h := (lt_div_iff₀ hv).mp hmin_mem.2.1; linarith
    have hmax_r : (m_max : ℝ) < v * b + s - δ := by
      have h := (div_lt_iff₀ hv).mp hmax_mem.2.2; linarith
    have hdiff : ((m_max - m_min : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith
    have hi : m_max - m_min < 2 := Int.cast_lt.mp hdiff
    have hsub : F ⊆ Finset.Icc m_min (m_min + 1) := by
      intro m hm
      have h1 : m_min ≤ m := Finset.min'_le F m hm
      have h2 : m ≤ m_max := Finset.le_max' F m hm
      exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    refine le_trans (Finset.card_le_card hsub) ?_
    have hpair : Finset.Icc m_min (m_min + 1) = {m_min, m_min + 1} := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hpair]
    exact Finset.card_insert_le _ _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

private lemma volume_bad_c1_sub0 {a b P v s : ℝ}
    (hP : 0 < P) (hab : b - a = (32 / 125 : ℝ) / P)
    (hv_low : P < v) (hv_high : v ≤ 2 * P) :
    volume {t ∈ Set.Icc a b | distInt (v * t + s) ≤ (3 / 125 : ℝ)} ≤
      ENNReal.ofReal ((6 / 125 : ℝ) / P) := by
  have hv : 0 < v := lt_trans hP hv_low
  set δ : ℝ := 3 / 125
  set m₀ : ℤ := ⌊v * b + s + δ⌋
  have hm₀_le : (m₀ : ℝ) ≤ v * b + s + δ := Int.floor_le _
  have hv_span : v * (b - a) ≤ 64 / 125 := by
    rw [hab]
    have h1 : v * ((32 / 125 : ℝ) / P) ≤ (2 * P) * ((32 / 125 : ℝ) / P) :=
      mul_le_mul_of_nonneg_right hv_high (by positivity)
    have h2 : (2 * P) * ((32 / 125 : ℝ) / P) = 64 / 125 := by field_simp [ne_of_gt hP]; ring
    linarith
  have hsub :
      {t ∈ Set.Icc a b | distInt (v * t + s) ≤ δ} ⊆
        Set.Icc (((m₀ : ℝ) - δ - s) / v) (((m₀ : ℝ) + δ - s) / v) := by
    intro t ⟨⟨hat, htb⟩, hdist⟩
    rcases exists_abs_sub_int_eq_distInt (v * t + s) with ⟨z, hz⟩
    have habs : |(v * t + s) - (z : ℝ)| ≤ δ := by linarith
    rw [abs_le] at habs
    have hvat : v * a ≤ v * t := mul_le_mul_of_nonneg_left hat (le_of_lt hv)
    have hvtb : v * t ≤ v * b := mul_le_mul_of_nonneg_left htb (le_of_lt hv)
    have hz_upper : z ≤ m₀ := Int.le_floor.mpr (by linarith)
    have hz_lower : m₀ - 1 < z := by
      apply Int.cast_lt (R := ℝ).mp
      push_cast
      have hvba : v * b - v * a ≤ 64 / 125 := by rw [← mul_sub]; exact hv_span
      dsimp [δ] at hm₀_le habs
      linarith
    have hzeq : z = m₀ := by omega
    subst hzeq
    refine ⟨(div_le_iff₀ hv).mpr (by linarith), (le_div_iff₀ hv).mpr (by linarith)⟩
  refine le_trans (measure_mono hsub) ?_
  rw [Real.volume_Icc]
  apply ENNReal.ofReal_le_ofReal
  have hdiff : ((m₀ : ℝ) + δ - s) / v - ((m₀ : ℝ) - δ - s) / v = (6 / 125 : ℝ) / v := by
    dsimp [δ]; field_simp [ne_of_gt hv]; ring
  rw [hdiff]
  exact div_le_div_of_nonneg_left (by norm_num) hP (le_of_lt hv_low)

private lemma volume_bad_c1_sub1 {a b P v s : ℝ}
    (hP : 0 < P) (hab : b - a = (32 / 125 : ℝ) / P)
    (hv_low : 2 * P < v) (hv_high : v ≤ 4 * P) :
    volume {t ∈ Set.Icc a b | distInt (v * t + s) ≤ (3 / 125 : ℝ)} ≤
      ENNReal.ofReal ((3 / 125 : ℝ) / P) := by
  have hv : 0 < v := lt_trans (by positivity) hv_low
  set δ : ℝ := 3 / 125
  set m₀ : ℤ := ⌊v * b + s + δ⌋
  have hm₀_le : (m₀ : ℝ) ≤ v * b + s + δ := Int.floor_le _
  have hv_span : v * (b - a) ≤ 128 / 125 := by
    rw [hab]
    have h1 : v * ((32 / 125 : ℝ) / P) ≤ (4 * P) * ((32 / 125 : ℝ) / P) :=
      mul_le_mul_of_nonneg_right hv_high (by positivity)
    have h2 : (4 * P) * ((32 / 125 : ℝ) / P) = 128 / 125 := by field_simp [ne_of_gt hP]; ring
    linarith
  let Lf (k : ℤ) : ℝ := max a (((k : ℝ) - δ - s) / v)
  let Rf (k : ℤ) : ℝ := min b (((k : ℝ) + δ - s) / v)
  have hsub :
      {t ∈ Set.Icc a b | distInt (v * t + s) ≤ δ} ⊆
        Set.Icc (Lf (m₀ - 1)) (Rf (m₀ - 1)) ∪ Set.Icc (Lf m₀) (Rf m₀) := by
    intro t ⟨⟨hat, htb⟩, hdist⟩
    rcases exists_abs_sub_int_eq_distInt (v * t + s) with ⟨z, hz⟩
    have habs : |(v * t + s) - (z : ℝ)| ≤ δ := by linarith
    rw [abs_le] at habs
    have hvat : v * a ≤ v * t := mul_le_mul_of_nonneg_left hat (le_of_lt hv)
    have hvtb : v * t ≤ v * b := mul_le_mul_of_nonneg_left htb (le_of_lt hv)
    have hz_upper : z ≤ m₀ := Int.le_floor.mpr (by linarith)
    have hz_lower : m₀ - 2 < z := by
      apply Int.cast_lt (R := ℝ).mp
      push_cast
      have hvba : v * b - v * a ≤ 128 / 125 := by rw [← mul_sub]; exact hv_span
      dsimp [δ] at hm₀_le habs
      linarith
    have hin : ∀ k : ℤ, z = k → t ∈ Set.Icc (Lf k) (Rf k) := fun k hk ↦ by
      subst hk
      exact ⟨max_le hat ((div_le_iff₀ hv).mpr (by linarith)),
        le_min htb ((le_div_iff₀ hv).mpr (by linarith))⟩
    rcases (by omega : z = m₀ - 1 ∨ z = m₀) with h1 | h0
    · exact Or.inl (hin (m₀ - 1) h1)
    · exact Or.inr (hin m₀ h0)
  have hofReal_max : ∀ x : ℝ, ENNReal.ofReal x = ENNReal.ofReal (max 0 x) := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_right hx]
    · rw [max_eq_left hx, ENNReal.ofReal_of_nonpos hx, ENNReal.ofReal_zero]
  refine le_trans (measure_mono hsub) (le_trans (measure_union_le _ _) ?_)
  rw [Real.volume_Icc, Real.volume_Icc, hofReal_max (Rf (m₀ - 1) - Lf (m₀ - 1)),
    hofReal_max (Rf m₀ - Lf m₀), ← ENNReal.ofReal_add (le_max_left _ _) (le_max_left _ _)]
  apply ENNReal.ofReal_le_ofReal
  have hone_le : ∀ k : ℤ, Rf k - Lf k ≤ (6 / 125 : ℝ) / v := fun k ↦ by
    have h1 : Rf k ≤ ((k : ℝ) + δ - s) / v := min_le_right _ _
    have h2 : ((k : ℝ) - δ - s) / v ≤ Lf k := le_max_right _ _
    have h3 : ((k : ℝ) + δ - s) / v - ((k : ℝ) - δ - s) / v = (6 / 125 : ℝ) / v := by
      dsimp [δ]; field_simp [ne_of_gt hv]; ring
    linarith
  have hv_div : (6 / 125 : ℝ) / v ≤ (3 / 125 : ℝ) / P := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6 / 125)
      (by positivity : 0 < 2 * P) (le_of_lt hv_low)
    have h2 : (6 / 125 : ℝ) / (2 * P) = (3 / 125 : ℝ) / P := by field_simp [ne_of_gt hP]; ring
    linarith
  by_cases hc1 : Rf (m₀ - 1) - Lf (m₀ - 1) ≤ 0
  · rw [max_eq_left hc1, zero_add]
    exact max_le (by positivity) (le_trans (hone_le m₀) hv_div)
  · by_cases hc0 : Rf m₀ - Lf m₀ ≤ 0
    · rw [max_eq_left hc0, add_zero]
      exact max_le (by positivity) (le_trans (hone_le (m₀ - 1)) hv_div)
    · rw [max_eq_right (le_of_lt (not_le.mp hc1)), max_eq_right (le_of_lt (not_le.mp hc0))]
      have hr1 : Rf (m₀ - 1) ≤ (((m₀ - 1 : ℤ) : ℝ) + δ - s) / v := min_le_right _ _
      have hl1 : a ≤ Lf (m₀ - 1) := le_max_left _ _
      have hr0 : Rf m₀ ≤ b := min_le_left _ _
      have hl0 : ((m₀ : ℝ) - δ - s) / v ≤ Lf m₀ := le_max_right _ _
      have hgap :
          ((m₀ : ℝ) - δ - s) / v - ((((m₀ - 1 : ℤ) : ℝ) + δ - s) / v) =
            (119 / 125 : ℝ) / v := by
        dsimp [δ]; push_cast; field_simp [ne_of_gt hv]; ring
      have hgap_ge : (119 / 500 : ℝ) / P ≤ (119 / 125 : ℝ) / v := by
        have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 119 / 125) hv hv_high
        have h2 : (119 / 125 : ℝ) / (4 * P) = (119 / 500 : ℝ) / P := by
          field_simp [ne_of_gt hP]; ring
        linarith
      have hsum_le :
          (Rf (m₀ - 1) - Lf (m₀ - 1)) + (Rf m₀ - Lf m₀) ≤ (b - a) - (119 / 125 : ℝ) / v := by
        linarith
      rw [hab] at hsum_le
      have h9 : (32 / 125 : ℝ) / P - (119 / 500 : ℝ) / P ≤ (3 / 125 : ℝ) / P := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hP)
      linarith

private lemma volume_bad_c1_sub2 {a b P v s : ℝ}
    (hP : 0 < P) (hab : b - a = (32 / 125 : ℝ) / P)
    (hv_low : 4 * P < v) (hv_high : v ≤ 8 * P) :
    volume {t ∈ Set.Icc a b | distInt (v * t + s) ≤ (3 / 125 : ℝ)} ≤
      ENNReal.ofReal ((3 / 125 : ℝ) / P) := by
  have hv : 0 < v := lt_trans (by positivity) hv_low
  set δ : ℝ := 3 / 125
  set m₀ : ℤ := ⌊v * b + s + δ⌋
  have hm₀_le : (m₀ : ℝ) ≤ v * b + s + δ := Int.floor_le _
  have hv_span : v * (b - a) ≤ 256 / 125 := by
    rw [hab]
    have h1 : v * ((32 / 125 : ℝ) / P) ≤ (8 * P) * ((32 / 125 : ℝ) / P) :=
      mul_le_mul_of_nonneg_right hv_high (by positivity)
    have h2 : (8 * P) * ((32 / 125 : ℝ) / P) = 256 / 125 := by field_simp [ne_of_gt hP]; ring
    linarith
  let Lf (k : ℤ) : ℝ := max a (((k : ℝ) - δ - s) / v)
  let Rf (k : ℤ) : ℝ := min b (((k : ℝ) + δ - s) / v)
  have hsub :
      {t ∈ Set.Icc a b | distInt (v * t + s) ≤ δ} ⊆
        Set.Icc (Lf (m₀ - 2)) (Rf (m₀ - 2)) ∪ Set.Icc (Lf (m₀ - 1)) (Rf (m₀ - 1)) ∪
          Set.Icc (Lf m₀) (Rf m₀) := by
    intro t ⟨⟨hat, htb⟩, hdist⟩
    rcases exists_abs_sub_int_eq_distInt (v * t + s) with ⟨z, hz⟩
    have habs : |(v * t + s) - (z : ℝ)| ≤ δ := by linarith
    rw [abs_le] at habs
    have hvat : v * a ≤ v * t := mul_le_mul_of_nonneg_left hat (le_of_lt hv)
    have hvtb : v * t ≤ v * b := mul_le_mul_of_nonneg_left htb (le_of_lt hv)
    have hz_upper : z ≤ m₀ := Int.le_floor.mpr (by linarith)
    have hz_lower : m₀ - 3 < z := by
      apply Int.cast_lt (R := ℝ).mp
      push_cast
      have hvba : v * b - v * a ≤ 256 / 125 := by rw [← mul_sub]; exact hv_span
      dsimp [δ] at hm₀_le habs
      linarith
    have hin : ∀ k : ℤ, z = k → t ∈ Set.Icc (Lf k) (Rf k) := fun k hk ↦ by
      subst hk
      exact ⟨max_le hat ((div_le_iff₀ hv).mpr (by linarith)),
        le_min htb ((le_div_iff₀ hv).mpr (by linarith))⟩
    rcases (by omega : z = m₀ - 2 ∨ z = m₀ - 1 ∨ z = m₀) with h2 | h1 | h0
    · exact Or.inl (Or.inl (hin (m₀ - 2) h2))
    · exact Or.inl (Or.inr (hin (m₀ - 1) h1))
    · exact Or.inr (hin m₀ h0)
  have hofReal_max : ∀ x : ℝ, ENNReal.ofReal x = ENNReal.ofReal (max 0 x) := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_right hx]
    · rw [max_eq_left hx, ENNReal.ofReal_of_nonpos hx, ENNReal.ofReal_zero]
  have hvol_u :
      volume (Set.Icc (Lf (m₀ - 2)) (Rf (m₀ - 2)) ∪ Set.Icc (Lf (m₀ - 1)) (Rf (m₀ - 1)) ∪
          Set.Icc (Lf m₀) (Rf m₀)) ≤
        ENNReal.ofReal (max 0 (Rf (m₀ - 2) - Lf (m₀ - 2)) +
          max 0 (Rf (m₀ - 1) - Lf (m₀ - 1)) + max 0 (Rf m₀ - Lf m₀)) := by
    calc
      volume (Set.Icc (Lf (m₀ - 2)) (Rf (m₀ - 2)) ∪ Set.Icc (Lf (m₀ - 1)) (Rf (m₀ - 1)) ∪
          Set.Icc (Lf m₀) (Rf m₀))
        ≤ (volume (Set.Icc (Lf (m₀ - 2)) (Rf (m₀ - 2))) +
            volume (Set.Icc (Lf (m₀ - 1)) (Rf (m₀ - 1)))) +
            volume (Set.Icc (Lf m₀) (Rf m₀)) :=
          le_trans (measure_union_le _ _) (add_le_add (measure_union_le _ _) le_rfl)
      _ = ENNReal.ofReal (max 0 (Rf (m₀ - 2) - Lf (m₀ - 2))) +
            ENNReal.ofReal (max 0 (Rf (m₀ - 1) - Lf (m₀ - 1))) +
            ENNReal.ofReal (max 0 (Rf m₀ - Lf m₀)) := by
          simp only [Real.volume_Icc, ← hofReal_max]
      _ = ENNReal.ofReal (max 0 (Rf (m₀ - 2) - Lf (m₀ - 2)) +
            max 0 (Rf (m₀ - 1) - Lf (m₀ - 1)) + max 0 (Rf m₀ - Lf m₀)) := by
          rw [← ENNReal.ofReal_add (le_max_left _ _) (le_max_left _ _),
            ← ENNReal.ofReal_add (add_nonneg (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)]
  refine le_trans (measure_mono hsub) (le_trans hvol_u (ENNReal.ofReal_le_ofReal ?_))
  have hone_le : ∀ k : ℤ, max 0 (Rf k - Lf k) ≤ (6 / 125 : ℝ) / v := fun k ↦ by
    refine max_le (by positivity) ?_
    have h1 : Rf k ≤ ((k : ℝ) + δ - s) / v := min_le_right _ _
    have h2 : ((k : ℝ) - δ - s) / v ≤ Lf k := le_max_right _ _
    have h3 : ((k : ℝ) + δ - s) / v - ((k : ℝ) - δ - s) / v = (6 / 125 : ℝ) / v := by
      dsimp [δ]; field_simp [ne_of_gt hv]; ring
    linarith
  have hv_div2 : 2 * ((6 / 125 : ℝ) / v) ≤ (3 / 125 : ℝ) / P := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6 / 125)
      (by positivity : 0 < 4 * P) (le_of_lt hv_low)
    have h2 : 2 * ((6 / 125 : ℝ) / (4 * P)) = (3 / 125 : ℝ) / P := by
      field_simp [ne_of_gt hP]; ring
    linarith
  by_cases hc2 : Rf (m₀ - 2) - Lf (m₀ - 2) ≤ 0
  · rw [max_eq_left hc2, zero_add]
    linarith [hone_le (m₀ - 1), hone_le m₀]
  · by_cases hc0 : Rf m₀ - Lf m₀ ≤ 0
    · rw [max_eq_left hc0, add_zero]
      linarith [hone_le (m₀ - 2), hone_le (m₀ - 1)]
    · rw [max_eq_right (le_of_lt (not_le.mp hc2)), max_eq_right (le_of_lt (not_le.mp hc0))]
      have hr2 : Rf (m₀ - 2) ≤ (((m₀ - 2 : ℤ) : ℝ) + δ - s) / v := min_le_right _ _
      have hl2 : a ≤ Lf (m₀ - 2) := le_max_left _ _
      have hr0 : Rf m₀ ≤ b := min_le_left _ _
      have hl0 : ((m₀ : ℝ) - δ - s) / v ≤ Lf m₀ := le_max_right _ _
      have hm1_ub : max 0 (Rf (m₀ - 1) - Lf (m₀ - 1)) ≤ (6 / 125 : ℝ) / v := hone_le (m₀ - 1)
      have hgap :
          ((m₀ : ℝ) - δ - s) / v - ((((m₀ - 2 : ℤ) : ℝ) + δ - s) / v) - (6 / 125 : ℝ) / v =
            (238 / 125 : ℝ) / v := by
        dsimp [δ]; push_cast; field_simp [ne_of_gt hv]; ring
      have hgap_ge : (119 / 500 : ℝ) / P ≤ (238 / 125 : ℝ) / v := by
        have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 238 / 125) hv hv_high
        have h2 : (238 / 125 : ℝ) / (8 * P) = (119 / 500 : ℝ) / P := by
          field_simp [ne_of_gt hP]; ring
        linarith
      have hsum_le :
          (Rf (m₀ - 2) - Lf (m₀ - 2)) + max 0 (Rf (m₀ - 1) - Lf (m₀ - 1)) + (Rf m₀ - Lf m₀) ≤
            (b - a) - (238 / 125 : ℝ) / v := by
        linarith
      rw [hab] at hsum_le
      have h9 : (32 / 125 : ℝ) / P - (119 / 500 : ℝ) / P ≤ (3 / 125 : ℝ) / P := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hP)
      linarith

private lemma exists_piece_ge_div {L : List (ℝ × ℝ)} {target : ℝ}
    (hlen_pos : 0 < pdLen L)
    (hlen : (L.length : ℝ) * target ≤ pdLen L) :
    ∃ p ∈ L, target ≤ p.2 - p.1 := by
  by_contra hall
  have hall' : ∀ p ∈ L, p.2 - p.1 < target :=
    fun p hp ↦ lt_of_not_ge fun hge ↦ hall ⟨p, hp, hge⟩
  have hstrict : ∀ (M : List (ℝ × ℝ)), (∀ p ∈ M, p.2 - p.1 < target) → M ≠ [] →
      pdLen M < (M.length : ℝ) * target := by
    intro M
    induction M with
    | nil => intro _ h; exact False.elim (h rfl)
    | cons p ps ih =>
        intro hM _
        have hp_lt : p.2 - p.1 < target := hM p List.mem_cons_self
        rcases ps with _ | ⟨q, qs⟩
        · simp only [pdLen, List.length_singleton, Nat.cast_one, one_mul, add_zero]
          exact hp_lt
        · have hps_lt := ih (fun u hu ↦ hM u (List.mem_cons_of_mem p hu)) (by simp)
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, pdLen] at hps_lt ⊢
          linarith
  have hne : L ≠ [] := by
    rintro rfl
    simp [pdLen] at hlen_pos
  linarith [hstrict L hall' hne]

private lemma punchOptRunner_step {a b : ℝ} {L : List (ℝ × ℝ)}
    (_hab : a ≤ b) (hL : IsSubIntervalList a b L)
    (S : Set ℝ) (s : ℝ → ℝ)
    (hS_pos : ∀ v ∈ S, 0 < v)
    (hS_sub : ∀ v₁ ∈ S, ∀ v₂ ∈ S, v₁ = v₂)
    (k_cuts : ℕ) (loss_ub : ℝ) (hloss_nn : 0 ≤ loss_ub)
    (hcuts : ∀ v ∈ S,
      ((Finset.Icc ⌊v * a + s v - (3 / 125 : ℝ)⌋ ⌈v * b + s v + (3 / 125 : ℝ)⌉).filter fun m : ℤ ↦
        a < ((m : ℝ) - (3 / 125 : ℝ) - s v) / v ∧
          ((m : ℝ) + (3 / 125 : ℝ) - s v) / v < b).card ≤ k_cuts)
    (hvol : ∀ v ∈ S,
      volume {t ∈ Set.Icc a b | distInt (v * t + s v) ≤ (3 / 125 : ℝ)} ≤
        ENNReal.ofReal loss_ub) :
    ∃ L' : List (ℝ × ℝ),
      IsSubIntervalList a b L' ∧
        pdUnion L' ⊆ pdUnion L ∧
        (∀ v ∈ S, ∀ t ∈ pdUnion L', (3 / 125 : ℝ) ≤ distInt (v * t + s v)) ∧
        L'.length ≤ L.length + k_cuts ∧
        pdLen L - loss_ub ≤ pdLen L' := by
  classical
  by_cases hne : S.Nonempty
  · let v₀ := Classical.choose hne
    have hv₀ : v₀ ∈ S := Classical.choose_spec hne
    set L' := punchRunner a b v₀ (s v₀) (3 / 125) L
    rcases punchRunner_props (s := s v₀) (δ := 3 / 125) (hS_pos v₀ hv₀) (by norm_num) hL with
      ⟨hL', hsub, hgood₀, hrem₀, hlen'⟩
    have hvol_L : volume (pdUnion L) = ENNReal.ofReal (pdLen L) :=
      volume_pdUnion_eq (fun p hp ↦ le_of_lt (hL.1 p hp).2.1) hL.2
    have hvol_L' : volume (pdUnion L') = ENNReal.ofReal (pdLen L') :=
      volume_pdUnion_eq (fun p hp ↦ le_of_lt (hL'.1 p hp).2.1) hL'.2
    have hlen'_nn : 0 ≤ pdLen L' := pdLen_nonneg fun p hp ↦ le_of_lt (hL'.1 p hp).2.1
    have hdiff_sub :
        pdUnion L \ pdUnion L' ⊆
          {t ∈ Set.Icc a b | distInt (v₀ * t + s v₀) ≤ (3 / 125 : ℝ)} := by
      intro t ⟨htL, htL'⟩
      rcases mem_pdUnion.mp htL with ⟨p, hp, htp⟩
      have hpb := hL.1 p hp
      exact ⟨⟨le_trans hpb.1 htp.1, le_trans htp.2 hpb.2.2⟩, hrem₀ t htL htL'⟩
    have hdiff_vol : ENNReal.ofReal (pdLen L - pdLen L') ≤ ENNReal.ofReal loss_ub := by
      have hfin : volume (pdUnion L') ≠ ⊤ := by rw [hvol_L']; exact ENNReal.ofReal_ne_top
      have heq : ENNReal.ofReal (pdLen L - pdLen L') = volume (pdUnion L \ pdUnion L') := by
        rw [measure_sdiff hsub (measurableSet_pdUnion _).nullMeasurableSet hfin,
          hvol_L, hvol_L', ENNReal.ofReal_sub _ hlen'_nn]
      rw [heq]
      exact le_trans (measure_mono hdiff_sub) (hvol v₀ hv₀)
    have hloss_le : pdLen L - pdLen L' ≤ loss_ub :=
      (ENNReal.ofReal_le_ofReal_iff hloss_nn).mp hdiff_vol
    refine ⟨L', hL', hsub, ?_, le_trans hlen' (Nat.add_le_add_left (hcuts v₀ hv₀) _), by linarith⟩
    intro v hv t ht
    rw [hS_sub v hv v₀ hv₀]
    exact hgood₀ t ht
  · refine ⟨L, hL, Set.Subset.rfl, ?_, by omega, by linarith⟩
    intro v hv
    exact False.elim (hne ⟨v, hv⟩)

private lemma base8_superblock_step {T : Set ℝ} (s : ℝ → ℝ)
    (hT_dyadic : ∀ (j : ℤ) {v₁ v₂ : ℝ}, v₁ ∈ T → v₂ ∈ T →
      (2 : ℝ) ^ j < v₁ ∧ v₁ ≤ (2 : ℝ) ^ (j + 1) →
      (2 : ℝ) ^ j < v₂ ∧ v₂ ≤ (2 : ℝ) ^ (j + 1) → v₁ = v₂)
    (J : ℤ) {a b : ℝ}
    (hab : b - a = (32 / 125 : ℝ) / (2 : ℝ) ^ J) :
    ∃ a' b' : ℝ,
      a ≤ a' ∧ b' ≤ b ∧
        b' - a' = (32 / 125 : ℝ) / (2 : ℝ) ^ (J + 3) ∧
        ∀ v ∈ T, (2 : ℝ) ^ J < v → v ≤ (2 : ℝ) ^ (J + 3) →
          ∀ t ∈ Set.Icc a' b', (3 / 125 : ℝ) ≤ distInt (v * t + s v) := by
  set P : ℝ := (2 : ℝ) ^ J
  have hP : 0 < P := zpow_pos (by norm_num) J
  have hab_lt : a < b := by
    have hpos : 0 < (32 / 125 : ℝ) / P := by positivity
    linarith
  have hpow1 : (2 : ℝ) ^ (J + 1) = 2 * P := by
    rw [zpow_add₀ (by norm_num), zpow_one]; ring
  have hpow2 : (2 : ℝ) ^ (J + 2) = 4 * P := by
    have h : J + 2 = (J + 1) + 1 := by omega
    rw [h, zpow_add₀ (by norm_num), zpow_one, hpow1]; ring
  have hpow3 : (2 : ℝ) ^ (J + 3) = 8 * P := by
    have h : J + 3 = (J + 2) + 1 := by omega
    rw [h, zpow_add₀ (by norm_num), zpow_one, hpow2]; ring
  set S₀ : Set ℝ := {v ∈ T | (2 : ℝ) ^ J < v ∧ v ≤ (2 : ℝ) ^ (J + 1)}
  set S₁ : Set ℝ := {v ∈ T | (2 : ℝ) ^ (J + 1) < v ∧ v ≤ (2 : ℝ) ^ (J + 2)}
  set S₂ : Set ℝ := {v ∈ T | (2 : ℝ) ^ (J + 2) < v ∧ v ≤ (2 : ℝ) ^ (J + 3)}
  have hL0 : IsSubIntervalList a b [(a, b)] :=
    ⟨by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨le_rfl, hab_lt, le_rfl⟩,
      List.pairwise_singleton _ _⟩
  have hstep0 :
      ∃ L₁ : List (ℝ × ℝ),
        IsSubIntervalList a b L₁ ∧
          pdUnion L₁ ⊆ pdUnion [(a, b)] ∧
          (∀ v ∈ S₀, ∀ t ∈ pdUnion L₁, (3 / 125 : ℝ) ≤ distInt (v * t + s v)) ∧
          L₁.length ≤ 1 + 1 ∧
          pdLen [(a, b)] - (6 / 125 : ℝ) / P ≤ pdLen L₁ := by
    apply punchOptRunner_step (le_of_lt hab_lt) hL0 S₀ s
      (fun v hv ↦ lt_trans hP hv.2.1)
      (fun v₁ hv₁ v₂ hv₂ ↦ hT_dyadic J hv₁.1 hv₂.1 hv₁.2 hv₂.2)
      1 ((6 / 125 : ℝ) / P) (by positivity)
    · intro v hv
      apply interior_cuts_card_le_one (lt_trans hP hv.2.1)
      have hv_ub : v ≤ 2 * P := by linarith [hv.2.2, hpow1]
      have hmul : v * (b - a) ≤ (2 * P) * ((32 / 125 : ℝ) / P) := by
        rw [hab]; exact mul_le_mul_of_nonneg_right hv_ub (by positivity)
      have hsimp : (2 * P) * ((32 / 125 : ℝ) / P) = 64 / 125 := by field_simp [ne_of_gt hP]; ring
      linarith
    · intro v hv
      exact volume_bad_c1_sub0 hP hab hv.2.1 (by linarith [hv.2.2, hpow1])
  rcases hstep0 with ⟨L₁, hL₁, hsub₁, hgood₀, hlen₁, hpd₁⟩
  have hstep1 :
      ∃ L₂ : List (ℝ × ℝ),
        IsSubIntervalList a b L₂ ∧
          pdUnion L₂ ⊆ pdUnion L₁ ∧
          (∀ v ∈ S₁, ∀ t ∈ pdUnion L₂, (3 / 125 : ℝ) ≤ distInt (v * t + s v)) ∧
          L₂.length ≤ L₁.length + 1 ∧
          pdLen L₁ - (3 / 125 : ℝ) / P ≤ pdLen L₂ := by
    apply punchOptRunner_step (le_of_lt hab_lt) hL₁ S₁ s
      (fun v hv ↦ lt_trans (zpow_pos (by norm_num) _) hv.2.1)
      (fun v₁ hv₁ v₂ hv₂ ↦ hT_dyadic (J + 1) hv₁.1 hv₂.1
        (by simpa [show J + 1 + 1 = J + 2 by omega] using hv₁.2)
        (by simpa [show J + 1 + 1 = J + 2 by omega] using hv₂.2))
      1 ((3 / 125 : ℝ) / P) (by positivity)
    · intro v hv
      apply interior_cuts_card_le_one (lt_trans (zpow_pos (by norm_num) _) hv.2.1)
      have hv_ub : v ≤ 4 * P := by linarith [hv.2.2, hpow2]
      have hmul : v * (b - a) ≤ (4 * P) * ((32 / 125 : ℝ) / P) := by
        rw [hab]; exact mul_le_mul_of_nonneg_right hv_ub (by positivity)
      have hsimp : (4 * P) * ((32 / 125 : ℝ) / P) = 128 / 125 := by field_simp [ne_of_gt hP]; ring
      linarith
    · intro v hv
      exact volume_bad_c1_sub1 hP hab (by linarith [hv.2.1, hpow1]) (by linarith [hv.2.2, hpow2])
  rcases hstep1 with ⟨L₂, hL₂, hsub₂, hgood₁, hlen₂, hpd₂⟩
  have hstep2 :
      ∃ L₃ : List (ℝ × ℝ),
        IsSubIntervalList a b L₃ ∧
          pdUnion L₃ ⊆ pdUnion L₂ ∧
          (∀ v ∈ S₂, ∀ t ∈ pdUnion L₃, (3 / 125 : ℝ) ≤ distInt (v * t + s v)) ∧
          L₃.length ≤ L₂.length + 2 ∧
          pdLen L₂ - (3 / 125 : ℝ) / P ≤ pdLen L₃ := by
    apply punchOptRunner_step (le_of_lt hab_lt) hL₂ S₂ s
      (fun v hv ↦ lt_trans (zpow_pos (by norm_num) _) hv.2.1)
      (fun v₁ hv₁ v₂ hv₂ ↦ hT_dyadic (J + 2) hv₁.1 hv₂.1
        (by simpa [show J + 2 + 1 = J + 3 by omega] using hv₁.2)
        (by simpa [show J + 2 + 1 = J + 3 by omega] using hv₂.2))
      2 ((3 / 125 : ℝ) / P) (by positivity)
    · intro v hv
      apply interior_cuts_card_le_two (lt_trans (zpow_pos (by norm_num) _) hv.2.1)
      have hv_ub : v ≤ 8 * P := by linarith [hv.2.2, hpow3]
      have hmul : v * (b - a) ≤ (8 * P) * ((32 / 125 : ℝ) / P) := by
        rw [hab]; exact mul_le_mul_of_nonneg_right hv_ub (by positivity)
      have hsimp : (8 * P) * ((32 / 125 : ℝ) / P) = 256 / 125 := by field_simp [ne_of_gt hP]; ring
      linarith
    · intro v hv
      exact volume_bad_c1_sub2 hP hab (by linarith [hv.2.1, hpow2]) (by linarith [hv.2.2, hpow3])
  rcases hstep2 with ⟨L₃, hL₃, hsub₃, hgood₂, hlen₃, hpd₃⟩
  have hlen3_le5 : L₃.length ≤ 5 := by omega
  have hpd0_eq : pdLen [(a, b)] = (32 / 125 : ℝ) / P := by simp [pdLen, hab]
  have hpd3_ge : (20 / 125 : ℝ) / P ≤ pdLen L₃ := by
    have hsum : (32 / 125 : ℝ) / P - (6 / 125 : ℝ) / P - (3 / 125 : ℝ) / P -
        (3 / 125 : ℝ) / P = (20 / 125 : ℝ) / P := by field_simp [ne_of_gt hP]; ring
    linarith
  set target : ℝ := (32 / 125 : ℝ) / (2 : ℝ) ^ (J + 3)
  have htarget_eq : target = (4 / 125 : ℝ) / P := by
    dsimp [target]; rw [hpow3]; field_simp [ne_of_gt hP]; ring
  have hmul_le : (L₃.length : ℝ) * target ≤ pdLen L₃ := by
    have hc : (L₃.length : ℝ) ≤ 5 := by exact_mod_cast hlen3_le5
    calc
      (L₃.length : ℝ) * target ≤ 5 * ((4 / 125 : ℝ) / P) := by
        rw [htarget_eq]; exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (20 / 125 : ℝ) / P := by ring
      _ ≤ pdLen L₃ := hpd3_ge
  have hpd3_pos : 0 < pdLen L₃ := lt_of_lt_of_le (by positivity) hpd3_ge
  rcases exists_piece_ge_div hpd3_pos hmul_le with ⟨p, hp_mem, hp_len⟩
  have hpb := hL₃.1 p hp_mem
  refine ⟨p.1, p.1 + target, hpb.1, by linarith, by ring, ?_⟩
  intro v hvT hv_gt hv_le t ht
  have htp : t ∈ Set.Icc p.1 p.2 := ⟨ht.1, by linarith [ht.2]⟩
  have ht3 : t ∈ pdUnion L₃ := mem_pdUnion.mpr ⟨p, hp_mem, htp⟩
  by_cases h1 : v ≤ (2 : ℝ) ^ (J + 1)
  · exact hgood₀ v ⟨hvT, hv_gt, h1⟩ t (hsub₂ (hsub₃ ht3))
  · by_cases h2 : v ≤ (2 : ℝ) ^ (J + 2)
    · exact hgood₁ v ⟨hvT, not_le.mp h1, h2⟩ t (hsub₃ ht3)
    · exact hgood₂ v ⟨hvT, not_le.mp h2, hv_le⟩ t ht3

/-- **Shifted `C = 1` Per-Dyadic-Block Lonely Runner Theorem on Positive Reals (`δ = 3 / 125`)**:
for any set `T ⊆ [t₀, ∞)` (`t₀ > 0`) of positive real speeds containing at most `1` speed in every
dyadic interval `(2^j, 2^{j + 1}]` (`j ∈ ℤ`) and arbitrary real phase shifts `s : ℝ → ℝ`, there
exists `θ ∈ ℝ` such that `3 / 125 ≤ distInt (v * θ + s v)` for all `v ∈ T`. This strictly improves
the unshifted `1 / 64` bound of M. Rosenfeld and A. Shen (`arXiv:2503.20529v1`, Mar 2025,
Theorem 9 worked example at `C = 1, k = 6`, p. 12) by a factor of `192 / 125 = 1.536×` while
allowing arbitrary real phase shifts. -/
theorem per_dyadic_block_1_real_shifted_loneliness
    {T : Set ℝ} {t₀ : ℝ} (s : ℝ → ℝ)
    (ht₀ : 0 < t₀)
    (hT_low : ∀ v ∈ T, t₀ ≤ v)
    (hT_dyadic : ∀ (j : ℤ) {v₁ v₂ : ℝ}, v₁ ∈ T → v₂ ∈ T →
      (2 : ℝ) ^ j < v₁ ∧ v₁ ≤ (2 : ℝ) ^ (j + 1) →
      (2 : ℝ) ^ j < v₂ ∧ v₂ ≤ (2 : ℝ) ^ (j + 1) → v₁ = v₂) :
    ∃ θ : ℝ, ∀ v ∈ T, (3 / 125 : ℝ) ≤ distInt (v * θ + s v) := by
  classical
  set k₀ : ℕ := ⌈1 / t₀⌉.toNat + 1
  have hk₀_pow : (2 : ℝ) ^ (- (3 * (k₀ : ℤ))) < t₀ := by
    have hber : ((k₀ : ℝ) + 1) ≤ (2 : ℝ) ^ (3 * k₀) := by
      have h1 : ((k₀ : ℝ) + 1) ≤ (2 : ℝ) ^ k₀ := by
        clear * -
        induction k₀ with
        | zero => norm_num
        | succ m ih =>
            push_cast; rw [pow_succ']
            linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ m from one_le_pow₀ (by norm_num)]
      have h2 : (2 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ (3 * k₀) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hgt : 1 / t₀ < (k₀ : ℝ) + 1 := by
      have hnn : 0 ≤ 1 / t₀ := by positivity
      have hceil : 1 / t₀ ≤ (⌈1 / t₀⌉ : ℝ) := Int.le_ceil _
      have hcast : ((⌈1 / t₀⌉.toNat : ℕ) : ℝ) = (⌈1 / t₀⌉ : ℝ) := by
        have hz : ((⌈1 / t₀⌉.toNat : ℕ) : ℤ) = ⌈1 / t₀⌉ :=
          Int.toNat_of_nonneg (le_trans (by norm_num) (Int.ceil_mono hnn))
        exact_mod_cast hz
      dsimp [k₀]; push_cast; linarith
    have hlt_pow : 1 / t₀ < (2 : ℝ) ^ (3 * k₀) := lt_of_lt_of_le hgt hber
    have hpow_z : (2 : ℝ) ^ (- (3 * (k₀ : ℤ))) = ((2 : ℝ) ^ (3 * k₀))⁻¹ := by
      have hcast : (3 * (k₀ : ℤ)) = ((3 * k₀ : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, zpow_neg, zpow_natCast]
    rw [hpow_z]
    have hpos_p : 0 < (2 : ℝ) ^ (3 * k₀) := by positivity
    rw [inv_lt_iff_one_lt_mul₀ hpos_p, mul_comm]
    exact (div_lt_iff₀ ht₀).mp hlt_pow
  set J₀ : ℤ := - (3 * (k₀ : ℤ))
  let J : ℕ → ℤ := fun n ↦ J₀ + 3 * (n : ℤ)
  let stepFn : ∀ (n : ℕ) (p : {ab : ℝ × ℝ // ab.2 - ab.1 = (32 / 125 : ℝ) / (2 : ℝ) ^ (J n)}),
      {ab' : ℝ × ℝ // ab'.2 - ab'.1 = (32 / 125 : ℝ) / (2 : ℝ) ^ (J (n + 1)) ∧
        p.1.1 ≤ ab'.1 ∧ ab'.2 ≤ p.1.2 ∧
        ∀ v ∈ T, (2 : ℝ) ^ (J n) < v → v ≤ (2 : ℝ) ^ (J (n + 1)) →
          ∀ t ∈ Set.Icc ab'.1 ab'.2, (3 / 125 : ℝ) ≤ distInt (v * t + s v)} := fun n p ↦ by
    have hex := base8_superblock_step s hT_dyadic (J n) p.2
    let a' := Classical.choose hex
    let h1 := Classical.choose_spec hex
    let b' := Classical.choose h1
    have hspec := Classical.choose_spec h1
    have hJsucc : J (n + 1) = J n + 3 := by dsimp [J]; ring
    refine ⟨(a', b'), ?_, hspec.1, hspec.2.1, ?_⟩
    · rw [hJsucc]; exact hspec.2.2.1
    · rw [hJsucc]; exact hspec.2.2.2
  let seq : ∀ n : ℕ, {ab : ℝ × ℝ // ab.2 - ab.1 = (32 / 125 : ℝ) / (2 : ℝ) ^ (J n)} :=
    fun n ↦ Nat.rec ⟨(0, (32 / 125 : ℝ) / (2 : ℝ) ^ (J 0)), by ring⟩
      (fun m p ↦ ⟨(stepFn m p).1, (stepFn m p).2.1⟩) n
  have hseq_succ : ∀ n : ℕ, (seq (n + 1)).1 = (stepFn n (seq n)).1 := fun _ ↦ rfl
  have hlr : ∀ n : ℕ, (seq n).1.1 ≤ (seq n).1.2 := fun n ↦ by
    have hpos : 0 < (32 / 125 : ℝ) / (2 : ℝ) ^ (J n) :=
      div_pos (by norm_num) (zpow_pos (by norm_num) _)
    linarith [(seq n).2]
  have ha_mono : ∀ n : ℕ, (seq n).1.1 ≤ (seq (n + 1)).1.1 := fun n ↦ by
    rw [hseq_succ]; exact (stepFn n (seq n)).2.2.1
  have hb_anti : ∀ n : ℕ, (seq (n + 1)).1.2 ≤ (seq n).1.2 := fun n ↦ by
    rw [hseq_succ]; exact (stepFn n (seq n)).2.2.2.1
  rcases nested_closed_intervals_nonempty hlr ha_mono hb_anti with ⟨θ, hθ⟩
  refine ⟨θ, fun v hv ↦ ?_⟩
  have hv_gt0 : (2 : ℝ) ^ J₀ < v := lt_of_lt_of_le hk₀_pow (hT_low v hv)
  -- Find minimal n : ℕ such that v ≤ 2^{J (n + 1)}
  have hex_n : ∃ n : ℕ, v ≤ (2 : ℝ) ^ (J (n + 1)) := by
    set M : ℕ := ⌈v / (2 : ℝ) ^ J₀⌉.toNat + 1
    refine ⟨M, ?_⟩
    have hP0 : 0 < (2 : ℝ) ^ J₀ := zpow_pos (by norm_num) J₀
    have hv_div : v / (2 : ℝ) ^ J₀ ≤ (M : ℝ) := by
      have hnn : 0 ≤ v / (2 : ℝ) ^ J₀ := div_nonneg (le_trans (le_of_lt ht₀) (hT_low v hv)) (le_of_lt hP0)
      have hc : v / (2 : ℝ) ^ J₀ ≤ (⌈v / (2 : ℝ) ^ J₀⌉ : ℝ) := Int.le_ceil _
      have hcast : ((⌈v / (2 : ℝ) ^ J₀⌉.toNat : ℕ) : ℝ) = (⌈v / (2 : ℝ) ^ J₀⌉ : ℝ) := by
        have hz : ((⌈v / (2 : ℝ) ^ J₀⌉.toNat : ℕ) : ℤ) = ⌈v / (2 : ℝ) ^ J₀⌉ :=
          Int.toNat_of_nonneg (le_trans (by norm_num) (Int.ceil_mono hnn))
        exact_mod_cast hz
      dsimp [M]; push_cast; linarith
    have hM_pow : (M : ℝ) ≤ (2 : ℝ) ^ (3 * (M + 1)) := by
      have h1 : ((M : ℝ) + 1) ≤ (2 : ℝ) ^ M := by
        clear * -
        induction M with
        | zero => norm_num
        | succ m ih =>
            push_cast; rw [pow_succ']
            linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ m from one_le_pow₀ (by norm_num)]
      have h2 : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (3 * (M + 1)) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hJ_eq : (2 : ℝ) ^ (J (M + 1)) = (2 : ℝ) ^ J₀ * (2 : ℝ) ^ (3 * (M + 1)) := by
      have hidx : J (M + 1) = J₀ + ((3 * (M + 1) : ℕ) : ℤ) := by simp [J]
      have h2ne : (2 : ℝ) ≠ 0 := by norm_num
      rw [hidx, zpow_add₀ h2ne, zpow_natCast]
    rw [hJ_eq]
    have hv_le1 : v ≤ (2 : ℝ) ^ J₀ * (M : ℝ) := by
      have h := (div_le_iff₀ hP0).mp hv_div; linarith
    exact le_trans hv_le1 (mul_le_mul_of_nonneg_left hM_pow (le_of_lt hP0))
  let n_star := Nat.find hex_n
  have hn_le : v ≤ (2 : ℝ) ^ (J (n_star + 1)) := Nat.find_spec hex_n
  have hn_gt : (2 : ℝ) ^ (J n_star) < v := by
    rcases Nat.eq_zero_or_pos n_star with h0 | hpos
    · rw [h0]; simpa [J] using hv_gt0
    · have hnot : ¬ (v ≤ (2 : ℝ) ^ (J ((n_star - 1) + 1))) :=
        Nat.find_min hex_n (Nat.sub_lt hpos Nat.one_pos)
      have hidx : (n_star - 1) + 1 = n_star := Nat.sub_add_cancel hpos
      rw [hidx] at hnot
      exact not_le.mp hnot
  have hθ_mem : θ ∈ Set.Icc (stepFn n_star (seq n_star)).1.1 (stepFn n_star (seq n_star)).1.2 := by
    rw [← hseq_succ n_star]
    exact hθ (n_star + 1)
  exact (stepFn n_star (seq n_star)).2.2.2.2 v hv hn_gt hn_le θ hθ_mem

private lemma dyadic_int_block_finite {T : Set ℤ} (hT_pos : ∀ v ∈ T, 0 < v) (j : ℤ) :
    {v ∈ T | (2 : ℝ) ^ j < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ (j + 1)}.Finite := by
  refine (Set.finite_Icc (1 : ℤ) ⌈(2 : ℝ) ^ (j + 1)⌉).subset ?_
  intro v ⟨hvT, _, hv_ub⟩
  refine ⟨hT_pos v hvT, ?_⟩
  exact Int.cast_le.mp (le_trans hv_ub (Int.le_ceil _))

/-- **Shifted `C = 1` Per-Dyadic-Block Lonely Runner Theorem on Positive Integers (`δ = 3 / 125`)**:
for any (finite or infinite) set `T ⊆ ℤ_{>0}` of positive integers satisfying
`∀ j : ℤ, |T ∩ (2^j, 2^{j + 1}]| ≤ 1` and arbitrary real phase shifts `s : ℤ → ℝ`, there exists
`θ ∈ [0, 1)` such that `3 / 125 ≤ distInt (v * θ + s v)` for all `v ∈ T`. This strictly improves
the unshifted `1 / 64` bound of M. Rosenfeld and A. Shen (`arXiv:2503.20529v1`, Mar 2025,
Theorem 9 worked example at `C = 1, k = 6`, p. 12) by a factor of `192 / 125 = 1.536×` while allowing arbitrary real
phase shifts. -/
theorem per_dyadic_block_1_int_shifted_loneliness
    {T : Set ℤ} (s : ℤ → ℝ)
    (hT_pos : ∀ v ∈ T, 0 < v)
    (hT_dyadic : ∀ j : ℤ,
      {v ∈ T | (2 : ℝ) ^ j < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ (j + 1)}.ncard ≤ 1) :
    ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∀ v ∈ T, (3 / 125 : ℝ) ≤ distInt ((v : ℝ) * θ + s v) := by
  classical
  set T_real : Set ℝ := (fun v : ℤ ↦ (v : ℝ)) '' T
  let s_real : ℝ → ℝ := fun x ↦ if h : ∃ w : ℤ, (w : ℝ) = x then s (Classical.choose h) else 0
  have hs_eq : ∀ v : ℤ, s_real (v : ℝ) = s v := by
    intro v
    have hex : ∃ w : ℤ, (w : ℝ) = (v : ℝ) := ⟨v, rfl⟩
    simp only [s_real, hex, ↓reduceDIte]
    have hch : ((Classical.choose hex : ℤ) : ℝ) = (v : ℝ) := Classical.choose_spec hex
    rw [Int.cast_inj.mp hch]
  have hlow : ∀ x ∈ T_real, (1 : ℝ) ≤ x := by
    rintro _ ⟨v, hvT, rfl⟩
    dsimp only
    have hv1 : (1 : ℤ) ≤ v := hT_pos v hvT
    exact_mod_cast hv1
  have hdyad_real : ∀ (j : ℤ) {x₁ x₂ : ℝ}, x₁ ∈ T_real → x₂ ∈ T_real →
      (2 : ℝ) ^ j < x₁ ∧ x₁ ≤ (2 : ℝ) ^ (j + 1) →
      (2 : ℝ) ^ j < x₂ ∧ x₂ ≤ (2 : ℝ) ^ (j + 1) → x₁ = x₂ := by
    rintro j _ _ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, rfl⟩ h1 h2
    by_contra hne
    have hv_ne : v₁ ≠ v₂ := fun heq ↦ hne (congrArg (Int.cast (R := ℝ)) heq)
    set S_j := {v ∈ T | (2 : ℝ) ^ j < (v : ℝ) ∧ (v : ℝ) ≤ (2 : ℝ) ^ (j + 1)}
    have hpair_sub : ({v₁, v₂} : Set ℤ) ⊆ S_j := by
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw2
      · exact ⟨hv₁, h1⟩
      · rw [Set.mem_singleton_iff.mp hw2]; exact ⟨hv₂, h2⟩
    have hcard2 : ({v₁, v₂} : Set ℤ).ncard = 2 := Set.ncard_pair hv_ne
    have hle1 : ({v₁, v₂} : Set ℤ).ncard ≤ 1 :=
      le_trans (Set.ncard_le_ncard hpair_sub (dyadic_int_block_finite hT_pos j)) (hT_dyadic j)
    omega
  rcases per_dyadic_block_1_real_shifted_loneliness s_real (by norm_num : (0 : ℝ) < 1)
      hlow hdyad_real with ⟨θ₀, hθ₀⟩
  refine ⟨Int.fract θ₀, ⟨Int.fract_nonneg θ₀, Int.fract_lt_one θ₀⟩, fun v hv ↦ ?_⟩
  rw [distInt_int_mul_fract_add]
  have h := hθ₀ (v : ℝ) ⟨v, hv, rfl⟩
  rwa [hs_eq v] at h

end TruthMines.LonelyRunnerShiftedLacunary
