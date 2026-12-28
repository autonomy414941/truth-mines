module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TruthMines.Results.LonelyRunnerShiftedLacunary.TwoStepPhaseSeparation

set_option autoImplicit false

/-!
# Non-Dyadic Pruned-Component Lacunary Good-Times Measure and Shifted Superincreasing Positive-Measure Bounds

Machine-checked non-dyadic sharpening of Proposition 21.2 and Corollary 21.3(a) of H. Yi, K. Gill,
R. Kim, and B. Bu (`arXiv:2610.40694v3`, Dec 2026, Section 21):

1. **Non-Dyadic Sharpening of `(r, G)`-Lacunary Good-Times Measure
   (`non_dyadic_lacunary_good_times_measure_ge`, `non_dyadic_lacunary_shifted_loneliness_infinite`)**:
   By pruning exact closed connected interval components of length `< h / v_i` rather than rounding
   to a base-`2` dyadic grid, the hypothesis
   `2 (δ + h) (1 + 2 / (G h)) ≤ (1 / r) (1 - 1 / r)^{r - 1}` of Yi–Gill–Kim–Bu Proposition 21.2 is
   sharpened strictly to `2 (δ + h) (1 + 1 / (G h)) ≤ (1 / r) (1 - 1 / r)^{r - 1}`, guaranteeing
   Lebesgue measure `≥ (1 - 1 / r)^k` on `[0, 1)` uniformly over all real phase shifts `s_i ∈ ℝ`
   (and simultaneous lonely times on `[0, 1)` for infinite sequences).
2. **Exact Perfect-Square Closed-Form `(r, G)`-Lacunary Threshold
   (`non_dyadic_lacunary_closed_form_measure_ge`)**:
   Choosing `h = √(δ / G)` factors `2 (δ + h) (1 + 1 / (G h)) = 2 (√δ + 1 / √G)²`, yielding the
   closed-form threshold `δ ≤ (√(((1 / r)(1 - 1 / r)^{r - 1}) / 2) - 1 / √G)²` whenever
   `2 / G < (1 / r)(1 - 1 / r)^{r - 1}`.
3. **Positive-Lebesgue-Measure Improvements for Superincreasing Speeds
   (`superincreasing_positive_measure_one_over_94`,
   `superincreasing_positive_measure_one_over_91_same_base`,
   `superincreasing_positive_measure_one_over_90`)**:
   Comparing directly against Yi–Gill–Kim–Bu Corollary 21.3(a) (`δ = 1 / 97` with Lebesgue measure
   `≥ (14 / 15)^k`, obtained from Proposition 21.2 at `r = 15, G = 2^{14}`):
   - At `r = 16, G = 2^{15} = 32768` (`superincreasing_positive_measure_one_over_94`), every
     strictly superincreasing positive integer tuple achieves shifted good-times Lebesgue measure
     at least `(15 / 16)^k` at threshold `δ = 1 / 94`, strictly improving **both** the gap
     threshold (`1 / 94 > 1 / 97`) and the exponential measure base (`15 / 16 > 14 / 15`).
   - At `r = 15, G = 2^{14} = 16384` (`superincreasing_positive_measure_one_over_91_same_base`),
     the threshold improves strictly to `δ = 1 / 91 > 1 / 97` at the **identical** measure base
     `(14 / 15)^k`.
   - At `r = 13, G = 2^{12} = 4096` (`superincreasing_positive_measure_one_over_90`), the
     positive-measure threshold reaches `δ = 1 / 90 > 1 / 91 > 1 / 97` with the smaller guaranteed
     measure base `(12 / 13)^k < (14 / 15)^k` (whereas Yi–Gill–Kim–Bu's `1 / 69` existence bound in
     Appendix A7, Theorem A7.1 has Hausdorff dimension `< 1` and Lebesgue measure `0`, and is
     improved `3.20×` in existence by `(2√3 - 3) / 10` in `SuperincreasingAndTwoLacunary.lean`).
-/

@[expose] public section

namespace TruthMines.LonelyRunnerShiftedLacunary

open scoped BigOperators
open MeasureTheory Set TruthMines.LonelyRunnerSpectralGap

/-! ### Explicit pairwise-disjoint closed-interval lists and Lebesgue measure -/

private def listClosedUnion : List (ℝ × ℝ) → Set ℝ
  | [] => ∅
  | p :: ps => Set.Icc p.1 p.2 ∪ listClosedUnion ps

private def listOpenUnion : List (ℝ × ℝ) → Set ℝ
  | [] => ∅
  | p :: ps => Set.Ioo p.1 p.2 ∪ listOpenUnion ps

private def listTotalLen : List (ℝ × ℝ) → ℝ
  | [] => 0
  | p :: ps => (p.2 - p.1) + listTotalLen ps

private lemma mem_listClosedUnion {t : ℝ} {L : List (ℝ × ℝ)} :
    t ∈ listClosedUnion L ↔ ∃ p ∈ L, t ∈ Set.Icc p.1 p.2 := by
  induction L with
  | nil => simp [listClosedUnion]
  | cons p ps ih =>
      simp only [listClosedUnion, Set.mem_union, ih, List.mem_cons]
      constructor
      · rintro (hp | ⟨q, hq, htq⟩)
        · exact ⟨p, Or.inl rfl, hp⟩
        · exact ⟨q, Or.inr hq, htq⟩
      · rintro ⟨q, rfl | hq, htq⟩
        · exact Or.inl htq
        · exact Or.inr ⟨q, hq, htq⟩

private lemma measurableSet_listClosedUnion (L : List (ℝ × ℝ)) :
    MeasurableSet (listClosedUnion L) := by
  induction L with
  | nil => exact MeasurableSet.empty
  | cons _ ps ih => exact measurableSet_Icc.union ih

private lemma isClosed_listClosedUnion (L : List (ℝ × ℝ)) :
    IsClosed (listClosedUnion L) := by
  induction L with
  | nil => exact isClosed_empty
  | cons _ ps ih => exact isClosed_Icc.union ih

private lemma listOpenUnion_subset_listClosedUnion (L : List (ℝ × ℝ)) :
    listOpenUnion L ⊆ listClosedUnion L := by
  induction L with
  | nil => exact Set.Subset.rfl
  | cons _ ps ih => exact Set.union_subset_union Set.Ioo_subset_Icc_self ih

private lemma listOpenUnion_subset_Ico {L : List (ℝ × ℝ)}
    (h : ∀ p ∈ L, 0 ≤ p.1 ∧ p.2 ≤ 1) :
    listOpenUnion L ⊆ Set.Ico (0 : ℝ) 1 := by
  induction L with
  | nil => simp [listOpenUnion]
  | cons p ps ih =>
      intro t ht
      rcases ht with htp | htps
      · have hp := h p List.mem_cons_self
        exact ⟨le_trans hp.1 (le_of_lt htp.1), lt_of_lt_of_le htp.2 hp.2⟩
      · exact ih (fun q hq ↦ h q (List.mem_cons_of_mem p hq)) htps

private def IsDisjointValidList (minLen : ℝ) (L : List (ℝ × ℝ)) : Prop :=
  (∀ p ∈ L, 0 ≤ p.1 ∧ p.2 ≤ 1 ∧ minLen ≤ p.2 - p.1) ∧
    L.Pairwise (fun p q ↦ Disjoint (Set.Icc p.1 p.2) (Set.Icc q.1 q.2))

private lemma listTotalLen_nonneg {L : List (ℝ × ℝ)} (h : ∀ p ∈ L, 0 ≤ p.2 - p.1) :
    0 ≤ listTotalLen L := by
  induction L with
  | nil => simp [listTotalLen]
  | cons p ps ih =>
      simp only [listTotalLen]
      exact add_nonneg (h p List.mem_cons_self) (ih fun q hq ↦ h q (List.mem_cons_of_mem p hq))

private lemma volume_listClosedUnion_eq {minLen : ℝ} {L : List (ℝ × ℝ)}
    (hmin : 0 ≤ minLen) (hL : IsDisjointValidList minLen L) :
    volume (listClosedUnion L) = ENNReal.ofReal (listTotalLen L) := by
  rcases hL with ⟨hbnd, hpair⟩
  induction L with
  | nil => simp [listClosedUnion, listTotalLen]
  | cons p ps ih =>
      rcases List.pairwise_cons.mp hpair with ⟨hdisj_head, hpair_tail⟩
      have hbnd_tail : ∀ q ∈ ps, 0 ≤ q.1 ∧ q.2 ≤ 1 ∧ minLen ≤ q.2 - q.1 :=
        fun q hq ↦ hbnd q (List.mem_cons_of_mem p hq)
      have hdisj : Disjoint (Set.Icc p.1 p.2) (listClosedUnion ps) := by
        rw [Set.disjoint_left]
        intro t htp htps
        rcases mem_listClosedUnion.mp htps with ⟨q, hq, htq⟩
        exact Set.disjoint_left.mp (hdisj_head q hq) htp htq
      simp only [listClosedUnion, listTotalLen]
      rw [measure_union hdisj (measurableSet_listClosedUnion ps), Real.volume_Icc,
        ih hbnd_tail hpair_tail]
      have hp_nn : 0 ≤ p.2 - p.1 := le_trans hmin (hbnd p List.mem_cons_self).2.2
      have hps_nn : 0 ≤ listTotalLen ps :=
        listTotalLen_nonneg fun q hq ↦ le_trans hmin (hbnd_tail q hq).2.2
      rw [ENNReal.ofReal_add hp_nn hps_nn]

private lemma volume_listOpenUnion_eq {minLen : ℝ} {L : List (ℝ × ℝ)}
    (hmin : 0 ≤ minLen) (hL : IsDisjointValidList minLen L) :
    volume (listOpenUnion L) = ENNReal.ofReal (listTotalLen L) := by
  rcases hL with ⟨hbnd, hpair⟩
  induction L with
  | nil => simp [listOpenUnion, listTotalLen]
  | cons p ps ih =>
      rcases List.pairwise_cons.mp hpair with ⟨hdisj_head, hpair_tail⟩
      have hbnd_tail : ∀ q ∈ ps, 0 ≤ q.1 ∧ q.2 ≤ 1 ∧ minLen ≤ q.2 - q.1 :=
        fun q hq ↦ hbnd q (List.mem_cons_of_mem p hq)
      have hmeas_open : ∀ M : List (ℝ × ℝ), MeasurableSet (listOpenUnion M) := by
        intro M
        induction M with
        | nil => exact MeasurableSet.empty
        | cons _ _ ihr => exact measurableSet_Ioo.union ihr
      have hdisj : Disjoint (Set.Ioo p.1 p.2) (listOpenUnion ps) := by
        refine Disjoint.mono Set.Ioo_subset_Icc_self (listOpenUnion_subset_listClosedUnion ps) ?_
        rw [Set.disjoint_left]
        intro t htp htps
        rcases mem_listClosedUnion.mp htps with ⟨q, hq, htq⟩
        exact Set.disjoint_left.mp (hdisj_head q hq) htp htq
      simp only [listOpenUnion, listTotalLen]
      rw [measure_union hdisj (hmeas_open ps), Real.volume_Ioo, ih hbnd_tail hpair_tail]
      have hp_nn : 0 ≤ p.2 - p.1 := le_trans hmin (hbnd p List.mem_cons_self).2.2
      have hps_nn : 0 ≤ listTotalLen ps :=
        listTotalLen_nonneg fun q hq ↦ le_trans hmin (hbnd_tail q hq).2.2
      rw [ENNReal.ofReal_add hp_nn hps_nn]

/-! ### Bisection compactness for decreasing closed subsets of `[0, 1]` -/

private lemma nonempty_iInter_decreasing_closed_in_Icc {U : ℕ → Set ℝ}
    (hsub0 : U 0 ⊆ Set.Icc (0 : ℝ) 1)
    (hanti : ∀ n : ℕ, U (n + 1) ⊆ U n)
    (hclosed : ∀ n : ℕ, IsClosed (U n))
    (hne : ∀ n : ℕ, (U n).Nonempty) :
    (⋂ n : ℕ, U n).Nonempty := by
  classical
  have hanti_le : ∀ {m n : ℕ}, m ≤ n → U n ⊆ U m := by
    intro m n hmn
    induction hmn with
    | refl => exact Set.Subset.rfl
    | @step k _ ih => exact Set.Subset.trans (hanti k) ih
  let stepPair : ℝ × ℝ → ℝ × ℝ := fun p ↦
    let mid := (p.1 + p.2) / 2
    if ∀ n : ℕ, (U n ∩ Set.Icc p.1 mid).Nonempty then (p.1, mid) else (mid, p.2)
  let ab : ℕ → ℝ × ℝ := fun m ↦ Nat.rec (0, 1) (fun _ p ↦ stepPair p) m
  have hab_succ : ∀ m : ℕ, ab (m + 1) = stepPair (ab m) := fun _ ↦ rfl
  have hinv : ∀ m : ℕ,
      (ab m).2 - (ab m).1 = (1 / 2 : ℝ) ^ m ∧
        ∀ n : ℕ, (U n ∩ Set.Icc (ab m).1 (ab m).2).Nonempty := by
    intro m
    induction m with
    | zero =>
        refine ⟨by simp [ab], fun n ↦ ?_⟩
        rcases hne n with ⟨x, hx⟩
        exact ⟨x, hx, hsub0 (hanti_le (Nat.zero_le n) hx)⟩
    | succ m ih =>
        rw [hab_succ]
        dsimp [stepPair]
        set a := (ab m).1
        set b := (ab m).2
        set mid := (a + b) / 2
        split_ifs with hleft
        · refine ⟨?_, hleft⟩
          dsimp only [mid]
          rw [pow_succ']
          linarith [ih.1]
        · refine ⟨?_, fun n ↦ ?_⟩
          · dsimp only [mid]
            rw [pow_succ']
            linarith [ih.1]
          · have hex : ∃ n₀ : ℕ, ¬ (U n₀ ∩ Set.Icc a mid).Nonempty := not_forall.mp hleft
            rcases hex with ⟨n₀, hn₀⟩
            rcases ih.2 (max n n₀) with ⟨x, hxU, hxI⟩
            have hnot_mid : ¬ (x ≤ mid) := by
              intro hx_mid
              exact hn₀ ⟨x, hanti_le (le_max_right n n₀) hxU, ⟨hxI.1, hx_mid⟩⟩
            exact ⟨x, hanti_le (le_max_left n n₀) hxU, ⟨le_of_lt (not_le.mp hnot_mid), hxI.2⟩⟩
  have hlr : ∀ m : ℕ, (ab m).1 ≤ (ab m).2 := by
    intro m
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    linarith [(hinv m).1]
  have ha_mono : ∀ m : ℕ, (ab m).1 ≤ (ab (m + 1)).1 := by
    intro m
    have hlr_m := hlr m
    rw [hab_succ]
    dsimp [stepPair]
    split_ifs <;> linarith
  have hb_anti : ∀ m : ℕ, (ab (m + 1)).2 ≤ (ab m).2 := by
    intro m
    have hlr_m := hlr m
    rw [hab_succ]
    dsimp [stepPair]
    split_ifs <;> linarith
  rcases nested_closed_intervals_nonempty hlr ha_mono hb_anti with ⟨t₀, ht₀⟩
  refine ⟨t₀, Set.mem_iInter.mpr fun n ↦ ?_⟩
  rw [← (hclosed n).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  set m : ℕ := ⌈1 / ε⌉.toNat + 1
  have hm_pow : (1 / 2 : ℝ) ^ m < ε := by
    have hber : ((m : ℝ) + 1) ≤ (2 : ℝ) ^ m := by
      clear * -
      induction m with
      | zero => norm_num
      | succ k ih =>
          push_cast
          rw [pow_succ']
          linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ k from one_le_pow₀ (by norm_num)]
    have hgt : 1 / ε < (m : ℝ) + 1 := by
      have h1 : 0 ≤ 1 / ε := by positivity
      have hceil : 1 / ε ≤ (⌈1 / ε⌉ : ℝ) := Int.le_ceil (1 / ε)
      have hcast : ((⌈1 / ε⌉.toNat : ℕ) : ℝ) = (⌈1 / ε⌉ : ℝ) := by
        have hz : ((⌈1 / ε⌉.toNat : ℕ) : ℤ) = ⌈1 / ε⌉ :=
          Int.toNat_of_nonneg (le_trans (by norm_num) (Int.ceil_mono h1))
        exact_mod_cast hz
      dsimp [m]
      push_cast
      linarith
    have hlt_pow : 1 / ε < (2 : ℝ) ^ m := lt_of_lt_of_le hgt hber
    have hpow_pos : 0 < (2 : ℝ) ^ m := by positivity
    rw [one_div, inv_pow, inv_lt_iff_one_lt_mul₀ hpow_pos, mul_comm]
    exact (div_lt_iff₀ hε).mp hlt_pow
  rcases (hinv m).2 n with ⟨y, hyU, hyI⟩
  refine ⟨y, hyU, ?_⟩
  rw [Real.dist_eq]
  have htI := ht₀ m
  have habs_le : |t₀ - y| ≤ (ab m).2 - (ab m).1 := by
    rw [abs_le]
    constructor <;> linarith [htI.1, htI.2, hyI.1, hyI.2]
  rw [(hinv m).1] at habs_le
  exact lt_of_le_of_lt habs_le hm_pow

/-! ### Three-interval unit-period Lebesgue measure bound for `distInt (v t + s) ≤ η` -/

private lemma volume_unit_bad_le {v s a η : ℝ} (hv : 0 < v) (hη0 : 0 ≤ η) (hη_half : η ≤ 1 / 2) :
    volume {t ∈ Set.Icc a (a + 1 / v) | distInt (v * t + s) ≤ η} ≤
      ENNReal.ofReal (2 * η / v) := by
  have hv_ne : v ≠ 0 := ne_of_gt hv
  set A := v * a + s
  set m : ℤ := ⌊A⌋
  have hm_le : (m : ℝ) ≤ A := Int.floor_le A
  have hA_lt : A < (m : ℝ) + 1 := Int.lt_floor_add_one A
  let Lf (k : ℤ) : ℝ := max a (((k : ℝ) - η - s) / v)
  let Rf (k : ℤ) : ℝ := min (a + 1 / v) (((k : ℝ) + η - s) / v)
  have hsub :
      {t ∈ Set.Icc a (a + 1 / v) | distInt (v * t + s) ≤ η} ⊆
        Set.Icc (Lf m) (Rf m) ∪ Set.Icc (Lf (m + 1)) (Rf (m + 1)) ∪
          Set.Icc (Lf (m + 2)) (Rf (m + 2)) := by
    intro t ⟨⟨hat, htb⟩, hdist⟩
    rcases exists_abs_sub_int_eq_distInt (v * t + s) with ⟨z, hz⟩
    have habs : |(v * t + s) - (z : ℝ)| ≤ η := by linarith
    rw [abs_le] at habs
    have hvt_low : A ≤ v * t + s := by dsimp [A]; nlinarith
    have hvt_high : v * t + s ≤ A + 1 := by
      dsimp [A]
      have h1 : v * t ≤ v * (a + 1 / v) := mul_le_mul_of_nonneg_left htb (le_of_lt hv)
      have h2 : v * (a + 1 / v) = v * a + 1 := by field_simp [hv_ne]
      linarith
    have hmz : m ≤ z := by
      have hlt : ((m - 1 : ℤ) : ℝ) < (z : ℝ) := by push_cast; linarith
      have hlt_int : m - 1 < z := Int.cast_lt.mp hlt
      omega
    have hzm2 : z ≤ m + 2 := by
      have hlt : (z : ℝ) < ((m + 3 : ℤ) : ℝ) := by push_cast; linarith
      have hlt_int : z < m + 3 := Int.cast_lt.mp hlt
      omega
    have ht_in : ∀ k : ℤ, z = k → t ∈ Set.Icc (Lf k) (Rf k) := by
      intro k hk
      subst hk
      refine ⟨max_le hat ?_, le_min htb ?_⟩
      · rw [div_le_iff₀ hv]; linarith
      · rw [le_div_iff₀ hv]; linarith
    have hcases : z = m ∨ z = m + 1 ∨ z = m + 2 := by omega
    rcases hcases with h0 | h1 | h2
    · exact Or.inl (Or.inl (ht_in m h0))
    · exact Or.inl (Or.inr (ht_in (m + 1) h1))
    · exact Or.inr (ht_in (m + 2) h2)
  have hofReal_max : ∀ x : ℝ, ENNReal.ofReal x = ENNReal.ofReal (max 0 x) := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_right hx]
    · rw [max_eq_left hx, ENNReal.ofReal_of_nonpos hx, ENNReal.ofReal_zero]
  have hvol_union :
      volume (Set.Icc (Lf m) (Rf m) ∪ Set.Icc (Lf (m + 1)) (Rf (m + 1)) ∪
          Set.Icc (Lf (m + 2)) (Rf (m + 2))) ≤
        ENNReal.ofReal (max 0 (Rf m - Lf m) + max 0 (Rf (m + 1) - Lf (m + 1)) +
          max 0 (Rf (m + 2) - Lf (m + 2))) := by
    calc
      volume (Set.Icc (Lf m) (Rf m) ∪ Set.Icc (Lf (m + 1)) (Rf (m + 1)) ∪
          Set.Icc (Lf (m + 2)) (Rf (m + 2)))
        ≤ volume (Set.Icc (Lf m) (Rf m) ∪ Set.Icc (Lf (m + 1)) (Rf (m + 1))) +
            volume (Set.Icc (Lf (m + 2)) (Rf (m + 2))) := measure_union_le _ _
      _ ≤ (volume (Set.Icc (Lf m) (Rf m)) + volume (Set.Icc (Lf (m + 1)) (Rf (m + 1)))) +
            volume (Set.Icc (Lf (m + 2)) (Rf (m + 2))) :=
          add_le_add (measure_union_le _ _) le_rfl
      _ = ENNReal.ofReal (max 0 (Rf m - Lf m)) +
            ENNReal.ofReal (max 0 (Rf (m + 1) - Lf (m + 1))) +
            ENNReal.ofReal (max 0 (Rf (m + 2) - Lf (m + 2))) := by
          simp only [Real.volume_Icc, ← hofReal_max]
      _ = ENNReal.ofReal (max 0 (Rf m - Lf m) + max 0 (Rf (m + 1) - Lf (m + 1)) +
            max 0 (Rf (m + 2) - Lf (m + 2))) := by
          rw [← ENNReal.ofReal_add (le_max_left _ _) (le_max_left _ _),
            ← ENNReal.ofReal_add (add_nonneg (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)]
  refine le_trans (measure_mono hsub) (le_trans hvol_union (ENNReal.ofReal_le_ofReal ?_))
  rw [le_div_iff₀ hv]
  have hmul_max : ∀ x : ℝ, max 0 x * v = max 0 (x * v) := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_right hx, max_eq_right (mul_nonneg hx (le_of_lt hv))]
    · rw [max_eq_left hx, zero_mul, max_eq_left (mul_nonpos_of_nonpos_of_nonneg hx (le_of_lt hv))]
  rw [add_mul, add_mul, hmul_max, hmul_max, hmul_max]
  set f := A - (m : ℝ)
  have hf0 : 0 ≤ f := by dsimp [f]; linarith
  have hf1 : f < 1 := by dsimp [f]; linarith
  have hterm_gen : ∀ (c : ℝ),
      (min (a + 1 / v) ((c + (m : ℝ) + η - s) / v) -
        max a ((c + (m : ℝ) - η - s) / v)) * v =
      min (f + 1) (c + η) - max f (c - η) := by
    intro c
    rw [sub_mul, min_mul_of_nonneg _ _ (le_of_lt hv), max_mul_of_nonneg _ _ (le_of_lt hv)]
    have ha1 : (a + 1 / v) * v = (f + 1) + ((m : ℝ) - s) := by
      dsimp [f, A]
      field_simp [hv_ne]
      ring
    have ha0 : a * v = f + ((m : ℝ) - s) := by
      dsimp [f, A]
      ring
    rw [ha1, ha0, div_mul_cancel₀ _ hv_ne, div_mul_cancel₀ _ hv_ne,
      show c + (m : ℝ) + η - s = (c + η) + ((m : ℝ) - s) by ring,
      show c + (m : ℝ) - η - s = (c - η) + ((m : ℝ) - s) by ring,
      min_add_add_right, max_add_add_right, add_sub_add_right_eq_sub]
  have hterm0 : (Rf m - Lf m) * v = min (f + 1) η - max f (-η) := by
    have h := hterm_gen 0
    simpa [Rf, Lf] using h
  have hterm1 : (Rf (m + 1) - Lf (m + 1)) * v = min (f + 1) (1 + η) - max f (1 - η) := by
    have h := hterm_gen 1
    dsimp [Rf, Lf]
    push_cast
    simpa [add_comm ((1 : ℝ)) (m : ℝ)] using h
  have hterm2 : (Rf (m + 2) - Lf (m + 2)) * v = min (f + 1) (2 + η) - max f (2 - η) := by
    have h := hterm_gen 2
    dsimp [Rf, Lf]
    push_cast
    simpa [add_comm ((2 : ℝ)) (m : ℝ)] using h
  rw [hterm0, hterm1, hterm2]
  rw [min_eq_right (by linarith : η ≤ f + 1), max_eq_left (by linarith : -η ≤ f),
    min_eq_left (by linarith : f + 1 ≤ 2 + η), max_eq_right (by linarith : f ≤ 2 - η)]
  by_cases hfη : f ≤ η
  · rw [max_eq_right (by linarith : 0 ≤ η - f),
      min_eq_left (by linarith : f + 1 ≤ 1 + η),
      max_eq_right (by linarith : f ≤ 1 - η),
      max_eq_right (by linarith : 0 ≤ f + 1 - (1 - η)),
      max_eq_left (by linarith : f + 1 - (2 - η) ≤ 0)]
    linarith
  · rw [max_eq_left (by linarith : η - f ≤ 0)]
    by_cases hf1η : f ≤ 1 - η
    · rw [min_eq_right (by linarith : 1 + η ≤ f + 1),
        max_eq_right hf1η,
        max_eq_right (by linarith : 0 ≤ 1 + η - (1 - η)),
        max_eq_left (by linarith : f + 1 - (2 - η) ≤ 0)]
      linarith
    · rw [min_eq_right (by linarith : 1 + η ≤ f + 1),
        max_eq_left (by linarith : 1 - η ≤ f),
        max_eq_right (by linarith : 0 ≤ 1 + η - f),
        max_eq_right (by linarith : 0 ≤ f + 1 - (2 - η))]
      linarith

private lemma volume_Icc_zero_one_int_bad_le {v : ℤ} {s η : ℝ}
    (hv : 0 < v) (hη0 : 0 ≤ η) (hη_half : η ≤ 1 / 2) :
    volume {t ∈ Set.Icc (0 : ℝ) 1 | distInt ((v : ℝ) * t + s) ≤ η} ≤
      ENNReal.ofReal (2 * η) := by
  have hv_r : 0 < (v : ℝ) := Int.cast_pos.mpr hv
  have hv_ne : (v : ℝ) ≠ 0 := ne_of_gt hv_r
  set N : ℕ := v.toNat
  have hN_pos : 0 < N := by
    dsimp [N]
    omega
  have hN_cast : (N : ℝ) = (v : ℝ) := by
    have hz : ((v.toNat : ℕ) : ℤ) = v := Int.toNat_of_nonneg (le_of_lt hv)
    exact_mod_cast hz
  have hcover :
      {t ∈ Set.Icc (0 : ℝ) 1 | distInt ((v : ℝ) * t + s) ≤ η} ⊆
        ⋃ j ∈ Finset.range N,
          {t ∈ Set.Icc ((j : ℝ) / (v : ℝ)) ((j : ℝ) / (v : ℝ) + 1 / (v : ℝ)) |
            distInt ((v : ℝ) * t + s) ≤ η} := by
    intro t ⟨⟨ht0, ht1⟩, hdist⟩
    rw [Set.mem_iUnion₂]
    rcases lt_or_eq_of_le ht1 with ht_lt1 | rfl
    · set j : ℕ := ⌊(v : ℝ) * t⌋.toNat
      have hvt_nn : 0 ≤ (v : ℝ) * t := mul_nonneg (le_of_lt hv_r) ht0
      have hfl_nn : 0 ≤ ⌊(v : ℝ) * t⌋ := Int.floor_nonneg.mpr hvt_nn
      have hj_cast : (j : ℝ) = (⌊(v : ℝ) * t⌋ : ℝ) := by
        have hz : ((⌊(v : ℝ) * t⌋.toNat : ℕ) : ℤ) = ⌊(v : ℝ) * t⌋ := Int.toNat_of_nonneg hfl_nn
        exact_mod_cast hz
      have hj_lt : j < N := by
        have hvt_lt : (v : ℝ) * t < (v : ℝ) := by nlinarith
        have hfl_lt : (⌊(v : ℝ) * t⌋ : ℝ) < (N : ℝ) := by
          rw [hN_cast]
          exact lt_of_le_of_lt (Int.floor_le _) hvt_lt
        rw [← hj_cast] at hfl_lt
        exact Nat.cast_lt.mp hfl_lt
      refine ⟨j, Finset.mem_range.mpr hj_lt, ⟨?_, ?_⟩, hdist⟩
      · rw [div_le_iff₀ hv_r, hj_cast, mul_comm t (v : ℝ)]
        exact Int.floor_le ((v : ℝ) * t)
      · rw [← add_div, le_div_iff₀ hv_r, hj_cast, mul_comm t (v : ℝ)]
        exact le_of_lt (Int.lt_floor_add_one ((v : ℝ) * t))
    · refine ⟨N - 1, Finset.mem_range.mpr (by omega), ⟨?_, ?_⟩, hdist⟩
      · rw [div_le_iff₀ hv_r]
        have hle : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
        linarith
      · rw [← add_div, le_div_iff₀ hv_r, Nat.cast_sub hN_pos, Nat.cast_one, hN_cast]
        linarith
  calc
    volume {t ∈ Set.Icc (0 : ℝ) 1 | distInt ((v : ℝ) * t + s) ≤ η}
      ≤ volume (⋃ j ∈ Finset.range N,
          {t ∈ Set.Icc ((j : ℝ) / (v : ℝ)) ((j : ℝ) / (v : ℝ) + 1 / (v : ℝ)) |
            distInt ((v : ℝ) * t + s) ≤ η}) := measure_mono hcover
    _ ≤ ∑ j ∈ Finset.range N,
          volume {t ∈ Set.Icc ((j : ℝ) / (v : ℝ)) ((j : ℝ) / (v : ℝ) + 1 / (v : ℝ)) |
            distInt ((v : ℝ) * t + s) ≤ η} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ Finset.range N, ENNReal.ofReal (2 * η / (v : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ volume_unit_bad_le hv_r hη0 hη_half
    _ = ENNReal.ofReal (2 * η) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), hN_cast,
            mul_div_cancel₀ _ hv_ne]

/-- Any interval `[a, b]` has bad-stripe Lebesgue measure `{t ∈ [a, b] | distInt (v t + s) ≤ η}`
at most `2 η ((b - a) + 1 / v)` for any `v > 0`, `s ∈ ℝ`, and `0 ≤ η ≤ 1 / 2`. -/
lemma volume_Icc_real_bad_le {v s a b η : ℝ}
    (hv : 0 < v) (hab : a ≤ b) (hη0 : 0 ≤ η) (hη_half : η ≤ 1 / 2) :
    volume {t ∈ Set.Icc a b | distInt (v * t + s) ≤ η} ≤
      ENNReal.ofReal (2 * η * ((b - a) + 1 / v)) := by
  have hv_ne : v ≠ 0 := ne_of_gt hv
  have hM_nn : 0 ≤ v * (b - a) := mul_nonneg (le_of_lt hv) (by linarith)
  set N : ℕ := ⌊v * (b - a)⌋.toNat + 1
  have hN_cast : (N : ℝ) = (⌊v * (b - a)⌋ : ℝ) + 1 := by
    have hz : ((⌊v * (b - a)⌋.toNat : ℕ) : ℤ) = ⌊v * (b - a)⌋ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr hM_nn)
    dsimp [N]
    push_cast
    exact congrArg (fun x : ℝ ↦ x + 1) (by exact_mod_cast hz)
  have hcover :
      {t ∈ Set.Icc a b | distInt (v * t + s) ≤ η} ⊆
        ⋃ j ∈ Finset.range N,
          {t ∈ Set.Icc (a + (j : ℝ) / v) (a + (j : ℝ) / v + 1 / v) |
            distInt (v * t + s) ≤ η} := by
    intro t ⟨⟨hat, htb⟩, hdist⟩
    rw [Set.mem_iUnion₂]
    set j : ℕ := ⌊v * (t - a)⌋.toNat
    have hvta_nn : 0 ≤ v * (t - a) := mul_nonneg (le_of_lt hv) (by linarith)
    have hj_cast : (j : ℝ) = (⌊v * (t - a)⌋ : ℝ) := by
      have hz : ((⌊v * (t - a)⌋.toNat : ℕ) : ℤ) = ⌊v * (t - a)⌋ :=
        Int.toNat_of_nonneg (Int.floor_nonneg.mpr hvta_nn)
      exact_mod_cast hz
    have hj_lt : j < N := by
      have hmono : ⌊v * (t - a)⌋ ≤ ⌊v * (b - a)⌋ :=
        Int.floor_mono (mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hv))
      have hlt_r : (j : ℝ) < (N : ℝ) := by
        rw [hj_cast, hN_cast]
        have hm_r : (⌊v * (t - a)⌋ : ℝ) ≤ (⌊v * (b - a)⌋ : ℝ) := Int.cast_le.mpr hmono
        linarith
      exact Nat.cast_lt.mp hlt_r
    refine ⟨j, Finset.mem_range.mpr hj_lt, ⟨?_, ?_⟩, hdist⟩
    · have h1 : (j : ℝ) ≤ v * (t - a) := by rw [hj_cast]; exact Int.floor_le (v * (t - a))
      have h2 : (j : ℝ) / v ≤ t - a := (div_le_iff₀ hv).mpr (by linarith)
      linarith
    · have h1 : v * (t - a) ≤ (j : ℝ) + 1 := by
        rw [hj_cast]
        exact le_of_lt (Int.lt_floor_add_one (v * (t - a)))
      have h2 : t - a ≤ ((j : ℝ) + 1) / v := (le_div_iff₀ hv).mpr (by linarith)
      rw [add_div] at h2
      linarith
  calc
    volume {t ∈ Set.Icc a b | distInt (v * t + s) ≤ η}
      ≤ volume (⋃ j ∈ Finset.range N,
          {t ∈ Set.Icc (a + (j : ℝ) / v) (a + (j : ℝ) / v + 1 / v) |
            distInt (v * t + s) ≤ η}) := measure_mono hcover
    _ ≤ ∑ j ∈ Finset.range N,
          volume {t ∈ Set.Icc (a + (j : ℝ) / v) (a + (j : ℝ) / v + 1 / v) |
            distInt (v * t + s) ≤ η} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ Finset.range N, ENNReal.ofReal (2 * η / v) :=
          Finset.sum_le_sum fun j _ ↦ volume_unit_bad_le hv hη0 hη_half
    _ = ENNReal.ofReal ((N : ℝ) * (2 * η / v)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    _ ≤ ENNReal.ofReal (2 * η * ((b - a) + 1 / v)) := by
          apply ENNReal.ofReal_le_ofReal
          have hN_le : (N : ℝ) ≤ v * (b - a) + 1 := by
            rw [hN_cast]
            linarith [Int.floor_le (v * (b - a))]
          have h1 : (N : ℝ) * (2 * η / v) ≤ (v * (b - a) + 1) * (2 * η / v) :=
            mul_le_mul_of_nonneg_right hN_le (div_nonneg (by linarith) (le_of_lt hv))
          have h2 : (v * (b - a) + 1) * (2 * η / v) = 2 * η * ((b - a) + 1 / v) := by
            field_simp [hv_ne]
          linarith

/-! ### Non-dyadic subdivide-and-prune operator -/

private noncomputable def clipGoodForInt (v s δ : ℝ) (p : ℝ × ℝ) (m : ℤ) : ℝ × ℝ :=
  (max p.1 (((m : ℝ) + δ - s) / v), min p.2 (((m : ℝ) + 1 - δ - s) / v))

private noncomputable def subdivideAndPruneOne (v s δ h : ℝ) (p : ℝ × ℝ) : List (ℝ × ℝ) := by
  classical
  exact ((Finset.Icc ⌊v * p.1 + s⌋ ⌈v * p.2 + s⌉).toList.map (clipGoodForInt v s δ p)).filter
    fun q ↦ decide (h / v ≤ q.2 - q.1)

private noncomputable def subdivideAndPruneList (v s δ h : ℝ) (L : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  L.flatMap (subdivideAndPruneOne v s δ h)

private lemma mem_listClosedUnion_flatMap {t : ℝ} {L : List (ℝ × ℝ)} {f : ℝ × ℝ → List (ℝ × ℝ)} :
    t ∈ listClosedUnion (L.flatMap f) ↔ ∃ p ∈ L, t ∈ listClosedUnion (f p) := by
  simp only [mem_listClosedUnion, List.mem_flatMap]
  constructor
  · rintro ⟨q, ⟨p, hp, hqp⟩, htq⟩
    exact ⟨p, hp, q, hqp, htq⟩
  · rintro ⟨p, hp, q, hqp, htq⟩
    exact ⟨q, ⟨p, hp, hqp⟩, htq⟩

private lemma subdivideAndPruneOne_props {v s δ h : ℝ} {p : ℝ × ℝ}
    (hv : 0 < v) (hδ : 0 < δ) (hh : 0 < h) (h2δh : 2 * δ + h ≤ 1)
    (hp0 : 0 ≤ p.1) (hp1 : p.2 ≤ 1) (hplen : h / v ≤ p.2 - p.1) :
    IsDisjointValidList (h / v) (subdivideAndPruneOne v s δ h p) ∧
      (∀ q ∈ subdivideAndPruneOne v s δ h p,
        Set.Icc q.1 q.2 ⊆ Set.Icc p.1 p.2 ∧
          ∀ t ∈ Set.Icc q.1 q.2, δ ≤ distInt (v * t + s)) ∧
      (∀ t ∈ Set.Icc p.1 p.2,
        t ∉ listClosedUnion (subdivideAndPruneOne v s δ h p) →
          distInt (v * t + s) ≤ δ + h) := by
  classical
  have hv_ne : v ≠ 0 := ne_of_gt hv
  have hsub_props : ∀ q ∈ subdivideAndPruneOne v s δ h p,
      0 ≤ q.1 ∧ q.2 ≤ 1 ∧ h / v ≤ q.2 - q.1 ∧
        Set.Icc q.1 q.2 ⊆ Set.Icc p.1 p.2 ∧
        ∀ t ∈ Set.Icc q.1 q.2, δ ≤ distInt (v * t + s) := by
    intro q hq
    simp only [subdivideAndPruneOne, List.mem_filter, List.mem_map,
      decide_eq_true_eq] at hq
    rcases hq with ⟨⟨m, _, rfl⟩, hqlen⟩
    have hq1_ge : p.1 ≤ (clipGoodForInt v s δ p m).1 := le_max_left _ _
    have hq2_le : (clipGoodForInt v s δ p m).2 ≤ p.2 := min_le_left _ _
    refine ⟨le_trans hp0 hq1_ge, le_trans hq2_le hp1, hqlen,
      fun t ht ↦ ⟨le_trans hq1_ge ht.1, le_trans ht.2 hq2_le⟩, fun t ht ↦ ?_⟩
    have hlow : ((m : ℝ) + δ - s) / v ≤ t := le_trans (le_max_right _ _) ht.1
    have hhigh : t ≤ ((m : ℝ) + 1 - δ - s) / v := le_trans ht.2 (min_le_right _ _)
    rw [div_le_iff₀ hv] at hlow
    rw [le_div_iff₀ hv] at hhigh
    exact distInt_ge_of_mem_Icc_int (m := m) (by linarith) (by linarith)
  have hpair_map :
      ((Finset.Icc ⌊v * p.1 + s⌋ ⌈v * p.2 + s⌉).toList.map (clipGoodForInt v s δ p)).Pairwise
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
  have hpair :
      (subdivideAndPruneOne v s δ h p).Pairwise
        (fun q₁ q₂ ↦ Disjoint (Set.Icc q₁.1 q₁.2) (Set.Icc q₂.1 q₂.2)) := by
    simpa only [subdivideAndPruneOne] using hpair_map.filter _
  refine ⟨⟨fun q hq ↦ ⟨(hsub_props q hq).1, (hsub_props q hq).2.1, (hsub_props q hq).2.2.1⟩, hpair⟩,
    fun q hq ↦ (hsub_props q hq).2.2.2, fun t htp hnotmem ↦ ?_⟩
  by_cases hlt_δ : distInt (v * t + s) < δ
  · linarith
  · have hge_δ : δ ≤ distInt (v * t + s) := not_lt.mp hlt_δ
    set m : ℤ := ⌊v * t + s⌋
    have hf_eq : (m : ℝ) + Int.fract (v * t + s) = v * t + s := Int.floor_add_fract (v * t + s)
    have hm_low : (m : ℝ) + δ ≤ v * t + s := by
      unfold distInt at hge_δ
      linarith [le_trans hge_δ (min_le_left _ _)]
    have hm_high : v * t + s ≤ (m : ℝ) + 1 - δ := by
      unfold distInt at hge_δ
      linarith [le_trans hge_δ (min_le_right _ _)]
    have hm_mem : m ∈ (Finset.Icc ⌊v * p.1 + s⌋ ⌈v * p.2 + s⌉).toList := by
      rw [Finset.mem_toList, Finset.mem_Icc]
      refine ⟨Int.floor_mono (by nlinarith [htp.1]),
        le_trans (Int.floor_le_ceil _) (Int.ceil_mono (by nlinarith [htp.2]))⟩
    set q := clipGoodForInt v s δ p m
    have htq : t ∈ Set.Icc q.1 q.2 := by
      refine ⟨max_le htp.1 ?_, le_min htp.2 ?_⟩
      · rw [div_le_iff₀ hv]; linarith
      · rw [le_div_iff₀ hv]; linarith
    have hq_short : q.2 - q.1 < h / v := by
      by_contra hnot_short
      have hge_hv : h / v ≤ q.2 - q.1 := not_lt.mp hnot_short
      apply hnotmem
      rw [mem_listClosedUnion]
      refine ⟨q, ?_, htq⟩
      simp only [subdivideAndPruneOne, List.mem_filter, List.mem_map, decide_eq_true_eq]
      exact ⟨⟨m, hm_mem, rfl⟩, hge_hv⟩
    set α_m := ((m : ℝ) + δ - s) / v
    set β_m := ((m : ℝ) + 1 - δ - s) / v
    have hβα : h / v ≤ β_m - α_m := by
      dsimp [α_m, β_m]
      rw [div_sub_div_same]
      have hnum : ((m : ℝ) + 1 - δ - s) - ((m : ℝ) + δ - s) = 1 - 2 * δ := by ring
      rw [hnum]
      exact (div_le_div_iff_of_pos_right hv).mpr (by linarith)
    by_cases hleft : p.1 ≤ α_m
    · have hq1 : q.1 = α_m := max_eq_right hleft
      by_cases hright : p.2 ≤ β_m
      · have hq2 : q.2 = p.2 := min_eq_left hright
        rw [hq1, hq2] at hq_short
        have hp2_lt : v * p.2 + s < (m : ℝ) + δ + h := by
          have h1 : p.2 - α_m < h / v := hq_short
          rw [lt_div_iff₀ hv] at h1
          have h2 : (p.2 - α_m) * v = v * p.2 + s - ((m : ℝ) + δ) := by
            dsimp [α_m]
            field_simp [hv_ne]
            ring
          linarith
        have hdist_m := distInt_le_abs_sub_int (v * t + s) m
        have habs : |(v * t + s) - (m : ℝ)| ≤ δ + h := by
          rw [abs_le]
          constructor <;> nlinarith [htp.2]
        exact le_trans hdist_m habs
      · have hq2 : q.2 = β_m := min_eq_right (le_of_lt (not_le.mp hright))
        rw [hq1, hq2] at hq_short
        linarith
    · have hq1 : q.1 = p.1 := max_eq_left (le_of_lt (not_le.mp hleft))
      by_cases hright : p.2 ≤ β_m
      · have hq2 : q.2 = p.2 := min_eq_left hright
        rw [hq1, hq2] at hq_short
        linarith
      · have hq2 : q.2 = β_m := min_eq_right (le_of_lt (not_le.mp hright))
        rw [hq1, hq2] at hq_short
        have hp1_gt : (m : ℝ) + 1 - δ - h < v * p.1 + s := by
          have h1 : β_m - p.1 < h / v := hq_short
          rw [lt_div_iff₀ hv] at h1
          have h2 : (β_m - p.1) * v = ((m : ℝ) + 1 - δ) - (v * p.1 + s) := by
            dsimp [β_m]
            field_simp [hv_ne]
            ring
          linarith
        have hdist_m1 := distInt_le_abs_sub_int (v * t + s) (m + 1)
        have habs : |(v * t + s) - ((m + 1 : ℤ) : ℝ)| ≤ δ + h := by
          push_cast
          rw [abs_le]
          constructor <;> nlinarith [htp.1]
        exact le_trans hdist_m1 habs

private lemma subdivideAndPruneList_props {v s δ h minPrev : ℝ} {L : List (ℝ × ℝ)}
    (hv : 0 < v) (hδ : 0 < δ) (hh : 0 < h) (h2δh : 2 * δ + h ≤ 1)
    (hmin_ge : h / v ≤ minPrev) (hL : IsDisjointValidList minPrev L) :
    IsDisjointValidList (h / v) (subdivideAndPruneList v s δ h L) ∧
      listClosedUnion (subdivideAndPruneList v s δ h L) ⊆ listClosedUnion L ∧
      (∀ t ∈ listClosedUnion (subdivideAndPruneList v s δ h L), δ ≤ distInt (v * t + s)) ∧
      (∀ t ∈ listClosedUnion L,
        t ∉ listClosedUnion (subdivideAndPruneList v s δ h L) →
          distInt (v * t + s) ≤ δ + h) := by
  rcases hL with ⟨hbnd, hpair⟩
  have hone : ∀ p ∈ L,
      IsDisjointValidList (h / v) (subdivideAndPruneOne v s δ h p) ∧
        (∀ q ∈ subdivideAndPruneOne v s δ h p,
          Set.Icc q.1 q.2 ⊆ Set.Icc p.1 p.2 ∧
            ∀ t ∈ Set.Icc q.1 q.2, δ ≤ distInt (v * t + s)) ∧
        (∀ t ∈ Set.Icc p.1 p.2,
          t ∉ listClosedUnion (subdivideAndPruneOne v s δ h p) →
            distInt (v * t + s) ≤ δ + h) := fun p hp ↦
    subdivideAndPruneOne_props hv hδ hh h2δh (hbnd p hp).1 (hbnd p hp).2.1
      (le_trans hmin_ge (hbnd p hp).2.2)
  have hvalid_flat : IsDisjointValidList (h / v) (subdivideAndPruneList v s δ h L) := by
    refine ⟨?_, ?_⟩
    · intro q hq
      simp only [subdivideAndPruneList, List.mem_flatMap] at hq
      rcases hq with ⟨p, hp, hqp⟩
      exact (hone p hp).1.1 q hqp
    · simp only [subdivideAndPruneList]
      clear hmin_ge
      induction L with
      | nil => simp
      | cons p ps ih =>
          rcases List.pairwise_cons.mp hpair with ⟨hdisj_p, hpair_ps⟩
          have hbnd_ps : ∀ r ∈ ps, 0 ≤ r.1 ∧ r.2 ≤ 1 ∧ minPrev ≤ r.2 - r.1 :=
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
  refine ⟨hvalid_flat, ?_, ?_, ?_⟩
  · intro t ht
    rw [subdivideAndPruneList, mem_listClosedUnion_flatMap] at ht
    rcases ht with ⟨p, hp, htp⟩
    rw [mem_listClosedUnion] at htp ⊢
    rcases htp with ⟨q, hqp, htq⟩
    exact ⟨p, hp, ((hone p hp).2.1 q hqp).1 htq⟩
  · intro t ht
    rw [subdivideAndPruneList, mem_listClosedUnion_flatMap] at ht
    rcases ht with ⟨p, hp, htp⟩
    rw [mem_listClosedUnion] at htp
    rcases htp with ⟨q, hqp, htq⟩
    exact ((hone p hp).2.1 q hqp).2 t htq
  · intro t htL hnot
    rw [mem_listClosedUnion] at htL
    rcases htL with ⟨p, hp, htp⟩
    apply (hone p hp).2.2 t htp
    intro hmem_p
    apply hnot
    rw [subdivideAndPruneList, mem_listClosedUnion_flatMap]
    exact ⟨p, hp, hmem_p⟩

private lemma volume_listClosedUnion_bad_le {v s η minLen : ℝ} {L : List (ℝ × ℝ)}
    (hv : 0 < v) (hmin_pos : 0 < minLen) (hη0 : 0 ≤ η) (hη_half : η ≤ 1 / 2)
    (hL : IsDisjointValidList minLen L) :
    volume (listClosedUnion L ∩ {t : ℝ | distInt (v * t + s) ≤ η}) ≤
      ENNReal.ofReal (2 * η * (1 + 1 / (v * minLen)) * listTotalLen L) := by
  rcases hL with ⟨hbnd, hpair⟩
  clear hpair
  induction L with
  | nil => simp [listClosedUnion, listTotalLen]
  | cons p ps ih =>
      have hbnd_ps : ∀ q ∈ ps, 0 ≤ q.1 ∧ q.2 ≤ 1 ∧ minLen ≤ q.2 - q.1 :=
        fun q hq ↦ hbnd q (List.mem_cons_of_mem p hq)
      have hp_len : minLen ≤ p.2 - p.1 := (hbnd p List.mem_cons_self).2.2
      have hp_ab : p.1 ≤ p.2 := by linarith
      simp only [listClosedUnion, listTotalLen, Set.union_inter_distrib_right]
      calc
        volume (Set.Icc p.1 p.2 ∩ {t : ℝ | distInt (v * t + s) ≤ η} ∪
            listClosedUnion ps ∩ {t : ℝ | distInt (v * t + s) ≤ η})
          ≤ volume (Set.Icc p.1 p.2 ∩ {t : ℝ | distInt (v * t + s) ≤ η}) +
              volume (listClosedUnion ps ∩ {t : ℝ | distInt (v * t + s) ≤ η}) :=
            measure_union_le _ _
        _ ≤ ENNReal.ofReal (2 * η * ((p.2 - p.1) + 1 / v)) +
              ENNReal.ofReal (2 * η * (1 + 1 / (v * minLen)) * listTotalLen ps) :=
            add_le_add (volume_Icc_real_bad_le hv hp_ab hη0 hη_half) (ih hbnd_ps)
        _ ≤ ENNReal.ofReal (2 * η * (1 + 1 / (v * minLen)) * (p.2 - p.1)) +
              ENNReal.ofReal (2 * η * (1 + 1 / (v * minLen)) * listTotalLen ps) := by
            refine add_le_add (ENNReal.ofReal_le_ofReal ?_) le_rfl
            have h1 : 1 / v ≤ (p.2 - p.1) / (v * minLen) := by
              have hvmin_pos : 0 < v * minLen := mul_pos hv hmin_pos
              rw [div_le_div_iff₀ hv hvmin_pos]
              nlinarith
            have hrew : 2 * η * (1 + 1 / (v * minLen)) * (p.2 - p.1) =
                2 * η * ((p.2 - p.1) + (p.2 - p.1) / (v * minLen)) := by ring
            rw [hrew]
            exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ = ENNReal.ofReal (2 * η * (1 + 1 / (v * minLen)) * ((p.2 - p.1) + listTotalLen ps)) := by
            have hfac_nn : 0 ≤ 2 * η * (1 + 1 / (v * minLen)) := by positivity
            have hps_nn : 0 ≤ listTotalLen ps :=
              listTotalLen_nonneg fun q hq ↦ le_trans (le_of_lt hmin_pos) (hbnd_ps q hq).2.2
            rw [← ENNReal.ofReal_add (mul_nonneg hfac_nn (by linarith)) (mul_nonneg hfac_nn hps_nn),
              ← mul_add]

/-! ### Headline Theorem 3a: Non-Dyadic `(r, G)`-Lacunary Good-Times Measure Bound -/

private noncomputable def lacunaryPrunedSeq (v : ℕ → ℤ) (s : ℕ → ℝ) (δ h : ℝ) :
    ℕ → List (ℝ × ℝ)
  | 0 => [(0, 1)]
  | n + 1 => subdivideAndPruneList (v n : ℝ) (s n) δ h (lacunaryPrunedSeq v s δ h n)

private lemma lacunaryPrunedSeq_structural {δ h : ℝ} {v : ℕ → ℤ} {s : ℕ → ℝ}
    (hδ : 0 < δ) (hh : 0 < h) (h2δ_plus_h : 2 * δ + h ≤ 1)
    (hv_pos : ∀ i : ℕ, 0 < v i) (hv_mono : Monotone v) :
    ∀ n : ℕ,
      IsDisjointValidList (if n = 0 then 1 else h / (v (n - 1) : ℝ))
          (lacunaryPrunedSeq v s δ h n) ∧
        listClosedUnion (lacunaryPrunedSeq v s δ h (n + 1)) ⊆
          listClosedUnion (lacunaryPrunedSeq v s δ h n) ∧
        (∀ t ∈ listClosedUnion (lacunaryPrunedSeq v s δ h (n + 1)),
          δ ≤ distInt ((v n : ℝ) * t + s n)) ∧
        (∀ t ∈ listClosedUnion (lacunaryPrunedSeq v s δ h n),
          t ∉ listClosedUnion (lacunaryPrunedSeq v s δ h (n + 1)) →
            distInt ((v n : ℝ) * t + s n) ≤ δ + h) := by
  have hh_lt1 : h < 1 := by linarith
  intro n
  have hvalid :
      IsDisjointValidList (if n = 0 then 1 else h / (v (n - 1) : ℝ))
        (lacunaryPrunedSeq v s δ h n) := by
    induction n with
    | zero =>
        refine ⟨?_, List.pairwise_singleton _ _⟩
        intro p hp
        simp only [lacunaryPrunedSeq, List.mem_singleton] at hp
        subst hp
        norm_num
    | succ k ih =>
        have hvk_pos : 0 < (v k : ℝ) := Int.cast_pos.mpr (hv_pos k)
        have hmin_ge : h / (v k : ℝ) ≤ (if k = 0 then 1 else h / (v (k - 1) : ℝ)) := by
          split_ifs with hk0
          · have hv_ge1 : (1 : ℝ) ≤ (v k : ℝ) := by exact_mod_cast hv_pos k
            rw [div_le_iff₀ hvk_pos]
            linarith
          · exact div_le_div_of_nonneg_left (le_of_lt hh) (Int.cast_pos.mpr (hv_pos (k - 1)))
              (Int.cast_le.mpr (hv_mono (by omega)))
        simpa [lacunaryPrunedSeq] using
          (subdivideAndPruneList_props (s := s k) hvk_pos hδ hh h2δ_plus_h hmin_ge ih).1
  have hvn_pos : 0 < (v n : ℝ) := Int.cast_pos.mpr (hv_pos n)
  have hmin_ge : h / (v n : ℝ) ≤ (if n = 0 then 1 else h / (v (n - 1) : ℝ)) := by
    split_ifs with hn0
    · have hv_ge1 : (1 : ℝ) ≤ (v n : ℝ) := by exact_mod_cast hv_pos n
      rw [div_le_iff₀ hvn_pos]
      linarith
    · exact div_le_div_of_nonneg_left (le_of_lt hh) (Int.cast_pos.mpr (hv_pos (n - 1)))
        (Int.cast_le.mpr (hv_mono (by omega)))
  have hprops := subdivideAndPruneList_props (s := s n) hvn_pos hδ hh h2δ_plus_h hmin_ge hvalid
  exact ⟨hvalid, hprops.2.1, hprops.2.2.1, hprops.2.2.2⟩

private lemma two_delta_add_h_le_one {r : ℕ} {G δ h : ℝ}
    (hr : 2 ≤ r) (hG : 1 < G) (hδ : 0 < δ) (hh : 0 < h)
    (hcond : 2 * (δ + h) * (1 + 1 / (G * h)) ≤
      (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1)) :
    2 * (δ + h) ≤ (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1) ∧
      δ + h ≤ 1 / 2 ∧
      2 * δ + h ≤ 1 := by
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hinv_half : 1 / (r : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr_ge2
  have hinv_nn : 0 ≤ 1 / (r : ℝ) := by positivity
  have hqp : (1 - 1 / (r : ℝ)) ^ (r - 1) ≤ 1 :=
    pow_le_one₀ (by linarith) (by linarith)
  have hE_half : (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1) ≤ 1 / 2 := by
    calc
      (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1)
        ≤ (1 / (r : ℝ)) * 1 := mul_le_mul_of_nonneg_left hqp hinv_nn
      _ ≤ 1 / 2 := by linarith
  have h1_le_fac : 1 ≤ 1 + 1 / (G * h) := by
    have hpos : 0 < 1 / (G * h) := by positivity
    linarith
  have h2δh_le : 2 * (δ + h) ≤ (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1) := by
    calc
      2 * (δ + h) = 2 * (δ + h) * 1 := (mul_one _).symm
      _ ≤ 2 * (δ + h) * (1 + 1 / (G * h)) :=
          mul_le_mul_of_nonneg_left h1_le_fac (by linarith)
      _ ≤ (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1) := hcond
  refine ⟨h2δh_le, by linarith, by linarith⟩

private lemma lacunaryPrunedSeq_len_ge {r : ℕ} {G δ h : ℝ} {v : ℕ → ℤ} {s : ℕ → ℝ}
    (hr : 2 ≤ r) (hG : 1 < G) (hδ : 0 < δ) (hh : 0 < h)
    (hv_pos : ∀ i : ℕ, 0 < v i)
    (hv_mono : Monotone v)
    (hv_lac : ∀ i : ℕ, G * (v i : ℝ) ≤ (v (i + r) : ℝ))
    (hcond : 2 * (δ + h) * (1 + 1 / (G * h)) ≤
      (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1)) :
    ∀ n : ℕ,
      (∀ m ≤ n, listClosedUnion (lacunaryPrunedSeq v s δ h n) ⊆
        listClosedUnion (lacunaryPrunedSeq v s δ h m)) ∧
        (∀ i < n, ∀ t ∈ listClosedUnion (lacunaryPrunedSeq v s δ h n),
          δ ≤ distInt ((v i : ℝ) * t + s i)) ∧
        (1 - 1 / (r : ℝ)) ^ n ≤ listTotalLen (lacunaryPrunedSeq v s δ h n) ∧
        (∀ i < n,
          (1 - 1 / (r : ℝ)) * listTotalLen (lacunaryPrunedSeq v s δ h i) ≤
            listTotalLen (lacunaryPrunedSeq v s δ h (i + 1))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  set q : ℝ := 1 - 1 / (r : ℝ)
  have hq_pos : 0 < q := by
    dsimp [q]
    have h1 : 1 / (r : ℝ) < 1 := (div_lt_one hr_pos).mpr (by linarith)
    linarith
  have hq_le1 : q ≤ 1 := by
    dsimp [q]
    have h1 : 0 ≤ 1 / (r : ℝ) := by positivity
    linarith
  rcases two_delta_add_h_le_one hr hG hδ hh hcond with ⟨h2δh_le, hδh_half, h2δ_plus_h⟩
  have hstruct := lacunaryPrunedSeq_structural (s := s) hδ hh h2δ_plus_h hv_pos hv_mono
  intro n
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m hm
        have hm0 : m = 0 := Nat.le_zero.mp hm
        subst hm0
        exact Set.Subset.rfl
      · intro i hi; omega
      · simp [lacunaryPrunedSeq, listTotalLen]
      · intro i hi; omega
  | succ n ih =>
      rcases ih with ⟨hsub_n, hgood_n, hlen_n, hstep_n⟩
      rcases hstruct n with ⟨hvalid_n, hsub_one, hgood_last, hdiff_bad⟩
      have hvalid_succ := (hstruct (n + 1)).1
      have hsub_all : ∀ m ≤ n + 1,
          listClosedUnion (lacunaryPrunedSeq v s δ h (n + 1)) ⊆
            listClosedUnion (lacunaryPrunedSeq v s δ h m) := by
        intro m hm
        rcases Nat.of_le_succ hm with hmn | rfl
        · exact Set.Subset.trans hsub_one (hsub_n m hmn)
        · exact Set.Subset.rfl
      have hgood_all : ∀ i < n + 1,
          ∀ t ∈ listClosedUnion (lacunaryPrunedSeq v s δ h (n + 1)),
            δ ≤ distInt ((v i : ℝ) * t + s i) := by
        intro i hi t ht
        by_cases hin : i < n
        · exact hgood_n i hin t (hsub_one ht)
        · have heq : i = n := by omega
          subst heq
          exact hgood_last t ht
      have hratio_step :
          q * listTotalLen (lacunaryPrunedSeq v s δ h n) ≤
            listTotalLen (lacunaryPrunedSeq v s δ h (n + 1)) := by
        set Un := listClosedUnion (lacunaryPrunedSeq v s δ h n)
        set Un1 := listClosedUnion (lacunaryPrunedSeq v s δ h (n + 1))
        set Ln := listTotalLen (lacunaryPrunedSeq v s δ h n)
        set Ln1 := listTotalLen (lacunaryPrunedSeq v s δ h (n + 1))
        have hvn_pos : 0 < (v n : ℝ) := Int.cast_pos.mpr (hv_pos n)
        have hmin_nn_n : 0 ≤ (if n = 0 then (1 : ℝ) else h / (v (n - 1) : ℝ)) := by
          split_ifs with hn0
          · norm_num
          · exact div_nonneg (le_of_lt hh) (le_of_lt (Int.cast_pos.mpr (hv_pos (n - 1))))
        have hmin_nn_n1 : 0 ≤ (if n + 1 = 0 then (1 : ℝ) else h / (v n : ℝ)) := by
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          exact div_nonneg (le_of_lt hh) (le_of_lt hvn_pos)
        have hvol_n : volume Un = ENNReal.ofReal Ln :=
          volume_listClosedUnion_eq hmin_nn_n hvalid_n
        have hvol_n1 : volume Un1 = ENNReal.ofReal Ln1 :=
          volume_listClosedUnion_eq hmin_nn_n1 hvalid_succ
        have hLn1_nn : 0 ≤ Ln1 :=
          listTotalLen_nonneg fun p hp ↦ le_trans hmin_nn_n1 (hvalid_succ.1 p hp).2.2
        have hdiff_vol : ENNReal.ofReal (Ln - Ln1) = volume (Un \ Un1) := by
          have hfin : volume Un1 ≠ ⊤ := by rw [hvol_n1]; exact ENNReal.ofReal_ne_top
          rw [measure_sdiff hsub_one (measurableSet_listClosedUnion _).nullMeasurableSet hfin,
            hvol_n, hvol_n1, ENNReal.ofReal_sub _ hLn1_nn]
        by_cases hlt_r : n < r
        · have hdiff_sub0 :
              Un \ Un1 ⊆ {t ∈ Set.Icc (0 : ℝ) 1 | distInt ((v n : ℝ) * t + s n) ≤ δ + h} := by
            intro t ⟨htn, htn1⟩
            have ht0 := hsub_n 0 (Nat.zero_le n) htn
            have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := by
              simpa [lacunaryPrunedSeq, listClosedUnion] using ht0
            exact ⟨ht_Icc, hdiff_bad t htn htn1⟩
          have hloss_enn : ENNReal.ofReal (Ln - Ln1) ≤ ENNReal.ofReal (2 * (δ + h)) := by
            rw [hdiff_vol]
            exact le_trans (measure_mono hdiff_sub0)
              (volume_Icc_zero_one_int_bad_le (hv_pos n) (by linarith) hδh_half)
          have hloss : Ln - Ln1 ≤ 2 * (δ + h) :=
            (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hloss_enn
          have hq_pow : q ^ (r - 1) ≤ q ^ n :=
            pow_le_pow_of_le_one (le_of_lt hq_pos) hq_le1 (by omega)
          have hloss_le : Ln - Ln1 ≤ (1 / (r : ℝ)) * Ln := by
            calc
              Ln - Ln1 ≤ 2 * (δ + h) := hloss
              _ ≤ (1 / (r : ℝ)) * q ^ (r - 1) := h2δh_le
              _ ≤ (1 / (r : ℝ)) * q ^ n := mul_le_mul_of_nonneg_left hq_pow (by positivity)
              _ ≤ (1 / (r : ℝ)) * Ln := mul_le_mul_of_nonneg_left hlen_n (by positivity)
          dsimp [q]
          linarith
        · have hge_r : r ≤ n := not_lt.mp hlt_r
          set m := n - r + 1
          have hmn : m ≤ n := by omega
          have hm_ne0 : m ≠ 0 := by omega
          have hm_sub : m - 1 = n - r := by omega
          set Um := listClosedUnion (lacunaryPrunedSeq v s δ h m)
          set Lm := listTotalLen (lacunaryPrunedSeq v s δ h m)
          have hdiff_subm :
              Un \ Un1 ⊆ Um ∩ {t : ℝ | distInt ((v n : ℝ) * t + s n) ≤ δ + h} :=
            fun t ⟨htn, htn1⟩ ↦ ⟨hsub_n m hmn htn, hdiff_bad t htn htn1⟩
          have hvnr_pos : 0 < (v (n - r) : ℝ) := Int.cast_pos.mpr (hv_pos (n - r))
          have hvalid_m :
              IsDisjointValidList (h / (v (n - r) : ℝ)) (lacunaryPrunedSeq v s δ h m) := by
            have hm_raw := (hstruct m).1
            simpa [hm_ne0, hm_sub] using hm_raw
          have hLm_nn : 0 ≤ Lm :=
            listTotalLen_nonneg fun p hp ↦ le_trans (by positivity) (hvalid_m.1 p hp).2.2
          have hloss_enn :
              ENNReal.ofReal (Ln - Ln1) ≤
                ENNReal.ofReal (2 * (δ + h) *
                  (1 + 1 / ((v n : ℝ) * (h / (v (n - r) : ℝ)))) * Lm) := by
            rw [hdiff_vol]
            exact le_trans (measure_mono hdiff_subm)
              (volume_listClosedUnion_bad_le hvn_pos (by positivity) (by linarith) hδh_half hvalid_m)
          have hloss_m :
              Ln - Ln1 ≤
                2 * (δ + h) * (1 + 1 / ((v n : ℝ) * (h / (v (n - r) : ℝ)))) * Lm :=
            (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hloss_enn
          have hv_ratio : G * h ≤ (v n : ℝ) * (h / (v (n - r) : ℝ)) := by
            have hidx : n - r + r = n := by omega
            have hlac := hv_lac (n - r)
            rw [hidx] at hlac
            have hmul := mul_le_mul_of_nonneg_right hlac (div_nonneg (le_of_lt hh) (le_of_lt hvnr_pos))
            have hsimp : G * (v (n - r) : ℝ) * (h / (v (n - r) : ℝ)) = G * h := by
              field_simp [ne_of_gt hvnr_pos]
            linarith
          have hcoeff_le :
              2 * (δ + h) * (1 + 1 / ((v n : ℝ) * (h / (v (n - r) : ℝ)))) ≤
                (1 / (r : ℝ)) * q ^ (r - 1) := by
            have hinv : 1 / ((v n : ℝ) * (h / (v (n - r) : ℝ))) ≤ 1 / (G * h) :=
              one_div_le_one_div_of_le (by positivity) hv_ratio
            have h1 : 2 * (δ + h) * (1 + 1 / ((v n : ℝ) * (h / (v (n - r) : ℝ)))) ≤
                2 * (δ + h) * (1 + 1 / (G * h)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            exact le_trans h1 hcond
          have hq_iter : ∀ d : ℕ, m + d ≤ n →
              q ^ d * Lm ≤ listTotalLen (lacunaryPrunedSeq v s δ h (m + d)) := by
            intro d
            induction d with
            | zero => intro _; simp [Lm]
            | succ d ihd =>
                intro hmd
                have hprev := ihd (by omega)
                have hst := hstep_n (m + d) (by omega)
                rw [pow_succ']
                calc
                  q * q ^ d * Lm = q * (q ^ d * Lm) := by ring
                  _ ≤ q * listTotalLen (lacunaryPrunedSeq v s δ h (m + d)) :=
                      mul_le_mul_of_nonneg_left hprev (le_of_lt hq_pos)
                  _ ≤ listTotalLen (lacunaryPrunedSeq v s δ h (m + d + 1)) := hst
          have hqLm_le_Ln : q ^ (r - 1) * Lm ≤ Ln := by
            have hmd : m + (r - 1) = n := by omega
            have h1 := hq_iter (r - 1) (by omega)
            simpa [hmd, Ln] using h1
          have hloss_le : Ln - Ln1 ≤ (1 / (r : ℝ)) * Ln := by
            calc
              Ln - Ln1 ≤ ((1 / (r : ℝ)) * q ^ (r - 1)) * Lm :=
                  le_trans hloss_m (mul_le_mul_of_nonneg_right hcoeff_le hLm_nn)
              _ = (1 / (r : ℝ)) * (q ^ (r - 1) * Lm) := by ring
              _ ≤ (1 / (r : ℝ)) * Ln := mul_le_mul_of_nonneg_left hqLm_le_Ln (by positivity)
          dsimp [q]
          linarith
      refine ⟨hsub_all, hgood_all, ?_, ?_⟩
      · rw [pow_succ']
        exact le_trans (mul_le_mul_of_nonneg_left hlen_n (le_of_lt hq_pos)) hratio_step
      · intro i hi
        by_cases hin : i < n
        · exact hstep_n i hin
        · have heq : i = n := by omega
          subst heq
          exact hratio_step

/-- **Headline Theorem 3a (Non-Dyadic `(r, G)`-Lacunary Good-Times Lebesgue Measure Bound)**:
for `r ≥ 2`, `G > 1`, `δ > 0`, `h > 0`, nondecreasing positive integer speeds `v : Fin k → ℤ`
satisfying `(v j : ℝ) ≥ G * (v i : ℝ)` whenever `i + r = j`, and arbitrary real phase shifts
`s : Fin k → ℝ`, if
`2 (δ + h) (1 + 1 / (G h)) ≤ (1 / r) (1 - 1 / r)^{r - 1}`, then
`volume {t ∈ [0, 1) : ∀ i, δ ≤ distInt (v_i t + s_i)} ≥ (1 - 1 / r)^k`.
This eliminates the base-`2` dyadic rounding factor `2 / (G h)` in Proposition 21.2 of
Yi–Gill–Kim–Bu (`arXiv:2610.40694v3`, Dec 2026), sharpening it strictly to `1 / (G h)`. -/
theorem non_dyadic_lacunary_good_times_measure_ge {k r : ℕ} {G δ h : ℝ}
    {v : Fin k → ℤ} {s : Fin k → ℝ}
    (hr : 2 ≤ r) (hG : 1 < G) (hδ : 0 < δ) (hh : 0 < h)
    (hv_pos : ∀ i : Fin k, 0 < v i)
    (hv_mono : Monotone v)
    (hv_lac : ∀ i j : Fin k, (i : ℕ) + r = (j : ℕ) → G * (v i : ℝ) ≤ (v j : ℝ))
    (hcond : 2 * (δ + h) * (1 + 1 / (G * h)) ≤
      (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1)) :
    (1 - 1 / (r : ℝ)) ^ k ≤
      (volume {t ∈ Set.Ico (0 : ℝ) 1 |
        ∀ i : Fin k, δ ≤ distInt ((v i : ℝ) * t + s i)}).toReal := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [pow_zero]
    have hset : {t ∈ Set.Ico (0 : ℝ) 1 | ∀ i : Fin 0, δ ≤ distInt ((v i : ℝ) * t + s i)} =
        Set.Ico (0 : ℝ) 1 := by
      ext t
      simp
    rw [hset, Real.volume_Ico]
    norm_num
  · have hk1 : k - 1 < k := by omega
    set C : ℤ := max 2 (⌈G⌉ + 1)
    have hC_ge2 : (2 : ℤ) ≤ C := le_max_left _ _
    have hC_gt_G : G < (C : ℝ) := by
      have h1 : G ≤ (⌈G⌉ : ℝ) := Int.le_ceil G
      have h2 : (⌈G⌉ : ℝ) + 1 ≤ (C : ℝ) := by
        have hz : ⌈G⌉ + 1 ≤ C := le_max_right _ _
        exact_mod_cast hz
      linarith
    set vExt : ℕ → ℤ := fun n ↦
      if hn : n < k then v ⟨n, hn⟩ else C ^ (n - (k - 1)) * v ⟨k - 1, hk1⟩
    set sExt : ℕ → ℝ := fun n ↦
      if hn : n < k then s ⟨n, hn⟩ else 0
    have hvExt_pos : ∀ n : ℕ, 0 < vExt n := by
      intro n
      dsimp [vExt]
      split_ifs with hn
      · exact hv_pos ⟨n, hn⟩
      · exact mul_pos (pow_pos (by omega) _) (hv_pos ⟨k - 1, hk1⟩)
    have hvExt_mono : Monotone vExt := by
      refine monotone_nat_of_le_succ fun n ↦ ?_
      by_cases hn1 : n + 1 < k
      · have hn : n < k := by omega
        simp only [vExt, hn, hn1, ↓reduceDIte]
        exact hv_mono (show (⟨n, hn⟩ : Fin k) ≤ ⟨n + 1, hn1⟩ from Nat.le_succ n)
      · by_cases hn : n < k
        · have hneq : n = k - 1 := by omega
          have hsub : n + 1 - (k - 1) = 1 := by omega
          simp only [vExt, hn, hn1, ↓reduceDIte, hsub, pow_one]
          have hfin : (⟨n, hn⟩ : Fin k) = ⟨k - 1, hk1⟩ := Fin.ext hneq
          rw [hfin]
          nlinarith [hv_pos ⟨k - 1, hk1⟩]
        · have hsub : n + 1 - (k - 1) = (n - (k - 1)) + 1 := by omega
          simp only [vExt, hn, hn1, ↓reduceDIte, hsub, pow_succ']
          have hpos_pow : 0 < C ^ (n - (k - 1)) * v ⟨k - 1, hk1⟩ :=
            mul_pos (pow_pos (by omega) _) (hv_pos ⟨k - 1, hk1⟩)
          nlinarith
    have hvExt_lac : ∀ n : ℕ, G * (vExt n : ℝ) ≤ (vExt (n + r) : ℝ) := by
      intro n
      by_cases hnr : n + r < k
      · have hn : n < k := by omega
        simp only [vExt, hn, hnr, ↓reduceDIte]
        exact hv_lac ⟨n, hn⟩ ⟨n + r, hnr⟩ rfl
      · by_cases hn : n < k
        · have hsub_ge1 : 1 ≤ n + r - (k - 1) := by omega
          simp only [vExt, hn, hnr, ↓reduceDIte, Int.cast_mul, Int.cast_pow]
          have hv_le : (v ⟨n, hn⟩ : ℝ) ≤ (v ⟨k - 1, hk1⟩ : ℝ) :=
            Int.cast_le.mpr (hv_mono (show (⟨n, hn⟩ : Fin k) ≤ ⟨k - 1, hk1⟩ from Nat.le_sub_one_of_lt hn))
          have hpow_ge : (C : ℝ) ≤ (C : ℝ) ^ (n + r - (k - 1)) := by
            have hC1 : (1 : ℝ) ≤ (C : ℝ) := by linarith
            calc
              (C : ℝ) = (C : ℝ) ^ (1 : ℕ) := (pow_one (C : ℝ)).symm
              _ ≤ (C : ℝ) ^ (n + r - (k - 1)) := pow_le_pow_right₀ hC1 hsub_ge1
          have hvk_pos_r : 0 < (v ⟨k - 1, hk1⟩ : ℝ) := Int.cast_pos.mpr (hv_pos ⟨k - 1, hk1⟩)
          calc
            G * (v ⟨n, hn⟩ : ℝ) ≤ (C : ℝ) * (v ⟨k - 1, hk1⟩ : ℝ) :=
                mul_le_mul (le_of_lt hC_gt_G) hv_le
                  (le_of_lt (Int.cast_pos.mpr (hv_pos ⟨n, hn⟩))) (by linarith)
            _ ≤ (C : ℝ) ^ (n + r - (k - 1)) * (v ⟨k - 1, hk1⟩ : ℝ) :=
                mul_le_mul_of_nonneg_right hpow_ge (le_of_lt hvk_pos_r)
        · have hsub_add : n + r - (k - 1) = r + (n - (k - 1)) := by omega
          have hvn_val : vExt n = C ^ (n - (k - 1)) * v ⟨k - 1, hk1⟩ := by
            simp only [vExt, hn, ↓reduceDIte]
          have hvnr_val : vExt (n + r) = C ^ r * vExt n := by
            simp only [vExt, hnr, ↓reduceDIte, hsub_add, pow_add, hvn_val]
            ring
          rw [hvnr_val, Int.cast_mul, Int.cast_pow]
          have hCr : (C : ℝ) ≤ (C : ℝ) ^ r := by
            calc
              (C : ℝ) = (C : ℝ) ^ (1 : ℕ) := (pow_one (C : ℝ)).symm
              _ ≤ (C : ℝ) ^ r := pow_le_pow_right₀ (by linarith) (by omega)
          have hvn_pos : 0 < (vExt n : ℝ) := Int.cast_pos.mpr (hvExt_pos n)
          nlinarith
    have h2δ_plus_h : 2 * δ + h ≤ 1 := (two_delta_add_h_le_one hr hG hδ hh hcond).2.2
    have hvalid_k :=
      (lacunaryPrunedSeq_structural (s := sExt) hδ hh h2δ_plus_h hvExt_pos hvExt_mono k).1
    rcases lacunaryPrunedSeq_len_ge (s := sExt) hr hG hδ hh hvExt_pos hvExt_mono hvExt_lac hcond k with
      ⟨_, hgood_k, hlen_k, _⟩
    set Lk := lacunaryPrunedSeq vExt sExt δ h k
    set Target := {t ∈ Set.Ico (0 : ℝ) 1 | ∀ i : Fin k, δ ≤ distInt ((v i : ℝ) * t + s i)}
    have hopen_sub : listOpenUnion Lk ⊆ Target := by
      intro t ht
      have hbnd : ∀ p ∈ Lk, 0 ≤ p.1 ∧ p.2 ≤ 1 :=
        fun p hp ↦ ⟨(hvalid_k.1 p hp).1, (hvalid_k.1 p hp).2.1⟩
      refine ⟨listOpenUnion_subset_Ico hbnd ht, fun i ↦ ?_⟩
      have ht_closed := listOpenUnion_subset_listClosedUnion Lk ht
      have hgi := hgood_k i.1 i.2 t ht_closed
      simp only [vExt, sExt, i.2, ↓reduceDIte] at hgi
      exact hgi
    have hTarget_sub : Target ⊆ Set.Ico (0 : ℝ) 1 := fun _ ht ↦ ht.1
    have hTarget_fin : volume Target ≠ ⊤ := by
      refine ne_of_lt (lt_of_le_of_lt (measure_mono hTarget_sub) ?_)
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_lt_top
    have hmin_nn_k : 0 ≤ (if k = 0 then (1 : ℝ) else h / (vExt (k - 1) : ℝ)) := by
      split_ifs with hk0
      · norm_num
      · exact div_nonneg (le_of_lt hh) (le_of_lt (Int.cast_pos.mpr (hvExt_pos (k - 1))))
    have hvol_open : volume (listOpenUnion Lk) = ENNReal.ofReal (listTotalLen Lk) :=
      volume_listOpenUnion_eq hmin_nn_k hvalid_k
    have hvol_le : ENNReal.ofReal ((1 - 1 / (r : ℝ)) ^ k) ≤ volume Target := by
      calc
        ENNReal.ofReal ((1 - 1 / (r : ℝ)) ^ k)
          ≤ ENNReal.ofReal (listTotalLen Lk) := ENNReal.ofReal_le_ofReal hlen_k
        _ = volume (listOpenUnion Lk) := hvol_open.symm
        _ ≤ volume Target := measure_mono hopen_sub
    exact (ENNReal.ofReal_le_iff_le_toReal hTarget_fin).mp hvol_le

/-- Infinite-sequence shifted `(r, G)`-lacunary loneliness on `[0, 1)` under the sharpened
non-dyadic condition `2 (δ + h) (1 + 1 / (G h)) ≤ (1 / r) (1 - 1 / r)^{r - 1}`. -/
theorem non_dyadic_lacunary_shifted_loneliness_infinite {r : ℕ} {G δ h : ℝ}
    {v : ℕ → ℤ} {s : ℕ → ℝ}
    (hr : 2 ≤ r) (hG : 1 < G) (hδ : 0 < δ) (hh : 0 < h)
    (hv_pos : ∀ i : ℕ, 0 < v i)
    (hv_mono : Monotone v)
    (hv_lac : ∀ i : ℕ, G * (v i : ℝ) ≤ (v (i + r) : ℝ))
    (hcond : 2 * (δ + h) * (1 + 1 / (G * h)) ≤
      (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1)) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1, ∀ i : ℕ, δ ≤ distInt ((v i : ℝ) * t + s i) := by
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hinv_half : 1 / (r : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr_ge2
  have hq_pos : 0 < 1 - 1 / (r : ℝ) := by linarith
  have h2δ_plus_h : 2 * δ + h ≤ 1 := (two_delta_add_h_le_one hr hG hδ hh hcond).2.2
  have hstruct := lacunaryPrunedSeq_structural (s := s) hδ hh h2δ_plus_h hv_pos hv_mono
  have hlen := lacunaryPrunedSeq_len_ge (s := s) hr hG hδ hh hv_pos hv_mono hv_lac hcond
  let U : ℕ → Set ℝ := fun n ↦ listClosedUnion (lacunaryPrunedSeq v s δ h n)
  have hU0 : U 0 ⊆ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    simpa [U, lacunaryPrunedSeq, listClosedUnion] using ht
  have hUne : ∀ n : ℕ, (U n).Nonempty := by
    intro n
    by_contra hempty
    have hvol0 : volume (U n) = 0 := by
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty]
    have hmin_nn : 0 ≤ (if n = 0 then (1 : ℝ) else h / (v (n - 1) : ℝ)) := by
      split_ifs with hn0
      · norm_num
      · exact div_nonneg (le_of_lt hh) (le_of_lt (Int.cast_pos.mpr (hv_pos (n - 1))))
    rw [volume_listClosedUnion_eq hmin_nn (hstruct n).1] at hvol0
    have hle0 : listTotalLen (lacunaryPrunedSeq v s δ h n) ≤ 0 :=
      ENNReal.ofReal_eq_zero.mp hvol0
    have hpow_pos : 0 < (1 - 1 / (r : ℝ)) ^ n := pow_pos hq_pos n
    linarith [(hlen n).2.2.1]
  rcases nonempty_iInter_decreasing_closed_in_Icc hU0 (fun n ↦ (hstruct n).2.1)
      (fun n ↦ isClosed_listClosedUnion _) hUne with ⟨t₀, ht₀⟩
  refine ⟨Int.fract t₀, ⟨Int.fract_nonneg t₀, Int.fract_lt_one t₀⟩, fun i ↦ ?_⟩
  rw [distInt_int_mul_fract_add]
  exact (hlen (i + 1)).2.1 i (Nat.lt_succ_self i) t₀ (Set.mem_iInter.mp ht₀ (i + 1))

/-! ### Headline Theorem 3b: Closed-Form Perfect-Square `(r, G)`-Lacunary Threshold -/

/-- Closed-form `(r, G)`-lacunary shifted loneliness threshold
`(√(((1 / r) (1 - 1 / r)^{r - 1}) / 2) - 1 / √G)²`. -/
noncomputable def nonDyadicLacunaryThreshold (r : ℕ) (G : ℝ) : ℝ :=
  (Real.sqrt (((1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1)) / 2) - 1 / Real.sqrt G) ^ 2

/-- **Headline Theorem 3b (Exact Closed-Form `(r, G)`-Lacunary Good-Times Measure Bound)**:
when `r ≥ 2`, `G > 1`, and `2 / G < (1 / r) (1 - 1 / r)^{r - 1}`, choosing `h = √(δ / G)` factors
`2 (δ + h) (1 + 1 / (G h)) = 2 (√δ + 1 / √G)²`, establishing good-times Lebesgue measure
`≥ (1 - 1 / r)^k` for every `0 < δ ≤ nonDyadicLacunaryThreshold r G` uniformly over all shifts. -/
theorem non_dyadic_lacunary_closed_form_measure_ge {k r : ℕ} {G δ : ℝ}
    {v : Fin k → ℤ} {s : Fin k → ℝ}
    (hr : 2 ≤ r) (hG : 1 < G)
    (hG_large : 2 / G < (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1))
    (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ nonDyadicLacunaryThreshold r G)
    (hv_pos : ∀ i : Fin k, 0 < v i)
    (hv_mono : Monotone v)
    (hv_lac : ∀ i j : Fin k, (i : ℕ) + r = (j : ℕ) → G * (v i : ℝ) ≤ (v j : ℝ)) :
    (1 - 1 / (r : ℝ)) ^ k ≤
      (volume {t ∈ Set.Ico (0 : ℝ) 1 |
        ∀ i : Fin k, δ ≤ distInt ((v i : ℝ) * t + s i)}).toReal := by
  set E : ℝ := (1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ (r - 1)
  change 2 / G < E at hG_large
  have hG_pos : 0 < G := by linarith
  set x : ℝ := Real.sqrt δ
  set y : ℝ := Real.sqrt G
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hδ_pos
  have hy_pos : 0 < y := Real.sqrt_pos.mpr hG_pos
  have hx2 : x ^ 2 = δ := Real.sq_sqrt (le_of_lt hδ_pos)
  have hy2 : y ^ 2 = G := Real.sq_sqrt (le_of_lt hG_pos)
  set h : ℝ := x / y
  have hh_pos : 0 < h := div_pos hx_pos hy_pos
  have hfac : 2 * (δ + h) * (1 + 1 / (G * h)) = 2 * (x + 1 / y) ^ 2 := by
    have halg : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 →
        2 * (a ^ 2 + a / b) * (1 + 1 / (b ^ 2 * (a / b))) = 2 * (a + 1 / b) ^ 2 := by
      intro a b ha hb
      field_simp [ha, hb]
    have hinst := halg x y (ne_of_gt hx_pos) (ne_of_gt hy_pos)
    rwa [hx2, hy2] at hinst
  have hrt_diff_pos : 0 < Real.sqrt (E / 2) - 1 / y := by
    have h1 : (1 / y) ^ 2 < E / 2 := by
      rw [div_pow, one_pow, hy2]
      have hdiv2 : 1 / G = (2 / G) / 2 := by ring
      linarith
    have hE_pos : 0 < E / 2 := lt_trans (by positivity) h1
    have h2 : (1 / y) ^ 2 < Real.sqrt (E / 2) ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hE_pos)]
      exact h1
    have hrtE_nn : 0 ≤ Real.sqrt (E / 2) := Real.sqrt_nonneg _
    nlinarith [show 0 < 1 / y by positivity]
  have hrtδ_le : x ≤ Real.sqrt (E / 2) - 1 / y := by
    unfold nonDyadicLacunaryThreshold at hδ_le
    change δ ≤ (Real.sqrt (E / 2) - 1 / y) ^ 2 at hδ_le
    rw [← hx2] at hδ_le
    nlinarith
  have hcond : 2 * (δ + h) * (1 + 1 / (G * h)) ≤ E := by
    rw [hfac]
    have hsum_le : x + 1 / y ≤ Real.sqrt (E / 2) := by linarith
    have hsum_nn : 0 ≤ x + 1 / y := by positivity
    have hE_nn : 0 ≤ E / 2 := le_of_lt (by linarith [show 0 < 2 / G by positivity])
    calc
      2 * (x + 1 / y) ^ 2
        ≤ 2 * Real.sqrt (E / 2) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum_nn hsum_le 2) (by norm_num)
      _ = E := by rw [Real.sq_sqrt hE_nn]; ring
  exact non_dyadic_lacunary_good_times_measure_ge hr hG hδ_pos hh_pos hv_pos hv_mono hv_lac hcond

/-! ### Corollary 3c: Shifted Superincreasing Positive-Measure Bounds (`1 / 94`, `1 / 91`, and `1 / 90`) -/

private lemma superincreasing_step_growth {k r : ℕ} {v : Fin k → ℤ}
    (hr : 1 ≤ r)
    (hv_pos : ∀ i : Fin k, 0 < v i)
    (hv_sup : ∀ i : Fin k, 0 < (i : ℕ) →
      (∑ j ∈ Finset.univ.filter (· < i), v j) < v i) :
    StrictMono v ∧
      ∀ i j : Fin k, (i : ℕ) + r = (j : ℕ) →
        ((2 : ℝ) ^ (r - 1)) * (v i : ℝ) ≤ (v j : ℝ) := by
  have hv_strict : StrictMono v := by
    intro a b hab
    have hb_pos : 0 < (b : ℕ) := lt_of_le_of_lt (Nat.zero_le _) hab
    have ha_mem : a ∈ Finset.univ.filter (· < b) := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
    have hle_sum : v a ≤ ∑ j ∈ Finset.univ.filter (· < b), v j :=
      Finset.single_le_sum (fun j _ ↦ le_of_lt (hv_pos j)) ha_mem
    exact lt_of_le_of_lt hle_sum (hv_sup b hb_pos)
  refine ⟨hv_strict, ?_⟩
  let prefSum : ℕ → ℤ := fun b ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < b), v j
  have hpref_eq : ∀ i : Fin k, prefSum (i : ℕ) = ∑ j ∈ Finset.univ.filter (· < i), v j := by
    intro i; dsimp [prefSum]; congr 1
  have hpref_succ : ∀ b : ℕ, (hb : b < k) → prefSum (b + 1) = prefSum b + v ⟨b, hb⟩ := by
    intro b hb
    dsimp [prefSum]
    have hset : Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < b + 1) =
        insert (⟨b, hb⟩ : Fin k) (Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < b)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨b, hb⟩ : Fin k) ∉ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < b) := by simp
    rw [hset, Finset.sum_insert hnot, add_comm]
  have hpref_double : ∀ b : ℕ, 1 ≤ b → b < k → 2 * prefSum b < prefSum (b + 1) := by
    intro b hb1 hbk
    rw [hpref_succ b hbk]
    have hlt := hv_sup ⟨b, hbk⟩ (by change 0 < b; omega)
    rw [← hpref_eq ⟨b, hbk⟩] at hlt
    linarith
  have hpref_pow : ∀ (m b : ℕ), 1 ≤ b → b + m ≤ k →
      (2 : ℤ) ^ m * prefSum b ≤ prefSum (b + m) := by
    intro m
    induction m with
    | zero => intro b _ _; simp
    | succ m ih =>
        intro b hb1 hbm
        have h1 := ih b hb1 (by omega)
        have h2 := hpref_double (b + m) (by omega) (by omega)
        rw [pow_succ', show b + (m + 1) = (b + m) + 1 by omega]
        linarith
  intro i j hij
  have hvi_le : v i ≤ prefSum ((i : ℕ) + 1) := by
    dsimp [prefSum]
    have hmem : i ∈ Finset.univ.filter (fun l : Fin k ↦ (l : ℕ) < (i : ℕ) + 1) := by simp
    exact Finset.single_le_sum (fun l _ ↦ le_of_lt (hv_pos l)) hmem
  have hpow := hpref_pow (r - 1) ((i : ℕ) + 1) (by omega) (by omega)
  have hidx : (i : ℕ) + 1 + (r - 1) = (j : ℕ) := by omega
  rw [hidx] at hpow
  have hvj_gt : prefSum (j : ℕ) < v j := by
    rw [hpref_eq j]
    exact hv_sup j (by omega)
  have hmul_le : (2 : ℤ) ^ (r - 1) * v i ≤ (2 : ℤ) ^ (r - 1) * prefSum ((i : ℕ) + 1) :=
    Int.mul_le_mul_of_nonneg_left hvi_le (by positivity)
  have hint : (2 : ℤ) ^ (r - 1) * v i ≤ v j := by linarith
  exact_mod_cast hint

/-- **Simultaneous Threshold & Measure-Base Improvement on Superincreasing Speeds (`r = 16`)**:
for every strictly superincreasing positive integer tuple `v : Fin k → ℤ` (`0 < v_i` and
`v_i > ∑_{j < i} v_j` for `i > 0`) and arbitrary real phase shifts `s : Fin k → ℝ`, the good-times
set on `[0, 1)` at threshold `δ = 1 / 94` has Lebesgue measure at least `(15 / 16)^k`, strictly
improving **both** the gap threshold `1 / 97` (`1 / 94 > 1 / 97`) and the exponential measure base
`(14 / 15)^k` (`15 / 16 > 14 / 15`) of Yi–Gill–Kim–Bu (`arXiv:2610.40694v3`, Corollary 21.3(a)). -/
theorem superincreasing_positive_measure_one_over_94 {k : ℕ} {v : Fin k → ℤ} {s : Fin k → ℝ}
    (hv_pos : ∀ i : Fin k, 0 < v i)
    (hv_sup : ∀ i : Fin k, 0 < (i : ℕ) →
      (∑ j ∈ Finset.univ.filter (· < i), v j) < v i) :
    (15 / 16 : ℝ) ^ k ≤
      (volume {t ∈ Set.Ico (0 : ℝ) 1 |
        ∀ i : Fin k, (1 / 94 : ℝ) ≤ distInt ((v i : ℝ) * t + s i)}).toReal := by
  rcases superincreasing_step_growth (r := 16) (by norm_num) hv_pos hv_sup with ⟨hv_strict, hstep⟩
  have hv_lac16 : ∀ i j : Fin k, (i : ℕ) + 16 = (j : ℕ) →
      (32768 : ℝ) * (v i : ℝ) ≤ (v j : ℝ) := by
    intro i j hij
    simpa [show ((2 : ℝ) ^ (16 - 1 : ℕ)) = 32768 by norm_num] using hstep i j hij
  have hG_large : (2 : ℝ) / 32768 < (1 / (16 : ℝ)) * (1 - 1 / (16 : ℝ)) ^ (16 - 1) := by norm_num
  have hδ_le : (1 / 94 : ℝ) ≤ nonDyadicLacunaryThreshold 16 32768 := by
    unfold nonDyadicLacunaryThreshold
    have hrtG : (181 : ℝ) ≤ Real.sqrt 32768 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hinvG : 1 / Real.sqrt 32768 ≤ (1 : ℝ) / 181 :=
      one_div_le_one_div_of_le (by norm_num) hrtG
    have hrtE : (108914 : ℝ) / 1000000 ≤
        Real.sqrt (((1 / (16 : ℝ)) * (1 - 1 / (16 : ℝ)) ^ (16 - 1)) / 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hrt94 : Real.sqrt (1 / 94 : ℝ) ≤ (103143 : ℝ) / 1000000 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hsq94 : Real.sqrt (1 / 94 : ℝ) ^ 2 = (1 / 94 : ℝ) := Real.sq_sqrt (by norm_num)
    have hdiff : Real.sqrt (1 / 94 : ℝ) ≤
        Real.sqrt (((1 / (16 : ℝ)) * (1 - 1 / (16 : ℝ)) ^ (16 - 1)) / 2) -
          1 / Real.sqrt 32768 := by
      linarith
    nlinarith [Real.sqrt_nonneg (1 / 94 : ℝ)]
  have hres := non_dyadic_lacunary_closed_form_measure_ge (r := 16) (G := 32768) (δ := 1 / 94)
    (s := s) (by norm_num) (by norm_num) hG_large (by norm_num) hδ_le hv_pos hv_strict.monotone
    hv_lac16
  have h15_16 : (1 : ℝ) - 1 / ((16 : ℕ) : ℝ) = 15 / 16 := by norm_num
  rwa [h15_16] at hres

/-- **Equal-Measure-Base Superincreasing Threshold Improvement (`r = 15`, `δ = 1 / 91 > 1 / 97`)**:
at the identical exponential measure base `(14 / 15)^k` of Yi–Gill–Kim–Bu (`arXiv:2610.40694v3`,
Corollary 21.3(a)), halving the boundary-shaving penalty raises the guaranteed shifted loneliness
threshold from `1 / 97` to `1 / 91`. -/
theorem superincreasing_positive_measure_one_over_91_same_base
    {k : ℕ} {v : Fin k → ℤ} {s : Fin k → ℝ}
    (hv_pos : ∀ i : Fin k, 0 < v i)
    (hv_sup : ∀ i : Fin k, 0 < (i : ℕ) →
      (∑ j ∈ Finset.univ.filter (· < i), v j) < v i) :
    (14 / 15 : ℝ) ^ k ≤
      (volume {t ∈ Set.Ico (0 : ℝ) 1 |
        ∀ i : Fin k, (1 / 91 : ℝ) ≤ distInt ((v i : ℝ) * t + s i)}).toReal := by
  rcases superincreasing_step_growth (r := 15) (by norm_num) hv_pos hv_sup with ⟨hv_strict, hstep⟩
  have hv_lac15 : ∀ i j : Fin k, (i : ℕ) + 15 = (j : ℕ) →
      (16384 : ℝ) * (v i : ℝ) ≤ (v j : ℝ) := by
    intro i j hij
    simpa [show ((2 : ℝ) ^ (15 - 1 : ℕ)) = 16384 by norm_num] using hstep i j hij
  have hG_large : (2 : ℝ) / 16384 < (1 / (15 : ℝ)) * (1 - 1 / (15 : ℝ)) ^ (15 - 1) := by norm_num
  have hδ_le : (1 / 91 : ℝ) ≤ nonDyadicLacunaryThreshold 15 16384 := by
    unfold nonDyadicLacunaryThreshold
    have hrt16384 : Real.sqrt 16384 = 128 := by
      rw [show (16384 : ℝ) = (128 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hrt16384]
    have hrtE : (11264108 : ℝ) / 100000000 ≤
        Real.sqrt (((1 / (15 : ℝ)) * (1 - 1 / (15 : ℝ)) ^ (15 - 1)) / 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hrt91 : Real.sqrt (1 / 91 : ℝ) ≤ (10482849 : ℝ) / 100000000 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hsq91 : Real.sqrt (1 / 91 : ℝ) ^ 2 = (1 / 91 : ℝ) := Real.sq_sqrt (by norm_num)
    have hdiff : Real.sqrt (1 / 91 : ℝ) ≤
        Real.sqrt (((1 / (15 : ℝ)) * (1 - 1 / (15 : ℝ)) ^ (15 - 1)) / 2) - 1 / 128 := by
      linarith
    nlinarith [Real.sqrt_nonneg (1 / 91 : ℝ)]
  have hres := non_dyadic_lacunary_closed_form_measure_ge (r := 15) (G := 16384) (δ := 1 / 91)
    (s := s) (by norm_num) (by norm_num) hG_large (by norm_num) hδ_le hv_pos hv_strict.monotone
    hv_lac15
  have h14_15 : (1 : ℝ) - 1 / ((15 : ℕ) : ℝ) = 14 / 15 := by norm_num
  rwa [h14_15] at hres

/-- **Higher-Threshold Positive-Measure Tradeoff on Superincreasing Speeds (`r = 13`, `δ = 1 / 90`)**:
at `r = 13, G = 2^{12} = 4096`, every strictly superincreasing positive integer tuple achieves
shifted good-times Lebesgue measure at least `(12 / 13)^k` at threshold `δ = 1 / 90`, trading a
smaller guaranteed measure base (`12 / 13 < 14 / 15`) for a higher positive-measure threshold
(`1 / 90 > 1 / 91 > 1 / 97`). -/
theorem superincreasing_positive_measure_one_over_90 {k : ℕ} {v : Fin k → ℤ} {s : Fin k → ℝ}
    (hv_pos : ∀ i : Fin k, 0 < v i)
    (hv_sup : ∀ i : Fin k, 0 < (i : ℕ) →
      (∑ j ∈ Finset.univ.filter (· < i), v j) < v i) :
    (12 / 13 : ℝ) ^ k ≤
      (volume {t ∈ Set.Ico (0 : ℝ) 1 |
        ∀ i : Fin k, (1 / 90 : ℝ) ≤ distInt ((v i : ℝ) * t + s i)}).toReal := by
  rcases superincreasing_step_growth (r := 13) (by norm_num) hv_pos hv_sup with ⟨hv_strict, hstep⟩
  have hv_lac13 : ∀ i j : Fin k, (i : ℕ) + 13 = (j : ℕ) →
      (4096 : ℝ) * (v i : ℝ) ≤ (v j : ℝ) := by
    intro i j hij
    simpa [show ((2 : ℝ) ^ (13 - 1 : ℕ)) = 4096 by norm_num] using hstep i j hij
  have hG_large : (2 : ℝ) / 4096 < (1 / (13 : ℝ)) * (1 - 1 / (13 : ℝ)) ^ (13 - 1) := by norm_num
  have hδ_le : (1 / 90 : ℝ) ≤ nonDyadicLacunaryThreshold 13 4096 := by
    unfold nonDyadicLacunaryThreshold
    have hrt4096 : Real.sqrt 4096 = 64 := by
      rw [show (4096 : ℝ) = (64 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hrt4096]
    have hrtE : (121035 : ℝ) / 1000000 ≤
        Real.sqrt (((1 / (13 : ℝ)) * (1 - 1 / (13 : ℝ)) ^ (13 - 1)) / 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hrt90 : Real.sqrt (1 / 90 : ℝ) ≤ (105410 : ℝ) / 1000000 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hsq90 : Real.sqrt (1 / 90 : ℝ) ^ 2 = (1 / 90 : ℝ) := Real.sq_sqrt (by norm_num)
    have hdiff : Real.sqrt (1 / 90 : ℝ) ≤
        Real.sqrt (((1 / (13 : ℝ)) * (1 - 1 / (13 : ℝ)) ^ (13 - 1)) / 2) - 1 / 64 := by
      linarith
    nlinarith [Real.sqrt_nonneg (1 / 90 : ℝ)]
  have hres := non_dyadic_lacunary_closed_form_measure_ge (r := 13) (G := 4096) (δ := 1 / 90)
    (s := s) (by norm_num) (by norm_num) hG_large (by norm_num) hδ_le hv_pos hv_strict.monotone
    hv_lac13
  have h12_13 : (1 : ℝ) - 1 / ((13 : ℕ) : ℝ) = 12 / 13 := by norm_num
  rwa [h12_13] at hres

end TruthMines.LonelyRunnerShiftedLacunary
