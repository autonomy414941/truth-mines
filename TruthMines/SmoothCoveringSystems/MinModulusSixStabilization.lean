import TruthMines.SmoothCoveringSystems.Basic
import Mathlib.Tactic.NormNum

/-!
# Minimum-Modulus-Six `{2, 3, 5}`-Smooth Systems and All-`a` `52`-Uncovered Stabilization

In `arXiv:2605.18644` (May 2026, Section 2, Open Problem 2 and Section 6, Table 2), Harrington,
Klein, Lowrance, and Trifonov investigate whether there exists a positive integer `a` and a finite
distinct covering system with minimum modulus `6` whose LCM divides `L_a = 2^a * 3^2 * 5 = 45 * 2^a`
(conjecturing that no finite system exists, whereas their Theorem 1.10 constructs an *infinite*
strong distinct covering system). Using Gurobi integer programming (up to `35,738` seconds at
`a = 9`, aborting `a = 10` after `48` hours), they empirically computed the minimum number of
uncovered residues modulo `45 * 2^a`:

* `a = 0` (`L = 45`): `36`
* `a = 1` (`L = 90`): `40`
* `a = 2` (`L = 180`): `51`
* `3 ≤ a ≤ 9` (`L = 360 .. 23040`): constant `52`.

This module establishes:

1. **Exact sharp non-covering and minimum uncovered counts at `a = 0` (`36`) and `a = 1` (`40`)**:
   proving `36 ≤ uncoveredCount 45 S` for every distinct system with moduli `≥ 6` dividing `45`
   (with equality achieved by an explicit `3`-modulus system), and `40 ≤ uncoveredCount 90 S` for
   every distinct system with moduli `≥ 6` dividing `90` (with equality achieved by an explicit
   `8`-modulus system), hence `¬ CoversAllInt S` for `a ∈ {0, 1}`.
2. **All-`a` Constant-`52` Stabilization Theorem (`uncoveredCount_minModSixChainSystem_eq_52`)**:
   constructing an explicit symbolic `(6a + 1)`-modulus distinct congruence system
   `minModSixChainSystem a` with minimum modulus `6` and `systemLcm = 45 * 2^a` such that for
   **every** `a ≥ 3` (including `a ≥ 10` beyond the `48`-hour IP barrier),
   `uncoveredCount (45 * 2^a) (minModSixChainSystem a) = 52` and
   `coveredDensity (minModSixChainSystem a) = 1 - 52 / (45 * 2^a)`.
-/

set_option autoImplicit false

namespace TruthMines.SmoothCoveringSystems

/-- A finite distinct congruence system with minimum modulus `≥ 6` whose moduli all divide
`45 * 2^a = 2^a * 3^2 * 5`. -/
def IsTwoThreeFiveMinSixSystem (a : ℕ) (S : Finset Congruence) : Prop :=
  IsDistinctModuli S ∧ MinModulusGe S 6 ∧ ModuliDivide S (45 * 2 ^ a)

theorem IsTwoThreeFiveMinSixSystem.validModuli {a : ℕ} {S : Finset Congruence}
    (h : IsTwoThreeFiveMinSixSystem a S) : ValidModuli S :=
  fun c hc => le_trans (by omega) (h.2.1 c hc)

/-! ## Sharp Base Cases `a = 0` (`min = 36`) and `a = 1` (`min = 40`) -/

theorem dvd_45_ge_6_mem {m : ℕ} (hm6 : 6 ≤ m) (hdvd : m ∣ 45) :
    m ∈ ({9, 15, 45} : Finset ℕ) := by
  have hdec : ∀ x ∈ Finset.Icc 6 45, x ∣ 45 → x ∈ ({9, 15, 45} : Finset ℕ) := by decide
  exact hdec m (Finset.mem_Icc.mpr ⟨hm6, Nat.le_of_dvd (by omega) hdvd⟩) hdvd

theorem coveredCount_singleton_dvd (L : ℕ) (c : Congruence) (hL : 0 < L)
    (hm : 0 < c.modulus) (hdvd : c.modulus ∣ L) :
    coveredCount L {c} = L / c.modulus := by
  rcases hdvd with ⟨k, rfl⟩
  have hdivc : ModuliDivide {c} c.modulus := by
    intro x hx; rw [Finset.mem_singleton.mp hx]
  rw [coveredCount_mul hdivc hm k, coveredCount_singleton_self c hm,
    Nat.mul_one, Nat.mul_div_cancel_left k hm]

theorem coveredCount_le_sum_singletons (L : ℕ) (S : Finset Congruence) :
    coveredCount L S ≤ ∑ c ∈ S, coveredCount L {c} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [coveredCount, coveredSet]
  | @insert c T hcnot ih =>
    have hu : insert c T = ({c} : Finset Congruence) ∪ T := by ext x; simp
    rw [Finset.sum_insert hcnot]
    calc coveredCount L (insert c T)
        = coveredCount L ({c} ∪ T) := by rw [hu]
      _ ≤ coveredCount L {c} + coveredCount L T := coveredCount_union_le L {c} T
      _ ≤ coveredCount L {c} + ∑ x ∈ T, coveredCount L {x} := Nat.add_le_add_left ih _

/-- **Sharp `a = 0` Lower Bound**: every distinct congruence system with moduli `≥ 6` dividing `45`
leaves at least `36` uncovered residues modulo `45`. -/
theorem uncoveredCount_45_ge_36 {S : Finset Congruence}
    (hS : IsTwoThreeFiveMinSixSystem 0 S) :
    36 ≤ uncoveredCount 45 S := by
  rcases hS with ⟨hdist, hmin, hdiv0⟩
  have hdiv : ModuliDivide S 45 := by simpa using hdiv0
  have hinj : Set.InjOn Congruence.modulus (S : Set Congruence) :=
    fun a ha b hb h => hdist a ha b hb h
  have hsub : S.image Congruence.modulus ⊆ ({9, 15, 45} : Finset ℕ) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨c, hc, rfl⟩
    exact dvd_45_ge_6_mem (hmin c hc) (hdiv c hc)
  have hcov : coveredCount 45 S ≤ 9 := by
    calc coveredCount 45 S
        ≤ ∑ c ∈ S, coveredCount 45 {c} := coveredCount_le_sum_singletons 45 S
      _ = ∑ c ∈ S, (45 / c.modulus) := by
          refine Finset.sum_congr rfl (fun c hc => ?_)
          have hm6 := hmin c hc
          exact coveredCount_singleton_dvd 45 c (by omega) (by omega) (hdiv c hc)
      _ = ∑ m ∈ S.image Congruence.modulus, (45 / m) := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ m ∈ ({9, 15, 45} : Finset ℕ), (45 / m) :=
          Finset.sum_le_sum_of_subset hsub
      _ = 9 := by decide
  have htot := coveredCount_add_uncoveredCount 45 S
  omega

/-- Explicit `3`-modulus optimal witness at `a = 0` (`L = 45`) achieving `36` uncovered residues. -/
def optimalFortyFiveMinSixSystem : Finset Congruence :=
  { ⟨0, 9⟩, ⟨1, 15⟩, ⟨2, 45⟩ }

theorem isTwoThreeFiveMinSixSystem_optimalFortyFive :
    IsTwoThreeFiveMinSixSystem 0 optimalFortyFiveMinSixSystem := by
  refine ⟨by decide, by decide, ?_⟩
  change ModuliDivide optimalFortyFiveMinSixSystem 45
  decide

theorem uncoveredCount_optimalFortyFive : uncoveredCount 45 optimalFortyFiveMinSixSystem = 36 := by
  decide

theorem dvd_90_not_dvd_45_ge_6_mem {m : ℕ} (hm6 : 6 ≤ m) (hd90 : m ∣ 90) (hnd45 : ¬ m ∣ 45) :
    m ∈ ({6, 10, 18, 30, 90} : Finset ℕ) := by
  have hdec : ∀ x ∈ Finset.Icc 6 90, x ∣ 90 → ¬ x ∣ 45 →
      x ∈ ({6, 10, 18, 30, 90} : Finset ℕ) := by decide
  exact hdec m (Finset.mem_Icc.mpr ⟨hm6, Nat.le_of_dvd (by omega) hd90⟩) hd90 hnd45

theorem dvd_45_ne_9_ge_6_mem {m : ℕ} (hm6 : 6 ≤ m) (hd45 : m ∣ 45) (hne9 : m ≠ 9) :
    m ∈ ({15, 45} : Finset ℕ) := by
  have hdec : ∀ x ∈ ({9, 15, 45} : Finset ℕ), x ≠ 9 → x ∈ ({15, 45} : Finset ℕ) := by decide
  exact hdec m (dvd_45_ge_6_mem hm6 hd45) hne9

/-- If `c₉.modulus = 9` and `c₁₀.modulus = 10`, at most `8` residues in `{0, ..., 89}` are covered
by `c₁₀` while left uncovered by `c₉`. -/
theorem card_uncovered_9_inter_covered_10 {c₉ c₁₀ : Congruence}
    (h₉ : c₉.modulus = 9) (h₁₀ : c₁₀.modulus = 10) :
    (uncoveredSet 90 {c₉} ∩ coveredSet 90 {c₁₀}).card ≤ 8 := by
  have hd₉ : ModuliDivide {c₉} 9 := fun x hx => by
    rw [Finset.mem_singleton.mp hx, h₉]
  have hd₁₀ : ModuliDivide {c₁₀} 10 := fun x hx => by
    rw [Finset.mem_singleton.mp hx, h₁₀]
  have hu₉ : uncoveredCount 9 {c₉} = 8 := by
    have htot := coveredCount_add_uncoveredCount 9 {c₉}
    have hcov : coveredCount 9 {c₉} = 1 := by
      simpa [h₉] using coveredCount_singleton_self c₉ (by omega)
    omega
  have hu₁₀ : uncoveredCount 10 {c₁₀} = 9 := by
    have htot := coveredCount_add_uncoveredCount 10 {c₁₀}
    have hcov : coveredCount 10 {c₁₀} = 1 := by
      simpa [h₁₀] using coveredCount_singleton_self c₁₀ (by omega)
    omega
  have hu90 : uncoveredCount 90 ({c₉} ∪ {c₁₀}) = 72 := by
    have hmul := uncoveredCount_union_mul hd₉ hd₁₀ (by omega) (by omega)
      (by decide : Nat.Coprime 9 10)
    change uncoveredCount (9 * 10) ({c₉} ∪ {c₁₀}) = 72
    rw [hmul, hu₉, hu₁₀]
  have hu90_c₉ : uncoveredCount 90 {c₉} = 80 := by
    have hmul := uncoveredCount_mul hd₉ (by omega) 10
    change uncoveredCount (9 * 10) {c₉} = 80
    rw [hmul, hu₉]
  have hpart : uncoveredSet 90 {c₉} =
      (uncoveredSet 90 {c₉} ∩ coveredSet 90 {c₁₀}) ∪ uncoveredSet 90 ({c₉} ∪ {c₁₀}) := by
    ext x
    simp only [uncoveredSet, coveredSet, Finset.mem_inter, Finset.mem_union, Finset.mem_filter,
      systemCovers_union, not_or]
    by_cases hcov10 : SystemCovers {c₁₀} (x : ℤ) <;> simp [hcov10]
    tauto
  have hdisj : Disjoint (uncoveredSet 90 {c₉} ∩ coveredSet 90 {c₁₀})
      (uncoveredSet 90 ({c₉} ∪ {c₁₀})) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [uncoveredSet, coveredSet, Finset.mem_inter, Finset.mem_filter,
      systemCovers_union, not_or] at hx1 hx2
    exact hx2.2.2 hx1.2.2
  have hcards : uncoveredCount 90 {c₉} =
      (uncoveredSet 90 {c₉} ∩ coveredSet 90 {c₁₀}).card +
        uncoveredCount 90 ({c₉} ∪ {c₁₀}) := by
    unfold uncoveredCount
    conv_lhs => rw [hpart]
    exact Finset.card_union_of_disjoint hdisj
  omega

/-- **Sharp `a = 1` Lower Bound**: every distinct congruence system with moduli `≥ 6` dividing `90`
leaves at least `40` uncovered residues modulo `90`. -/
theorem uncoveredCount_90_ge_40 {S : Finset Congruence}
    (hS : IsTwoThreeFiveMinSixSystem 1 S) :
    40 ≤ uncoveredCount 90 S := by
  classical
  rcases hS with ⟨hdist, hmin, hdiv1⟩
  have hdiv : ModuliDivide S 90 := by simpa using hdiv1
  set S₀ := S.filter (fun c => c.modulus ∣ 45)
  set S₁ := S.filter (fun c => ¬ c.modulus ∣ 45)
  have hsplit : S = S₀ ∪ S₁ := by
    ext c
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
    by_cases h : c.modulus ∣ 45 <;> simp [h]
  have hdiv₀ : ModuliDivide S₀ 45 := fun c hc => (Finset.mem_filter.mp hc).2
  have hu90_S₀ : uncoveredCount 90 S₀ = 2 * uncoveredCount 45 S₀ := by
    simpa [Nat.mul_comm] using uncoveredCount_mul hdiv₀ (by omega) 2
  have hsub_uncov : uncoveredSet 90 S₀ ⊆
      uncoveredSet 90 S ∪ (uncoveredSet 90 S₀ ∩ coveredSet 90 S₁) := by
    intro x hx
    by_cases hxS : SystemCovers S (x : ℤ)
    · rw [hsplit, systemCovers_union] at hxS
      have hnot0 : ¬ SystemCovers S₀ (x : ℤ) := (Finset.mem_filter.mp hx).2
      rcases hxS with h0 | h1
      · exact False.elim (hnot0 h0)
      · exact Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hx, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, h1⟩⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hxS⟩)
  have hcard_base : uncoveredCount 90 S₀ ≤
      uncoveredCount 90 S + (uncoveredSet 90 S₀ ∩ coveredSet 90 S₁).card :=
    le_trans (Finset.card_le_card hsub_uncov) (Finset.card_union_le _ _)
  have hinj₁ : Set.InjOn Congruence.modulus (S₁ : Set Congruence) :=
    fun a ha b hb h => hdist a (Finset.mem_of_mem_filter a ha) b (Finset.mem_of_mem_filter b hb) h
  by_cases h9 : ∃ c₉ ∈ S₀, c₉.modulus = 9
  · rcases h9 with ⟨c₉, hc₉, hc₉mod⟩
    have hS₀_sys : IsTwoThreeFiveMinSixSystem 0 S₀ :=
      ⟨fun a ha b hb h => hdist a (Finset.mem_of_mem_filter a ha) b (Finset.mem_of_mem_filter b hb) h,
        fun c hc => hmin c (Finset.mem_of_mem_filter c hc), by simpa using hdiv₀⟩
    have hu45_ge : 36 ≤ uncoveredCount 45 S₀ := uncoveredCount_45_ge_36 hS₀_sys
    -- Split S₁ into modulus = 10 and modulus ≠ 10
    set S₁_no10 := S₁.filter (fun c => c.modulus ≠ 10)
    set S₁_10 := S₁.filter (fun c => c.modulus = 10)
    have hS₁_split : S₁ = S₁_no10 ∪ S₁_10 := by
      ext c
      simp only [S₁_no10, S₁_10, Finset.mem_union, Finset.mem_filter]
      by_cases h : c.modulus = 10 <;> simp [h]
    have hcov_sub : uncoveredSet 90 S₀ ∩ coveredSet 90 S₁ ⊆
        coveredSet 90 S₁_no10 ∪ (uncoveredSet 90 {c₉} ∩ coveredSet 90 S₁_10) := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hx0, hx1⟩
      rcases Finset.mem_filter.mp hx1 with ⟨hxr, hcov1⟩
      rw [hS₁_split, systemCovers_union] at hcov1
      rcases hcov1 with hno10 | h10
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxr, hno10⟩)
      · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨?_, Finset.mem_filter.mpr ⟨hxr, h10⟩⟩)
        refine Finset.mem_filter.mpr ⟨hxr, fun hc9x => ?_⟩
        rw [systemCovers_singleton] at hc9x
        exact (Finset.mem_filter.mp hx0).2 ⟨c₉, hc₉, hc9x⟩
    have hno10_le : coveredCount 90 S₁_no10 ≤ 24 := by
      have hinj_no10 : Set.InjOn Congruence.modulus (S₁_no10 : Set Congruence) :=
        hinj₁.mono (fun _ hx => Finset.mem_of_mem_filter _ hx)
      have hsub_no10 : S₁_no10.image Congruence.modulus ⊆ ({6, 18, 30, 90} : Finset ℕ) := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨c, hc, rfl⟩
        rcases Finset.mem_filter.mp hc with ⟨hc1, hne10⟩
        rcases Finset.mem_filter.mp hc1 with ⟨hcS, hnd45⟩
        have hmem5 := dvd_90_not_dvd_45_ge_6_mem (hmin c hcS) (hdiv c hcS) hnd45
        have hdec : ∀ x ∈ ({6, 10, 18, 30, 90} : Finset ℕ), x ≠ 10 →
            x ∈ ({6, 18, 30, 90} : Finset ℕ) := by decide
        exact hdec c.modulus hmem5 hne10
      calc coveredCount 90 S₁_no10
          ≤ ∑ c ∈ S₁_no10, coveredCount 90 {c} := coveredCount_le_sum_singletons 90 S₁_no10
        _ = ∑ c ∈ S₁_no10, (90 / c.modulus) := by
            refine Finset.sum_congr rfl (fun c hc => ?_)
            have hcS := Finset.mem_of_mem_filter c (Finset.mem_of_mem_filter c hc)
            have hm6 := hmin c hcS
            exact coveredCount_singleton_dvd 90 c (by omega) (by omega) (hdiv c hcS)
        _ = ∑ m ∈ S₁_no10.image Congruence.modulus, (90 / m) := by rw [Finset.sum_image hinj_no10]
        _ ≤ ∑ m ∈ ({6, 18, 30, 90} : Finset ℕ), (90 / m) := Finset.sum_le_sum_of_subset hsub_no10
        _ = 24 := by decide
    have h10_le : (uncoveredSet 90 {c₉} ∩ coveredSet 90 S₁_10).card ≤ 8 := by
      by_cases h10_nonempty : S₁_10.Nonempty
      · rcases h10_nonempty with ⟨c₁₀, hc₁₀⟩
        have hS₁_10_eq : S₁_10 = {c₁₀} := by
          ext c
          simp only [Finset.mem_singleton]
          constructor
          · intro hc
            have hm_c := (Finset.mem_filter.mp hc).2
            have hm_10 := (Finset.mem_filter.mp hc₁₀).2
            exact hdist c (Finset.mem_of_mem_filter c (Finset.mem_of_mem_filter c hc))
              c₁₀ (Finset.mem_of_mem_filter c₁₀ (Finset.mem_of_mem_filter c₁₀ hc₁₀))
              (hm_c.trans hm_10.symm)
          · rintro rfl; exact hc₁₀
        rw [hS₁_10_eq]
        exact card_uncovered_9_inter_covered_10 hc₉mod (Finset.mem_filter.mp hc₁₀).2
      · rw [Finset.not_nonempty_iff_eq_empty.mp h10_nonempty]
        have hempty : coveredSet 90 ∅ = ∅ := by
          ext x; simp [coveredSet]
        rw [hempty, Finset.inter_empty, Finset.card_empty]
        omega
    have hinter_le : (uncoveredSet 90 S₀ ∩ coveredSet 90 S₁).card ≤ 32 := by
      have h1 := le_trans (Finset.card_le_card hcov_sub) (Finset.card_union_le _ _)
      unfold coveredCount at hno10_le
      omega
    omega
  · have h9' : ∀ c ∈ S₀, c.modulus ≠ 9 := fun c hc h => h9 ⟨c, hc, h⟩
    have hinj₀ : Set.InjOn Congruence.modulus (S₀ : Set Congruence) :=
      fun a ha b hb h => hdist a (Finset.mem_of_mem_filter a ha) b (Finset.mem_of_mem_filter b hb) h
    have hsub₀ : S₀.image Congruence.modulus ⊆ ({15, 45} : Finset ℕ) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨c, hc, rfl⟩
      rcases Finset.mem_filter.mp hc with ⟨hcS, hd45⟩
      exact dvd_45_ne_9_ge_6_mem (hmin c hcS) hd45 (h9' c hc)
    have hcov₀ : coveredCount 45 S₀ ≤ 4 := by
      calc coveredCount 45 S₀
          ≤ ∑ c ∈ S₀, coveredCount 45 {c} := coveredCount_le_sum_singletons 45 S₀
        _ = ∑ c ∈ S₀, (45 / c.modulus) := by
            refine Finset.sum_congr rfl (fun c hc => ?_)
            have hcS := (Finset.mem_filter.mp hc).1
            have hm6 := hmin c hcS
            exact coveredCount_singleton_dvd 45 c (by omega) (by omega) (hdiv₀ c hc)
        _ = ∑ m ∈ S₀.image Congruence.modulus, (45 / m) := by rw [Finset.sum_image hinj₀]
        _ ≤ ∑ m ∈ ({15, 45} : Finset ℕ), (45 / m) := Finset.sum_le_sum_of_subset hsub₀
        _ = 4 := by decide
    have hu45_ge : 41 ≤ uncoveredCount 45 S₀ := by
      have htot := coveredCount_add_uncoveredCount 45 S₀
      omega
    have hsub₁ : S₁.image Congruence.modulus ⊆ ({6, 10, 18, 30, 90} : Finset ℕ) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨c, hc, rfl⟩
      rcases Finset.mem_filter.mp hc with ⟨hcS, hnd45⟩
      exact dvd_90_not_dvd_45_ge_6_mem (hmin c hcS) (hdiv c hcS) hnd45
    have hcov₁ : coveredCount 90 S₁ ≤ 33 := by
      calc coveredCount 90 S₁
          ≤ ∑ c ∈ S₁, coveredCount 90 {c} := coveredCount_le_sum_singletons 90 S₁
        _ = ∑ c ∈ S₁, (90 / c.modulus) := by
            refine Finset.sum_congr rfl (fun c hc => ?_)
            have hcS := (Finset.mem_filter.mp hc).1
            have hm6 := hmin c hcS
            exact coveredCount_singleton_dvd 90 c (by omega) (by omega) (hdiv c hcS)
        _ = ∑ m ∈ S₁.image Congruence.modulus, (90 / m) := by rw [Finset.sum_image hinj₁]
        _ ≤ ∑ m ∈ ({6, 10, 18, 30, 90} : Finset ℕ), (90 / m) := Finset.sum_le_sum_of_subset hsub₁
        _ = 33 := by decide
    have hinter_le : (uncoveredSet 90 S₀ ∩ coveredSet 90 S₁).card ≤ 33 := by
      refine le_trans (Finset.card_le_card Finset.inter_subset_right) ?_
      exact hcov₁
    omega

/-- Explicit `8`-modulus optimal witness at `a = 1` (`L = 90`) achieving `40` uncovered residues. -/
def optimalNinetyMinSixSystem : Finset Congruence :=
  { ⟨0, 9⟩, ⟨8, 15⟩, ⟨33, 45⟩, ⟨1, 6⟩, ⟨0, 10⟩, ⟨3, 18⟩, ⟨28, 30⟩, ⟨48, 90⟩ }

theorem isTwoThreeFiveMinSixSystem_optimalNinety :
    IsTwoThreeFiveMinSixSystem 1 optimalNinetyMinSixSystem := by
  refine ⟨by decide, by decide, ?_⟩
  change ModuliDivide optimalNinetyMinSixSystem 90
  decide

theorem uncoveredCount_optimalNinety : uncoveredCount 90 optimalNinetyMinSixSystem = 40 := by
  decide

theorem not_coversAllInt_of_minSix_le_one {a : ℕ} (ha : a ≤ 1) {S : Finset Congruence}
    (hS : IsTwoThreeFiveMinSixSystem a S) : ¬ CoversAllInt S := by
  intro hcov
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
  · have hdiv : ModuliDivide S 45 := by simpa using hS.2.2
    have h0 := (coversAllInt_iff_uncoveredCount_eq_zero hdiv (by omega)).mp hcov
    have h36 := uncoveredCount_45_ge_36 hS
    omega
  · have hdiv : ModuliDivide S 90 := by simpa using hS.2.2
    have h0 := (coversAllInt_iff_uncoveredCount_eq_zero hdiv (by omega)).mp hcov
    have h40 := uncoveredCount_90_ge_40 hS
    omega

/-! ## All-`a` Constant-`52` Uncovered Residue Stabilization (`a ≥ 3`) -/

/-- Closed-form Chinese Remainder Theorem congruence on `2^k * m` (`m ∣ 45`) combining
`x ≡ ry (mod 2^k)` and `x ≡ rz (mod m)` via `2 * 23 = 46 ≡ 1 (mod 45)`. -/
def combineCongruence (k m ry rz : ℕ) : Congruence :=
  ⟨(ry : ℤ) + (2 ^ k : ℤ) * ((rz : ℤ) - (ry : ℤ)) * (23 ^ k : ℤ), 2 ^ k * m⟩

theorem dvd_45_46_pow_sub_one (k : ℕ) : (45 : ℤ) ∣ ((46 : ℤ) ^ k - 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨46 * q + 1, ?_⟩
    have hexp : (46 : ℤ) ^ (n + 1) - 1 = 46 * ((46 : ℤ) ^ n - 1) + 45 := by ring
    rw [hexp, hq]
    ring

theorem int_dvd_sub_iff_mod_eq {d r x : ℕ} (hr : r < d) :
    (d : ℤ) ∣ ((x : ℤ) - (r : ℤ)) ↔ x % d = r := by
  have hdpos : 0 < d := by omega
  constructor
  · rintro ⟨q, hq⟩
    have hdiv := Nat.div_add_mod x d
    have hlt : x % d < d := Nat.mod_lt x hdpos
    have hcast : (x : ℤ) = (d : ℤ) * ((x / d : ℕ) : ℤ) + ((x % d : ℕ) : ℤ) := by
      exact_mod_cast hdiv.symm
    have hdiff : ((x % d : ℕ) : ℤ) - (r : ℤ) = (d : ℤ) * (q - ((x / d : ℕ) : ℤ)) := by
      linarith
    set k : ℤ := q - ((x / d : ℕ) : ℤ)
    have hltZ : ((x % d : ℕ) : ℤ) < (d : ℤ) := by exact_mod_cast hlt
    have hrZ : (r : ℤ) < (d : ℤ) := by exact_mod_cast hr
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := by positivity
    have hx0 : (0 : ℤ) ≤ ((x % d : ℕ) : ℤ) := by positivity
    have hlt1 : ¬ (1 ≤ k) := fun hk1 => by nlinarith
    have hlt2 : ¬ (k ≤ -1) := fun hk2 => by nlinarith
    have hqeq : k = 0 := by omega
    have h0 : ((x % d : ℕ) : ℤ) - (r : ℤ) = 0 := by rw [hdiff, hqeq, mul_zero]
    omega
  · intro hmod
    refine ⟨((x / d : ℕ) : ℤ), ?_⟩
    have hdiv := Nat.div_add_mod x d
    rw [hmod] at hdiv
    have hcast : (d : ℤ) * ((x / d : ℕ) : ℤ) + (r : ℤ) = (x : ℤ) := by exact_mod_cast hdiv
    linarith

theorem combineCongruence_covers_iff {k m ry rz x : ℕ}
    (hm : m ∣ 45) (hry : ry < 2 ^ k) (hrz : rz < m) :
    (combineCongruence k m ry rz).Covers (x : ℤ) ↔ x % (2 ^ k) = ry ∧ x % m = rz := by
  unfold combineCongruence Congruence.Covers
  dsimp only
  set diff : ℤ := (x : ℤ) - ((ry : ℤ) + (2 ^ k : ℤ) * ((rz : ℤ) - (ry : ℤ)) * (23 ^ k : ℤ))
  have hcop : Nat.Coprime (2 ^ k) m :=
    ((by decide : Nat.Coprime 2 45).pow_left k).coprime_dvd_right hm
  have hmul_iff : ((2 ^ k * m : ℕ) : ℤ) ∣ diff ↔
      ((2 ^ k : ℕ) : ℤ) ∣ diff ∧ (m : ℤ) ∣ diff := by
    constructor
    · intro h
      refine ⟨dvd_trans (Int.ofNat_dvd.mpr ⟨m, rfl⟩) h,
        dvd_trans (Int.ofNat_dvd.mpr ⟨2 ^ k, Nat.mul_comm _ _⟩) h⟩
    · rintro ⟨h1, h2⟩
      rw [Int.ofNat_dvd_left] at h1 h2 ⊢
      exact hcop.mul_dvd_of_dvd_of_dvd h1 h2
  have h2k_iff : ((2 ^ k : ℕ) : ℤ) ∣ diff ↔ x % (2 ^ k) = ry := by
    have hshift : diff = ((x : ℤ) - (ry : ℤ)) +
        ((2 ^ k : ℕ) : ℤ) * (-(((rz : ℤ) - (ry : ℤ)) * (23 ^ k : ℤ))) := by
      dsimp [diff]; ring
    rw [hshift, dvd_add_left (dvd_mul_right _ _)]
    exact int_dvd_sub_iff_mod_eq hry
  have hm_iff : (m : ℤ) ∣ diff ↔ x % m = rz := by
    have h46 : (45 : ℤ) ∣ ((2 ^ k : ℤ) * (23 ^ k : ℤ) - 1) := by
      have hpow : (2 ^ k : ℤ) * (23 ^ k : ℤ) = (46 : ℤ) ^ k := by
        rw [← mul_pow]; norm_num
      rw [hpow]
      exact dvd_45_46_pow_sub_one k
    have hmdvd45 : (m : ℤ) ∣ (45 : ℤ) := by exact_mod_cast hm
    rcases dvd_trans hmdvd45 h46 with ⟨q, hq⟩
    have hshift : diff = ((x : ℤ) - (rz : ℤ)) +
        (m : ℤ) * (-q * ((rz : ℤ) - (ry : ℤ))) := by
      dsimp [diff]
      have hlin : (2 ^ k : ℤ) * (23 ^ k : ℤ) = (m : ℤ) * q + 1 := by linarith
      calc (x : ℤ) - ((ry : ℤ) + (2 ^ k : ℤ) * ((rz : ℤ) - (ry : ℤ)) * (23 ^ k : ℤ))
          = (x : ℤ) - (ry : ℤ) - ((2 ^ k : ℤ) * (23 ^ k : ℤ)) * ((rz : ℤ) - (ry : ℤ)) := by ring
        _ = (x : ℤ) - (ry : ℤ) - ((m : ℤ) * q + 1) * ((rz : ℤ) - (ry : ℤ)) := by rw [hlin]
        _ = ((x : ℤ) - (rz : ℤ)) + (m : ℤ) * (-q * ((rz : ℤ) - (ry : ℤ))) := by ring
    rw [hshift, dvd_add_left (dvd_mul_right _ _)]
    exact int_dvd_sub_iff_mod_eq hrz
  rw [hmul_iff, h2k_iff, hm_iff]

theorem pow_two_mul_odd_inj {k₁ m₁ k₂ m₂ : ℕ}
    (hm₁ : m₁ % 2 = 1) (hm₂ : m₂ % 2 = 1)
    (heq : 2 ^ k₁ * m₁ = 2 ^ k₂ * m₂) : k₁ = k₂ ∧ m₁ = m₂ := by
  have hk : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨d, hd⟩ : ∃ d, k₂ = k₁ + (d + 1) := ⟨k₂ - k₁ - 1, by omega⟩
      rw [hd, pow_add, mul_assoc] at heq
      have hpos : 0 < 2 ^ k₁ := by positivity
      have hm1_eq : m₁ = 2 ^ (d + 1) * m₂ := Nat.mul_left_cancel hpos heq
      have heven : 2 ∣ m₁ := by
        rw [hm1_eq, pow_succ']
        exact ⟨2 ^ d * m₂, by ring⟩
      omega
    · obtain ⟨d, hd⟩ : ∃ d, k₁ = k₂ + (d + 1) := ⟨k₁ - k₂ - 1, by omega⟩
      rw [hd, pow_add, mul_assoc] at heq
      have hpos : 0 < 2 ^ k₂ := by positivity
      have hm2_eq : 2 ^ (d + 1) * m₁ = m₂ := Nat.mul_left_cancel hpos heq
      have heven : 2 ∣ m₂ := by
        rw [← hm2_eq, pow_succ']
        exact ⟨2 ^ d * m₁, by ring⟩
      omega
  subst hk
  have hpos : 0 < 2 ^ k₁ := by positivity
  exact ⟨rfl, Nat.mul_left_cancel hpos heq⟩

/-- The `13` fixed congruences `(k, m, ry, rz)` at levels `k ∈ {0, 1, 2}`. -/
def base13Specs : Finset (ℕ × ℕ × ℕ × ℕ) :=
  { (0, 9, 0, 0), (0, 15, 0, 8), (0, 45, 0, 33),
    (1, 3, 1, 1), (1, 9, 1, 3), (1, 5, 0, 0), (1, 15, 0, 13), (1, 45, 0, 3),
    (2, 3, 1, 2), (2, 9, 1, 6), (2, 5, 2, 1), (2, 15, 2, 4), (2, 45, 2, 39) }

/-- The `6` dyadic chain templates `(m, u, rz)` instantiated for each `3 ≤ k ≤ a`
with `ry = u + 2^(k - 1)`. -/
def chain6Specs : Finset (ℕ × ℕ × ℕ) :=
  { (1, 0, 0), (3, 3, 2), (9, 3, 6), (5, 2, 2), (15, 2, 14), (45, 2, 24) }

/-- Explicit `(6a + 1)`-modulus distinct congruence system on `L_a = 45 * 2^a` (`a ≥ 3`)
with minimum modulus `6` and constant `52` uncovered residues for every `a ≥ 3`. -/
def minModSixChainSystem (a : ℕ) : Finset Congruence :=
  base13Specs.image (fun s => combineCongruence s.1 s.2.1 s.2.2.1 s.2.2.2) ∪
    ((Finset.Icc 3 a) ×ˢ chain6Specs).image
      (fun p => combineCongruence p.1 p.2.1 (p.2.2.1 + 2 ^ (p.1 - 1)) p.2.2.2)

theorem base13Specs_props :
    ∀ s ∈ base13Specs,
      s.1 ≤ 2 ∧ s.2.1 ∣ 45 ∧ s.2.1 % 2 = 1 ∧ 6 ≤ 2 ^ s.1 * s.2.1 ∧
        s.2.2.1 < 2 ^ s.1 ∧ s.2.2.2 < s.2.1 := by
  decide

theorem base13Specs_unique_km :
    ∀ s₁ ∈ base13Specs, ∀ s₂ ∈ base13Specs,
      s₁.1 = s₂.1 → s₁.2.1 = s₂.2.1 → s₁ = s₂ := by
  decide

theorem chain6Specs_props :
    ∀ t ∈ chain6Specs,
      t.1 ∣ 45 ∧ t.1 % 2 = 1 ∧ 1 ≤ t.1 ∧ t.2.1 < 4 ∧ t.2.2 < t.1 := by
  decide

theorem chain6Specs_unique_m :
    ∀ t₁ ∈ chain6Specs, ∀ t₂ ∈ chain6Specs, t₁.1 = t₂.1 → t₁ = t₂ := by
  decide

theorem isTwoThreeFiveMinSixSystem_chain {a : ℕ} (ha : 3 ≤ a) :
    IsTwoThreeFiveMinSixSystem a (minModSixChainSystem a) := by
  refine ⟨?_, ?_, ?_⟩
  · -- IsDistinctModuli
    intro c₁ hc₁ c₂ hc₂ hmod
    unfold minModSixChainSystem at hc₁ hc₂
    rcases Finset.mem_union.mp hc₁ with h₁ | h₁ <;> rcases Finset.mem_union.mp hc₂ with h₂ | h₂
    · rcases Finset.mem_image.mp h₁ with ⟨s₁, hs₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨s₂, hs₂, rfl⟩
      have hp₁ := base13Specs_props s₁ hs₁
      have hp₂ := base13Specs_props s₂ hs₂
      simp only [combineCongruence] at hmod
      rcases pow_two_mul_odd_inj hp₁.2.2.1 hp₂.2.2.1 hmod with ⟨hk, hm⟩
      rw [base13Specs_unique_km s₁ hs₁ s₂ hs₂ hk hm]
    · exfalso
      rcases Finset.mem_image.mp h₁ with ⟨s₁, hs₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨⟨k₂, t₂⟩, hkt₂, rfl⟩
      rcases Finset.mem_product.mp hkt₂ with ⟨hk₂, ht₂⟩
      have hp₁ := base13Specs_props s₁ hs₁
      have hp₂ := chain6Specs_props t₂ ht₂
      simp only [combineCongruence] at hmod
      rcases pow_two_mul_odd_inj hp₁.2.2.1 hp₂.2.1 hmod with ⟨hk, _⟩
      have hk₂ge : 3 ≤ k₂ := (Finset.mem_Icc.mp hk₂).1
      omega
    · exfalso
      rcases Finset.mem_image.mp h₁ with ⟨⟨k₁, t₁⟩, hkt₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨s₂, hs₂, rfl⟩
      rcases Finset.mem_product.mp hkt₁ with ⟨hk₁, ht₁⟩
      have hp₁ := chain6Specs_props t₁ ht₁
      have hp₂ := base13Specs_props s₂ hs₂
      simp only [combineCongruence] at hmod
      rcases pow_two_mul_odd_inj hp₁.2.1 hp₂.2.2.1 hmod with ⟨hk, _⟩
      have hk₁ge : 3 ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
      omega
    · rcases Finset.mem_image.mp h₁ with ⟨⟨k₁, t₁⟩, hkt₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨⟨k₂, t₂⟩, hkt₂, rfl⟩
      rcases Finset.mem_product.mp hkt₁ with ⟨_, ht₁⟩
      rcases Finset.mem_product.mp hkt₂ with ⟨_, ht₂⟩
      have hp₁ := chain6Specs_props t₁ ht₁
      have hp₂ := chain6Specs_props t₂ ht₂
      simp only [combineCongruence] at hmod
      rcases pow_two_mul_odd_inj hp₁.2.1 hp₂.2.1 hmod with ⟨hk, hm⟩
      subst hk
      rw [chain6Specs_unique_m t₁ ht₁ t₂ ht₂ hm]
  · -- MinModulusGe 6
    intro c hc
    unfold minModSixChainSystem at hc
    rcases Finset.mem_union.mp hc with h | h
    · rcases Finset.mem_image.mp h with ⟨s, hs, rfl⟩
      exact (base13Specs_props s hs).2.2.2.1
    · rcases Finset.mem_image.mp h with ⟨⟨k, t⟩, hkt, rfl⟩
      rcases Finset.mem_product.mp hkt with ⟨hk, ht⟩
      have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
      have hm1 : 1 ≤ t.1 := (chain6Specs_props t ht).2.2.1
      have h8 : 8 ≤ 2 ^ k := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk3
      simp only [combineCongruence]
      nlinarith
  · -- ModuliDivide (45 * 2^a)
    intro c hc
    unfold minModSixChainSystem at hc
    rcases Finset.mem_union.mp hc with h | h
    · rcases Finset.mem_image.mp h with ⟨s, hs, rfl⟩
      have hp := base13Specs_props s hs
      have hk_le : s.1 ≤ a := by omega
      have hd2 : 2 ^ s.1 ∣ 2 ^ a := Nat.pow_dvd_pow 2 hk_le
      rw [Nat.mul_comm 45 (2 ^ a)]
      exact Nat.mul_dvd_mul hd2 hp.2.1
    · rcases Finset.mem_image.mp h with ⟨⟨k, t⟩, hkt, rfl⟩
      rcases Finset.mem_product.mp hkt with ⟨hk, ht⟩
      have hk_le : k ≤ a := (Finset.mem_Icc.mp hk).2
      have hd2 : 2 ^ k ∣ 2 ^ a := Nat.pow_dvd_pow 2 hk_le
      rw [Nat.mul_comm 45 (2 ^ a)]
      exact Nat.mul_dvd_mul hd2 (chain6Specs_props t ht).1

theorem systemLcm_minModSixChainSystem {a : ℕ} (ha : 3 ≤ a) :
    systemLcm (minModSixChainSystem a) = 45 * 2 ^ a := by
  have hsys := isTwoThreeFiveMinSixSystem_chain ha
  have hdvd1 : systemLcm (minModSixChainSystem a) ∣ 45 * 2 ^ a :=
    systemLcm_dvd_of_moduliDivide hsys.2.2
  have h45_mem : combineCongruence 0 45 0 33 ∈ minModSixChainSystem a := by
    unfold minModSixChainSystem
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(0, 45, 0, 33), by decide, rfl⟩)
  have h100 : ((1, 0, 0) : ℕ × ℕ × ℕ) ∈ chain6Specs := by decide
  have h2a_mem : combineCongruence a 1 (0 + 2 ^ (a - 1)) 0 ∈ minModSixChainSystem a := by
    unfold minModSixChainSystem
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, (1, 0, 0)), ?_, rfl⟩)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha, le_rfl⟩, h100⟩
  have hdiv_lcm := moduliDivide_systemLcm (minModSixChainSystem a)
  have hd45 : 45 ∣ systemLcm (minModSixChainSystem a) := by
    simpa [combineCongruence] using hdiv_lcm _ h45_mem
  have hd2a : 2 ^ a ∣ systemLcm (minModSixChainSystem a) := by
    simpa [combineCongruence] using hdiv_lcm _ h2a_mem
  have hcop : Nat.Coprime 45 (2 ^ a) := (by decide : Nat.Coprime 45 2).pow_right a
  exact Nat.dvd_antisymm hdvd1 (hcop.mul_dvd_of_dvd_of_dvd hd45 hd2a)

/-- Every integer `1 ≤ q < 2^m` admits a 2-adic factorization `q = 2^t * (2 * s + 1)` with `t < m`. -/
theorem exists_dyadic_step :
    ∀ {m q : ℕ}, 1 ≤ q → q < 2 ^ m → ∃ t < m, ∃ s, q = 2 ^ t * (2 * s + 1) := by
  intro m
  induction m with
  | zero =>
    intro q hq1 hqlt
    simp at hqlt
    omega
  | succ n ih =>
    intro q hq1 hqlt
    rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
    · have hq'1 : 1 ≤ q / 2 := by omega
      have hq'lt : q / 2 < 2 ^ n := by
        rw [pow_succ'] at hqlt
        omega
      rcases ih hq'1 hq'lt with ⟨t, ht, s, hqs⟩
      refine ⟨t + 1, by omega, s, ?_⟩
      have hq2 : q = 2 * (q / 2) := by omega
      rw [hq2, hqs, pow_succ']
      ring
    · refine ⟨0, by omega, q / 2, ?_⟩
      simp only [pow_zero, one_mul]
      omega

/-- Pair-coordinate coverage predicate for `base13Specs` on `(y, z) ∈ ℕ × ℕ`. -/
def base13PairCovered (y z : ℕ) : Prop :=
  ∃ s ∈ base13Specs, y % (2 ^ s.1) = s.2.2.1 ∧ z % s.2.1 = s.2.2.2

instance (y z : ℕ) : Decidable (base13PairCovered y z) :=
  inferInstanceAs (Decidable (∃ s ∈ base13Specs, _))

/-- Pair-coordinate coverage predicate for `chain6Specs` at `u = y % 4` and `z`. -/
def chain6PairCovered (u z : ℕ) : Prop :=
  ∃ t ∈ chain6Specs, t.2.1 = u ∧ z % t.1 = t.2.2

instance (u z : ℕ) : Decidable (chain6PairCovered u z) :=
  inferInstanceAs (Decidable (∃ t ∈ chain6Specs, _))

/-- Exact uncovered count `52` on the four tail fibers `(y, z) ∈ range 4 ×ˢ range 45`. -/
theorem card_tail_uncovered_base13 :
    ((Finset.range 4 ×ˢ Finset.range 45).filter
      (fun p : ℕ × ℕ => ¬ base13PairCovered p.1 p.2)).card = 52 := by
  decide

/-- Every `(u, z) ∈ range 4 ×ˢ range 45` is covered either by `base13Specs` or by `chain6Specs`. -/
theorem generic_leaf_covered_all :
    ∀ u ∈ Finset.range 4, ∀ z ∈ Finset.range 45,
      base13PairCovered u z ∨ chain6PairCovered u z := by
  decide

theorem base13PairCovered_mod4 (y z : ℕ) :
    base13PairCovered (y % 4) z ↔ base13PairCovered y z := by
  unfold base13PairCovered
  refine exists_congr (fun s => and_congr_right (fun hs => and_congr_left (fun _ => ?_)))
  have hk2 : s.1 ≤ 2 := (base13Specs_props s hs).1
  have hdvd : 2 ^ s.1 ∣ 4 := by
    simpa using Nat.pow_dvd_pow 2 hk2
  rw [Nat.mod_mod_of_dvd y hdvd]

theorem systemCovers_chain_iff_pair {a x : ℕ} (ha : 3 ≤ a) :
    SystemCovers (minModSixChainSystem a) (x : ℤ) ↔
      base13PairCovered (x % (2 ^ a)) (x % 45) ∨
        ∃ k ∈ Finset.Icc 3 a, ∃ t ∈ chain6Specs,
          (x % (2 ^ a)) % (2 ^ k) = t.2.1 + 2 ^ (k - 1) ∧ (x % 45) % t.1 = t.2.2 := by
  unfold SystemCovers minModSixChainSystem
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨c, (⟨s, hs, rfl⟩ | ⟨⟨k, t⟩, ⟨hk, ht⟩, rfl⟩), hcov⟩
    · left
      have hp := base13Specs_props s hs
      rw [combineCongruence_covers_iff hp.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2] at hcov
      have hd2 : 2 ^ s.1 ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
      refine ⟨s, hs, ?_, ?_⟩
      · rw [Nat.mod_mod_of_dvd x hd2]; exact hcov.1
      · rw [Nat.mod_mod_of_dvd x hp.2.1]; exact hcov.2
    · right
      have hp := chain6Specs_props t ht
      have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
      have hlt_ry : t.2.1 + 2 ^ (k - 1) < 2 ^ k := by
        have h4 : 4 ≤ 2 ^ (k - 1) := by
          have h2 : 2 ≤ k - 1 := by omega
          simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) h2
        have hpow : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          ring
        have hu4 : t.2.1 < 4 := hp.2.2.2.1
        omega
      rw [combineCongruence_covers_iff hp.1 hlt_ry hp.2.2.2.2] at hcov
      have hd2 : 2 ^ k ∣ 2 ^ a := Nat.pow_dvd_pow 2 (Finset.mem_Icc.mp hk).2
      refine ⟨k, hk, t, ht, ?_, ?_⟩
      · rw [Nat.mod_mod_of_dvd x hd2]; exact hcov.1
      · rw [Nat.mod_mod_of_dvd x hp.1]; exact hcov.2
  · rintro (⟨s, hs, hy, hz⟩ | ⟨k, hk, t, ht, hy, hz⟩)
    · have hp := base13Specs_props s hs
      have hd2 : 2 ^ s.1 ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
      rw [Nat.mod_mod_of_dvd x hd2] at hy
      rw [Nat.mod_mod_of_dvd x hp.2.1] at hz
      refine ⟨combineCongruence s.1 s.2.1 s.2.2.1 s.2.2.2, Or.inl ⟨s, hs, rfl⟩, ?_⟩
      exact (combineCongruence_covers_iff hp.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2).mpr ⟨hy, hz⟩
    · have hp := chain6Specs_props t ht
      have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
      have hlt_ry : t.2.1 + 2 ^ (k - 1) < 2 ^ k := by
        have h4 : 4 ≤ 2 ^ (k - 1) := by
          have h2 : 2 ≤ k - 1 := by omega
          simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) h2
        have hpow : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          ring
        have hu4 : t.2.1 < 4 := hp.2.2.2.1
        omega
      have hd2 : 2 ^ k ∣ 2 ^ a := Nat.pow_dvd_pow 2 (Finset.mem_Icc.mp hk).2
      rw [Nat.mod_mod_of_dvd x hd2] at hy
      rw [Nat.mod_mod_of_dvd x hp.1] at hz
      refine ⟨combineCongruence k t.1 (t.2.1 + 2 ^ (k - 1)) t.2.2,
        Or.inr ⟨(k, t), ⟨hk, ht⟩, rfl⟩, ?_⟩
      exact (combineCongruence_covers_iff hp.1 hlt_ry hp.2.2.2.2).mpr ⟨hy, hz⟩

/-- Full `(y, z)` CRT coverage predicate for `minModSixChainSystem a`. -/
def chainSystemPairCovered (a : ℕ) (p : ℕ × ℕ) : Prop :=
  base13PairCovered p.1 p.2 ∨
    ∃ k ∈ Finset.Icc 3 a, ∃ t ∈ chain6Specs,
      p.1 % (2 ^ k) = t.2.1 + 2 ^ (k - 1) ∧ p.2 % t.1 = t.2.2

instance (a : ℕ) (p : ℕ × ℕ) : Decidable (chainSystemPairCovered a p) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- **All-`a` Constant-`52` Uncovered Residue Theorem (`a ≥ 3`)**:
for every integer `a ≥ 3`, `minModSixChainSystem a` leaves **exact constant `52`** uncovered
residues modulo `45 * 2^a = 2^a * 3^2 * 5`, explaining and analytically bounding for all `a ≥ 3`
the empirical `52`-stabilization table of Harrington, Klein, Lowrance, and Trifonov
(`arXiv:2605.18644`, Section 6, Table 2). -/
theorem uncoveredCount_minModSixChainSystem_eq_52 {a : ℕ} (ha : 3 ≤ a) :
    uncoveredCount (45 * 2 ^ a) (minModSixChainSystem a) = 52 := by
  set N := 2 ^ a
  have hNpos : 0 < N := by positivity
  have h8leN : 8 ≤ N := by
    simpa [N] using Nat.pow_le_pow_right (by omega : 1 ≤ 2) ha
  have hcop : Nat.Coprime N 45 := (by decide : Nat.Coprime 2 45).pow_left a
  rw [Nat.mul_comm 45 N]
  unfold uncoveredCount uncoveredSet
  have hinj : Set.InjOn (fun x : ℕ => (x % N, x % 45))
      (((Finset.range (N * 45)).filter
        (fun x : ℕ => ¬ SystemCovers (minModSixChainSystem a) (x : ℤ)) : Finset ℕ) : Set ℕ) := by
    intro x hx y hy heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx hy
    simp only [Prod.mk.injEq] at heq
    rcases le_total x y with hxy | hyx
    · have hd : N * 45 ∣ (y - x) := hcop.mul_dvd_of_dvd_of_dvd
        ((Nat.modEq_iff_dvd' hxy).mp heq.1) ((Nat.modEq_iff_dvd' hxy).mp heq.2)
      have h0 : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
    · have hd : N * 45 ∣ (x - y) := hcop.mul_dvd_of_dvd_of_dvd
        ((Nat.modEq_iff_dvd' hyx).mp heq.1.symm) ((Nat.modEq_iff_dvd' hyx).mp heq.2.symm)
      have h0 : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
  have himg : ((Finset.range (N * 45)).filter
        (fun x : ℕ => ¬ SystemCovers (minModSixChainSystem a) (x : ℤ))).image
        (fun x : ℕ => (x % N, x % 45)) =
      (Finset.range N ×ˢ Finset.range 45).filter (fun p => ¬ chainSystemPairCovered a p) := by
    ext ⟨y, z⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨x, ⟨_, hncov⟩, hpair⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      refine ⟨⟨Finset.mem_range.mpr (Nat.mod_lt x hNpos),
        Finset.mem_range.mpr (Nat.mod_lt x (by omega))⟩, ?_⟩
      rw [systemCovers_chain_iff_pair ha] at hncov
      exact hncov
    · rintro ⟨⟨hy, hz⟩, hnp⟩
      have hmem : (y, z) ∈ (Finset.range (N * 45)).image (fun x : ℕ => (x % N, x % 45)) := by
        rw [crt_image_range N 45 hNpos (by omega) hcop]
        exact Finset.mem_product.mpr ⟨hy, hz⟩
      rcases Finset.mem_image.mp hmem with ⟨x, hx, hpair⟩
      refine ⟨x, ⟨hx, ?_⟩, hpair⟩
      rw [systemCovers_chain_iff_pair ha]
      simp only [Prod.mk.injEq] at hpair
      change ¬ chainSystemPairCovered a (x % N, x % 45)
      rwa [hpair.1, hpair.2]
  rw [← Finset.card_image_of_injOn hinj, himg]
  have hsplit : ((Finset.range N ×ˢ Finset.range 45).filter
        (fun p => ¬ chainSystemPairCovered a p)) =
      ((Finset.range 4 ×ˢ Finset.range 45).filter
        (fun p : ℕ × ℕ => ¬ base13PairCovered p.1 p.2)) := by
    ext ⟨y, z⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨hyN, hz45⟩, hnp⟩
      by_cases hy4 : y < 4
      · refine ⟨⟨hy4, hz45⟩, fun hb => hnp (Or.inl hb)⟩
      · exfalso
        apply hnp
        have hq1 : 1 ≤ y / 4 := by omega
        have hqlt : y / 4 < 2 ^ (a - 2) := by
          have hpow : N = 4 * 2 ^ (a - 2) := by
            dsimp [N]
            conv_lhs => rw [show a = 2 + (a - 2) by omega, pow_add]
            norm_num
          omega
        rcases exists_dyadic_step hq1 hqlt with ⟨t, ht, s, hqs⟩
        set k : ℕ := t + 3
        have hk_mem : k ∈ Finset.Icc 3 a := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hy_mod : y % (2 ^ k) = (y % 4) + 2 ^ (k - 1) := by
          have hy_eq : y = 2 ^ k * s + ((y % 4) + 2 ^ (k - 1)) := by
            have hdiv4 := Nat.div_add_mod y 4
            have hpowk : 2 ^ k = 4 * 2 ^ t * 2 := by
              dsimp [k]; rw [pow_add]; ring
            have hpowk1 : 2 ^ (k - 1) = 4 * 2 ^ t := by
              have hk1 : k - 1 = t + 2 := by omega
              rw [hk1, pow_add]; ring
            calc y = 4 * (y / 4) + y % 4 := hdiv4.symm
              _ = 4 * (2 ^ t * (2 * s + 1)) + y % 4 := by rw [hqs]
              _ = (4 * 2 ^ t * 2) * s + (y % 4 + 4 * 2 ^ t) := by ring
              _ = 2 ^ k * s + ((y % 4) + 2 ^ (k - 1)) := by rw [← hpowk, ← hpowk1]
          have hlt_rem : (y % 4) + 2 ^ (k - 1) < 2 ^ k := by
            have h4 : 4 ≤ 2 ^ (k - 1) := by
              have h2 : 2 ≤ k - 1 := by omega
              simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) h2
            have hpow2 : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
              ring
            have hu4 : y % 4 < 4 := Nat.mod_lt y (by omega)
            omega
          conv_lhs => rw [hy_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rem]
        have hu_mem : y % 4 ∈ Finset.range 4 := Finset.mem_range.mpr (Nat.mod_lt y (by omega))
        have hz_mem : z ∈ Finset.range 45 := Finset.mem_range.mpr hz45
        rcases generic_leaf_covered_all (y % 4) hu_mem z hz_mem with hb | ⟨sp, hsp, husp, hzsp⟩
        · exact Or.inl ((base13PairCovered_mod4 y z).mp hb)
        · right
          refine ⟨k, hk_mem, sp, hsp, ?_, hzsp⟩
          rw [hy_mod, husp]
    · rintro ⟨⟨hy4, hz45⟩, hnb⟩
      refine ⟨⟨by omega, hz45⟩, ?_⟩
      rintro (hb | ⟨k, hk, sp, _, hysp, _⟩)
      · exact hnb hb
      · have hk3 : 3 ≤ k := (Finset.mem_Icc.mp hk).1
        have h4 : 4 ≤ 2 ^ (k - 1) := by
          have h2 : 2 ≤ k - 1 := by omega
          simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) h2
        have h8 : 8 ≤ 2 ^ k := by
          simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk3
        have hymod : y % (2 ^ k) = y := Nat.mod_eq_of_lt (by omega)
        rw [hymod] at hysp
        omega
  rw [hsplit, card_tail_uncovered_base13]

/-- Exact covered density `1 - 52 / (45 * 2^a)` of `minModSixChainSystem a` for every `a ≥ 3`. -/
theorem coveredDensity_minModSixChainSystem {a : ℕ} (ha : 3 ≤ a) :
    coveredDensity (minModSixChainSystem a) = 1 - (52 : ℚ) / ((45 * 2 ^ a : ℕ) : ℚ) := by
  have hsys := isTwoThreeFiveMinSixSystem_chain ha
  have hpos : 0 < 45 * 2 ^ a := by positivity
  have hsub := one_sub_coveredDensity_eq_of_moduliDivide hsys.validModuli hsys.2.2 hpos
  rw [uncoveredCount_minModSixChainSystem_eq_52 ha] at hsub
  linarith

end TruthMines.SmoothCoveringSystems
