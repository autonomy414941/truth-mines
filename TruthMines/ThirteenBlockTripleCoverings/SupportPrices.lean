import TruthMines.ThirteenBlockTripleCoverings.WeightProfile

/-!
# Reduction at density 23/12

A counterexample has one of five heavy degree profiles. We also derive the
linear inequalities used to price arbitrary subfamilies. The finite exclusion
of the profiles is checked separately in `verify_support_prices.py`.
-/

set_option autoImplicit false

namespace TruthMines.ThirteenBlockTripleCoverings.SupportPrices

open Finset

abbrev Support := Finset (Fin 13)
abbrev Family := Finset Support

variable {S : Family} {w : Support → ℝ} {M : ℝ}

/-- Sum the loads in a set of labels and deduct a common incidence floor.
The inequality survives projection onto any subset of the variables. -/
theorem price (hw : WeightingAt S w M 12) (hm : 23 < M)
    (B : Support) (b : ℕ) (floor : ∀ s ∈ S, b ≤ (B ∩ s).card)
    {T : Family} (sub : T ⊆ S) :
    ∑ s ∈ T, (((B ∩ s).card : ℝ) - b) * w s ≤ 12 * B.card - 23 * b := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub ?_) ?_
  · intro s hs _
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast floor s hs)) (hw.pos s hs).le
  · simp only [sub_mul, sum_sub_distrib, ← mul_sum, hw.sum_eq,
      ← sum_labels_filter_eq_sum_inter]
    have h := sum_le_sum (fun i (_ : i ∈ B) => hw.load_le i)
    rw [sum_const, nsmul_eq_mul] at h
    unfold labelLoad at h
    linarith [mul_le_mul_of_nonneg_left hm.le (Nat.cast_nonneg (α := ℝ) b)]

/-- The excess above degree six costs strictly less than 18 in total. -/
theorem degree_budget (hw : WeightingAt S w M 12) (hm : 23 < M) :
    ∑ s ∈ S, ((s.card : ℝ) - 6) * w s < 18 := by
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, hw.sum_eq]
  linarith [sum_card_mul_weight_le hw]

/-- Every heavy row meets every row at least three times, including itself. -/
theorem heavy_floor (hw : WeightingAt S w M 12) {s : Support}
    (hs : s ∈ S) (hh : 1 < w s) : ∀ t ∈ S, 3 ≤ (s ∩ t).card := by
  intro t ht
  by_cases he : s = t
  · rw [he, inter_self]
    exact le_trans (by decide : 3 ≤ 6) (six_le_card_of_mem hw ht)
  · exact three_le_inter_of_one_lt_add hw hs ht he (by linarith [hw.pos t ht])

/-- `H` consists of the heavies and `R` of its degree-seven rows.
There can be at most one exceptional row, necessarily of degree eight. -/
structure Profile (H R : Family) (w : Support → ℝ) : Prop where
  lower : 10 + (H.card : ℝ) < ∑ s ∈ H, w s
  regular : 2 * (H.card : ℝ) + 2 < ∑ s ∈ R, w s
  cases : (R = H ∧ 5 ≤ H.card ∧ H.card ≤ 7) ∨
    (4 ≤ R.card ∧ R.card ≤ 5 ∧ ∃ x, x ∉ R ∧ x.card = 8 ∧ H = insert x R)

theorem heavy_profile (hw : WeightingAt S w M 12) (hm : 23 < M) (hc : S.card ≤ 13) :
    let H := S.filter fun s => 1 < w s
    Profile H (H.filter fun s => s.card = 7) w := by
  let H := S.filter fun s => 1 < w s
  let R := H.filter fun s => s.card = 7
  let E := H \ R
  let L := S \ H
  have sub : H ⊆ S := filter_subset _ _
  have subR : R ⊆ H := filter_subset _ _
  have subE : E ⊆ H := sdiff_subset
  have heavy : ∀ s ∈ H, 1 < w s := fun s hs => (mem_filter.mp hs).2
  have reg : ∀ s ∈ R, s.card = 7 := fun s hs => (mem_filter.mp hs).2
  have exc : ∀ s ∈ E, 8 ≤ s.card := by
    intro s hs
    have hg := seven_le_card_of_heavy hw (sub (subE hs)) (heavy s (subE hs))
    have hn : s.card ≠ 7 := fun h => (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨subE hs, h⟩)
    omega
  have lower : 10 + (H.card : ℝ) < ∑ s ∈ H, w s := by
    have hl : ∑ s ∈ L, w s ≤ ∑ _s ∈ L, (1 : ℝ) :=
      sum_le_sum fun s hs => le_of_not_gt fun h =>
        (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1, h⟩)
    rw [sum_const, nsmul_eq_mul] at hl
    have he : (∑ s ∈ L, w s) + ∑ s ∈ H, w s = M := (sum_sdiff sub).trans hw.sum_eq
    have hcard : (L.card : ℝ) + H.card ≤ 13 :=
      by exact_mod_cast (card_sdiff_add_card_eq_card sub).trans_le hc
    linarith
  have budget : (∑ s ∈ R, w s) + ∑ s ∈ E, ((s.card : ℝ) - 6) * w s < 18 := by
    have h := (sum_le_sum_of_subset_of_nonneg sub (f := fun s => ((s.card : ℝ) - 6) * w s)
      (fun s hs _ => mul_nonneg (sub_nonneg.mpr (by exact_mod_cast six_le_card_of_mem hw hs))
        (hw.pos s hs).le)).trans_lt (degree_budget hw hm)
    rw [← sum_sdiff subR, add_comm] at h
    have eq : ∑ s ∈ R, ((s.card : ℝ) - 6) * w s = ∑ s ∈ R, w s :=
      sum_congr rfl fun s hs => by norm_num [reg s hs]
    rwa [eq] at h
  have partition : (∑ s ∈ E, w s) + ∑ s ∈ R, w s = ∑ s ∈ H, w s := sum_sdiff subR
  have ec : E.card + R.card = H.card := card_sdiff_add_card_eq_card subR
  have charge : 2 * ∑ s ∈ E, w s ≤ ∑ s ∈ E, ((s.card : ℝ) - 6) * w s := by
    rw [mul_sum]
    refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_right ?_ (hw.pos s (sub (subE hs))).le
    have ge : (8 : ℝ) ≤ s.card := by exact_mod_cast exc s hs
    linarith
  have regular : 2 * (H.card : ℝ) + 2 < ∑ s ∈ R, w s := by linarith
  have small : R.card ≤ 3 → ∑ s ∈ R, w s ≤ 2 * (R.card : ℝ) + 4 := by
    intro hr
    by_cases three : R.card = 3
    · have h := three_heavy_weight_le hw (subR.trans sub) three
        (fun s hs => heavy s (subR hs)) reg
      rw [three]
      norm_num
      linarith
    have hs : ∑ s ∈ R, w s ≤ ∑ _s ∈ R, (12 + 3 : ℝ) / 4 :=
      sum_le_sum fun s hs => weight_le_of_heavy_card_seven hw
        (sub (subR hs)) (heavy s (subR hs)) (reg s hs)
    rw [sum_const, nsmul_eq_mul] at hs
    have h : (R.card : ℝ) ≤ 2 := by exact_mod_cast (show R.card ≤ 2 by omega)
    linarith
  have four : R.card = 4 → ∑ s ∈ R, w s ≤ 13 := by
    intro hr
    linarith [four_heavy_weight_le hw (subR.trans sub) hr (fun s hs => heavy s (subR hs)) reg]
  change Profile H R w
  refine ⟨lower, regular, ?_⟩
  by_cases emp : E = ∅
  · have eq : R = H := Subset.antisymm subR (sdiff_eq_empty_iff_subset.mp emp)
    left
    refine ⟨eq, ?_, ?_⟩
    · by_contra! h
      rw [← eq] at lower h
      by_cases hr : R.card = 4
      · have hb := four hr
        rw [hr] at lower
        norm_num at lower
        linarith
      have hb := small (by omega)
      have hr' : (R.card : ℝ) ≤ 3 := by exact_mod_cast (show R.card ≤ 3 by omega)
      linarith
    · rw [emp, sum_empty, eq] at budget
      have h : (H.card : ℝ) < 8 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast h)
  · obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr emp
    have hxw := heavy x (subE hx)
    have hxle : w x ≤ ∑ s ∈ E, w s :=
      single_le_sum (fun s hs => (hw.pos s (sub (subE hs))).le) hx
    have hh : H.card ≤ 6 := by
      have h : (H.card : ℝ) < 7 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast h)
    have hcE := card_pos.mpr (show E.Nonempty from ⟨x, hx⟩)
    have hrh : (R.card : ℝ) + 1 ≤ H.card :=
      by exact_mod_cast (show R.card + 1 ≤ H.card by omega)
    have hr : 4 ≤ R.card := by
      by_contra! h
      linarith [small (by omega)]
    have hf : R.card = 4 → H.card ≤ 5 := by
      intro h
      have h' : (H.card : ℝ) < 6 := by linarith [four h]
      exact Nat.lt_succ_iff.mp (by exact_mod_cast h')
    have hec : E.card ≤ 1 := by
      by_cases f : R.card = 4
      · have := hf f
        omega
      · omega
    have he : E = {x} := eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy =>
      card_le_one.mp hec y hy x hx⟩
    right
    refine ⟨hr, by omega, x, (mem_sdiff.mp hx).2, ?_, ?_⟩
    · rw [he, sum_singleton] at budget partition
      have hwx : 3 < 2 * w x ∨ H.card = 6 := by
        by_cases f : R.card = 4
        · left
          have h : (5 : ℝ) ≤ H.card := by exact_mod_cast (show 5 ≤ H.card by omega)
          linarith [four f]
        · right
          omega
      by_contra h
      have hx9 : (9 : ℝ) ≤ x.card := by exact_mod_cast (show 9 ≤ x.card by have := exc x hx; omega)
      have hmul := mul_le_mul_of_nonneg_right hx9 (hw.pos x (sub (subE hx))).le
      rcases hwx with h' | h'
      · have h : (5 : ℝ) ≤ H.card := by exact_mod_cast (show 5 ≤ H.card by omega)
        linarith
      · rw [h'] at lower
        norm_num at lower
        linarith
    · have eq : E ∪ R = H := sdiff_union_of_subset subR
      rw [he, singleton_union] at eq
      exact eq.symm

/-- For seven heavy rows the light excess is small. The diagonal contributes
18, and an unordered pair involving a light costs twice its excess. -/
theorem seven_heavies (hw : WeightingAt S w M 12) (hm : 23 < M) (hc : S.card ≤ 13)
    {H : Family} (defH : H = S.filter fun s => 1 < w s)
    (size : H.card = 7) (deg : ∀ s ∈ H, s.card = 7) :
    let L := S \ H
    let e := fun s t : Support => ((s ∩ t).card : ℝ) - 3
    L.card = 6 ∧ (∀ s ∈ L, s.card = 6) ∧ (∀ s ∈ L, ∀ t ∈ S, 3 ≤ (s ∩ t).card) ∧
    (∑ s ∈ L, ∑ t ∈ L, e s t) + 2 * (∑ s ∈ L, ∑ t ∈ H, e s t) < 24 ∧
    ∀ i, 11 < labelLoad S w i ∧ 11 < M - labelLoad S w i := by
  let L := S \ H
  let e := fun s t : Support => ((s ∩ t).card : ℝ) - 3
  have sub : H ⊆ S := defH ▸ filter_subset _ _
  have subL : L ⊆ S := sdiff_subset
  have heavy : ∀ s ∈ H, 1 < w s := by
    rw [defH]
    exact fun s hs => (mem_filter.mp hs).2
  have light : ∀ s ∈ L, w s ≤ 1 := fun s hs =>
    le_of_not_gt fun h => (mem_sdiff.mp hs).2 (defH.symm ▸ mem_filter.mpr ⟨subL hs, h⟩)
  have part : (∑ s ∈ L, w s) + ∑ s ∈ H, w s = M := (sum_sdiff sub).trans hw.sum_eq
  have hcard : L.card ≤ 6 := by
    have eq : L.card + H.card = S.card := card_sdiff_add_card_eq_card sub
    omega
  have maxL (T : Family) (ht : T ⊆ L) : ∑ s ∈ T, w s ≤ (T.card : ℝ) := by
    simpa using sum_le_sum (fun s (hs : s ∈ T) => light s (ht hs))
  have budget := degree_budget hw hm
  have eq : (∑ s ∈ H, ((s.card : ℝ) - 6) * w s) = ∑ s ∈ H, w s :=
    sum_congr rfl fun s hs => by norm_num [deg s hs]
  rw [← sum_sdiff sub, eq] at budget
  have nn (s : Support) (hs : s ∈ L) : 0 ≤ ((s.card : ℝ) - 6) * w s :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast six_le_card_of_mem hw (subL hs)))
      (hw.pos s (subL hs)).le
  have mass : 5 < ∑ s ∈ L, w s := by linarith [sum_nonneg nn]
  have six : L.card = 6 := by
    have lt : 5 < L.card := by exact_mod_cast mass.trans_le (maxL L Subset.rfl)
    omega
  have sixL (s : Support) (hs : s ∈ L) : s.card = 6 := by
    have h := six_le_card_of_mem hw (subL hs)
    by_contra hn
    have ge : (7 : ℝ) ≤ s.card := by exact_mod_cast (show 7 ≤ s.card by omega)
    have small := maxL (L.erase s) (erase_subset _ _)
    rw [card_erase_of_mem hs, six] at small
    norm_num at small
    have term := single_le_sum nn hs
    have mul := mul_le_mul_of_nonneg_right ge (hw.pos s (subL hs)).le
    linarith [sum_erase_add L w hs]
  have pairs (s : Support) (hs : s ∈ L) (t : Support) (ht : t ∈ L) (ne : s ≠ t) :
      1 < w s + w t := by
    have st : ({s, t} : Family) ⊆ L := by
      intro u hu
      rw [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have small := maxL (L \ {s, t}) sdiff_subset
    rw [card_sdiff_of_subset st, six, card_pair ne] at small
    norm_num at small
    have h := sum_sdiff st (f := w)
    rw [sum_pair ne] at h
    linarith
  have floor (s : Support) (hs : s ∈ L) (t : Support) (ht : t ∈ S) :
      3 ≤ (s ∩ t).card := by
    by_cases h : s = t
    · rw [← h, inter_self, sixL s hs]
      decide
    apply three_le_inter_of_one_lt_add hw (subL hs) ht h
    by_cases htH : t ∈ H
    · linarith [heavy t htH, hw.pos s (subL hs)]
    exact pairs s hs t (mem_sdiff.mpr ⟨ht, htH⟩) h
  have enn (s : Support) (hs : s ∈ L) (t : Support) (ht : t ∈ S) : 0 ≤ e s t :=
    sub_nonneg.mpr (by exact_mod_cast floor s hs t ht)
  refine ⟨six, sixL, floor, ?_, ?_⟩
  · have cost : (∑ s ∈ L, ∑ t ∈ L, e s t * w t) +
        (∑ s ∈ L, ∑ t ∈ H, e s t * w t) ≤ 18 := by
      rw [← sum_add_distrib]
      calc
        _ ≤ ∑ _s ∈ L, (3 : ℝ) := by
          refine sum_le_sum fun s hs => ?_
          unfold L
          rw [sum_sdiff sub]
          have h := price hw hm s 3 (floor s hs) (Subset.refl S)
          norm_num [sixL s hs] at h
          exact h
        _ = 18 := by norm_num [six]
    have mixed : (∑ s ∈ L, ∑ t ∈ H, e s t) ≤ ∑ s ∈ L, ∑ t ∈ H, e s t * w t :=
      sum_le_sum fun s hs => sum_le_sum fun t ht =>
        le_mul_of_one_le_right (enn s hs t (sub ht)) (heavy t ht).le
    have flip : (∑ s ∈ L, ∑ t ∈ L, e s t * w s) = ∑ s ∈ L, ∑ t ∈ L, e s t * w t := by
      rw [sum_comm]
      unfold e
      simp_rw [inter_comm]
    have diag : (∑ s ∈ L, ∑ t ∈ L, if t = s then 6*w s - 3 else 0) =
        ∑ s ∈ L, (6*w s - 3) := sum_congr rfl fun s hs => by simp [hs]
    have both : (∑ s ∈ L, ∑ t ∈ L, (e s t + if t = s then 6*w s - 3 else 0)) ≤
        ∑ s ∈ L, ∑ t ∈ L, e s t * (w s + w t) := by
      refine sum_le_sum fun s hs => sum_le_sum fun t ht => ?_
      by_cases h : t = s
      · subst t
        norm_num [e, sixL s hs]
        linarith
      rw [ite_eq_right h, add_zero]
      exact le_mul_of_one_le_right (enn s hs t (subL ht)) (pairs s hs t ht (Ne.symm h)).le
    simp only [mul_add, sum_add_distrib, diag, flip, sum_sub_distrib, ← mul_sum,
      sum_const, six, nsmul_eq_mul] at both
    norm_num at both
    linarith only [mass, both, mixed, cost]
  · intro i
    refine ⟨?_, by linarith [hw.load_le i]⟩
    have hsum : (∑ i, labelLoad S w i) = ∑ s ∈ S, (s.card : ℝ) * w s := by
      simpa [labelLoad] using sum_labels_filter_eq_sum_inter univ S w
    have inc : (∑ s ∈ S, (s.card : ℝ) * w s) =
        6 * (∑ s ∈ L, w s) + 7 * ∑ s ∈ H, w s := by
      rw [← sum_sdiff sub, mul_sum, mul_sum]
      exact congrArg₂ (· + ·) (sum_congr rfl fun s hs => by rw [sixL s hs]; norm_num)
        (sum_congr rfl fun s hs => by rw [deg s hs]; norm_num)
    have upper := sum_le_sum (fun j (_ : j ∈ univ.erase i) => hw.load_le j)
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ i)] at upper
    norm_num at upper
    have low := maxL L Subset.rfl
    rw [six] at low
    norm_num at low
    linarith [sum_erase_add univ (labelLoad S w) (mem_univ i)]

/-- Soundness of the arithmetic in `check_prices`. The terms in `x` may
include unused light variables of weight zero. Each row `i` of `A` is a
valid inequality with right hand side `b i`. The denominator is `D`. -/
theorem dual_bound {ι : Type*} (I : Finset ι) (T : Family)
    (x : Support → ℝ) (A : ι → Support → ℝ) (b y : ι → ℝ) (D : ℝ)
    (nonneg : ∀ t ∈ T, 0 ≤ x t)
    (feasible : ∀ i ∈ I, ∑ t ∈ T, A i t * x t ≤ b i)
    (prices : ∀ i ∈ I, 0 ≤ y i)
    (covered : ∀ t ∈ T, 1 < x t → D ≤ ∑ i ∈ I, y i * A i t) :
    D * ∑ t ∈ T, x t ≤ (∑ i ∈ I, y i * b i) +
      ∑ t ∈ T, (if 1 < x t then D - ∑ i ∈ I, y i * A i t
        else max 0 (D - ∑ i ∈ I, y i * A i t)) := by
  let p := fun t => ∑ i ∈ I, y i * A i t
  have h : (∑ t ∈ T, p t * x t) ≤ ∑ i ∈ I, y i * b i := by
    simp only [p, sum_mul, mul_assoc]
    rw [sum_comm]
    exact sum_le_sum fun i hi => by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (feasible i hi) (prices i hi)
  refine le_trans ?_ (add_le_add_left h _)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  change D * x t ≤ p t * x t + (if 1 < x t then D - p t else max 0 (D - p t))
  split_ifs with hx
  · have hp : D ≤ p t := covered t ht hx
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hx.le)]
  · rcases le_total D (p t) with hle | hle
    · nlinarith only [mul_le_mul_of_nonneg_right hle (nonneg t ht), le_max_left 0 (D - p t)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr (le_of_not_gt hx)),
        le_max_right 0 (D - p t)]

/-- A violation at any positive capacity gives a compressed profile at capacity twelve. -/
theorem reduction {K : ℝ} (h3 : IsThreeWiseIntersecting S)
    (hf : IsFeasibleWeighting S w K) (hk : 0 < K)
    (h : 23 * K < 12 * ∑ s ∈ S, w s) :
    ∃ (T : Family) (v : Support → ℝ) (m : ℝ), 23 < m ∧ T.card ≤ 13 ∧
      WeightingAt T v m 12 ∧
      let H := T.filter fun s => 1 < v s
      Profile H (H.filter fun s => s.card = 7) v := by
  let m := (12 * ∑ s ∈ S, w s) / K
  have hm : 23 < m := (lt_div_iff₀ hk).mpr h
  obtain ⟨T, v, -, ht⟩ := rescale_weighting (k := 12) (M := m)
    le_rfl (by norm_num) (by linarith) h3 hf hk (div_mul_cancel₀ _ hk.ne').le
  obtain ⟨U, u, hc, hu⟩ := compress_normalized_le_thirteen T.card le_rfl ht
  exact ⟨U, u, m, hm, hc, hu, heavy_profile hu hm hc⟩

end TruthMines.ThirteenBlockTripleCoverings.SupportPrices
