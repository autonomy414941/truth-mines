/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.AdditiveEFX.TypeEnvyCycle
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FinCases

/-!
# Closed-Form Two-Type Complete `EFX₀` Existence and Common-Worst Three-Type Lifting

Using `typedPerturb` and `exists_typeCount_efx0_of_exhausted_fav` from
`TruthMines.AdditiveEFX.GoodTypes`, this module gives a loop-free closed-form formalization of
complete strong `EFX₀` existence for arbitrary numbers of agents and arbitrary inventories of two
types of goods (Gorantla, Marwaha, and Velusamy, *SODA 2023*, `arXiv:2202.05186`), together with the
general-`n` three-type lifting theorem whenever one of the three good types is universally
least-valued across all agents:

- `exists_typeCount_efx0_two_types` and `exists_complete_efx0_two_types`: unconditional complete
  `EFX₀` existence for every finite nonempty agent set `ι` and every two-type nonnegative integer
  valuation profile across all multiplicity pairs `(m₀, m₁) ∈ ℕ²`.
- `exists_typeCount_efx0_three_types_of_common_worst`: unconditional complete `EFX₀` existence for
  every finite nonempty agent set `ι`, arbitrary three-type inventories `(m₀, m₁, m₂) ∈ ℕ³`, and
  any nonnegative three-type profile admitting one universally least-valued good type.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Classical

namespace TruthMines.AdditiveEFX

section TwoGoodTypes

private theorem typeVal_fin2 (u : Fin 2 → ℤ) (c : Fin 2 → ℕ) :
    typeVal u c = (c 0 : ℤ) * u 0 + (c 1 : ℤ) * u 1 := by
  unfold typeVal
  rw [Fin.sum_univ_two]

/-- Equitable distribution of `k` identical items across a nonempty agent subset `U : Finset ι`:
`k % |U|` agents in `U` receive `k / |U| + 1` copies, the remaining agents in `U` receive
`k / |U|` copies, and agents outside `U` receive `0`. -/
private theorem exists_equitable_subset_counts {ι : Type*} [DecidableEq ι]
    {U : Finset ι} (hU : U.Nonempty) (k : ℕ) :
    ∃ c : ι → ℕ,
      (∑ i ∈ U, c i = k) ∧
      (∀ i ∉ U, c i = 0) ∧
      (∀ i ∈ U, k / U.card ≤ c i ∧ c i ≤ k / U.card + 1) ∧
      (∀ i ∈ U, c i ≤ (k + U.card - 1) / U.card) := by
  have hd : 0 < U.card := Finset.card_pos.mpr hU
  let q : ℕ := k / U.card
  let r : ℕ := k % U.card
  have hr_lt : r < U.card := Nat.mod_lt k hd
  rcases Finset.exists_subset_card_eq (le_of_lt hr_lt) with ⟨Uplus, hUp_sub, hUp_card⟩
  let c : ι → ℕ := fun i =>
    if i ∈ U then q + (if i ∈ Uplus then 1 else 0) else 0
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · have hsum_on : ∑ i ∈ U, c i = ∑ i ∈ U, (q + if i ∈ Uplus then 1 else 0) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      simp [c, hi]
    rw [hsum_on, Finset.sum_add_distrib, Finset.sum_const]
    have hnsmul : U.card • q = U.card * q := rfl
    rw [hnsmul]
    have hfilt : (∑ i ∈ U, if i ∈ Uplus then (1 : ℕ) else 0) = r := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hUp_sub, hUp_card]
    rw [hfilt]
    have hdiv := Nat.div_add_mod k U.card
    dsimp [q, r]
    omega
  · intro i hi
    simp [c, hi]
  · intro i hi
    by_cases hp : i ∈ Uplus <;> simp [c, hi, hp] <;> dsimp [q] <;> omega
  · intro i hi
    by_cases hr0 : r = 0
    · have hUp_emp : Uplus = ∅ := Finset.card_eq_zero.mp (hUp_card.trans hr0)
      have hnp : i ∉ Uplus := by simp [hUp_emp]
      have hci : c i = q := by simp [c, hi, hnp]
      rw [hci]
      have hk_eq : k = U.card * q := by
        have hdiv := Nat.div_add_mod k U.card
        dsimp [q, r] at hr0 ⊢
        omega
      have hceil : (k + U.card - 1) / U.card = q := by
        have h1 : k + U.card - 1 = (U.card - 1) + q * U.card := by
          rw [mul_comm U.card q] at hk_eq
          omega
        rw [h1, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (by omega), zero_add]
      omega
    · have hceil : q + 1 ≤ (k + U.card - 1) / U.card := by
        have hk_ge : U.card * q + 1 ≤ k := by
          have hdiv := Nat.div_add_mod k U.card
          dsimp [q, r] at hr0 ⊢
          omega
        have hnum : (q + 1) * U.card ≤ k + U.card - 1 := by
          have : (q + 1) * U.card = U.card * q + U.card := by ring
          omega
        calc q + 1 = ((q + 1) * U.card) / U.card := (Nat.mul_div_cancel (q + 1) hd).symm
          _ ≤ (k + U.card - 1) / U.card := Nat.div_le_div_right hnum
      by_cases hp : i ∈ Uplus <;> simp [c, hi, hp] <;> omega

/-- Cross-multiplied ratio maximizer on any nonempty `U : Finset ι` under strictly positive
denominators `0 < w i 1`. -/
private theorem exists_max_cross_ratio {ι : Type*} [DecidableEq ι]
    {w : ι → Fin 2 → ℤ} (hpos : IsPosTypeProfile w)
    {U : Finset ι} (hU : U.Nonempty) :
    ∃ s ∈ U, ∀ j ∈ U, w j 0 * w s 1 ≤ w s 0 * w j 1 := by
  induction U using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hU)
  | @insert a U ha ih =>
    by_cases hU_ne : U.Nonempty
    · rcases ih hU_ne with ⟨s, hsU, hs_max⟩
      by_cases hcmp : w a 0 * w s 1 ≤ w s 0 * w a 1
      · refine ⟨s, Finset.mem_insert_of_mem hsU, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjU
        · exact hcmp
        · exact hs_max j hjU
      · push Not at hcmp
        refine ⟨a, Finset.mem_insert_self a U, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hjU
        · exact le_refl _
        · have hjs := hs_max j hjU
          have hws1 : 0 < w s 1 := hpos s 1
          have hwa1 : 0 < w a 1 := hpos a 1
          have hwj1 : 0 < w j 1 := hpos j 1
          have hmul1 : (w j 0 * w s 1) * w a 1 ≤ (w s 0 * w j 1) * w a 1 :=
            mul_le_mul_of_nonneg_right hjs (le_of_lt hwa1)
          have hmul2 : (w s 0 * w a 1) * w j 1 ≤ (w a 0 * w s 1) * w j 1 :=
            mul_le_mul_of_nonneg_right (le_of_lt hcmp) (le_of_lt hwj1)
          have hcomb : (w j 0 * w a 1) * w s 1 ≤ (w a 0 * w j 1) * w s 1 := by linarith
          exact le_of_mul_le_mul_right hcomb hws1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hU_ne]
      exact ⟨a, Finset.mem_singleton_self a, fun j hj => by
        rw [Finset.mem_singleton.mp hj]⟩

/-- By induction on `u ≤ Fintype.card ι`, select a top-`u` ratio subset `S : Finset ι`. -/
private theorem exists_top_ratio_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → Fin 2 → ℤ} (hpos : IsPosTypeProfile w)
    {u : ℕ} (hu : u ≤ Fintype.card ι) :
    ∃ S : Finset ι, S.card = u ∧ ∀ s ∈ S, ∀ j ∉ S, w j 0 * w s 1 ≤ w s 0 * w j 1 := by
  induction u with
  | zero =>
    exact ⟨∅, rfl, fun _ hs => False.elim (Finset.notMem_empty _ hs)⟩
  | succ u ih =>
    rcases ih (by omega) with ⟨S₀, hcard₀, hsep₀⟩
    have hcompl_card : 0 < (Finset.univ \ S₀).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₀), Finset.card_univ, hcard₀]
      omega
    rcases exists_max_cross_ratio hpos (Finset.card_pos.mp hcompl_card) with ⟨s, hs_mem, hs_max⟩
    have hs_not : s ∉ S₀ := (Finset.mem_sdiff.mp hs_mem).2
    refine ⟨insert s S₀, Finset.card_insert_of_notMem hs_not ▸ congrArg Nat.succ hcard₀, ?_⟩
    intro x hx j hj
    have hj_not₀ : j ∉ S₀ := fun hm => hj (Finset.mem_insert_of_mem hm)
    rcases Finset.mem_insert.mp hx with rfl | hx₀
    · exact hs_max j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj_not₀⟩)
    · exact hsep₀ x hx₀ j hj_not₀

/-- Closed-form base solver for two good types when `m 0 < |{i : ι | w i 1 < w i 0}|`. -/
private theorem exists_typeCount_efx0_two_types_exhausted0
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {w : ι → Fin 2 → ℤ} (hpos : IsPosTypeProfile w)
    {m : Fin 2 → ℕ}
    (hm0 : m 0 < (Finset.univ.filter (fun i : ι => w i 1 < w i 0)).card) :
    ∃ x : ι → Fin 2 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  let N0 : Finset ι := Finset.univ.filter (fun i : ι => w i 1 < w i 0)
  have hN0_le : N0.card ≤ Fintype.card ι := Finset.card_le_univ N0
  by_cases hm0_zero : m 0 = 0
  · -- Only type `1` goods exist: distribute `m 1` equitably across `Finset.univ`!
    have huniv_ne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
    rcases exists_equitable_subset_counts huniv_ne (m 1) with ⟨c, hcsum, _, hcbds, _⟩
    let x : ι → Fin 2 → ℕ := fun i k => if k = 0 then 0 else c i
    refine ⟨x, ?_, ?_⟩
    · intro k
      fin_cases k
      · simp [x, hm0_zero]
      · simpa [x] using hcsum
    · intro i j k hxk
      fin_cases k
      · simp [x] at hxk
      · rw [typeVal_fin2, typeVal_fin2]
        have hxi := (hcbds i (Finset.mem_univ i)).1
        have hxj := (hcbds j (Finset.mem_univ j)).2
        have hle_cnt : (c j : ℤ) - 1 ≤ (c i : ℤ) := by omega
        have hw1 : 0 ≤ w i 1 := le_of_lt (hpos i 1)
        have hmul := mul_le_mul_of_nonneg_right hle_cnt hw1
        dsimp [x]
        linarith
  · -- `1 ≤ m 0 < N0.card ≤ |ι|`
    have hm0_pos : 1 ≤ m 0 := by omega
    have hm0_lt_n : m 0 < Fintype.card ι := lt_of_lt_of_le hm0 hN0_le
    rcases exists_top_ratio_subset hpos (le_of_lt hm0_lt_n) with ⟨S, hScard, hS_sep⟩
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    let T : Finset ι := Finset.univ \ S
    have hT_card : T.card = Fintype.card ι - m 0 := by
      dsimp [T]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hScard]
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by rw [hT_card]; omega)
    -- Every `s ∈ S` prefers type `0` strictly over type `1` (`w s 1 < w s 0`).
    have hS_pref0 : ∀ s ∈ S, w s 1 < w s 0 := by
      have hnot_sub : ¬ N0 ⊆ S := by
        intro hsub
        have hle := Finset.card_le_card hsub
        dsimp [N0] at hle
        omega
      rcases Finset.not_subset.mp hnot_sub with ⟨i₀, hi₀N0, hi₀_notS⟩
      have hi₀_lt : w i₀ 1 < w i₀ 0 := (Finset.mem_filter.mp hi₀N0).2
      intro s hs
      have hrat := hS_sep s hs i₀ hi₀_notS
      have hws0 : 0 < w s 0 := hpos s 0
      have hwi0 : 0 < w i₀ 0 := hpos i₀ 0
      nlinarith
    -- Threshold `qStar = min_{s ∈ S} (w s 0 / w s 1).toNat ≥ 1`
    let qOf : ι → ℕ := fun s => (w s 0 / w s 1).toNat
    let qStar : ℕ := S.inf' hS_ne qOf
    have hq_le_ratio : ∀ s ∈ S, (qStar : ℤ) * w s 1 ≤ w s 0 := by
      intro s hs
      have hle_nat : qStar ≤ qOf s := Finset.inf'_le qOf hs
      have hdiv_nonneg : 0 ≤ w s 0 / w s 1 :=
        Int.ediv_nonneg (le_of_lt (hpos s 0)) (le_of_lt (hpos s 1))
      have hqOf_cast : ((qOf s : ℕ) : ℤ) = w s 0 / w s 1 :=
        Int.toNat_of_nonneg hdiv_nonneg
      have hle_int : (qStar : ℤ) ≤ w s 0 / w s 1 := by
        rw [← hqOf_cast]
        exact_mod_cast hle_nat
      calc (qStar : ℤ) * w s 1
          ≤ (w s 0 / w s 1) * w s 1 :=
            mul_le_mul_of_nonneg_right hle_int (le_of_lt (hpos s 1))
        _ ≤ w s 0 := Int.ediv_mul_le (w s 0) (ne_of_gt (hpos s 1))
    rcases Finset.exists_mem_eq_inf' hS_ne qOf with ⟨sStar, hsStar_mem, hsStar_eq⟩
    have hqStar_gt : w sStar 0 < ((qStar : ℤ) + 1) * w sStar 1 := by
      have hdiv_nonneg : 0 ≤ w sStar 0 / w sStar 1 :=
        Int.ediv_nonneg (le_of_lt (hpos sStar 0)) (le_of_lt (hpos sStar 1))
      have hcast : (qStar : ℤ) = w sStar 0 / w sStar 1 := by
        change ((S.inf' hS_ne qOf : ℕ) : ℤ) = _
        rw [hsStar_eq]
        exact Int.toNat_of_nonneg hdiv_nonneg
      rw [hcast]
      have hmod := Int.emod_add_mul_ediv (w sStar 0) (w sStar 1)
      have hmod_lt : w sStar 0 % w sStar 1 < w sStar 1 :=
        Int.emod_lt_of_pos (w sStar 0) (hpos sStar 1)
      linarith
    have hT_noenvy_q1 : ∀ j ∈ T, w j 0 < ((qStar : ℤ) + 1) * w j 1 := by
      intro j hjT
      have hj_notS : j ∉ S := (Finset.mem_sdiff.mp hjT).2
      have hrat : w j 0 * w sStar 1 ≤ w sStar 0 * w j 1 :=
        hS_sep sStar hsStar_mem j hj_notS
      have hws1 : 0 < w sStar 1 := hpos sStar 1
      have hwj1 : 0 < w j 1 := hpos j 1
      have hstrict : w sStar 0 * w j 1 < (((qStar : ℤ) + 1) * w sStar 1) * w j 1 :=
        mul_lt_mul_of_pos_right hqStar_gt hwj1
      have hcomb : (w j 0 * w sStar 1) < (((qStar : ℤ) + 1) * w j 1) * w sStar 1 := by
        linarith
      exact lt_of_mul_lt_mul_right hcomb (le_of_lt hws1)
    by_cases hcaseA : m 1 ≤ (qStar + 1) * T.card
    · -- Case A: `S` holds `(1, 0)` and `T` divides `m 1` equitably (`≤ qStar + 1` copies each)!
      rcases exists_equitable_subset_counts hT_ne (m 1) with
        ⟨cT, hcT_sum, hcT_out, hcT_bds, hcT_ceil⟩
      have hcT_le_q1 : ∀ j ∈ T, cT j ≤ qStar + 1 := by
        intro j hjT
        refine le_trans (hcT_ceil j hjT) ?_
        have hd : 0 < T.card := Finset.card_pos.mpr hT_ne
        have hnum : m 1 + T.card - 1 ≤ (qStar + 1) * T.card + (T.card - 1) := by omega
        calc (m 1 + T.card - 1) / T.card
            ≤ ((qStar + 1) * T.card + (T.card - 1)) / T.card := Nat.div_le_div_right hnum
          _ = (T.card - 1) / T.card + (qStar + 1) := by
              rw [add_comm ((qStar + 1) * T.card), Nat.add_mul_div_right _ _ hd]
          _ = qStar + 1 := by
              rw [Nat.div_eq_of_lt (by omega), zero_add]
      let x : ι → Fin 2 → ℕ := fun i k =>
        if k = 0 then (if i ∈ S then 1 else 0) else cT i
      refine ⟨x, ?_, ?_⟩
      · intro k
        fin_cases k
        · dsimp [x]
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hScard]
        · dsimp [x]
          rw [← Finset.sum_subset (Finset.subset_univ T)
            (fun i _ hi => hcT_out i hi), hcT_sum]
      · intro i j k hxk
        rw [typeVal_fin2, typeVal_fin2]
        by_cases hjS : j ∈ S
        · have hj_notT : j ∉ T := fun hm => (Finset.mem_sdiff.mp hm).2 hjS
          have hcj0 : cT j = 0 := hcT_out j hj_notT
          fin_cases k
          · -- `j ∈ S` only has `(1, 0)`; removing type `0` leaves `0`!
            have h0 : 0 ≤ (x i 0 : ℤ) * w i 0 + (x i 1 : ℤ) * w i 1 :=
              add_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i 0)))
                (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos i 1)))
            dsimp [x] at h0 ⊢
            simp only [hjS, hcj0, ↓reduceIte]
            push_cast at h0 ⊢
            linarith
          · dsimp [x] at hxk
            simp [hcj0] at hxk
        · have hjT : j ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩
          fin_cases k
          · dsimp [x] at hxk
            simp [hjS] at hxk
          · by_cases hiS : i ∈ S
            · have hi_notT : i ∉ T := fun hm => (Finset.mem_sdiff.mp hm).2 hiS
              have hci0 : cT i = 0 := hcT_out i hi_notT
              have hcj_le : (cT j : ℤ) - 1 ≤ (qStar : ℤ) := by
                have := hcT_le_q1 j hjT
                omega
              have hmul : ((cT j : ℤ) - 1) * w i 1 ≤ (qStar : ℤ) * w i 1 :=
                mul_le_mul_of_nonneg_right hcj_le (le_of_lt (hpos i 1))
              rw [sub_mul, one_mul] at hmul
              have hqi := hq_le_ratio i hiS
              dsimp [x]
              simp only [hjS, hiS, hci0, ↓reduceIte]
              push_cast
              linarith
            · have hiT : i ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩
              have h1 := (hcT_bds i hiT).1
              have h2 := (hcT_bds j hjT).2
              have hle_cnt : (cT j : ℤ) - 1 ≤ (cT i : ℤ) := by omega
              have hmul := mul_le_mul_of_nonneg_right hle_cnt (le_of_lt (hpos i 1))
              dsimp [x]
              simp only [hjS, hiS, ↓reduceIte]
              linarith
    · -- Case B: `(qStar + 1) * T.card < m 1` (Step 4 alternating water-filling: `S` first, then `T`!)
      push Not at hcaseA
      let remTotal : ℕ := m 1 - (qStar + 1) * T.card
      let n : ℕ := Fintype.card ι
      have hn_pos : 0 < n := Fintype.card_pos
      let rAll : ℕ := remTotal / n
      let rem : ℕ := remTotal % n
      have hrem_lt : rem < n := Nat.mod_lt remTotal hn_pos
      have hST_sum : S.card + T.card = n := by
        rw [hT_card, hScard]
        dsimp [n]
        omega
      -- Choose `extra : ι → ℕ` taking values in `{0, 1}` with `∑ i, extra i = rem`,
      -- prioritizing `S` before `T` (`rem ≤ S.card → extra|_T = 0`; `S.card < rem → extra|_S = 1`).
      have hex_extra : ∃ extra : ι → ℕ,
          (∑ i : ι, extra i = rem) ∧
          (∀ i : ι, extra i ≤ 1) ∧
          (rem ≤ S.card → ∀ j ∈ T, extra j = 0) ∧
          (S.card < rem → ∀ s ∈ S, extra s = 1) := by
        by_cases hremS : rem ≤ S.card
        · rcases Finset.exists_subset_card_eq hremS with ⟨Sp, hSp_sub, hSp_card⟩
          refine ⟨fun i => if i ∈ Sp then 1 else 0, ?_, ?_, ?_, ?_⟩
          · simp [hSp_card]
          · intro i; by_cases h : i ∈ Sp <;> simp [h]
          · intro _ j hjT
            have hnot : j ∉ Sp := fun hm => (Finset.mem_sdiff.mp hjT).2 (hSp_sub hm)
            simp [hnot]
          · intro hgt; omega
        · push Not at hremS
          have hremT : rem - S.card ≤ T.card := by omega
          rcases Finset.exists_subset_card_eq hremT with ⟨Tp, hTp_sub, hTp_card⟩
          refine ⟨fun i => if i ∈ S ∨ i ∈ Tp then 1 else 0, ?_, ?_, ?_, ?_⟩
          · have hdisj : Disjoint S Tp :=
              Disjoint.mono_right hTp_sub disjoint_sdiff_self_right
            have hunion_card : (S ∪ Tp).card = rem := by
              rw [Finset.card_union_of_disjoint hdisj, hTp_card]
              omega
            have hsum_eq : (∑ i : ι, if i ∈ S ∨ i ∈ Tp then (1 : ℕ) else 0) = (S ∪ Tp).card := by
              rw [← Finset.card_filter]
              congr 1
              ext i
              simp
            rw [hsum_eq, hunion_card]
          · intro i; by_cases h : i ∈ S ∨ i ∈ Tp <;> simp [h]
          · intro hle; omega
          · intro _ s hs; simp [hs]
      rcases hex_extra with ⟨extra, hextra_sum, hextra_le1, hextra_T0, hextra_S1⟩
      let x : ι → Fin 2 → ℕ := fun i k =>
        if k = 0 then
          (if i ∈ S then 1 else 0)
        else
          (if i ∈ S then rAll + extra i else qStar + 1 + rAll + extra i)
      refine ⟨x, ?_, ?_⟩
      · intro k
        fin_cases k
        · dsimp [x]
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hScard]
        · dsimp [x]
          have hsplit : (∑ i : ι, if i ∈ S then rAll + extra i else qStar + 1 + rAll + extra i) =
              (∑ i : ι, ((if i ∈ S then 0 else qStar + 1) + rAll + extra i)) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            by_cases hi : i ∈ S <;> simp [hi, add_assoc]
          rw [hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib, hextra_sum]
          have hsum_T : (∑ i : ι, if i ∈ S then 0 else qStar + 1) = (qStar + 1) * T.card := by
            have h1 : (∑ i : ι, if i ∈ S then 0 else qStar + 1) =
                ∑ i ∈ T, (qStar + 1) := by
              rw [← Finset.sum_filter_not_add_sum_filter (s := Finset.univ) (p := (· ∈ S))
                (f := fun i => if i ∈ S then 0 else qStar + 1)]
              have hA : (Finset.univ.filter (fun i => i ∉ S)) = T := by
                ext i; simp [T]
              rw [hA]
              have hZ : ∑ i ∈ Finset.univ.filter (· ∈ S),
                  (if i ∈ S then 0 else qStar + 1) = 0 :=
                Finset.sum_eq_zero (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
              have hNZ : ∑ i ∈ T, (if i ∈ S then 0 else qStar + 1) = ∑ i ∈ T, (qStar + 1) :=
                Finset.sum_congr rfl (fun i hi => by simp [(Finset.mem_sdiff.mp hi).2])
              rw [hZ, hNZ, add_zero]
            rw [h1, Finset.sum_const]
            have hns : T.card • (qStar + 1) = T.card * (qStar + 1) := rfl
            rw [hns, mul_comm]
          have hsum_r : (∑ _i : ι, rAll) = n * rAll := by
            simp [n]
          rw [hsum_T, hsum_r]
          have hdiv := Nat.div_add_mod remTotal n
          dsimp [rAll, rem, remTotal] at hdiv ⊢
          omega
      · intro i j k hxk
        rw [typeVal_fin2, typeVal_fin2]
        have hex_i : extra i ≤ 1 := hextra_le1 i
        have hex_j : extra j ≤ 1 := hextra_le1 j
        have hwi0 : 0 < w i 0 := hpos i 0
        have hwi1 : 0 < w i 1 := hpos i 1
        by_cases hjS : j ∈ S
        · by_cases hiS : i ∈ S
          · -- `i ∈ S` and `j ∈ S`
            have hipref : w i 1 < w i 0 := hS_pref0 i hiS
            fin_cases k
            · dsimp [x]
              simp only [hiS, hjS, ↓reduceIte]
              have hcnt : ((rAll + extra j : ℕ) : ℤ) ≤ ((rAll + extra i : ℕ) : ℤ) + 1 := by omega
              have hm := mul_le_mul_of_nonneg_right hcnt (le_of_lt hwi1)
              push_cast at hm ⊢
              linarith
            · dsimp [x]
              simp only [hiS, hjS, ↓reduceIte]
              have hcnt : ((rAll + extra j : ℕ) : ℤ) - 1 ≤ ((rAll + extra i : ℕ) : ℤ) := by omega
              have hm := mul_le_mul_of_nonneg_right hcnt (le_of_lt hwi1)
              push_cast at hm ⊢
              linarith
          · -- `i ∈ T` and `j ∈ S`
            have hiT : i ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩
            have hi_noenv : w i 0 < ((qStar : ℤ) + 1) * w i 1 := hT_noenvy_q1 i hiT
            fin_cases k
            · dsimp [x]
              simp only [hiS, hjS, ↓reduceIte]
              have hcnt : ((rAll + extra j : ℕ) : ℤ) ≤
                  ((qStar + 1 + rAll + extra i : ℕ) : ℤ) := by omega
              have hm := mul_le_mul_of_nonneg_right hcnt (le_of_lt hwi1)
              push_cast at hm ⊢
              linarith
            · dsimp [x] at hxk ⊢
              simp only [hiS, hjS, ↓reduceIte] at hxk ⊢
              have hcnt : ((rAll + extra j : ℕ) : ℤ) - 1 ≤ ((rAll + extra i : ℕ) : ℤ) := by omega
              have hm := mul_le_mul_of_nonneg_right hcnt (le_of_lt hwi1)
              push_cast at hm ⊢
              linarith
        · have hjT : j ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjS⟩
          fin_cases k
          · dsimp [x] at hxk
            simp [hjS] at hxk
          · by_cases hiS : i ∈ S
            · -- `i ∈ S` and `j ∈ T`
              have hqi : (qStar : ℤ) * w i 1 ≤ w i 0 := hq_le_ratio i hiS
              by_cases hremS : rem ≤ S.card
              · have hxj_ex0 : extra j = 0 := hextra_T0 hremS j hjT
                dsimp [x]
                simp only [hiS, hjS, hxj_ex0, ↓reduceIte]
                have hcnt : ((rAll : ℕ) : ℤ) ≤ ((rAll + extra i : ℕ) : ℤ) := by omega
                have hm := mul_le_mul_of_nonneg_right hcnt (le_of_lt hwi1)
                push_cast at hm ⊢
                linarith
              · push Not at hremS
                have hxi_ex1 : extra i = 1 := hextra_S1 hremS i hiS
                dsimp [x]
                simp only [hiS, hjS, hxi_ex1, ↓reduceIte]
                have hcnt : ((rAll + extra j : ℕ) : ℤ) ≤ ((rAll + 1 : ℕ) : ℤ) := by omega
                have hm := mul_le_mul_of_nonneg_right hcnt (le_of_lt hwi1)
                push_cast at hm ⊢
                linarith
            · -- `i ∈ T` and `j ∈ T`
              dsimp [x]
              simp only [hiS, hjS, ↓reduceIte]
              have hcnt : ((qStar + 1 + rAll + extra j : ℕ) : ℤ) - 1 ≤
                  ((qStar + 1 + rAll + extra i : ℕ) : ℤ) := by omega
              have hm := mul_le_mul_of_nonneg_right hcnt (le_of_lt hwi1)
              push_cast at hm ⊢
              linarith

/-- **Unconditional Complete `EFX₀` Existence for Two Good Types (Multiplicity Form)**:
For every finite nonempty agent set `ι`, every nonnegative two-type valuation matrix
`w : ι → Fin 2 → ℤ`, and every multiplicity pair `m : Fin 2 → ℕ`, there exists a complete
type-count allocation `x : ι → Fin 2 → ℕ` satisfying `IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x`
(Gorantla, Marwaha, and Velusamy, *SODA 2023*, `arXiv:2202.05186`). -/
theorem exists_typeCount_efx0_two_types {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {w : ι → Fin 2 → ℤ} (hw : IsNonnegTypeProfile w) (m : Fin 2 → ℕ) :
    ∃ x : ι → Fin 2 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  let wp : ι → Fin 2 → ℤ := typedPerturb w (∑ k : Fin 2, m k)
  have hpos : IsPosTypeProfile wp := isPosTypeProfile_typedPerturb hw _
  have hstrict : IsStrictTypeOrder wp := isStrictTypeOrder_typedPerturb w _
  have hwp_nn : IsNonnegTypeProfile wp := fun i k => le_of_lt (hpos i k)
  let f : ι → Fin 2 := fun i => if wp i 1 < wp i 0 then 0 else 1
  have hfav : ∀ i : ι, ∀ k : Fin 2, wp i k ≤ wp i (f i) := by
    intro i k
    dsimp [f]
    by_cases hlt : wp i 1 < wp i 0
    · simp only [hlt, ↓reduceIte]
      fin_cases k
      · exact le_refl _
      · exact le_of_lt hlt
    · simp only [hlt, ↓reduceIte]
      fin_cases k
      · exact le_of_not_gt hlt
      · exact le_refl _
  suffices h : ∃ x : ι → Fin 2 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 wp x by
    rcases h with ⟨x, hxalloc, hxefx⟩
    exact ⟨x, hxalloc, isTypeCountEFX0_of_typedPerturb w hxalloc hxefx⟩
  refine exists_typeCount_efx0_of_exhausted_fav hwp_nn f hfav ?_ m
  intro m₀ ⟨a, ha⟩
  fin_cases a
  · refine exists_typeCount_efx0_two_types_exhausted0 hpos ?_
    have hfilt : Finset.univ.filter (fun i : ι => f i = 0) =
        Finset.univ.filter (fun i : ι => wp i 1 < wp i 0) := by
      ext i
      simp [f]
    simpa [hfilt] using ha
  · -- Swap type `0` and type `1` via `Equiv.swap 0 1`!
    let σ₂ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    let wSwap : ι → Fin 2 → ℤ := fun i k => wp i (σ₂ k)
    have hpos_swap : IsPosTypeProfile wSwap := fun i k => hpos i (σ₂ k)
    have hfilt1 : (Finset.univ.filter (fun i : ι => f i = 1)).card =
        (Finset.univ.filter (fun i : ι => wSwap i 1 < wSwap i 0)).card := by
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, wSwap, σ₂]
      have hne01 : wp i 0 ≠ wp i 1 := hstrict i (by decide : (0 : Fin 2) ≠ 1)
      have h0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := Equiv.swap_apply_left 0 1
      have h1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := Equiv.swap_apply_right 0 1
      rw [h0, h1]
      by_cases hlt : wp i 1 < wp i 0
      · simp only [hlt, ↓reduceIte]
        exact ⟨fun h => absurd h (by decide), fun h => False.elim (lt_asymm hlt h)⟩
      · simp only [hlt, ↓reduceIte, true_iff]
        exact lt_of_le_of_ne (le_of_not_gt hlt) hne01
    have ha_swap : m₀ 1 < (Finset.univ.filter (fun i : ι => wSwap i 1 < wSwap i 0)).card := by
      simpa [hfilt1] using ha
    rcases exists_typeCount_efx0_two_types_exhausted0 hpos_swap (m := fun k => m₀ (σ₂ k)) ha_swap
      with ⟨y, hyalloc, hyefx⟩
    refine ⟨fun i k => y i (σ₂ k), ?_, ?_⟩
    · intro k
      have h := hyalloc (σ₂ k)
      simpa [σ₂] using h
    · intro i j k hxk
      have h := hyefx i j (σ₂ k) hxk
      have hv_eq : ∀ l : ι, typeVal (wSwap i) (y l) = typeVal (wp i) (fun r => y l (σ₂ r)) := by
        intro l
        rw [typeVal_fin2, typeVal_fin2]
        have h0 : σ₂ 0 = 1 := Equiv.swap_apply_left 0 1
        have h1 : σ₂ 1 = 0 := Equiv.swap_apply_right 0 1
        dsimp [wSwap]
        rw [h0, h1]
        ring
      rw [hv_eq j, hv_eq i] at h
      have hwk : wSwap i (σ₂ k) = wp i k := by simp [wSwap, σ₂]
      rw [hwk] at h
      exact h

/-- **Unconditional Complete `EFX₀` Existence for Two Good Types (Bundle Form)**:
For every finite nonempty agent set `ι`, finite item set `G`, type map `τ : G → Fin 2`, and
nonnegative two-type valuation matrix `w : ι → Fin 2 → ℤ`, there exists a complete bundle allocation
`X : ι → Finset G` satisfying `IsCompleteAllocation X ∧ IsEFX0 (fun i g => w i (τ g)) X`. -/
theorem exists_complete_efx0_two_types {ι G : Type*} [Fintype ι] [Nonempty ι] [Fintype G]
    [DecidableEq ι] [DecidableEq G]
    (τ : G → Fin 2) {w : ι → Fin 2 → ℤ} (hw : IsNonnegTypeProfile w) :
    ∃ X : ι → Finset G, IsCompleteAllocation X ∧ IsEFX0 (fun i g => w i (τ g)) X :=
  (exists_complete_efx0_typed_iff τ w).mpr (exists_typeCount_efx0_two_types hw (typeInventory τ))

/-- **General-`n` Three-Type Complete `EFX₀` Existence Under a Universally Least-Valued Type**:
Whenever one of three good types `c : Fin 3` is universally at most the other two types across all
agents (`∀ i k, w i c ≤ w i k`), a complete three-type `EFX₀` allocation exists for every finite
nonempty agent set `ι` and every multiplicity vector `m : Fin 3 → ℕ`. -/
theorem exists_typeCount_efx0_three_types_of_common_worst
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {w : ι → Fin 3 → ℤ} (hw : IsNonnegTypeProfile w)
    (c : Fin 3) (hmin : ∀ i : ι, ∀ k : Fin 3, w i c ≤ w i k)
    (m : Fin 3 → ℕ) :
    ∃ x : ι → Fin 3 → ℕ, IsTypeCountAlloc m x ∧ IsTypeCountEFX0 w x := by
  let e : Fin 3 ≃ Fin 3 := Equiv.swap c 2
  let w2 : ι → Fin 2 → ℤ := fun i k => w i (e ⟨k.val, by omega⟩)
  have hw2 : IsNonnegTypeProfile w2 := fun i k => hw i _
  let m2 : Fin 2 → ℕ := fun k => m (e ⟨k.val, by omega⟩)
  rcases exists_typeCount_efx0_two_types hw2 m2 with ⟨y2, hy2_alloc, hy2_efx⟩
  let m₀ : Fin 3 → ℕ := fun k => if k = c then 0 else m k
  let x₀ : ι → Fin 3 → ℕ := fun i k =>
    if hlt : (e k).val < 2 then y2 i ⟨(e k).val, hlt⟩ else 0
  have he_c : e c = 2 := Equiv.swap_apply_left c 2
  have he_lt2_iff : ∀ k : Fin 3, (e k).val < 2 ↔ k ≠ c := by
    intro k
    constructor
    · intro hlt hkc
      subst hkc
      rw [he_c] at hlt
      omega
    · intro hne
      have hne2 : e k ≠ 2 := by
        intro hEq
        apply hne
        exact e.injective (hEq.trans he_c.symm)
      have hlt3 : (e k).val < 3 := (e k).isLt
      have hval_ne : (e k).val ≠ 2 := fun hv => hne2 (Fin.ext hv)
      omega
  have halloc₀ : IsTypeCountAlloc m₀ x₀ := by
    intro k
    by_cases hkc : k = c
    · subst hkc
      have hnot : ¬ (e k).val < 2 := by rw [he_c]; omega
      simp [m₀, x₀, hnot]
    · have hlt : (e k).val < 2 := (he_lt2_iff k).mpr hkc
      have hy := hy2_alloc ⟨(e k).val, hlt⟩
      have he_inv : e ⟨(e k).val, by omega⟩ = k := by
        have hfin : (⟨(e k).val, by omega⟩ : Fin 3) = e k := Fin.ext rfl
        rw [hfin]
        exact Equiv.swap_apply_self c 2 k
      dsimp [m2] at hy
      rw [he_inv] at hy
      simpa [m₀, x₀, hkc, hlt] using hy
  have hx₀_val : ∀ (i l : ι), typeVal (w i) (x₀ l) = typeVal (w2 i) (y2 l) := by
    intro i l
    unfold typeVal
    rw [← Equiv.sum_comp e.symm]
    have h3 : ∑ r : Fin 3, (x₀ l (e.symm r) : ℤ) * w i (e.symm r) =
        (y2 l 0 : ℤ) * w2 i 0 + (y2 l 1 : ℤ) * w2 i 1 := by
      rw [Fin.sum_univ_three]
      have hsymm : ∀ r : Fin 3, e (e.symm r) = r := e.apply_symm_apply
      have he_symm : ∀ r : Fin 3, e.symm r = e r := fun r =>
        e.injective (by rw [e.apply_symm_apply]; exact (Equiv.swap_apply_self c 2 r).symm)
      simp only [x₀, hsymm]
      simp [he_symm, w2]
    rw [h3, Fin.sum_univ_two]
  have hefx₀ : IsTypeCountEFX0 w x₀ := by
    intro i j k hxk
    by_cases hkc : k = c
    · subst hkc
      have hnot : ¬ (e k).val < 2 := by rw [he_c]; omega
      dsimp [x₀] at hxk
      simp [hnot] at hxk
    · have hlt : (e k).val < 2 := (he_lt2_iff k).mpr hkc
      have hyk : 1 ≤ y2 j ⟨(e k).val, hlt⟩ := by
        dsimp [x₀] at hxk
        simpa [hlt] using hxk
      have h := hy2_efx i j ⟨(e k).val, hlt⟩ hyk
      rw [hx₀_val i j, hx₀_val i i]
      have hwk : w2 i ⟨(e k).val, hlt⟩ = w i k := by
        dsimp [w2]
        have hfin : (⟨(e k).val, by omega⟩ : Fin 3) = e k := Fin.ext rfl
        change w i (e ⟨(e k).val, _⟩) = w i k
        rw [hfin]
        exact congrArg (w i) (Equiv.swap_apply_self c 2 k)
      rw [← hwk]
      exact h
  rcases exists_typeCount_efx0_add_min_type hw halloc₀ hefx₀ c
    (fun i k _ => hmin i k) (m c) with ⟨x, hxalloc, hxefx⟩
  refine ⟨x, ?_, hxefx⟩
  intro k
  have h := hxalloc k
  by_cases hkc : k = c <;> simpa [m₀, hkc] using h

end TwoGoodTypes

end TruthMines.AdditiveEFX
