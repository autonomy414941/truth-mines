module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic.FinCases
public import TruthMines.Results.TripleCoverings13Blocks.WeightProfile
public import TruthMines.Results.TripleCoverings13Blocks.UniformOverlapDag
public import TruthMines.Results.TripleCoverings13Blocks.FourOverlapDagLower

/-!
# Soundness of the Refutation DAG Checker for Seven-Light Six-Heavy Profiles

Connects `checkDag = true` on `uniformOverlapDag` and `fourOverlapDag` to the non-existence of
any `ValidSevenSixProfile L C` on `Fin 13`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.TripleCoverings13Blocks

open Finset

/-! ## Section 1: `Mask13` and `Finset (Fin 13)` Equivalence -/

def toFin13 (n : Nat) : Fin 13 :=
  ⟨n % 13, Nat.mod_lt n (by decide)⟩

lemma toFin13_val {n : Nat} (hn : n < 13) : (toFin13 n).val = n :=
  Nat.mod_eq_of_lt hn

lemma toFin13_coe (i : Fin 13) : toFin13 i.val = i := by
  ext; exact toFin13_val i.isLt

lemma toFin13_inj {a b : Nat} (ha : a < 13) (hb : b < 13) (h : toFin13 a = toFin13 b) :
    a = b := by
  have hv := congrArg Fin.val h
  rwa [toFin13_val ha, toFin13_val hb] at hv

def maskToFinset (m : Mask13) : Finset (Fin 13) :=
  univ.filter fun i : Fin 13 => m.getIdx i.val = true

def finsetToMask (s : Finset (Fin 13)) : Mask13 :=
  ⟨decide ((0 : Fin 13) ∈ s), decide ((1 : Fin 13) ∈ s), decide ((2 : Fin 13) ∈ s),
   decide ((3 : Fin 13) ∈ s), decide ((4 : Fin 13) ∈ s), decide ((5 : Fin 13) ∈ s),
   decide ((6 : Fin 13) ∈ s), decide ((7 : Fin 13) ∈ s), decide ((8 : Fin 13) ∈ s),
   decide ((9 : Fin 13) ∈ s), decide ((10 : Fin 13) ∈ s), decide ((11 : Fin 13) ∈ s),
   decide ((12 : Fin 13) ∈ s)⟩

lemma mem_maskToFinset (m : Mask13) (i : Fin 13) :
    i ∈ maskToFinset m ↔ m.getIdx i.val = true := by
  simp [maskToFinset]

lemma getIdx_finsetToMask (s : Finset (Fin 13)) (i : Fin 13) :
    (finsetToMask s).getIdx i.val = decide (i ∈ s) := by
  fin_cases i <;> rfl

lemma maskToFinset_finsetToMask (s : Finset (Fin 13)) :
    maskToFinset (finsetToMask s) = s := by
  ext i
  simp [mem_maskToFinset, getIdx_finsetToMask]

lemma mask13_ext {a b : Mask13} (h : ∀ i : Fin 13, a.getIdx i.val = b.getIdx i.val) :
    a = b := by
  cases a; cases b
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  have h4 := h 4; have h5 := h 5; have h6 := h 6; have h7 := h 7
  have h8 := h 8; have h9 := h 9; have h10 := h 10; have h11 := h 11
  have h12 := h 12
  dsimp [Mask13.getIdx] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  rfl

lemma finsetToMask_maskToFinset (m : Mask13) :
    finsetToMask (maskToFinset m) = m := by
  apply mask13_ext
  intro i
  rw [getIdx_finsetToMask]
  simp [mem_maskToFinset]

lemma maskToFinset_injective : Function.Injective maskToFinset := by
  intro a b h
  have := congrArg finsetToMask h
  rwa [finsetToMask_maskToFinset, finsetToMask_maskToFinset] at this

lemma bool_beq_true_iff (x y : Bool) : Bool.beq x y = true ↔ x = y := by
  cases x <;> cases y <;> decide

lemma Mask13.beq_iff (a b : Mask13) : Mask13.beq a b = true ↔ a = b := by
  cases a; cases b
  simp only [Mask13.beq, Bool.and_eq_true, bool_beq_true_iff, Mask13.mk.injEq]
  tauto

lemma listContainsMask_iff (m : Mask13) :
    ∀ (xs : List Mask13), listContainsMask m xs = true ↔ m ∈ xs
  | [] => by simp [listContainsMask]
  | x :: xs => by
    simp only [listContainsMask, Bool.or_eq_true, Mask13.beq_iff, List.mem_cons]
    rw [listContainsMask_iff m xs]

lemma allInMaskList_iff (ys : List Mask13) :
    ∀ (xs : List Mask13), allInMaskList ys xs = true ↔ ∀ x ∈ xs, x ∈ ys
  | [] => by simp [allInMaskList]
  | x :: xs => by
    simp only [allInMaskList, Bool.and_eq_true, listContainsMask_iff, List.mem_cons,
      forall_eq_or_imp]
    rw [allInMaskList_iff ys xs]

lemma pairwiseNeMasks_iff :
    ∀ (xs : List Mask13), pairwiseNeMasks xs = true ↔ xs.Nodup
  | [] => by simp [pairwiseNeMasks]
  | x :: xs => by
    simp only [pairwiseNeMasks, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons]
    rw [← Bool.not_eq_true, listContainsMask_iff, pairwiseNeMasks_iff xs]

lemma univ_fin13_eq :
    (univ : Finset (Fin 13)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by
  decide

lemma sum_fin13 (f : Fin 13 → ℕ) :
    (∑ i : Fin 13, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  rw [univ_fin13_eq]
  simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true]
  omega

lemma interCount_eq_card_inter (a b : Mask13) :
    Mask13.interCount a b = (maskToFinset a ∩ maskToFinset b).card := by
  have hflt : maskToFinset a ∩ maskToFinset b =
      univ.filter (fun i : Fin 13 => (a.getIdx i.val && b.getIdx i.val) = true) := by
    ext i
    simp [mem_maskToFinset, Bool.and_eq_true]
  rw [hflt, card_filter, sum_fin13]
  rfl

lemma interCount_self_eq_card (m : Mask13) :
    Mask13.interCount m m = (maskToFinset m).card := by
  rw [interCount_eq_card_inter, inter_self]

lemma meets3_of_nonempty {a b c : Mask13}
    (h : (maskToFinset a ∩ maskToFinset b ∩ maskToFinset c).Nonempty) :
    Mask13.meets3 a b c = true := by
  rcases h with ⟨i, hi⟩
  simp only [mem_inter, mem_maskToFinset] at hi
  rcases hi with ⟨⟨ha, hb⟩, hc⟩
  fin_cases i <;> simp_all [Mask13.meets3, Mask13.getIdx]

lemma pairMeetsComp_of_nonempty {a b c : Mask13}
    (h : (maskToFinset a ∩ maskToFinset b ∩ (univ \ maskToFinset c)).Nonempty) :
    Mask13.pairMeetsComp a b c = true := by
  rcases h with ⟨i, hi⟩
  simp only [mem_inter, mem_sdiff, mem_univ, true_and, mem_maskToFinset] at hi
  rcases hi with ⟨⟨ha, hb⟩, hc⟩
  fin_cases i <;> simp_all [Mask13.pairMeetsComp, Mask13.getIdx]

lemma allInter3_of_forall {c : Mask13} {rows : List Mask13}
    (h : ∀ r ∈ rows, (maskToFinset r ∩ maskToFinset c).card = 3) :
    allInter3 c rows = true := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [allInter3, Bool.and_eq_true, Nat.beq_eq, interCount_eq_card_inter]
    exact ⟨h r List.mem_cons_self, ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))⟩

lemma allWithOneMeets3_of_forall {x r1 : Mask13} {rows : List Mask13}
    (h : ∀ r2 ∈ rows, (maskToFinset x ∩ maskToFinset r1 ∩ maskToFinset r2).Nonempty) :
    allWithOneMeets3 x r1 rows = true := by
  induction rows with
  | nil => rfl
  | cons r2 rs ih =>
    simp only [allWithOneMeets3, Bool.and_eq_true]
    exact ⟨meets3_of_nonempty (h r2 List.mem_cons_self),
      ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))⟩

lemma allPairsMeet3_of_forall {x : Mask13} {rows : List Mask13}
    (h : ∀ r1 ∈ rows, ∀ r2 ∈ rows, (maskToFinset x ∩ maskToFinset r1 ∩ maskToFinset r2).Nonempty) :
    allPairsMeet3 x rows = true := by
  induction rows with
  | nil => rfl
  | cons r1 rs ih =>
    simp only [allPairsMeet3, Bool.and_eq_true]
    exact ⟨allWithOneMeets3_of_forall (fun r2 hr2 =>
        h r1 List.mem_cons_self r2 (List.mem_cons_of_mem _ hr2)),
      ih (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩

lemma allWithOneMeetsComp_of_forall {r1 c : Mask13} {rows : List Mask13}
    (h : ∀ r2 ∈ rows, (maskToFinset r1 ∩ maskToFinset r2 ∩ (univ \ maskToFinset c)).Nonempty) :
    allWithOneMeetsComp r1 c rows = true := by
  induction rows with
  | nil => rfl
  | cons r2 rs ih =>
    simp only [allWithOneMeetsComp, Bool.and_eq_true]
    exact ⟨pairMeetsComp_of_nonempty (h r2 List.mem_cons_self),
      ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))⟩

lemma allPairsMeetComp_of_forall {c : Mask13} {rows : List Mask13}
    (h : ∀ r1 ∈ rows, ∀ r2 ∈ rows,
      (maskToFinset r1 ∩ maskToFinset r2 ∩ (univ \ maskToFinset c)).Nonempty) :
    allPairsMeetComp c rows = true := by
  induction rows with
  | nil => rfl
  | cons r1 rs ih =>
    simp only [allPairsMeetComp, Bool.and_eq_true]
    exact ⟨allWithOneMeetsComp_of_forall (fun r2 hr2 =>
        h r1 List.mem_cons_self r2 (List.mem_cons_of_mem _ hr2)),
      ih (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩

/-! ## Section 2: `Counts13`, `allMasks6` Completeness, and Pruning Soundness -/

lemma addMask_total (m : Mask13) (acc : Counts13) :
    (Counts13.addMask m acc).total = acc.total + 1 := rfl

lemma addMask_getCol (m : Mask13) (acc : Counts13) (i : Fin 13) :
    (Counts13.addMask m acc).getCol i.val = acc.getCol i.val + b2n (m.getIdx i.val) := by
  fin_cases i <;> rfl

lemma sumMaskCounts_total :
    ∀ (ms : List Mask13) (acc : Counts13),
      (sumMaskCounts ms acc).total = acc.total + ms.length
  | [], acc => by simp [sumMaskCounts]
  | m :: ms, acc => by
    simp only [sumMaskCounts, List.length_cons]
    rw [sumMaskCounts_total ms (Counts13.addMask m acc), addMask_total]
    omega

lemma sumMaskCounts_getCol (i : Fin 13) :
    ∀ (ms : List Mask13) (acc : Counts13),
      (sumMaskCounts ms acc).getCol i.val =
        acc.getCol i.val + (ms.filter fun m => m.getIdx i.val).length
  | [], acc => by simp [sumMaskCounts]
  | m :: ms, acc => by
    simp only [sumMaskCounts, List.filter_cons]
    rw [sumMaskCounts_getCol i ms (Counts13.addMask m acc), addMask_getCol]
    cases m.getIdx i.val <;> simp [b2n]; omega

lemma zero_getCol (i : Fin 13) : Counts13.zero.getCol i.val = 0 := by
  fin_cases i <;> rfl

lemma demNat_mono {a b : ℕ} (h : a ≤ b) : demNat a ≤ demNat b := by
  unfold demNat
  simp only [Nat.ble_eq]
  split_ifs <;> omega

lemma col_step_le_free_add_mul_dem (a rem b : ℕ) (hb : b ≤ rem) :
    demNat a ≤ demNat (a + b) ∧
    b ≤ freeNat a rem + (demNat (a + b) - demNat a) * rem := by
  refine ⟨demNat_mono (Nat.le_add_right a b), ?_⟩
  unfold demNat freeNat
  simp only [Nat.ble_eq, Nat.min_def]
  split_ifs <;> omega

lemma demNat_eq_profile_dem (a : ℕ) :
    demNat a = 2 + (if 2 ≤ a then 1 else 0) + (if 6 ≤ a then 1 else 0) := by
  unfold demNat
  simp [Nat.ble_eq]

lemma sum_filter_card_eq_sum_card {T : Finset (Finset (Fin 13))} {k : ℕ}
    (hk : ∀ s ∈ T, s.card = k) :
    (∑ i : Fin 13, (T.filter (i ∈ ·)).card) = k * T.card := by
  calc
    (∑ i : Fin 13, (T.filter (i ∈ ·)).card) =
        ∑ i : Fin 13, ∑ s ∈ T, if i ∈ s then 1 else 0 := by
      congr 1; ext i; rw [card_filter]
    _ = ∑ s ∈ T, ∑ i : Fin 13, if i ∈ s then 1 else 0 := sum_comm
    _ = ∑ s ∈ T, s.card := by
      congr 1; ext s; rw [← card_filter]; congr 1; ext i; simp
    _ = ∑ _s ∈ T, k := sum_congr rfl (fun s hs => hk s hs)
    _ = k * T.card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma filter_length_eq_toFinset_filter_card {ms : List Mask13} (hnodup : ms.Nodup) (i : Fin 13) :
    (ms.filter fun m => m.getIdx i.val).length =
      (((ms.map maskToFinset).toFinset).filter (i ∈ ·)).card := by
  have hmap_nodup : (ms.map maskToFinset).Nodup := hnodup.map maskToFinset_injective
  have hflt_nodup : ((ms.filter fun m => m.getIdx i.val).map maskToFinset).Nodup :=
    (hnodup.filter _).map maskToFinset_injective
  have heq : (((ms.map maskToFinset).toFinset).filter (i ∈ ·)) =
      ((ms.filter fun m => m.getIdx i.val).map maskToFinset).toFinset := by
    ext s
    simp only [mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨⟨m, hm, rfl⟩, his⟩
      exact ⟨m, ⟨hm, (mem_maskToFinset m i).mp his⟩, rfl⟩
    · rintro ⟨m, ⟨hm, hgi⟩, rfl⟩
      exact ⟨⟨m, hm, rfl⟩, (mem_maskToFinset m i).mpr hgi⟩
  rw [heq, List.toFinset_card_of_nodup hflt_nodup, List.length_map]

lemma earlyDemandCounts_of_profile {L C : Finset (Finset (Fin 13))}
    (hp : ValidSevenSixProfile L C) {nxt : List Mask13}
    (hnodup : nxt.Nodup) (hsub : ∀ m ∈ nxt, maskToFinset m ∈ L) :
    earlyDemandCounts (sumMaskCounts nxt Counts13.zero) = true := by
  let rc := sumMaskCounts nxt Counts13.zero
  let S_nxt : Finset (Finset (Fin 13)) := (nxt.map maskToFinset).toFinset
  have hS_sub : S_nxt ⊆ L := by
    intro s hs
    simp only [S_nxt, List.mem_toFinset, List.mem_map] at hs
    rcases hs with ⟨m, hm, rfl⟩
    exact hsub m hm
  have hS_card : S_nxt.card = nxt.length := by
    rw [List.toFinset_card_of_nodup (hnodup.map maskToFinset_injective), List.length_map]
  have hlen_le7 : nxt.length ≤ 7 := by
    have := card_le_card hS_sub
    rw [hS_card, hp.card_L] at this
    exact this
  have hrc_tot : rc.total = nxt.length := by
    dsimp [rc]; rw [sumMaskCounts_total]; simp [Counts13.zero]
  have hrc_col : ∀ i : Fin 13, rc.getCol i.val = (S_nxt.filter (i ∈ ·)).card := by
    intro i
    dsimp [rc]
    rw [sumMaskCounts_getCol, zero_getCol, Nat.zero_add]
    exact filter_length_eq_toFinset_filter_card hnodup i
  let R : Finset (Finset (Fin 13)) := L \ S_nxt
  let rem : ℕ := 7 - nxt.length
  have hR_card : R.card = rem := by
    have hadd := card_sdiff_add_card_eq_card hS_sub
    dsimp [R, rem] at hadd ⊢
    rw [hS_card, hp.card_L] at hadd
    omega
  have hR_sum : (∑ i : Fin 13, (R.filter (i ∈ ·)).card) = 6 * rem := by
    rw [sum_filter_card_eq_sum_card (fun s hs => hp.card_mem_L s (sdiff_subset hs)), hR_card]
  have hL_split : ∀ i : Fin 13,
      (L.filter (i ∈ ·)).card = rc.getCol i.val + (R.filter (i ∈ ·)).card := by
    intro i
    rw [hrc_col i]
    have hunion : S_nxt.filter (i ∈ ·) ∪ R.filter (i ∈ ·) = L.filter (i ∈ ·) := by
      ext s
      simp only [R, mem_union, mem_filter, mem_sdiff]
      constructor
      · rintro (⟨hs, hi⟩ | ⟨⟨hsL, _⟩, hi⟩)
        · exact ⟨hS_sub hs, hi⟩
        · exact ⟨hsL, hi⟩
      · rintro ⟨hsL, hi⟩
        by_cases hs : s ∈ S_nxt
        · exact Or.inl ⟨hs, hi⟩
        · exact Or.inr ⟨⟨hsL, hs⟩, hi⟩
    have hdisj : Disjoint (S_nxt.filter (i ∈ ·)) (R.filter (i ∈ ·)) :=
      disjoint_iff_ne.mpr (fun u hu v hv huv => by
        subst huv
        exact (mem_sdiff.mp (mem_filter.mp hv).1).2 (mem_filter.mp hu).1)
    rw [← card_union_of_disjoint hdisj, hunion]
  have hC_sum : (∑ i : Fin 13, (C.filter (i ∈ ·)).card) = 36 := by
    rw [sum_filter_card_eq_sum_card hp.card_mem_C, hp.card_C]
  have hdem_L_le36 : (∑ i : Fin 13, demNat ((L.filter (i ∈ ·)).card)) ≤ 36 := by
    rw [← hC_sum]
    apply sum_le_sum
    intro i _
    rw [demNat_eq_profile_dem]
    exact hp.column_demand i
  have htd_le_demL :
      (∑ i : Fin 13, demNat (rc.getCol i.val)) ≤
        ∑ i : Fin 13, demNat ((L.filter (i ∈ ·)).card) := by
    apply sum_le_sum
    intro i _
    rw [hL_split i]
    exact demNat_mono (Nat.le_add_right _ _)
  have htd_le36 : (∑ i : Fin 13, demNat (rc.getCol i.val)) ≤ 36 :=
    htd_le_demL.trans hdem_L_le36
  have hrem_bound :
      6 * rem ≤
        (∑ i : Fin 13, freeNat (rc.getCol i.val) rem) +
          (36 - ∑ i : Fin 13, demNat (rc.getCol i.val)) * rem := by
    have hstep :
        (∑ i : Fin 13, (R.filter (i ∈ ·)).card) ≤
          ∑ i : Fin 13,
            (freeNat (rc.getCol i.val) rem +
              (demNat ((L.filter (i ∈ ·)).card) - demNat (rc.getCol i.val)) * rem) := by
      apply sum_le_sum
      intro i _
      have hb : (R.filter (i ∈ ·)).card ≤ rem := by
        rw [← hR_card]; exact card_le_card (filter_subset _ _)
      rw [hL_split i]
      exact (col_step_le_free_add_mul_dem (rc.getCol i.val) rem _ hb).2
    rw [hR_sum, sum_add_distrib, ← sum_mul] at hstep
    have hdiff_sum :
        (∑ i : Fin 13, (demNat ((L.filter (i ∈ ·)).card) - demNat (rc.getCol i.val))) ≤
          36 - ∑ i : Fin 13, demNat (rc.getCol i.val) := by
      have hadd_eq :
          (∑ i : Fin 13, (demNat ((L.filter (i ∈ ·)).card) - demNat (rc.getCol i.val))) +
            (∑ i : Fin 13, demNat (rc.getCol i.val)) =
          ∑ i : Fin 13, demNat ((L.filter (i ∈ ·)).card) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        have hle : demNat (rc.getCol i.val) ≤ demNat ((L.filter (i ∈ ·)).card) := by
          rw [hL_split i]; exact demNat_mono (Nat.le_add_right _ _)
        omega
      omega
    exact hstep.trans (Nat.add_le_add_left (Nat.mul_le_mul_right rem hdiff_sum) _)
  change earlyDemandCounts rc = true
  unfold earlyDemandCounts
  have htd_exp :
      (∑ i : Fin 13, demNat (rc.getCol i.val)) =
        demNat rc.c0 + demNat rc.c1 + demNat rc.c2 + demNat rc.c3 + demNat rc.c4 +
        demNat rc.c5 + demNat rc.c6 + demNat rc.c7 + demNat rc.c8 + demNat rc.c9 +
        demNat rc.c10 + demNat rc.c11 + demNat rc.c12 := by
    rw [sum_fin13]; rfl
  have hfsum_exp :
      (∑ i : Fin 13, freeNat (rc.getCol i.val) rem) =
        freeNat rc.c0 rem + freeNat rc.c1 rem + freeNat rc.c2 rem + freeNat rc.c3 rem +
        freeNat rc.c4 rem + freeNat rc.c5 rem + freeNat rc.c6 rem + freeNat rc.c7 rem +
        freeNat rc.c8 rem + freeNat rc.c9 rem + freeNat rc.c10 rem + freeNat rc.c11 rem +
        freeNat rc.c12 rem := by
    rw [sum_fin13]; rfl
  rw [htd_exp] at htd_le36 hrem_bound
  rw [hfsum_exp] at hrem_bound
  dsimp only
  rw [hrc_tot]
  simp only [Bool.and_eq_true, Nat.ble_eq]
  exact ⟨hlen_le7, htd_le36, hrem_bound⟩


lemma getIdx_empty (j : Nat) : Mask13.empty.getIdx j = false := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 13 => rfl

lemma setTrue_getIdx (m : Mask13) (idx j : Fin 13) :
    (Mask13.setTrue m idx.val).getIdx j.val = (if j = idx then true else m.getIdx j.val) := by
  fin_cases idx <;> fin_cases j <;> rfl

lemma mem_chooseFromIndices_of_mem_acc :
    ∀ (idxs : List Nat) (k : Nat) (m : Mask13) (acc : List Mask13) {y : Mask13},
      y ∈ acc → y ∈ chooseFromIndices idxs k m acc
  | [], 0, m, _, _, hy => List.mem_cons_of_mem m hy
  | _ :: _, 0, m, _, _, hy => List.mem_cons_of_mem m hy
  | [], _ + 1, _, _, _, hy => hy
  | idx :: rest, k + 1, m, acc, _, hy =>
    mem_chooseFromIndices_of_mem_acc rest (k + 1) m _
      (mem_chooseFromIndices_of_mem_acc rest k (Mask13.setTrue m idx) acc hy)

def prefixMask13 (target : Mask13) (t : Nat) : Mask13 :=
  finsetToMask (univ.filter fun i : Fin 13 => i.val < t ∧ target.getIdx i.val = true)

lemma prefixMask13_zero (target : Mask13) : prefixMask13 target 0 = Mask13.empty := by
  apply mask13_ext
  intro i
  rw [prefixMask13, getIdx_finsetToMask, getIdx_empty]
  simp

lemma prefixMask13_13 (target : Mask13) : prefixMask13 target 13 = target := by
  apply mask13_ext
  intro i
  rw [prefixMask13, getIdx_finsetToMask]
  simp

lemma prefixMask13_step_false (target : Mask13) {t : Nat}
    (hf : target.getIdx t = false) :
    prefixMask13 target (t + 1) = prefixMask13 target t := by
  apply mask13_ext
  intro i
  simp only [prefixMask13, getIdx_finsetToMask, mem_filter, mem_univ, true_and, decide_eq_decide]
  constructor
  · rintro ⟨hlt, hgi⟩
    refine ⟨?_, hgi⟩
    by_contra hge
    have heq : i.val = t := by omega
    rw [heq, hf] at hgi
    cases hgi
  · rintro ⟨hlt, hgi⟩
    exact ⟨Nat.lt_succ_of_lt hlt, hgi⟩

lemma prefixMask13_step_true (target : Mask13) {t : Nat} (ht : t < 13)
    (htr : target.getIdx t = true) :
    prefixMask13 target (t + 1) = Mask13.setTrue (prefixMask13 target t) t := by
  apply mask13_ext
  intro i
  let tf : Fin 13 := ⟨t, ht⟩
  have htf : tf.val = t := rfl
  rw [← htf, setTrue_getIdx (prefixMask13 target t) tf i]
  simp only [prefixMask13, getIdx_finsetToMask, mem_filter, mem_univ, true_and]
  by_cases hij : i = tf
  · subst hij
    simp [htf, htr]
  · have hne : i.val ≠ t := fun hv => hij (Fin.ext hv)
    simp only [hij, ite_false, decide_eq_decide]
    exact ⟨fun ⟨hlt, hgi⟩ => ⟨by omega, hgi⟩, fun ⟨hlt, hgi⟩ => ⟨by omega, hgi⟩⟩

def suffixOnesList (target : Mask13) : List Nat → Nat
  | [] => 0
  | idx :: rest => b2n (target.getIdx idx) + suffixOnesList target rest

lemma range13_drop_cons {t : Nat} (ht : t < 13) :
    (List.range 13).drop t = t :: (List.range 13).drop (t + 1) := by
  have hlt : t < (List.range 13).length := by simp [ht]
  rw [← List.cons_getElem_drop_succ (h := hlt), List.getElem_range]

lemma suffixOnes_zero_imp_eq (target : Mask13) :
    ∀ (n : Nat) (t : Nat), t + n = 13 →
      suffixOnesList target ((List.range 13).drop t) = 0 →
      prefixMask13 target t = target
  | 0, t, htn, _ => by
    have ht : t = 13 := by omega
    subst ht
    exact prefixMask13_13 target
  | n + 1, t, htn, hzero => by
    have ht13 : t < 13 := by omega
    rw [range13_drop_cons ht13, suffixOnesList] at hzero
    have hb0 : b2n (target.getIdx t) = 0 := by omega
    have hrest0 : suffixOnesList target ((List.range 13).drop (t + 1)) = 0 := by omega
    have hf : target.getIdx t = false := by
      cases h : target.getIdx t <;> simp [h, b2n] at hb0 ⊢
    rw [← prefixMask13_step_false target hf]
    exact suffixOnes_zero_imp_eq target n (t + 1) (by omega) hrest0

lemma mem_chooseFromIndices_suffix (target : Mask13) :
    ∀ (n : Nat) (t : Nat) (acc : List Mask13), t + n = 13 →
      target ∈ chooseFromIndices ((List.range 13).drop t)
        (suffixOnesList target ((List.range 13).drop t)) (prefixMask13 target t) acc
  | 0, t, acc, htn => by
    have ht : t = 13 := by omega
    subst ht
    have hdrop : (List.range 13).drop 13 = [] := by decide
    rw [hdrop, suffixOnesList, prefixMask13_13, chooseFromIndices]
    exact List.mem_cons_self
  | n + 1, t, acc, htn => by
    have ht13 : t < 13 := by omega
    cases hs : suffixOnesList target ((List.range 13).drop t) with
    | zero =>
      rw [suffixOnes_zero_imp_eq target (n + 1) t htn hs]
      cases (List.range 13).drop t <;> exact List.mem_cons_self
    | succ k =>
      have hdrop := range13_drop_cons ht13
      have hs' := hs
      rw [hdrop, suffixOnesList] at hs'
      rw [hdrop, chooseFromIndices]
      cases hbit : target.getIdx t with
      | false =>
        rw [hbit] at hs'
        dsimp [b2n] at hs'
        rw [Nat.zero_add] at hs'
        have ih := mem_chooseFromIndices_suffix target n (t + 1)
          (chooseFromIndices ((List.range 13).drop (t + 1)) k
            (Mask13.setTrue (prefixMask13 target t) t) acc) (by omega)
        rwa [hs', prefixMask13_step_false target hbit] at ih
      | true =>
        rw [hbit] at hs'
        dsimp [b2n] at hs'
        have hk : suffixOnesList target ((List.range 13).drop (t + 1)) = k := by omega
        apply mem_chooseFromIndices_of_mem_acc
        have ih := mem_chooseFromIndices_suffix target n (t + 1) acc (by omega)
        rwa [hk, prefixMask13_step_true target ht13 hbit] at ih

lemma mem_allMasks6 {m : Mask13} (hcard : (maskToFinset m).card = 6) :
    m ∈ allMasks6 := by
  unfold allMasks6
  have hrange : (List.range 13).drop 0 = allIndexes13 := by decide
  have hones : suffixOnesList m ((List.range 13).drop 0) = 6 := by
    rw [hrange, ← hcard, ← interCount_self_eq_card]
    cases m
    simp [allIndexes13, suffixOnesList, Mask13.interCount, Mask13.getIdx, Nat.add_assoc]
  have hp0 : prefixMask13 m 0 = Mask13.empty := prefixMask13_zero m
  have hmem := mem_chooseFromIndices_suffix m 13 0 [] rfl
  rwa [hones, hrange, hp0] at hmem

lemma mem_filterValidCompsAcc (rows : List Mask13) :
    ∀ (cs acc : List Mask13) (c : Mask13),
      (c ∈ acc ∨ (c ∈ cs ∧ allInter3 c rows = true ∧ allPairsMeetComp c rows = true)) →
        c ∈ filterValidCompsAcc rows cs acc
  | [], acc, _, h => by
    rcases h with hacc | ⟨hcs, _⟩
    · exact hacc
    · cases hcs
  | m :: ms, acc, c, h => by
    simp only [filterValidCompsAcc]
    rcases h with hacc | ⟨hcs, hi3, hpmc⟩
    · split_ifs
      · exact mem_filterValidCompsAcc rows ms (m :: acc) c (Or.inl (List.mem_cons_of_mem m hacc))
      · exact mem_filterValidCompsAcc rows ms acc c (Or.inl hacc)
    · rcases List.mem_cons.mp hcs with rfl | hms
      · simp only [hi3, hpmc, Bool.and_self, ↓reduceIte]
        exact mem_filterValidCompsAcc rows ms (c :: acc) c (Or.inl List.mem_cons_self)
      · split_ifs
        · exact mem_filterValidCompsAcc rows ms (m :: acc) c (Or.inr ⟨hms, hi3, hpmc⟩)
        · exact mem_filterValidCompsAcc rows ms acc c (Or.inr ⟨hms, hi3, hpmc⟩)

def stepValidComps (rows : List Mask13) (x : Mask13) (cs : List Mask13) : List Mask13 :=
  cs.filter fun c => Nat.beq (Mask13.interCount x c) 3 && allWithOneMeetsComp x c rows

lemma countStepComps_eq_sumMaskCounts (rows : List Mask13) (x : Mask13) :
    ∀ (cs : List Mask13) (acc : Counts13),
      countStepComps rows x cs acc = sumMaskCounts (stepValidComps rows x cs) acc
  | [], acc => rfl
  | c :: cs, acc => by
    unfold countStepComps stepValidComps
    rw [List.filter_cons]
    cases h : (Nat.beq (Mask13.interCount x c) 3 && allWithOneMeetsComp x c rows)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact countStepComps_eq_sumMaskCounts rows x cs acc
    · simp only [↓reduceIte, sumMaskCounts]
      exact countStepComps_eq_sumMaskCounts rows x cs (Counts13.addMask c acc)

lemma compAvailCounts_of_profile {L C : Finset (Finset (Fin 13))}
    (hp : ValidSevenSixProfile L C) {rows baseComps : List Mask13} {x : Mask13}
    (hnodup_rows : rows.Nodup)
    (hrows_sub : ∀ r ∈ rows, maskToFinset r ∈ L)
    (hx_mem : maskToFinset x ∈ L)
    (hx_not_in : x ∉ rows)
    (hbase : ∀ c : Mask13, c ∈ allMasks6 → allInter3 c rows = true →
      allPairsMeetComp c rows = true → c ∈ baseComps) :
    compAvailCounts
      (Counts13.addMask x (sumMaskCounts rows Counts13.zero))
      (countStepComps rows x baseComps Counts13.zero) = true := by
  let rc := Counts13.addMask x (sumMaskCounts rows Counts13.zero)
  let sv := stepValidComps rows x baseComps
  let cc := countStepComps rows x baseComps Counts13.zero
  have hcc_eq : cc = sumMaskCounts sv Counts13.zero :=
    countStepComps_eq_sumMaskCounts rows x baseComps Counts13.zero
  have hC_in_sv : ∀ c ∈ C, finsetToMask c ∈ sv := by
    intro c hc
    have hcard : (maskToFinset (finsetToMask c)).card = 6 := by
      rw [maskToFinset_finsetToMask]; exact hp.card_mem_C c hc
    have hall6 : finsetToMask c ∈ allMasks6 := mem_allMasks6 hcard
    have hi3 : allInter3 (finsetToMask c) rows = true := by
      apply allInter3_of_forall
      intro r hr
      rw [maskToFinset_finsetToMask]
      exact hp.light_comp_inter (maskToFinset r) (hrows_sub r hr) c hc
    have hpmc : allPairsMeetComp (finsetToMask c) rows = true := by
      apply allPairsMeetComp_of_forall
      intro r1 hr1 r2 hr2
      rw [maskToFinset_finsetToMask]
      exact hp.pair_meets_comp (maskToFinset r1) (hrows_sub r1 hr1)
        (maskToFinset r2) (hrows_sub r2 hr2) c hc
    have hin_base : finsetToMask c ∈ baseComps := hbase (finsetToMask c) hall6 hi3 hpmc
    simp only [sv, stepValidComps, List.mem_filter, Bool.and_eq_true, Nat.beq_eq]
    refine ⟨hin_base, ?_, ?_⟩
    · rw [interCount_eq_card_inter, maskToFinset_finsetToMask]
      exact hp.light_comp_inter (maskToFinset x) hx_mem c hc
    · apply allWithOneMeetsComp_of_forall
      intro r2 hr2
      rw [maskToFinset_finsetToMask]
      exact hp.pair_meets_comp (maskToFinset x) hx_mem (maskToFinset r2) (hrows_sub r2 hr2) c hc
  have h6_le_tot : 6 ≤ cc.total := by
    rw [hcc_eq, sumMaskCounts_total]
    have hsub : C ⊆ (sv.map maskToFinset).toFinset := by
      intro c hc
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨finsetToMask c, hC_in_sv c hc, maskToFinset_finsetToMask c⟩
    have hc_le : C.card ≤ sv.length := by
      calc
        C.card ≤ (sv.map maskToFinset).toFinset.card := card_le_card hsub
        _ ≤ (sv.map maskToFinset).length := List.toFinset_card_le _
        _ = sv.length := List.length_map _
    rw [hp.card_C] at hc_le
    simpa [Counts13.zero] using hc_le
  have hcol_le : ∀ i : Fin 13, demNat (rc.getCol i.val) ≤ cc.getCol i.val := by
    intro i
    let nxt := x :: rows
    have hnxt_nodup : nxt.Nodup := List.nodup_cons.mpr ⟨hx_not_in, hnodup_rows⟩
    have hrc_col : rc.getCol i.val = (((nxt.map maskToFinset).toFinset).filter (i ∈ ·)).card := by
      dsimp [rc]
      rw [addMask_getCol, sumMaskCounts_getCol, zero_getCol, Nat.zero_add]
      have hlen : (nxt.filter fun m => m.getIdx i.val).length =
          b2n (x.getIdx i.val) + (rows.filter fun m => m.getIdx i.val).length := by
        dsimp [nxt]
        rw [List.filter_cons]
        cases x.getIdx i.val <;> simp [b2n]
        omega
      rw [Nat.add_comm, ← hlen]
      exact filter_length_eq_toFinset_filter_card hnxt_nodup i
    have hS_sub_L : ((nxt.map maskToFinset).toFinset).filter (i ∈ ·) ⊆ L.filter (i ∈ ·) := by
      intro s hs
      simp only [nxt, mem_filter, List.mem_toFinset, List.mem_map, List.mem_cons] at hs ⊢
      rcases hs with ⟨⟨m, rfl | hm, rfl⟩, his⟩
      · exact ⟨hx_mem, his⟩
      · exact ⟨hrows_sub m hm, his⟩
    have hdem_le_C : demNat (rc.getCol i.val) ≤ (C.filter (i ∈ ·)).card := by
      calc
        demNat (rc.getCol i.val) ≤ demNat ((L.filter (i ∈ ·)).card) := by
          rw [hrc_col]; exact demNat_mono (card_le_card hS_sub_L)
        _ ≤ (C.filter (i ∈ ·)).card := by
          rw [demNat_eq_profile_dem]; exact hp.column_demand i
    have hC_flt_sub : C.filter (i ∈ ·) ⊆
        ((sv.filter fun m => m.getIdx i.val).map maskToFinset).toFinset := by
      intro c hc
      rcases mem_filter.mp hc with ⟨hcC, hic⟩
      rw [List.mem_toFinset, List.mem_map]
      refine ⟨finsetToMask c, ?_, maskToFinset_finsetToMask c⟩
      rw [List.mem_filter]
      refine ⟨hC_in_sv c hcC, ?_⟩
      rw [getIdx_finsetToMask, decide_eq_true_eq]
      exact hic
    have hC_flt_le : (C.filter (i ∈ ·)).card ≤ cc.getCol i.val := by
      rw [hcc_eq, sumMaskCounts_getCol, zero_getCol, Nat.zero_add]
      calc
        (C.filter (i ∈ ·)).card ≤
            ((sv.filter fun m => m.getIdx i.val).map maskToFinset).toFinset.card :=
          card_le_card hC_flt_sub
        _ ≤ ((sv.filter fun m => m.getIdx i.val).map maskToFinset).length :=
          List.toFinset_card_le _
        _ = (sv.filter fun m => m.getIdx i.val).length := List.length_map _
    exact hdem_le_C.trans hC_flt_le
  change compAvailCounts rc cc = true
  unfold compAvailCounts
  simp only [Bool.and_eq_true, Nat.ble_eq, and_assoc]
  exact ⟨h6_le_tot, hcol_le 0, hcol_le 1, hcol_le 2, hcol_le 3, hcol_le 4, hcol_le 5,
    hcol_le 6, hcol_le 7, hcol_le 8, hcol_le 9, hcol_le 10, hcol_le 11, hcol_le 12⟩

/-! ## Section 3: Permutations of `Fin 13` and Equivariance of `ValidSevenSixProfile` -/

lemma image_perm_inj (σ : Equiv.Perm (Fin 13)) :
    Function.Injective (fun s : Finset (Fin 13) => s.image σ) := by
  intro a b h
  ext x
  have hx := Finset.ext_iff.mp h (σ x)
  simp only [mem_image, Equiv.apply_eq_iff_eq, exists_eq_right] at hx
  exact hx

lemma image_perm_inter (σ : Equiv.Perm (Fin 13)) (a b : Finset (Fin 13)) :
    a.image σ ∩ b.image σ = (a ∩ b).image σ := by
  ext y
  simp only [mem_inter, mem_image]
  constructor
  · rintro ⟨⟨x1, hx1, rfl⟩, ⟨x2, hx2, heq⟩⟩
    have h12 : x1 = x2 := σ.injective heq.symm
    subst h12
    exact ⟨x1, ⟨hx1, hx2⟩, rfl⟩
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨x, h1, rfl⟩, ⟨x, h2, rfl⟩⟩

lemma image_perm_sdiff_univ (σ : Equiv.Perm (Fin 13)) (c : Finset (Fin 13)) :
    univ \ c.image σ = (univ \ c).image σ := by
  ext y
  simp only [mem_sdiff, mem_univ, true_and, mem_image]
  constructor
  · intro hnot
    refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
    intro hc
    exact hnot ⟨σ.symm y, hc, σ.apply_symm_apply y⟩
  · rintro ⟨x, hnotc, rfl⟩ ⟨z, hzc, hzx⟩
    have hxz : z = x := σ.injective hzx
    subst hxz
    exact hnotc hzc

lemma filter_mem_image_perm_card (σ : Equiv.Perm (Fin 13))
    (T : Finset (Finset (Fin 13))) (i : Fin 13) :
    ((T.image fun s => s.image σ).filter (i ∈ ·)).card =
      (T.filter (σ.symm i ∈ ·)).card := by
  have heq : (T.image fun s => s.image σ).filter (i ∈ ·) =
      (T.filter (σ.symm i ∈ ·)).image (fun s => s.image σ) := by
    ext u
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hiu⟩
      rcases mem_image.mp hiu with ⟨x, hxs, hxi⟩
      have hx_eq : x = σ.symm i := by
        rw [← hxi, σ.symm_apply_apply]
      subst hx_eq
      exact ⟨s, ⟨hs, hxs⟩, rfl⟩
    · rintro ⟨s, ⟨hs, hsym⟩, rfl⟩
      exact ⟨⟨s, hs, rfl⟩, mem_image.mpr ⟨σ.symm i, hsym, σ.apply_symm_apply i⟩⟩
  rw [heq, card_image_of_injective _ (image_perm_inj σ)]

lemma ValidSevenSixProfile.map_perm {L C : Finset (Finset (Fin 13))}
    (hp : ValidSevenSixProfile L C) (σ : Equiv.Perm (Fin 13)) :
    ValidSevenSixProfile (L.image fun s => s.image σ) (C.image fun s => s.image σ) := by
  refine
    { card_L := by rw [card_image_of_injective _ (image_perm_inj σ), hp.card_L]
      card_mem_L := by
        intro l hl
        rcases mem_image.mp hl with ⟨s, hs, rfl⟩
        rw [card_image_of_injective _ σ.injective]
        exact hp.card_mem_L s hs
      card_C := by rw [card_image_of_injective _ (image_perm_inj σ), hp.card_C]
      card_mem_C := by
        intro c hc
        rcases mem_image.mp hc with ⟨s, hs, rfl⟩
        rw [card_image_of_injective _ σ.injective]
        exact hp.card_mem_C s hs
      threeWise_L := by
        intro a ha b hb c hc
        rcases mem_image.mp ha with ⟨a0, ha0, rfl⟩
        rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩
        rcases mem_image.mp hc with ⟨c0, hc0, rfl⟩
        rw [image_perm_inter, image_perm_inter]
        exact (hp.threeWise_L a0 ha0 b0 hb0 c0 hc0).image σ
      pair_meets_comp := by
        intro l1 hl1 l2 hl2 c hc
        rcases mem_image.mp hl1 with ⟨a0, ha0, rfl⟩
        rcases mem_image.mp hl2 with ⟨b0, hb0, rfl⟩
        rcases mem_image.mp hc with ⟨c0, hc0, rfl⟩
        rw [image_perm_inter, image_perm_sdiff_univ, image_perm_inter]
        exact (hp.pair_meets_comp a0 ha0 b0 hb0 c0 hc0).image σ
      light_comp_inter := by
        intro l hl c hc
        rcases mem_image.mp hl with ⟨a0, ha0, rfl⟩
        rcases mem_image.mp hc with ⟨c0, hc0, rfl⟩
        rw [image_perm_inter, card_image_of_injective _ σ.injective]
        exact hp.light_comp_inter a0 ha0 c0 hc0
      light_pair_dichotomy := by
        rcases hp.light_pair_dichotomy with ⟨l0, hl0, l1, hl1, hne01, hov, hrest⟩
        refine ⟨l0.image σ, mem_image_of_mem _ hl0, l1.image σ, mem_image_of_mem _ hl1,
          fun heq => hne01 (image_perm_inj σ heq), ?_, ?_⟩
        · rw [image_perm_inter, card_image_of_injective _ σ.injective]
          exact hov
        · intro a ha b hb hab hpair_ne
          rcases mem_image.mp ha with ⟨a0, ha0, rfl⟩
          rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩
          rw [image_perm_inter, card_image_of_injective _ σ.injective]
          apply hrest a0 ha0 b0 hb0 (fun h => hab (by rw [h]))
          intro hp0
          apply hpair_ne
          have hpair_img : ({a0, b0} : Finset (Finset (Fin 13))).image (fun s => s.image σ) =
              ({l0, l1} : Finset (Finset (Fin 13))).image (fun s => s.image σ) := by
            rw [hp0]
          simpa [image_insert, image_singleton] using hpair_img
      column_demand := by
        intro i
        dsimp only
        rw [filter_mem_image_perm_card σ L i, filter_mem_image_perm_card σ C i]
        exact hp.column_demand (σ.symm i) }

lemma colPerm13_getIdx_lt {p : ColPerm13} (hv : ColPerm13.valid13 p = true) (i : Fin 13) :
    p.getIdx i.val < 13 := by
  unfold ColPerm13.valid13 at hv
  simp only [Bool.and_eq_true, Nat.blt_eq, and_assoc] at hv
  fin_cases i <;> simp [ColPerm13.getIdx, hv]

lemma colPerm13_leftInv {fwd inv : ColPerm13}
    (h : ColPerm13.isLeftInv fwd inv = true) (i : Fin 13) :
    inv.getIdx (fwd.getIdx i.val) = i.val := by
  unfold ColPerm13.isLeftInv at h
  simp only [Bool.and_eq_true, Nat.beq_eq, and_assoc] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  fin_cases i <;> dsimp [ColPerm13.getIdx] <;> assumption

def equivOfColPerm13 {fwd inv : ColPerm13}
    (hfwd : ColPerm13.valid13 fwd = true) (hinv : ColPerm13.valid13 inv = true)
    (hli : ColPerm13.isLeftInv fwd inv = true) (hri : ColPerm13.isLeftInv inv fwd = true) :
    Equiv.Perm (Fin 13) where
  toFun i := ⟨fwd.getIdx i.val, colPerm13_getIdx_lt hfwd i⟩
  invFun i := ⟨inv.getIdx i.val, colPerm13_getIdx_lt hinv i⟩
  left_inv i := Fin.ext (colPerm13_leftInv hli i)
  right_inv i := Fin.ext (colPerm13_leftInv hri i)

lemma maskToFinset_permByInv {fwd inv : ColPerm13}
    (hfwd : ColPerm13.valid13 fwd = true) (hinv : ColPerm13.valid13 inv = true)
    (hli : ColPerm13.isLeftInv fwd inv = true) (hri : ColPerm13.isLeftInv inv fwd = true)
    (m : Mask13) :
    maskToFinset (Mask13.permByInv inv m) =
      (maskToFinset m).image (equivOfColPerm13 hfwd hinv hli hri) := by
  let σ := equivOfColPerm13 hfwd hinv hli hri
  have hget : ∀ k : Fin 13, (Mask13.permByInv inv m).getIdx k.val = m.getIdx (inv.getIdx k.val) := by
    intro k; fin_cases k <;> rfl
  ext k
  simp only [mem_maskToFinset, hget k, mem_image]
  constructor
  · intro hk
    refine ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩
    exact hk
  · rintro ⟨j, hj, rfl⟩
    have hinv_fwd : inv.getIdx (σ j).val = j.val := colPerm13_leftInv hli j
    rwa [hinv_fwd]

lemma mapPermByInv_eq_map (inv : ColPerm13) :
    ∀ (ms : List Mask13), mapPermByInv inv ms = ms.map (Mask13.permByInv inv)
  | [] => rfl
  | m :: ms => by simp [mapPermByInv, mapPermByInv_eq_map inv ms]


/-! ## Section 4: Two-List Permutations, Symmetry Breaking, and DAG Soundness -/

noncomputable def equivOfNodupList13 (l : List (Fin 13)) (hlen : l.length = 13)
    (hnd : l.Nodup) : Equiv.Perm (Fin 13) :=
  Equiv.ofBijective
    (fun j : Fin 13 => l[j.val]'(by rw [hlen]; exact j.isLt))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun j1 j2 heq => Fin.ext ((hnd.getElem_inj_iff).mp heq), rfl⟩)

noncomputable def permOfTwoLists13 (v u : List (Fin 13))
    (hv_len : v.length = 13) (hv_nd : v.Nodup)
    (hu_len : u.length = 13) (hu_nd : u.Nodup) : Equiv.Perm (Fin 13) :=
  (equivOfNodupList13 v hv_len hv_nd).symm.trans (equivOfNodupList13 u hu_len hu_nd)

lemma permOfTwoLists13_getElem (v u : List (Fin 13))
    (hv_len : v.length = 13) (hv_nd : v.Nodup)
    (hu_len : u.length = 13) (hu_nd : u.Nodup)
    (k : Nat) (hk : k < 13) :
    permOfTwoLists13 v u hv_len hv_nd hu_len hu_nd (v[k]'(by omega)) = u[k]'(by omega) := by
  let j : Fin 13 := ⟨k, hk⟩
  let ev := equivOfNodupList13 v hv_len hv_nd
  let eu := equivOfNodupList13 u hu_len hu_nd
  have hvj : v[k]'(by omega) = ev j := rfl
  have huj : u[k]'(by omega) = eu j := rfl
  change eu (ev.symm (v[k]'(by omega))) = u[k]'(by omega)
  rw [hvj, ev.symm_apply_apply, huj]

lemma firstSix_card : (maskToFinset Mask13.firstSix).card = 6 := by decide
lemma secondOverlapThree_card : (maskToFinset Mask13.secondOverlapThree).card = 6 := by decide
lemma secondOverlapFour_card : (maskToFinset Mask13.secondOverlapFour).card = 6 := by decide

lemma mem_firstSix_of_lt {i : Fin 13} (hi : i.val < 6) :
    i ∈ maskToFinset Mask13.firstSix := by
  fin_cases i <;> first | decide | simp at hi

lemma mem_secondOverlapThree_of_bounds {i : Fin 13}
    (hi : i.val < 3 ∨ (6 ≤ i.val ∧ i.val < 9)) :
    i ∈ maskToFinset Mask13.secondOverlapThree := by
  fin_cases i <;> first | decide | simp at hi

lemma mem_secondOverlapFour_of_bounds {i : Fin 13}
    (hi : i.val < 4 ∨ (6 ≤ i.val ∧ i.val < 8)) :
    i ∈ maskToFinset Mask13.secondOverlapFour := by
  fin_cases i <;> first | decide | simp at hi

lemma exists_perm_two_rows {l0 l1 : Finset (Fin 13)}
    (hc0 : l0.card = 6) (hc1 : l1.card = 6)
    {ov : Nat} (hov : (l0 ∩ l1).card = ov) (hov_le : ov ≤ 4) :
    ∃ σ : Equiv.Perm (Fin 13),
      l0.image σ = maskToFinset Mask13.firstSix ∧
      (ov = 3 → l1.image σ = maskToFinset Mask13.secondOverlapThree) ∧
      (ov = 4 → l1.image σ = maskToFinset Mask13.secondOverlapFour) := by
  let A := (l0 ∩ l1).toList
  let B := (l0 \ l1).toList
  let D := (l1 \ l0).toList
  let E := (univ \ (l0 ∪ l1)).toList
  have hA_len : A.length = ov := by simp [A, hov]
  have hB_len : B.length = 6 - ov := by
    have heq : l0 \ l1 = l0 \ (l0 ∩ l1) := (sdiff_inter_self_left l0 l1).symm
    have hadd := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := l0) (s₂ := l1))
    rw [← heq, hov, hc0] at hadd
    simp [B]; omega
  have hD_len : D.length = 6 - ov := by
    have heq : l1 \ l0 = l1 \ (l0 ∩ l1) := by
      rw [inter_comm]; exact (sdiff_inter_self_left l1 l0).symm
    have hadd := card_sdiff_add_card_eq_card (inter_subset_right (s₁ := l0) (s₂ := l1))
    rw [← heq, hov, hc1] at hadd
    simp [D]; omega
  have hE_len : E.length = 1 + ov := by
    have hun := card_union_add_card_inter l0 l1
    rw [hc0, hc1, hov] at hun
    have hadd := card_sdiff_add_card_eq_card (subset_univ (l0 ∪ l1))
    have hu13 : (univ : Finset (Fin 13)).card = 13 := by decide
    rw [hu13] at hadd
    simp [E]; omega
  let v := A ++ B ++ D ++ E
  have hv_len : v.length = 13 := by
    simp only [v, List.length_append, hA_len, hB_len, hD_len, hE_len]
    omega
  have hdisj_AB : List.Disjoint A B := by
    intro x hxA hxB
    simp only [A, B, Finset.mem_toList, mem_inter, mem_sdiff] at hxA hxB
    exact hxB.2 hxA.2
  have hdisj_ABD : List.Disjoint (A ++ B) D := by
    intro x hxAB hxD
    simp only [A, B, D, List.mem_append, Finset.mem_toList, mem_inter, mem_sdiff] at hxAB hxD
    rcases hxAB with ⟨hx0, _⟩ | ⟨hx0, _⟩ <;> exact hxD.2 hx0
  have hdisj_ABDE : List.Disjoint (A ++ B ++ D) E := by
    intro x hxABD hxE
    simp only [A, B, D, E, List.mem_append, Finset.mem_toList, mem_inter, mem_sdiff,
      mem_union, mem_univ, true_and] at hxABD hxE
    rcases hxABD with (⟨hx0, _⟩ | ⟨hx0, _⟩) | ⟨hx1, _⟩
    · exact hxE (Or.inl hx0)
    · exact hxE (Or.inl hx0)
    · exact hxE (Or.inr hx1)
  have hv_nd : v.Nodup :=
    ((Finset.nodup_toList _).append (Finset.nodup_toList _) hdisj_AB |>.append
      (Finset.nodup_toList _) hdisj_ABD).append (Finset.nodup_toList _) hdisj_ABDE
  let u := List.finRange 13
  have hu_len : u.length = 13 := List.length_finRange
  have hu_nd : u.Nodup := List.nodup_finRange 13
  let σ := permOfTwoLists13 v u hv_len hv_nd hu_len hu_nd
  have hσ_get : ∀ (k : Nat) (hk : k < 13), (σ (v[k]'(by omega))).val = k := by
    intro k hk
    rw [permOfTwoLists13_getElem v u hv_len hv_nd hu_len hu_nd k hk]
    simp [u]
  have hA_idx : ∀ x ∈ l0 ∩ l1, (σ x).val < ov := by
    intro x hx
    have hxA : x ∈ A := Finset.mem_toList.mpr hx
    rcases List.mem_iff_getElem.mp hxA with ⟨t, ht, rfl⟩
    have ht13 : t < 13 := by omega
    have hvt : v[t]'(by omega) = A[t] := by
      dsimp [v]
      rw [List.getElem_append_left (by simp [List.length_append]; omega),
        List.getElem_append_left (by simp [List.length_append]; omega),
        List.getElem_append_left ht]
    rw [← hvt, hσ_get t ht13]
    omega
  have hB_idx : ∀ x ∈ l0 \ l1, ov ≤ (σ x).val ∧ (σ x).val < 6 := by
    intro x hx
    have hxB : x ∈ B := Finset.mem_toList.mpr hx
    rcases List.mem_iff_getElem.mp hxB with ⟨t, ht, rfl⟩
    have hkt : A.length + t < 13 := by omega
    have hvt : v[A.length + t]'(by omega) = B[t] := by
      dsimp [v]
      rw [List.getElem_append_left (by simp [List.length_append]; omega),
        List.getElem_append_left (by simp [List.length_append]; omega),
        List.getElem_append_right (Nat.le_add_right _ _)]
      simp
    rw [← hvt, hσ_get (A.length + t) hkt]
    omega
  have hD_idx : ∀ x ∈ l1 \ l0, 6 ≤ (σ x).val ∧ (σ x).val < 12 - ov := by
    intro x hx
    have hxD : x ∈ D := Finset.mem_toList.mpr hx
    rcases List.mem_iff_getElem.mp hxD with ⟨t, ht, rfl⟩
    have hkt : (A ++ B).length + t < 13 := by simp [List.length_append]; omega
    have hvt : v[(A ++ B).length + t]'(by omega) = D[t] := by
      dsimp [v]
      rw [List.getElem_append_left (by simp [List.length_append]; omega),
        List.getElem_append_right (Nat.le_add_right _ _)]
      simp
    rw [← hvt, hσ_get ((A ++ B).length + t) hkt]
    simp only [List.length_append]
    omega
  refine ⟨σ, ?_, ?_, ?_⟩
  · apply eq_of_subset_of_card_le
    · intro y hy
      rcases mem_image.mp hy with ⟨x, hx0, rfl⟩
      apply mem_firstSix_of_lt
      by_cases hx1 : x ∈ l1
      · have := hA_idx x (mem_inter.mpr ⟨hx0, hx1⟩); omega
      · exact (hB_idx x (mem_sdiff.mpr ⟨hx0, hx1⟩)).2
    · rw [firstSix_card, card_image_of_injective _ σ.injective, hc0]
  · intro hov3
    apply eq_of_subset_of_card_le
    · intro y hy
      rcases mem_image.mp hy with ⟨x, hx1, rfl⟩
      apply mem_secondOverlapThree_of_bounds
      by_cases hx0 : x ∈ l0
      · left; have := hA_idx x (mem_inter.mpr ⟨hx0, hx1⟩); omega
      · right; have := hD_idx x (mem_sdiff.mpr ⟨hx1, hx0⟩); omega
    · rw [secondOverlapThree_card, card_image_of_injective _ σ.injective, hc1]
  · intro hov4
    apply eq_of_subset_of_card_le
    · intro y hy
      rcases mem_image.mp hy with ⟨x, hx1, rfl⟩
      apply mem_secondOverlapFour_of_bounds
      by_cases hx0 : x ∈ l0
      · left; have := hA_idx x (mem_inter.mpr ⟨hx0, hx1⟩); omega
      · right; have := hD_idx x (mem_sdiff.mpr ⟨hx1, hx0⟩); omega
    · rw [secondOverlapFour_card, card_image_of_injective _ σ.injective, hc1]

/-! ### Class Partition Invariants and `genInitialSegMasks` Completeness -/

lemma splitClassByRow_eq_filters (r : Mask13) :
    ∀ (cls : List Nat),
      splitClassByRow r cls =
        (cls.filter (fun i => r.getIdx i), cls.filter (fun i => !r.getIdx i))
  | [] => rfl
  | i :: is => by
    simp only [splitClassByRow, List.filter_cons]
    rw [splitClassByRow_eq_filters r is]
    cases r.getIdx i <;> rfl

lemma splitClassByRow_perm (r : Mask13) :
    ∀ (cls : List Nat),
      ((splitClassByRow r cls).1 ++ (splitClassByRow r cls).2).Perm cls
  | [] => List.Perm.nil
  | i :: is => by
    simp only [splitClassByRow]
    have ih := splitClassByRow_perm r is
    cases r.getIdx i
    · exact List.perm_middle.trans (ih.cons i)
    · exact ih.cons i

lemma refineClassesByRow_flatten_perm (r : Mask13) :
    ∀ (classes : List (List Nat)),
      (refineClassesByRow r classes).flatten.Perm classes.flatten
  | [] => List.Perm.nil
  | cls :: rest => by
    unfold refineClassesByRow
    have hp := splitClassByRow_perm r cls
    have ih := refineClassesByRow_flatten_perm r rest
    generalize hsplit : splitClassByRow r cls = p at hp ⊢
    rcases p with ⟨p1, p2⟩
    cases p1 <;> cases p2 <;> simp only [List.flatten_cons, List.nil_append, List.append_nil] at hp ⊢
    · have hcls_nil : cls = [] := (List.Perm.nil_eq hp).symm
      rw [hcls_nil, List.nil_append]
      exact ih
    · exact hp.append ih
    · exact hp.append ih
    · rw [← List.append_assoc]
      exact hp.append ih

lemma mem_refineClassesByRow {r : Mask13} {classes : List (List Nat)} {c : List Nat}
    (hc : c ∈ refineClassesByRow r classes) :
    ∃ cls ∈ classes,
      (c = (splitClassByRow r cls).1 ∧ (∀ i ∈ c, r.getIdx i = true)) ∨
      (c = (splitClassByRow r cls).2 ∧ (∀ i ∈ c, r.getIdx i = false)) := by
  induction classes with
  | nil => simp [refineClassesByRow] at hc
  | cons cls rest ih =>
    unfold refineClassesByRow at hc
    have hflt := splitClassByRow_eq_filters r cls
    have h1 : ∀ i ∈ (splitClassByRow r cls).1, r.getIdx i = true := by
      intro i hi; rw [hflt] at hi; exact (List.mem_filter.mp hi).2
    have h2 : ∀ i ∈ (splitClassByRow r cls).2, r.getIdx i = false := by
      intro i hi; rw [hflt] at hi
      have := (List.mem_filter.mp hi).2
      simpa using this
    generalize hs : splitClassByRow r cls = p at hc h1 h2
    rcases p with ⟨p1, p2⟩
    cases p1 with
    | nil =>
      cases p2 with
      | nil =>
        rcases ih hc with ⟨cls0, hcls0, hprop⟩
        exact ⟨cls0, List.mem_cons_of_mem _ hcls0, hprop⟩
      | cons b bs =>
        rcases List.mem_cons.mp hc with rfl | hrest
        · exact ⟨cls, List.mem_cons_self, Or.inr ⟨by rw [hs], h2⟩⟩
        · rcases ih hrest with ⟨cls0, hcls0, hprop⟩
          exact ⟨cls0, List.mem_cons_of_mem _ hcls0, hprop⟩
    | cons a as =>
      cases p2 with
      | nil =>
        rcases List.mem_cons.mp hc with rfl | hrest
        · exact ⟨cls, List.mem_cons_self, Or.inl ⟨by rw [hs], h1⟩⟩
        · rcases ih hrest with ⟨cls0, hcls0, hprop⟩
          exact ⟨cls0, List.mem_cons_of_mem _ hcls0, hprop⟩
      | cons b bs =>
        rcases List.mem_cons.mp hc with rfl | hmid
        · exact ⟨cls, List.mem_cons_self, Or.inl ⟨by rw [hs], h1⟩⟩
        · rcases List.mem_cons.mp hmid with rfl | hrest
          · exact ⟨cls, List.mem_cons_self, Or.inr ⟨by rw [hs], h2⟩⟩
          · rcases ih hrest with ⟨cls0, hcls0, hprop⟩
            exact ⟨cls0, List.mem_cons_of_mem _ hcls0, hprop⟩

lemma classesOfRowsAux_props :
    ∀ (rs : List Mask13) (init : List (List Nat)),
      init.flatten.Perm allIndexes13 →
      (∀ r ∈ rs, True) →
      (classesOfRowsAux rs init).flatten.Perm allIndexes13 ∧
      (∀ r, (r ∈ rs ∨ ∀ c0 ∈ init, ∃ b : Bool, ∀ i ∈ c0, r.getIdx i = b) →
        ∀ c ∈ classesOfRowsAux rs init, ∃ b : Bool, ∀ i ∈ c, r.getIdx i = b)
  | [], init, hperm, _ =>
    ⟨hperm, fun r hr => by
      rcases hr with hmem | hconst
      · cases hmem
      · exact hconst⟩
  | r0 :: rs, init, hperm, _ => by
    simp only [classesOfRowsAux]
    have hperm' : (refineClassesByRow r0 init).flatten.Perm allIndexes13 :=
      (refineClassesByRow_flatten_perm r0 init).trans hperm
    rcases classesOfRowsAux_props rs (refineClassesByRow r0 init) hperm' (fun _ _ => trivial) with
      ⟨hp_out, hconst_out⟩
    refine ⟨hp_out, fun r hr => hconst_out r ?_⟩
    rcases hr with hmem | hinit_const
    · rcases List.mem_cons.mp hmem with rfl | hrs
      · right
        intro c hc
        rcases mem_refineClassesByRow hc with ⟨_, _, ⟨_, ht⟩ | ⟨_, hf⟩⟩
        · exact ⟨true, ht⟩
        · exact ⟨false, hf⟩
      · exact Or.inl hrs
    · right
      intro c hc
      rcases mem_refineClassesByRow hc with ⟨cls0, hcls0, ⟨heq, _⟩ | ⟨heq, _⟩⟩
      · rcases hinit_const cls0 hcls0 with ⟨b, hb⟩
        refine ⟨b, fun i hi => hb i ?_⟩
        rw [heq, splitClassByRow_eq_filters] at hi
        exact (List.mem_filter.mp hi).1
      · rcases hinit_const cls0 hcls0 with ⟨b, hb⟩
        refine ⟨b, fun i hi => hb i ?_⟩
        rw [heq, splitClassByRow_eq_filters] at hi
        exact (List.mem_filter.mp hi).1

lemma classesOfRows_props (rows : List Mask13) :
    (classesOfRows rows).flatten.Perm allIndexes13 ∧
    (∀ r ∈ rows, ∀ c ∈ classesOfRows rows, ∃ b : Bool, ∀ i ∈ c, r.getIdx i = b) := by
  have hinit : ([allIndexes13] : List (List Nat)).flatten.Perm allIndexes13 := by
    simp [allIndexes13]
  rcases classesOfRowsAux_props rows [allIndexes13] hinit (fun _ _ => trivial) with ⟨hp, hc⟩
  exact ⟨hp, fun r hr => hc r (Or.inl hr)⟩

def setPrefixMask : List Nat → Nat → Mask13 → Mask13
  | _, 0, m => m
  | [], _ + 1, m => m
  | idx :: rest, k + 1, m => setPrefixMask rest k (Mask13.setTrue m idx)

lemma setPrefixMask_getIdx (j : Fin 13) :
    ∀ (cls : List Nat) (k : Nat) (m : Mask13),
      (∀ i ∈ cls, i < 13) →
      (setPrefixMask cls k m).getIdx j.val =
        (if j.val ∈ cls.take k then true else m.getIdx j.val)
  | _, 0, m, _ => by simp [setPrefixMask]
  | [], _ + 1, m, _ => by simp [setPrefixMask]
  | idx :: rest, k + 1, m, hlt => by
    simp only [setPrefixMask, List.take_succ_cons, List.mem_cons]
    rw [setPrefixMask_getIdx j rest k (Mask13.setTrue m idx)
      (fun i hi => hlt i (List.mem_cons_of_mem _ hi))]
    have hidx : idx < 13 := hlt idx List.mem_cons_self
    let idxf : Fin 13 := ⟨idx, hidx⟩
    have hidxf : idxf.val = idx := rfl
    rw [← hidxf, setTrue_getIdx m idxf j]
    have hj_val : (j.val = idxf.val) ↔ (j = idxf) := Fin.val_inj
    by_cases hj : j = idxf
    · subst hj
      simp only [ true_or, ↓reduceIte, ite_self ]
    · have hne : j.val ≠ idxf.val := fun hv => hj (hj_val.mp hv)
      by_cases htake : j.val ∈ rest.take k <;>
        simp only [htake, hj, hne, false_or, ↓reduceIte]

lemma mem_extendByClass_of_le :
    ∀ (cls : List Nat) (t rem : Nat) (m : Mask13) (k : Mask13 → Nat → List Mask13),
      t ≤ cls.length → t ≤ rem →
      ∀ {y : Mask13}, y ∈ k (setPrefixMask cls t m) (rem - t) →
        y ∈ extendByClass cls m rem k
  | cls, 0, rem, m, k, _, _, _, hy => by
    cases cls with
    | nil => simpa [setPrefixMask, extendByClass] using hy
    | cons idx rest =>
      cases rem with
      | zero => simpa [setPrefixMask, extendByClass] using hy
      | succ r =>
        simp only [setPrefixMask, Nat.sub_zero, extendByClass] at hy ⊢
        exact List.mem_append_left _ hy
  | [], _ + 1, _, _, _, hlen, _, _, _ => by simp at hlen
  | idx :: rest, t + 1, 0, _, _, _, hrem, _, _ => by omega
  | idx :: rest, t + 1, r + 1, m, k, hlen, hrem, _, hy => by
    simp only [List.length_cons] at hlen
    simp only [setPrefixMask, Nat.succ_sub_succ_eq_sub, extendByClass] at hy ⊢
    apply List.mem_append_right
    exact mem_extendByClass_of_le rest t r (Mask13.setTrue m idx) k
      (by omega) (by omega) hy

def reordClass (ms : Mask13) (cls : List Nat) : List Nat :=
  (splitClassByRow ms cls).1 ++ (splitClassByRow ms cls).2

lemma reordClass_perm (ms : Mask13) (cls : List Nat) :
    (reordClass ms cls).Perm cls :=
  splitClassByRow_perm ms cls

lemma reordClass_length (ms : Mask13) (cls : List Nat) :
    (reordClass ms cls).length = cls.length :=
  (reordClass_perm ms cls).length_eq

lemma map_reordClass_flatten_perm (ms : Mask13) :
    ∀ (classes : List (List Nat)),
      ((classes.map (reordClass ms)).flatten).Perm classes.flatten
  | [] => List.Perm.nil
  | cls :: rest => by
    simp only [List.map_cons, List.flatten_cons]
    exact (reordClass_perm ms cls).append (map_reordClass_flatten_perm ms rest)

def sumOnesClasses (ms : Mask13) : List (List Nat) → Nat
  | [] => 0
  | cls :: rest => (splitClassByRow ms cls).1.length + sumOnesClasses ms rest

lemma sumOnesClasses_eq_filter_length (ms : Mask13) :
    ∀ (classes : List (List Nat)),
      sumOnesClasses ms classes = (classes.flatten.filter (fun i => ms.getIdx i)).length
  | [] => rfl
  | cls :: rest => by
    simp only [sumOnesClasses, List.flatten_cons, List.filter_append, List.length_append]
    rw [splitClassByRow_eq_filters ms cls, sumOnesClasses_eq_filter_length ms rest]

lemma classes_step_induction (ms : Mask13) (σ : Equiv.Perm (Fin 13)) :
    ∀ (classes : List (List Nat)) (m_acc : Mask13),
      (∀ i ∈ classes.flatten, i < 13) →
      classes.flatten.Nodup →
      (∀ i ∈ classes.flatten, m_acc.getIdx i = false) →
      (∀ j : Nat, (hj : j < (classes.flatten).length) →
        σ (toFin13 (((classes.map (reordClass ms)).flatten)[j]'(by
          rw [(map_reordClass_flatten_perm ms classes).length_eq]; exact hj))) =
        toFin13 ((classes.flatten)[j]'hj)) →
      (∃ m_out ∈ genInitialSegFrom classes m_acc (sumOnesClasses ms classes),
        (∀ i : Fin 13,
          i.val ∈ classes.flatten →
            (m_out.getIdx i.val = decide (i ∈ (maskToFinset ms).image σ))) ∧
        (∀ i : Fin 13,
          i.val ∉ classes.flatten →
            m_out.getIdx i.val = m_acc.getIdx i.val)) ∧
      (∀ cls ∈ classes, ∀ x ∈ cls, ∃ y ∈ cls, σ (toFin13 x) = toFin13 y)
  | [], m_acc, _, _, _, _ => by
    refine ⟨⟨m_acc, ?_, ?_, ?_⟩, ?_⟩
    · simp [sumOnesClasses, genInitialSegFrom]
    · intro i hi; simp at hi
    · intro _ _; rfl
    · intro cls hcls; simp at hcls
  | cls :: rest, m_acc, hlt, hnd, hm_false, hσ_align => by
    simp only [List.flatten_cons, List.nodup_append] at hlt hnd hm_false
    rcases hnd with ⟨hnd_cls, hnd_rest, hdisj⟩
    have hlt_cls : ∀ i ∈ cls, i < 13 := fun i hi => hlt i (List.mem_append_left _ hi)
    have hlt_rest : ∀ i ∈ rest.flatten, i < 13 := fun i hi => hlt i (List.mem_append_right _ hi)
    have hreord_len : (reordClass ms cls).length = cls.length := reordClass_length ms cls
    have hσ_head : ∀ (t : Nat) (ht : t < cls.length),
        σ (toFin13 ((reordClass ms cls)[t]'(by omega))) = toFin13 (cls[t]'ht) := by
      intro t ht
      have hj : t < ((cls :: rest).flatten).length := by
        rw [List.flatten_cons, List.length_append]; omega
      have h1 := hσ_align t hj
      have hL : ((cls :: rest).map (reordClass ms)).flatten[t]'(by
          rw [(map_reordClass_flatten_perm ms (cls :: rest)).length_eq]; exact hj) =
          (reordClass ms cls)[t]'(by omega) := by
        simp only [List.map_cons, List.flatten_cons]
        exact List.getElem_append_left (by omega)
      have hR : ((cls :: rest).flatten)[t]'hj = cls[t]'ht := by
        simp only [List.flatten_cons]
        exact List.getElem_append_left ht
      rw [hL, hR] at h1
      exact h1
    have hσ_tail : ∀ (j : Nat) (hj : j < rest.flatten.length),
        σ (toFin13 (((rest.map (reordClass ms)).flatten)[j]'(by
          rw [(map_reordClass_flatten_perm ms rest).length_eq]; exact hj))) =
        toFin13 ((rest.flatten)[j]'hj) := by
      intro j hj
      have hk : cls.length + j < ((cls :: rest).flatten).length := by
        rw [List.flatten_cons, List.length_append]; omega
      have h1 := hσ_align (cls.length + j) hk
      have hL : ((cls :: rest).map (reordClass ms)).flatten[cls.length + j]'(by
          rw [(map_reordClass_flatten_perm ms (cls :: rest)).length_eq]; exact hk) =
          ((rest.map (reordClass ms)).flatten)[j]'(by
            rw [(map_reordClass_flatten_perm ms rest).length_eq]; exact hj) := by
        simp only [List.map_cons, List.flatten_cons]
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      have hR : ((cls :: rest).flatten)[cls.length + j]'hk = (rest.flatten)[j]'hj := by
        simp only [List.flatten_cons]
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        congr 1; omega
      rw [hL, hR] at h1
      exact h1
    let p1 := (splitClassByRow ms cls).1
    let p2 := (splitClassByRow ms cls).2
    let k_cls := p1.length
    have hk_le_cls : k_cls ≤ cls.length := by
      have : p1.length + p2.length = cls.length := by
        have := reordClass_length ms cls
        simpa [reordClass, p1, p2, List.length_append] using this
      omega
    let m_next := setPrefixMask cls k_cls m_acc
    have hm_next_rest : ∀ i ∈ rest.flatten, m_next.getIdx i = false := by
      intro i hi
      have hi13 : i < 13 := hlt_rest i hi
      let ifin : Fin 13 := ⟨i, hi13⟩
      have hifin : ifin.val = i := rfl
      rw [← hifin, setPrefixMask_getIdx ifin cls k_cls m_acc hlt_cls]
      have hnot_take : i ∉ cls.take k_cls := fun htk =>
        hdisj i (List.mem_of_mem_take htk) i hi rfl
      simp only [hifin, hnot_take, ↓reduceIte]
      exact hm_false i (List.mem_append_right _ hi)
    rcases classes_step_induction ms σ rest m_next hlt_rest hnd_rest hm_next_rest hσ_tail with
      ⟨⟨m_out, hm_out_mem, hm_out_in, hm_out_out⟩, hstab_rest⟩
    have hm_out_in_ext : m_out ∈ genInitialSegFrom (cls :: rest) m_acc
        (sumOnesClasses ms (cls :: rest)) := by
      simp only [sumOnesClasses, genInitialSegFrom]
      apply mem_extendByClass_of_le cls k_cls (k_cls + sumOnesClasses ms rest) m_acc
        (fun m' r' => genInitialSegFrom rest m' r') hk_le_cls (Nat.le_add_right _ _)
      simpa using hm_out_mem
    have hcls_bits : ∀ (t : Nat) (ht : t < cls.length),
        m_next.getIdx (cls[t]'ht) = decide (toFin13 (cls[t]'ht) ∈ (maskToFinset ms).image σ) := by
      intro t ht
      have hct13 : cls[t]'ht < 13 := hlt_cls _ (List.getElem_mem ht)
      have htf_eq : (toFin13 (cls[t]'ht)).val = cls[t]'ht := toFin13_val hct13
      rw [← htf_eq, setPrefixMask_getIdx (toFin13 (cls[t]'ht)) cls k_cls m_acc hlt_cls, htf_eq]
      by_cases htk : t < k_cls
      · have hin_take : cls[t]'ht ∈ cls.take k_cls := by
          have htl : (cls.take k_cls).length = k_cls :=
            List.length_take_of_le hk_le_cls
          have hget_tk : (cls.take k_cls)[t]'(by omega) = cls[t]'ht :=
            List.getElem_take
          rw [← hget_tk]
          exact List.getElem_mem (by omega)
        simp only [hin_take, ↓reduceIte]
        have hp1_prop : ∀ x ∈ p1, x ∈ cls ∧ ms.getIdx x = true := by
          intro x hx
          dsimp [p1] at hx
          rw [splitClassByRow_eq_filters] at hx
          exact List.mem_filter.mp hx
        have hre_t : (reordClass ms cls)[t]'(by omega) = p1[t]'htk := by
          unfold reordClass
          exact List.getElem_append_left htk
        have hp1_mem : p1[t]'htk ∈ p1 := List.getElem_mem htk
        have hp1_true : ms.getIdx (p1[t]'htk) = true := (hp1_prop _ hp1_mem).2
        have hp1_lt13 : p1[t]'htk < 13 := hlt_cls _ (hp1_prop _ hp1_mem).1
        have hin_img : toFin13 (cls[t]'ht) ∈ (maskToFinset ms).image σ := by
          rw [← hσ_head t ht, hre_t]
          apply mem_image_of_mem
          rw [mem_maskToFinset, toFin13_val hp1_lt13]
          exact hp1_true
        simp [hin_img]
      · have hnot_take : cls[t]'ht ∉ cls.take k_cls := by
          intro hin
          rcases List.mem_iff_getElem.mp hin with ⟨s, hs, hseq⟩
          rw [List.getElem_take] at hseq
          have hst : s = t := (hnd_cls.getElem_inj_iff).mp hseq
          have htl : (cls.take k_cls).length = k_cls := List.length_take_of_le hk_le_cls
          omega
        simp only [hnot_take, ↓reduceIte, hm_false _ (List.mem_append_left _ (List.getElem_mem ht))]
        have hp2_prop : ∀ x ∈ p2, x ∈ cls ∧ ms.getIdx x = false := by
          intro x hx
          dsimp [p2] at hx
          rw [splitClassByRow_eq_filters] at hx
          rcases List.mem_filter.mp hx with ⟨hxc, hnx⟩
          exact ⟨hxc, by simpa using hnx⟩
        have hs_lt : t - k_cls < p2.length := by
          have : k_cls + p2.length = cls.length := by
            have := reordClass_length ms cls
            simpa [reordClass, k_cls, p1, p2, List.length_append] using this
          omega
        have hre_t : (reordClass ms cls)[t]'(by omega) = p2[t - k_cls]'hs_lt := by
          have hlen_re : t < (p1 ++ p2).length := by
            change t < (reordClass ms cls).length; omega
          have hget : (p1 ++ p2)[t]'hlen_re = p2[t - p1.length]'hs_lt :=
            List.getElem_append_right (by omega)
          exact hget
        have hp2_mem : p2[t - k_cls]'hs_lt ∈ p2 := List.getElem_mem hs_lt
        have hp2_false : ms.getIdx (p2[t - k_cls]'hs_lt) = false := (hp2_prop _ hp2_mem).2
        have hp2_lt13 : p2[t - k_cls]'hs_lt < 13 := hlt_cls _ (hp2_prop _ hp2_mem).1
        have hnot_img : toFin13 (cls[t]'ht) ∉ (maskToFinset ms).image σ := by
          rw [← hσ_head t ht, hre_t]
          intro hin
          rcases mem_image.mp hin with ⟨z, hz, hzeq⟩
          have hz_eq := σ.injective hzeq
          subst hz_eq
          rw [mem_maskToFinset, toFin13_val hp2_lt13] at hz
          rw [hp2_false] at hz
          cases hz
        simp [hnot_img]
    refine ⟨⟨m_out, hm_out_in_ext, ?_, ?_⟩, ?_⟩
    · intro i hi
      rcases List.mem_append.mp hi with hicls | hirest
      · have hnot_rest : i.val ∉ rest.flatten := fun hr => hdisj i.val hicls i.val hr rfl
        rw [hm_out_out i hnot_rest]
        rcases List.mem_iff_getElem.mp hicls with ⟨t, ht, hteq⟩
        have h1 := hcls_bits t ht
        rw [hteq, toFin13_coe] at h1
        exact h1
      · exact hm_out_in i hirest
    · intro i hi
      have hnot_cls : i.val ∉ cls := fun hc => hi (List.mem_append_left _ hc)
      have hnot_rest : i.val ∉ rest.flatten := fun hr => hi (List.mem_append_right _ hr)
      rw [hm_out_out i hnot_rest, setPrefixMask_getIdx i cls k_cls m_acc hlt_cls]
      have hnot_take : i.val ∉ cls.take k_cls := fun htk =>
        hnot_cls (List.mem_of_mem_take htk)
      simp only [hnot_take, ↓reduceIte]
    · intro c hc x hx
      rcases List.mem_cons.mp hc with rfl | hcrest
      · have hx_re : x ∈ reordClass ms c := (reordClass_perm ms c).mem_iff.mpr hx
        rcases List.mem_iff_getElem.mp hx_re with ⟨t, ht, rfl⟩
        have ht_cls : t < c.length := by rw [← reordClass_length ms c]; exact ht
        exact ⟨c[t]'ht_cls, List.getElem_mem ht_cls, hσ_head t ht_cls⟩
      · exact hstab_rest c hcrest x hx

lemma exists_perm_mem_genInitialSegMasks (rows : List Mask13) {s : Finset (Fin 13)}
    (hs_card : s.card = 6) :
    ∃ σ : Equiv.Perm (Fin 13),
      (∀ r ∈ rows, (maskToFinset r).image σ = maskToFinset r) ∧
      finsetToMask (s.image σ) ∈ genInitialSegMasks (classesOfRows rows) := by
  let classes := classesOfRows rows
  let ms := finsetToMask s
  rcases classesOfRows_props rows with ⟨hperm_all, hconst_rows⟩
  have hall_nd : allIndexes13.Nodup := by decide
  have hall_len : allIndexes13.length = 13 := by decide
  have hall_mem : ∀ i : Nat, i ∈ allIndexes13 ↔ i < 13 := by
    intro i
    have hr : allIndexes13 = List.range 13 := by decide
    rw [hr, List.mem_range]
  have hu_nat_nd : classes.flatten.Nodup := hperm_all.nodup_iff.mpr hall_nd
  have hu_nat_len : classes.flatten.length = 13 := by rw [hperm_all.length_eq, hall_len]
  have hu_nat_mem : ∀ i : Nat, i ∈ classes.flatten ↔ i < 13 :=
    fun i => hperm_all.mem_iff.trans (hall_mem i)
  have hlt_all : ∀ i ∈ classes.flatten, i < 13 := fun i hi => (hu_nat_mem i).mp hi
  have hv_perm : ((classes.map (reordClass ms)).flatten).Perm allIndexes13 :=
    (map_reordClass_flatten_perm ms classes).trans hperm_all
  have hv_nat_nd : ((classes.map (reordClass ms)).flatten).Nodup :=
    hv_perm.nodup_iff.mpr hall_nd
  have hv_nat_len : ((classes.map (reordClass ms)).flatten).length = 13 := by
    rw [hv_perm.length_eq, hall_len]
  have hv_lt_all : ∀ i ∈ (classes.map (reordClass ms)).flatten, i < 13 :=
    fun i hi => (hall_mem i).mp (hv_perm.mem_iff.mp hi)
  let u := classes.flatten.map toFin13
  let v := ((classes.map (reordClass ms)).flatten).map toFin13
  have hu_len : u.length = 13 := by dsimp [u]; rw [List.length_map, hu_nat_len]
  have hv_len : v.length = 13 := by dsimp [v]; rw [List.length_map, hv_nat_len]
  have hu_nd : u.Nodup :=
    hu_nat_nd.map_on (fun a ha b hb hab => toFin13_inj (hlt_all a ha) (hlt_all b hb) hab)
  have hv_nd : v.Nodup :=
    hv_nat_nd.map_on (fun a ha b hb hab => toFin13_inj (hv_lt_all a ha) (hv_lt_all b hb) hab)
  let σ := permOfTwoLists13 v u hv_len hv_nd hu_len hu_nd
  have hσ_align : ∀ (j : Nat) (hj : j < classes.flatten.length),
      σ (toFin13 (((classes.map (reordClass ms)).flatten)[j]'(by
        rw [(map_reordClass_flatten_perm ms classes).length_eq]; exact hj))) =
      toFin13 ((classes.flatten)[j]'hj) := by
    intro j hj
    have hj13 : j < 13 := by omega
    have h1 := permOfTwoLists13_getElem v u hv_len hv_nd hu_len hu_nd j hj13
    have hget_v : v[j]'(by omega) =
        toFin13 (((classes.map (reordClass ms)).flatten)[j]'(by
          rw [(map_reordClass_flatten_perm ms classes).length_eq]; exact hj)) := by
      dsimp [v]; exact List.getElem_map _
    have hget_u : u[j]'(by omega) = toFin13 ((classes.flatten)[j]'hj) := by
      dsimp [u]; exact List.getElem_map _
    rw [hget_v, hget_u] at h1
    exact h1
  have hm_false : ∀ i ∈ classes.flatten, Mask13.empty.getIdx i = false :=
    fun i _ => getIdx_empty i
  rcases classes_step_induction ms σ classes Mask13.empty hlt_all hu_nat_nd hm_false hσ_align with
    ⟨⟨m_out, hm_out_mem, hm_out_in, _⟩, hstab_cls⟩
  have hsum_eq6 : sumOnesClasses ms classes = 6 := by
    rw [sumOnesClasses_eq_filter_length, (hperm_all.filter _).length_eq]
    have hcons_flt : ∀ (idx : Nat) (xs : List Nat),
        ((idx :: xs).filter (fun i => ms.getIdx i)).length =
          b2n (ms.getIdx idx) + (xs.filter (fun i => ms.getIdx i)).length := by
      intro idx xs
      rw [List.filter_cons]
      cases ms.getIdx idx <;> simp [b2n]
      omega
    have hflt_eq : (allIndexes13.filter (fun i => ms.getIdx i)).length =
        Mask13.interCount ms ms := by
      dsimp [allIndexes13]
      repeat rw [hcons_flt]
      simp only [List.filter_nil, List.length_nil, Nat.add_zero]
      cases ms
      simp only [Mask13.interCount, Mask13.getIdx, Bool.and_self]
      omega
    rw [hflt_eq, interCount_self_eq_card, maskToFinset_finsetToMask, hs_card]
  have hm_out_eq : m_out = finsetToMask (s.image σ) := by
    apply mask13_ext
    intro i
    have hi_mem : i.val ∈ classes.flatten := (hu_nat_mem i.val).mpr i.isLt
    rw [hm_out_in i hi_mem, maskToFinset_finsetToMask, getIdx_finsetToMask]
  refine ⟨σ, ?_, ?_⟩
  · intro r hr
    apply eq_of_subset_of_card_le
    · intro z hz
      rcases mem_image.mp hz with ⟨x, hx, rfl⟩
      have hx_in : x.val ∈ classes.flatten := (hu_nat_mem x.val).mpr x.isLt
      rcases List.mem_flatten.mp hx_in with ⟨cls, hcls, hx_cls⟩
      rcases hstab_cls cls hcls x.val hx_cls with ⟨y, hy_cls, hσxy⟩
      rcases hconst_rows r hr cls hcls with ⟨b, hb⟩
      have hy13 : y < 13 := hlt_all y (List.mem_flatten.mpr ⟨cls, hcls, hy_cls⟩)
      rw [toFin13_coe] at hσxy
      rw [hσxy, mem_maskToFinset, toFin13_val hy13, hb y hy_cls, ← hb x.val hx_cls]
      exact (mem_maskToFinset r x).mp hx
    · rw [card_image_of_injective _ σ.injective]
  · unfold genInitialSegMasks
    rwa [← hm_out_eq, ← hsum_eq6]

/-! ### Main DAG Induction and Non-Existence of `ValidSevenSixProfile` -/

def NodeRefuted (rows : List Mask13) : Prop :=
  ∀ L C : Finset (Finset (Fin 13)),
    ValidSevenSixProfile L C →
    rows.Nodup →
    (∀ r ∈ rows, maskToFinset r ∈ L) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b →
      (a ∩ b).card = 3 ∨
      (a ∈ (rows.map maskToFinset).toFinset ∧ b ∈ (rows.map maskToFinset).toFinset)) →
    False

lemma nthDagNode_mem :
    ∀ (ns : List DagNode) (off : Nat) {target : DagNode},
      nthDagNode ns off = some target → target ∈ ns
  | [], _, _, h => by simp [nthDagNode] at h
  | x :: _, 0, _, h => by
    simp only [nthDagNode, Option.some.injEq] at h
    subst h
    exact List.mem_cons_self
  | _ :: xs, n + 1, _, h =>
    List.mem_cons_of_mem _ (nthDagNode_mem xs n h)

lemma checkDagAux_nodup_of_mem (masks6 : List Mask13) :
    ∀ (dag : List DagNode), checkDagAux masks6 dag = true →
      ∀ node ∈ dag, node.rows.Nodup
  | [], _, node, hmem => by cases hmem
  | n :: ns, h, node, hmem => by
    simp only [checkDagAux, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with rfl | hns
    · unfold checkNode at h
      simp only [Bool.and_eq_true, pairwiseNeMasks_iff] at h
      exact h.1.1.2
    · exact checkDagAux_nodup_of_mem masks6 ns h.2 node hns

lemma checkCandsLoop_at_mem {rows : List Mask13} {rowCounts : Counts13}
    {baseComps : List Mask13} {edges : List DagEdge} {suffix : List DagNode} :
    ∀ {cands : List Mask13} {x : Mask13},
      checkCandsLoop rows rowCounts baseComps edges suffix cands = true →
      x ∈ cands →
      allInter3 x rows = true →
      allPairsMeet3 x rows = true →
      earlyDemandCounts (Counts13.addMask x rowCounts) = true →
      compAvailCounts (Counts13.addMask x rowCounts)
        (countStepComps rows x baseComps Counts13.zero) = true →
      checkEdgeMatch rows x suffix edges = true
  | [], _, _, hx, _, _, _, _ => by cases hx
  | y :: ys, x, hloop, hx, hi3, hpm3, hed, hca => by
    simp only [checkCandsLoop, Bool.and_eq_true] at hloop
    rcases List.mem_cons.mp hx with rfl | hys
    · have h1 := hloop.1
      simp only [hi3, hpm3, hed, hca, and_self, ↓reduceIte] at h1
      exact h1
    · exact checkCandsLoop_at_mem hloop.2 hys hi3 hpm3 hed hca

lemma checkEdgeMatch_extract {rows : List Mask13} {cand : Mask13} {suffix : List DagNode} :
    ∀ {edges : List DagEdge},
      checkEdgeMatch rows cand suffix edges = true →
      ∃ (e : DagEdge) (target : DagNode),
        e.cand = cand ∧
        nthDagNode suffix e.offset = some target ∧
        ColPerm13.valid13 e.fwd = true ∧
        ColPerm13.valid13 e.inv = true ∧
        ColPerm13.isLeftInv e.fwd e.inv = true ∧
        ColPerm13.isLeftInv e.inv e.fwd = true ∧
        (∀ m ∈ mapPermByInv e.inv (cand :: rows), m ∈ target.rows) ∧
        (∀ m ∈ target.rows, m ∈ mapPermByInv e.inv (cand :: rows))
  | [], h => by simp [checkEdgeMatch] at h
  | e :: es, h => by
    unfold checkEdgeMatch at h
    cases hbeq : Mask13.beq e.cand cand
    · simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
      exact checkEdgeMatch_extract h
    · simp only [hbeq, ↓reduceIte] at h
      have hcand : e.cand = cand := (Mask13.beq_iff _ _).mp hbeq
      cases hnth : nthDagNode suffix e.offset with
      | none => rw [hnth] at h; cases h
      | some target =>
        rw [hnth] at h
        dsimp only at h
        simp only [Bool.and_eq_true, allInMaskList_iff, and_assoc] at h
        rcases h with ⟨hfwd, hinv, hli, hri, _, hm1, hm2⟩
        exact ⟨e, target, hcand, hnth, hfwd, hinv, hli, hri, hm1, hm2⟩

lemma checkDagAux_sound (masks6 : List Mask13) (hmasks : masks6 = allMasks6) :
    ∀ (dag : List DagNode), checkDagAux masks6 dag = true →
      ∀ node ∈ dag, NodeRefuted node.rows
  | [], _, node, hmem => by cases hmem
  | node :: ns, hdag, q, hq => by
    simp only [checkDagAux, Bool.and_eq_true] at hdag
    rcases hdag with ⟨hnode, hns⟩
    rcases List.mem_cons.mp hq with hq_eq | hq_ns
    · subst q
      intro L C hp hnodup hrows_sub hdich
      unfold checkNode at hnode
      have hwith : ∀ (xs : List Mask13) (k : List Mask13 → Bool),
          withForcedMasks xs k = k xs := by
        intro xs k; cases xs <;> rfl
      rw [hwith] at hnode
      simp only [Bool.and_eq_true, Nat.ble_eq, and_assoc] at hnode
      rcases hnode with ⟨_, hlen_le6, _, hloop⟩
      let S_rows : Finset (Finset (Fin 13)) := (node.rows.map maskToFinset).toFinset
      have hS_rows_sub : S_rows ⊆ L := by
        intro s hs
        rw [List.mem_toFinset, List.mem_map] at hs
        rcases hs with ⟨r, hr, rfl⟩
        exact hrows_sub r hr
      have hS_rows_card : S_rows.card = node.rows.length := by
        rw [List.toFinset_card_of_nodup (hnodup.map maskToFinset_injective), List.length_map]
      have hdiff_ne : (L \ S_rows).Nonempty := by
        apply card_pos.mp
        have hadd := card_sdiff_add_card_eq_card hS_rows_sub
        rw [hS_rows_card, hp.card_L] at hadd
        omega
      rcases hdiff_ne with ⟨x0, hx0_diff⟩
      rcases mem_sdiff.mp hx0_diff with ⟨hx0_L, hx0_not_S⟩
      rcases exists_perm_mem_genInitialSegMasks node.rows (hp.card_mem_L x0 hx0_L) with
        ⟨σ, hσ_stab, hcand_mem⟩
      let L' := L.image (fun s => s.image σ)
      let C' := C.image (fun s => s.image σ)
      have hp' : ValidSevenSixProfile L' C' := hp.map_perm σ
      let cand := finsetToMask (x0.image σ)
      have hcand_set : maskToFinset cand = x0.image σ := maskToFinset_finsetToMask _
      have hcand_L' : maskToFinset cand ∈ L' := by
        rw [hcand_set]; exact mem_image_of_mem _ hx0_L
      have hrows_sub' : ∀ r ∈ node.rows, maskToFinset r ∈ L' := by
        intro r hr
        rw [← hσ_stab r hr]
        exact mem_image_of_mem _ (hrows_sub r hr)
      have hS_rows_img : S_rows.image (fun s => s.image σ) = S_rows := by
        ext u
        simp only [S_rows, mem_image, List.mem_toFinset, List.mem_map]
        constructor
        · rintro ⟨s, ⟨r, hr, rfl⟩, rfl⟩
          exact ⟨r, hr, (hσ_stab r hr).symm⟩
        · rintro ⟨r, hr, rfl⟩
          exact ⟨maskToFinset r, ⟨r, hr, rfl⟩, hσ_stab r hr⟩
      have hcand_not_S : maskToFinset cand ∉ S_rows := by
        intro hin
        rw [hcand_set, ← hS_rows_img] at hin
        rcases mem_image.mp hin with ⟨s, hs, hseq⟩
        have hsx : s = x0 := image_perm_inj σ hseq
        subst hsx
        exact hx0_not_S hs
      have hcand_not_rows : cand ∉ node.rows := by
        intro hr
        apply hcand_not_S
        simp only [S_rows, List.mem_toFinset, List.mem_map]
        exact ⟨cand, hr, rfl⟩
      have hdich' : ∀ a ∈ L', ∀ b ∈ L', a ≠ b →
          (a ∩ b).card = 3 ∨ (a ∈ S_rows ∧ b ∈ S_rows) := by
        intro a ha b hb hab
        rcases mem_image.mp ha with ⟨a0, ha0, rfl⟩
        rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩
        rcases hdich a0 ha0 b0 hb0 (fun h => hab (by rw [h])) with h3 | ⟨haS, hbS⟩
        · left
          rw [image_perm_inter, card_image_of_injective _ σ.injective]
          exact h3
        · right
          rw [← hS_rows_img]
          exact ⟨mem_image_of_mem _ haS, mem_image_of_mem _ hbS⟩
      have hi3 : allInter3 cand node.rows = true := by
        apply allInter3_of_forall
        intro r hr
        have hr_S : maskToFinset r ∈ S_rows := by
          simp only [S_rows, List.mem_toFinset, List.mem_map]
          exact ⟨r, hr, rfl⟩
        have hne : maskToFinset r ≠ maskToFinset cand :=
          fun heq => hcand_not_S (heq ▸ hr_S)
        rcases hdich' (maskToFinset r) (hrows_sub' r hr) (maskToFinset cand) hcand_L' hne with
          h3 | ⟨_, hcS⟩
        · exact h3
        · exact False.elim (hcand_not_S hcS)
      have hpm3 : allPairsMeet3 cand node.rows = true := by
        apply allPairsMeet3_of_forall
        intro r1 hr1 r2 hr2
        exact hp'.threeWise_L (maskToFinset cand) hcand_L'
          (maskToFinset r1) (hrows_sub' r1 hr1)
          (maskToFinset r2) (hrows_sub' r2 hr2)
      have hed : earlyDemandCounts
          (Counts13.addMask cand (sumMaskCounts node.rows Counts13.zero)) = true := by
        have hsum_cons : Counts13.addMask cand (sumMaskCounts node.rows Counts13.zero) =
            sumMaskCounts (node.rows ++ [cand]) Counts13.zero := by
          have haux : ∀ (ms : List Mask13) (acc : Counts13),
              sumMaskCounts (ms ++ [cand]) acc = Counts13.addMask cand (sumMaskCounts ms acc) := by
            intro ms
            induction ms with
            | nil => intro acc; rfl
            | cons m ms ih => intro acc; exact ih (Counts13.addMask m acc)
          exact (haux node.rows Counts13.zero).symm
        rw [hsum_cons]
        have hnd_app : (node.rows ++ [cand]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnodup, List.nodup_singleton cand, ?_⟩
          intro a ha b hb hab
          rw [List.mem_singleton] at hb
          subst hb
          subst hab
          exact hcand_not_rows ha
        apply earlyDemandCounts_of_profile hp' hnd_app
        intro m hm
        rcases List.mem_append.mp hm with hr | hsing
        · exact hrows_sub' m hr
        · rw [List.mem_singleton.mp hsing]; exact hcand_L'
      have hbase_mem : ∀ c : Mask13, c ∈ allMasks6 → allInter3 c node.rows = true →
          allPairsMeetComp c node.rows = true →
          c ∈ filterValidCompsAcc node.rows masks6 [] := by
        intro c hc1 hc2 hc3
        rw [hmasks]
        exact mem_filterValidCompsAcc node.rows allMasks6 [] c (Or.inr ⟨hc1, hc2, hc3⟩)
      have hca : compAvailCounts
          (Counts13.addMask cand (sumMaskCounts node.rows Counts13.zero))
          (countStepComps node.rows cand (filterValidCompsAcc node.rows masks6 [])
            Counts13.zero) = true :=
        compAvailCounts_of_profile hp' hnodup hrows_sub' hcand_L' hcand_not_rows hbase_mem
      have hedge_ok : checkEdgeMatch node.rows cand ns node.edges = true :=
        checkCandsLoop_at_mem hloop hcand_mem hi3 hpm3 hed hca
      rcases checkEdgeMatch_extract hedge_ok with
        ⟨e, target, _, hnth, hfwd, hinv, hli, hri, hm_to_t, ht_to_m⟩
      have htarget_mem : target ∈ ns := nthDagNode_mem ns e.offset hnth
      have htarget_nd : target.rows.Nodup := checkDagAux_nodup_of_mem masks6 ns hns target htarget_mem
      let τ := equivOfColPerm13 hfwd hinv hli hri
      let L'' := L'.image (fun s => s.image τ)
      let C'' := C'.image (fun s => s.image τ)
      have hp'' : ValidSevenSixProfile L'' C'' := hp'.map_perm τ
      have htarget_sub : ∀ m ∈ target.rows, maskToFinset m ∈ L'' := by
        intro m hm
        have hm_map := ht_to_m m hm
        rw [mapPermByInv_eq_map, List.mem_map] at hm_map
        rcases hm_map with ⟨orig, horig, rfl⟩
        rw [maskToFinset_permByInv hfwd hinv hli hri orig]
        apply mem_image_of_mem
        rcases List.mem_cons.mp horig with rfl | hr
        · exact hcand_L'
        · exact hrows_sub' orig hr
      have hdich'' : ∀ a ∈ L'', ∀ b ∈ L'', a ≠ b →
          (a ∩ b).card = 3 ∨
          (a ∈ (target.rows.map maskToFinset).toFinset ∧
           b ∈ (target.rows.map maskToFinset).toFinset) := by
        intro a ha b hb hab
        rcases mem_image.mp ha with ⟨a1, ha1, rfl⟩
        rcases mem_image.mp hb with ⟨b1, hb1, rfl⟩
        rcases hdich' a1 ha1 b1 hb1 (fun h => hab (by rw [h])) with h3 | ⟨haS, hbS⟩
        · left
          rw [image_perm_inter, card_image_of_injective _ τ.injective]
          exact h3
        · right
          have hin_t : ∀ s ∈ S_rows, s.image τ ∈ (target.rows.map maskToFinset).toFinset := by
            intro s hs
            rw [List.mem_toFinset, List.mem_map] at hs ⊢
            rcases hs with ⟨r, hr, rfl⟩
            have hm_in : Mask13.permByInv e.inv r ∈ target.rows := by
              apply hm_to_t
              rw [mapPermByInv_eq_map, List.mem_map]
              exact ⟨r, List.mem_cons_of_mem cand hr, rfl⟩
            exact ⟨Mask13.permByInv e.inv r, hm_in, maskToFinset_permByInv hfwd hinv hli hri r⟩
          exact ⟨hin_t a1 haS, hin_t b1 hbS⟩
      exact checkDagAux_sound masks6 hmasks ns hns target htarget_mem
        L'' C'' hp'' htarget_nd htarget_sub hdich''
    · exact checkDagAux_sound masks6 hmasks ns hns q hq_ns

lemma checkDag_sound {dag : List DagNode} (h : checkDag dag = true) :
    ∀ node ∈ dag, NodeRefuted node.rows := by
  unfold checkDag at h
  have hwith : withForcedMasks allMasks6 (fun masks6 => checkDagAux masks6 dag) =
      checkDagAux allMasks6 dag := by
    cases allMasks6 <;> rfl
  rw [hwith] at h
  exact checkDagAux_sound allMasks6 rfl dag h

/-- **Main Combinatorial Obstruction**: No `ValidSevenSixProfile L C` exists on `Fin 13`. -/
theorem no_valid_seven_light_six_heavy_profile :
    ∀ L C : Finset (Finset (Fin 13)), ¬ ValidSevenSixProfile L C := by
  intro L C hp
  rcases hp.light_pair_dichotomy with ⟨l0, hl0, l1, hl1, hne01, hov3 | hov4, hrest⟩
  · rcases exists_perm_two_rows (hp.card_mem_L l0 hl0) (hp.card_mem_L l1 hl1) hov3 (by omega) with
      ⟨σ, h0, h1_3, _⟩
    have h1 := h1_3 rfl
    let L' := L.image (fun s => s.image σ)
    let C' := C.image (fun s => s.image σ)
    have hp' : ValidSevenSixProfile L' C' := hp.map_perm σ
    rcases uniformOverlapDag_head_rows with ⟨e0, rest, hdag_eq⟩
    have href : NodeRefuted [Mask13.firstSix, Mask13.secondOverlapThree] := by
      have hall := checkDag_sound uniformOverlapDag_valid
      rw [hdag_eq] at hall
      exact hall ⟨[Mask13.firstSix, Mask13.secondOverlapThree], e0⟩ List.mem_cons_self
    have hnd : ([Mask13.firstSix, Mask13.secondOverlapThree] : List Mask13).Nodup := by
      rw [ ← pairwiseNeMasks_iff]; decide
    apply href L' C' hp' hnd
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [← h0]; exact mem_image_of_mem _ hl0
      · rw [← h1]; exact mem_image_of_mem _ hl1
    · intro a ha b hb hab
      left
      rcases mem_image.mp ha with ⟨a0, ha0, rfl⟩
      rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩
      rw [image_perm_inter, card_image_of_injective _ σ.injective]
      have hne0 : a0 ≠ b0 := fun h => hab (by rw [h])
      by_cases hpair : ({a0, b0} : Finset (Finset (Fin 13))) = {l0, l1}
      · have hcard_eq : (a0 ∩ b0).card = (l0 ∩ l1).card := by
          have ha_in : a0 ∈ ({l0, l1} : Finset _) := by rw [← hpair]; simp
          have hb_in : b0 ∈ ({l0, l1} : Finset _) := by rw [← hpair]; simp
          simp only [mem_insert, mem_singleton] at ha_in hb_in
          rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
          · exact False.elim (hne0 rfl)
          · rfl
          · rw [inter_comm]
          · exact False.elim (hne0 rfl)
        rw [hcard_eq, hov3]
      · exact hrest a0 ha0 b0 hb0 hne0 hpair
  · rcases exists_perm_two_rows (hp.card_mem_L l0 hl0) (hp.card_mem_L l1 hl1) hov4 (by omega) with
      ⟨σ, h0, _, h1_4⟩
    have h1 := h1_4 rfl
    let L' := L.image (fun s => s.image σ)
    let C' := C.image (fun s => s.image σ)
    have hp' : ValidSevenSixProfile L' C' := hp.map_perm σ
    rcases fourOverlapDag_head_rows with ⟨e0, rest, hdag_eq⟩
    have href : NodeRefuted [Mask13.firstSix, Mask13.secondOverlapFour] := by
      have hall := checkDag_sound fourOverlapDag_valid
      rw [hdag_eq] at hall
      exact hall ⟨[Mask13.firstSix, Mask13.secondOverlapFour], e0⟩ List.mem_cons_self
    have hnd : ([Mask13.firstSix, Mask13.secondOverlapFour] : List Mask13).Nodup := by
      rw [← pairwiseNeMasks_iff]; decide
    apply href L' C' hp' hnd
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [← h0]; exact mem_image_of_mem _ hl0
      · rw [← h1]; exact mem_image_of_mem _ hl1
    · intro a ha b hb hab
      rcases mem_image.mp ha with ⟨a0, ha0, rfl⟩
      rcases mem_image.mp hb with ⟨b0, hb0, rfl⟩
      have hne0 : a0 ≠ b0 := fun h => hab (by rw [h])
      by_cases hpair : ({a0, b0} : Finset (Finset (Fin 13))) = {l0, l1}
      · right
        have ha_in : a0 ∈ ({l0, l1} : Finset _) := by rw [← hpair]; simp
        have hb_in : b0 ∈ ({l0, l1} : Finset _) := by rw [← hpair]; simp
        simp only [mem_insert, mem_singleton] at ha_in hb_in
        simp only [List.map_cons, List.map_nil, List.mem_toFinset, List.mem_cons,
          List.not_mem_nil, or_false, ← h0, ← h1]
        exact ⟨ha_in.imp (congrArg (fun s : Finset (Fin 13) => s.image σ))
            (congrArg (fun s : Finset (Fin 13) => s.image σ)),
          hb_in.imp (congrArg (fun s : Finset (Fin 13) => s.image σ))
            (congrArg (fun s : Finset (Fin 13) => s.image σ))⟩
      · left
        rw [image_perm_inter, card_image_of_injective _ σ.injective]
        exact hrest a0 ha0 b0 hb0 hne0 hpair

end TruthMines.Results.TripleCoverings13Blocks
