module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import TruthMines.Results.ErdosMatchingNearPerfect.BoardOrbits

/-!
# Deterministic short-set completions, orbit-averaging bounds, and reduction to normalized board loads.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ErdosMatchingNearPerfect

open scoped BigOperators

/-! ### Board Decomposition Geometry and Deterministic Short-Set Completions -/

lemma boardG0_card (k : ℕ) : (boardG0 k).card = k - 1 := by
  dsimp [boardG0]
  rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]

lemma boardBlock_card (k : ℕ) (r : Fin k) : (boardBlock k r).card = k := by
  dsimp [boardBlock]
  have hinj : Function.Injective (fun y : Fin k => (Sum.inr (r, y) : BoardVert k)) := by
    intro y₁ y₂ h; exact (Prod.mk.inj (Sum.inr.inj h)).2
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

lemma boardG0_disjoint_block (k : ℕ) (r : Fin k) :
    Disjoint (boardG0 k) (boardBlock k r) := by
  rw [Finset.disjoint_left]
  intro u huG huB
  rcases Finset.mem_image.mp huG with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp huB with ⟨y, _, h⟩
  cases h

lemma boardBlock_disjoint (k : ℕ) {r₁ r₂ : Fin k} (hne : r₁ ≠ r₂) :
    Disjoint (boardBlock k r₁) (boardBlock k r₂) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rcases Finset.mem_image.mp hu₁ with ⟨y₁, _, rfl⟩
  rcases Finset.mem_image.mp hu₂ with ⟨y₂, _, h⟩
  exact hne (Prod.mk.inj (Sum.inr.inj h)).1.symm

lemma card_eq_res_add_sum_blocks (k : ℕ) (X : Finset (BoardVert k)) :
    X.card = boardRes k X + ∑ r : Fin k, (X ∩ boardBlock k r).card := by
  have hEq : X = (X ∩ boardG0 k) ∪ Finset.univ.biUnion (fun r : Fin k => X ∩ boardBlock k r) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ,
      true_and, boardG0, boardBlock, Finset.mem_image]
    constructor
    · intro hu
      cases u with
      | inl x => exact Or.inl ⟨hu, ⟨x, rfl⟩⟩
      | inr ry => exact Or.inr ⟨ry.1, hu, ⟨ry.2, rfl⟩⟩
    · rintro (⟨hu, _⟩ | ⟨r, hu, _⟩) <;> exact hu
  have hDisjOuter :
      Disjoint (X ∩ boardG0 k) (Finset.univ.biUnion (fun r : Fin k => X ∩ boardBlock k r)) := by
    rw [Finset.disjoint_left]
    intro u huG huU
    rcases Finset.mem_biUnion.mp huU with ⟨r, _, huB⟩
    exact Finset.disjoint_left.mp (boardG0_disjoint_block k r)
      (Finset.mem_inter.mp huG).2 (Finset.mem_inter.mp huB).2
  have hDisjInner :
      ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
        (fun r : Fin k => X ∩ boardBlock k r) := by
    intro r₁ _ r₂ _ hne
    exact (boardBlock_disjoint k hne).mono Finset.inter_subset_right Finset.inter_subset_right
  conv_lhs => rw [hEq]
  rw [Finset.card_union_of_disjoint hDisjOuter, Finset.card_biUnion hDisjInner]
  rfl

lemma assemble_row_slices {k : ℕ}
    (PG0 : Finset (BoardVert k)) (hPG0 : PG0 ⊆ boardG0 k)
    (PBlk : Fin k → Finset (BoardVert k)) (hPBlk : ∀ r, PBlk r ⊆ boardBlock k r) :
    let R := PG0 ∪ Finset.univ.biUnion PBlk
    R ∩ boardG0 k = PG0 ∧
    (∀ r : Fin k, R ∩ boardBlock k r = PBlk r) ∧
    R.card = PG0.card + ∑ r : Fin k, (PBlk r).card := by
  intro R
  have hRG0 : R ∩ boardG0 k = PG0 := by
    ext u
    simp only [R, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨huP | ⟨r, hur⟩, huG⟩
      · exact huP
      · exfalso
        exact Finset.disjoint_left.mp (boardG0_disjoint_block k r) huG (hPBlk r hur)
    · intro huP
      exact ⟨Or.inl huP, hPG0 huP⟩
  have hRBlk : ∀ r : Fin k, R ∩ boardBlock k r = PBlk r := by
    intro r
    ext u
    simp only [R, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨huP | ⟨r', hur'⟩, huB⟩
      · exfalso
        exact Finset.disjoint_left.mp (boardG0_disjoint_block k r) (hPG0 huP) huB
      · by_cases hrr' : r' = r
        · exact hrr' ▸ hur'
        · exfalso
          exact Finset.disjoint_left.mp (boardBlock_disjoint k hrr') (hPBlk r' hur') huB
    · intro hur
      exact ⟨Or.inr ⟨r, hur⟩, hPBlk r hur⟩
  refine ⟨hRG0, hRBlk, ?_⟩
  rw [card_eq_res_add_sum_blocks k R]
  dsimp [boardRes]
  rw [hRG0]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by rw [hRBlk r]

/-- Deterministic completion for Case `z > 0`: extends `T` to `T'` of size `k - 1` and
partitions the remainder of the board into `z + 1` sets of `TypeF k` and `k - 1 - z` sets
of `TypeJ k`. -/
lemma exists_completion_pos_res {k : ℕ} (hk : 2 ≤ k)
    (T : Finset (BoardVert k)) (hd : T.card < k) (hz : 0 < boardRes k T) :
    ∃ (T' : Finset (BoardVert k)) (Row : Fin k → Finset (BoardVert k)),
      T ⊆ T' ∧
      T'.card = k - 1 ∧
      (∀ i : Fin k, Disjoint T' (Row i)) ∧
      (∀ i j : Fin k, i ≠ j → Disjoint (Row i) (Row j)) ∧
      ((Finset.univ.filter (fun i : Fin k => i.1 < k - 1 - boardRes k T)).card =
        k - 1 - boardRes k T) ∧
      ((Finset.univ.filter (fun i : Fin k => ¬ i.1 < k - 1 - boardRes k T)).card =
        boardRes k T + 1) ∧
      (∀ i : Fin k, i.1 < k - 1 - boardRes k T → Row i ∈ TypeJ k) ∧
      (∀ i : Fin k, ¬ i.1 < k - 1 - boardRes k T → Row i ∈ TypeF k) := by
  let z := boardRes k T
  have hz_le_G0 : z ≤ k - 1 := by
    calc
      z = (T ∩ boardG0 k).card := rfl
      _ ≤ (boardG0 k).card := Finset.card_le_card Finset.inter_subset_right
      _ = k - 1 := boardG0_card k
  have hz_le_d : z ≤ T.card := Finset.card_le_card Finset.inter_subset_left
  let BlockAll : Finset (BoardVert k) := (Finset.univ : Finset (BoardVert k)) \ boardG0 k
  have hBlockAllCard : BlockAll.card = k * k := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (BoardVert k)) (boardG0 k)
    rw [Finset.inter_eq_right.mpr (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin,
      boardG0_card k] at h1
    dsimp [BlockAll]; omega
  have hT_inter_BlockAll : (T ∩ BlockAll).card = T.card - z := by
    have hEq : T \ (T ∩ boardG0 k) = T ∩ BlockAll := by
      ext u
      simp only [BlockAll, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_univ, true_and]
      tauto
    have h1 := Finset.card_sdiff_add_card_inter T (T ∩ boardG0 k)
    rw [Finset.inter_eq_right.mpr Finset.inter_subset_left, hEq] at h1
    dsimp [z, boardRes] at h1 ⊢; omega
  have hPoolAvail : k - 1 - T.card ≤ (BlockAll \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter BlockAll T
    rw [Finset.inter_comm, hT_inter_BlockAll, hBlockAllCard] at h1
    have hkk : k ≤ k * k := by nlinarith
    omega
  obtain ⟨Add, hAddSub, hAddCard⟩ := Finset.exists_subset_card_eq hPoolAvail
  let T' : Finset (BoardVert k) := T ∪ Add
  have hDisjTAdd : Disjoint T Add := by
    rw [Finset.disjoint_left]
    intro u huT huAdd
    exact (Finset.mem_sdiff.mp (hAddSub huAdd)).2 huT
  have hT'_card : T'.card = k - 1 := by
    dsimp [T']
    rw [Finset.card_union_of_disjoint hDisjTAdd, hAddCard]; omega
  have hAddDisjG0 : Disjoint Add (boardG0 k) := by
    rw [Finset.disjoint_left]
    intro u huAdd huG0
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hAddSub huAdd)).1).2 huG0
  have hT'_res : (T' ∩ boardG0 k).card = z := by
    have hEq : T' ∩ boardG0 k = T ∩ boardG0 k := by
      ext u
      simp only [T', Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨huT | huAdd, huG0⟩
        · exact ⟨huT, huG0⟩
        · exact False.elim (Finset.disjoint_left.mp hAddDisjG0 huAdd huG0)
      · rintro ⟨huT, huG0⟩
        exact ⟨Or.inl huT, huG0⟩
    rw [hEq]; rfl
  let TB : Finset (BoardVert k) := T' \ boardG0 k
  have hTB_card : TB.card = k - 1 - z := by
    have h1 := Finset.card_sdiff_add_card_inter T' (boardG0 k)
    rw [hT'_res, hT'_card] at h1
    dsimp [TB]; omega
  let eTB : Fin (k - 1 - z) ≃ {u // u ∈ TB} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hTB_card])
  let blkOf : Fin (k - 1 - z) → Fin k := fun j =>
    match h : (eTB j).1 with
    | Sum.inl x =>
        False.elim ((Finset.mem_sdiff.mp (eTB j).2).2
          (h ▸ Finset.mem_image_of_mem Sum.inl (Finset.mem_univ x)))
    | Sum.inr (r, _) => r
  have hBlkOf_mem : ∀ (j : Fin (k - 1 - z)) (r : Fin k),
      (blkOf j = r ↔ (eTB j).1 ∈ T' ∩ boardBlock k r) := by
    intro j r
    have hNotG0 : (eTB j).1 ∉ boardG0 k := (Finset.mem_sdiff.mp (eTB j).2).2
    have hInT' : (eTB j).1 ∈ T' := (Finset.mem_sdiff.mp (eTB j).2).1
    cases h : (eTB j).1 with
    | inl x =>
      exact False.elim (hNotG0 (h ▸ Finset.mem_image_of_mem Sum.inl (Finset.mem_univ x)))
    | inr ry =>
      have hBlkEq : blkOf j = ry.1 := by
        dsimp [blkOf]
        split
        · next x hx =>
          rw [h] at hx; cases hx
        · next r' y' hry =>
          rw [h] at hry
          exact (Prod.mk.inj (Sum.inr.inj hry)).1.symm
      rw [hBlkEq]
      constructor
      · intro hrr
        rw [← hrr, ← h]
        exact Finset.mem_inter.mpr ⟨hInT', by rw [h]; exact Finset.mem_image_of_mem _ (Finset.mem_univ ry.2)⟩
      · intro hMem
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hMem).2 with ⟨y', _, hEq⟩
        exact (Prod.mk.inj (Sum.inr.inj hEq)).1.symm
  have hCountBlkOf : ∀ r : Fin k,
      (Finset.univ.filter (fun j : Fin (k - 1 - z) => blkOf j = r)).card =
        (T' ∩ boardBlock k r).card := by
    intro r
    refine Finset.card_bij (fun j _ => (eTB j).1) ?_ ?_ ?_
    · intro j hj
      exact (hBlkOf_mem j r).mp (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ hEq
      exact eTB.injective (Subtype.ext hEq)
    · intro u hu
      have huTB : u ∈ TB := by
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hu).1, ?_⟩
        exact Finset.disjoint_right.mp (boardG0_disjoint_block k r) (Finset.mem_inter.mp hu).2
      let j := eTB.symm ⟨u, huTB⟩
      have hj_val : (eTB j).1 = u := by dsimp [j]; rw [eTB.apply_symm_apply]
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, hj_val⟩
      exact (hBlkOf_mem j r).mpr (hj_val.symm ▸ hu)
  -- Demand functions for G0 \ T' and boardBlock k r \ T'
  let szG0 : Fin k → ℕ := fun i => if i.1 < k - 1 - z then 1 else 0
  have hLt_k : k - 1 - z ≤ k := by omega
  have hFiltLtCard :
      ((Finset.univ : Finset (Fin k)).filter (fun i => i.1 < k - 1 - z)).card = k - 1 - z :=
    coreVerts_card k (k - 1 - z) hLt_k
  have hFiltGeCard :
      ((Finset.univ : Finset (Fin k)).filter (fun i => ¬ i.1 < k - 1 - z)).card = z + 1 := by
    have hTot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k))) (fun i : Fin k => i.1 < k - 1 - z)
    rw [hFiltLtCard, Finset.card_univ, Fintype.card_fin] at hTot
    omega
  have hSumSzG0 : ∑ i : Fin k, szG0 i = (boardG0 k \ T').card := by
    have h1 := Finset.card_sdiff_add_card_inter (boardG0 k) T'
    rw [Finset.inter_comm, hT'_res, boardG0_card k] at h1
    have hSum : ∑ i : Fin k, szG0 i = k - 1 - z := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
        (fun i : Fin k => i.1 < k - 1 - z) szG0]
      have hA : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < k - 1 - z), szG0 i =
          k - 1 - z := by
        calc
          ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < k - 1 - z), szG0 i
              = ∑ _i ∈ Finset.univ.filter (fun i : Fin k => i.1 < k - 1 - z), 1 := by
                refine Finset.sum_congr rfl fun i hi => ?_
                dsimp [szG0]; exact ite_eq_left (Finset.mem_filter.mp hi).2
          _ = k - 1 - z := by rw [Finset.sum_const, hFiltLtCard, smul_eq_mul, mul_one]
      have hB : ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < k - 1 - z), szG0 i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        dsimp [szG0]
        split_ifs with h
        · exact False.elim ((Finset.mem_filter.mp hi).2 h)
        · rfl
      rw [hA, hB, add_zero]
    omega
  obtain ⟨PG0, hPG0Sub, hPG0Card, hPG0Disj, _⟩ :=
    finset_partition_of_sum_card (boardG0 k \ T') szG0 hSumSzG0
  let szBlk : Fin k → Fin k → ℕ := fun r i =>
    if h : i.1 < k - 1 - z then
      if blkOf ⟨i.1, h⟩ = r then 0 else 1
    else 1
  have hSumSzBlk : ∀ r : Fin k, ∑ i : Fin k, szBlk r i = (boardBlock k r \ T').card := by
    intro r
    have h1 := Finset.card_sdiff_add_card_inter (boardBlock k r) T'
    rw [Finset.inter_comm, boardBlock_card k r] at h1
    have hT'r_le : (T' ∩ boardBlock k r).card ≤ k - 1 - z := by
      rw [← hCountBlkOf r]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    -- Count how many i : Fin k have szBlk r i = 0 vs 1
    have hZeroOne : ∀ i : Fin k, szBlk r i ≤ 1 := by
      intro i; dsimp [szBlk]; split_ifs <;> omega
    have hZeroCard :
        ((Finset.univ : Finset (Fin k)).filter (fun i => szBlk r i = 0)).card =
          (T' ∩ boardBlock k r).card := by
      rw [← hCountBlkOf r]
      refine Finset.card_bij
        (fun (i : Fin k) hi =>
          have hlt : i.1 < k - 1 - z := by
            by_contra hge
            have hz0 : szBlk r i = 0 := (Finset.mem_filter.mp hi).2
            dsimp [szBlk] at hz0
            rw [dite_eq_right hge] at hz0
            omega
          (⟨i.1, hlt⟩ : Fin (k - 1 - z)))
        ?_ ?_ ?_
      · intro i hi
        have hz0 : szBlk r i = 0 := (Finset.mem_filter.mp hi).2
        by_cases hlt : i.1 < k - 1 - z
        · have hz1 : (if blkOf ⟨i.1, hlt⟩ = r then 0 else 1) = 0 := by
            dsimp [szBlk] at hz0; rwa [dite_eq_left hlt] at hz0
          by_cases hblk : blkOf ⟨i.1, hlt⟩ = r
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblk⟩
          · rw [ite_eq_right hblk] at hz1; omega
        · dsimp [szBlk] at hz0; rw [dite_eq_right hlt] at hz0; omega
      · intro i₁ _ i₂ _ hEq
        have hv : i₁.1 = i₂.1 := by simpa using congrArg Fin.val hEq
        exact Fin.ext hv
      · intro j hj
        have hblk : blkOf j = r := (Finset.mem_filter.mp hj).2
        let i : Fin k := ⟨j.1, lt_of_lt_of_le j.2 hLt_k⟩
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, ?_⟩
        · dsimp [szBlk, i]
          rw [dite_eq_left j.2, ite_eq_left hblk]
        · exact Fin.ext rfl
    have hOneCard :
        ((Finset.univ : Finset (Fin k)).filter (fun i => ¬ szBlk r i = 0)).card =
          k - (T' ∩ boardBlock k r).card := by
      have hTot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k))) (fun i : Fin k => szBlk r i = 0)
      rw [hZeroCard, Finset.card_univ, Fintype.card_fin] at hTot
      omega
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
      (fun i : Fin k => szBlk r i = 0) (szBlk r)]
    have hS0 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => szBlk r i = 0), szBlk r i = 0 :=
      Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp hi).2
    have hS1 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ szBlk r i = 0), szBlk r i =
        k - (T' ∩ boardBlock k r).card := by
      calc
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ szBlk r i = 0), szBlk r i
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin k => ¬ szBlk r i = 0), 1 := by
              refine Finset.sum_congr rfl fun i hi => ?_
              have hne0 := (Finset.mem_filter.mp hi).2
              have hle1 := hZeroOne i
              omega
        _ = k - (T' ∩ boardBlock k r).card := by
              rw [Finset.sum_const, hOneCard, smul_eq_mul, mul_one]
    rw [hS0, hS1, zero_add]
    omega
  choose PBlk hPBlkSub hPBlkCard hPBlkDisj _ using
    fun r : Fin k => finset_partition_of_sum_card (boardBlock k r \ T') (szBlk r) (hSumSzBlk r)
  let Row : Fin k → Finset (BoardVert k) :=
    fun i => PG0 i ∪ Finset.univ.biUnion (fun r : Fin k => PBlk r i)
  refine ⟨T', Row, Finset.subset_union_left, hT'_card, ?_, ?_, hFiltLtCard, hFiltGeCard, ?_, ?_⟩
  · intro i
    rw [Finset.disjoint_right]
    intro u huRow huT'
    rcases Finset.mem_union.mp huRow with huG0 | huB
    · exact (Finset.mem_sdiff.mp (hPG0Sub i huG0)).2 huT'
    · rcases Finset.mem_biUnion.mp huB with ⟨r, _, hur⟩
      exact (Finset.mem_sdiff.mp (hPBlkSub r i hur)).2 huT'
  · intro i j hij
    rw [Finset.disjoint_left]
    intro u hui huj
    rcases Finset.mem_union.mp hui with hiG | hiB <;>
      rcases Finset.mem_union.mp huj with hjG | hjB
    · exact Finset.disjoint_left.mp (hPG0Disj i j hij) hiG hjG
    · rcases Finset.mem_biUnion.mp hjB with ⟨r, _, hjr⟩
      exact Finset.disjoint_left.mp (boardG0_disjoint_block k r)
        (Finset.mem_sdiff.mp (hPG0Sub i hiG)).1
        (Finset.mem_sdiff.mp (hPBlkSub r j hjr)).1
    · rcases Finset.mem_biUnion.mp hiB with ⟨r, _, hir⟩
      exact Finset.disjoint_left.mp (boardG0_disjoint_block k r)
        (Finset.mem_sdiff.mp (hPG0Sub j hjG)).1
        (Finset.mem_sdiff.mp (hPBlkSub r i hir)).1
    · rcases Finset.mem_biUnion.mp hiB with ⟨r₁, _, hir₁⟩
      rcases Finset.mem_biUnion.mp hjB with ⟨r₂, _, hjr₂⟩
      by_cases hrr : r₁ = r₂
      · subst hrr
        exact Finset.disjoint_left.mp (hPBlkDisj r₁ i j hij) hir₁ hjr₂
      · exact Finset.disjoint_left.mp (boardBlock_disjoint k hrr)
          (Finset.mem_sdiff.mp (hPBlkSub r₁ i hir₁)).1
          (Finset.mem_sdiff.mp (hPBlkSub r₂ j hjr₂)).1
  · intro i hi
    classical
    obtain ⟨hRG0, hRBlk, hRCard⟩ :=
      assemble_row_slices (PG0 i) ((hPG0Sub i).trans Finset.sdiff_subset)
        (fun r => PBlk r i) (fun r => (hPBlkSub r i).trans Finset.sdiff_subset)
    let r_skip : Fin k := blkOf ⟨i.1, hi⟩
    have hPG0_i : (PG0 i).card = 1 := by
      rw [hPG0Card i]; dsimp [szG0]; split_ifs with h; rfl; exact False.elim (h hi)
    have hPBlk_i : ∀ r : Fin k, (PBlk r i).card = if r.1 = r_skip.1 then 0 else 1 := by
      intro r
      rw [hPBlkCard r i]
      dsimp [szBlk, r_skip]
      rw [dite_eq_left hi]
      by_cases hrr : r = blkOf ⟨i.1, hi⟩
      · rw [ite_eq_left hrr.symm, ite_eq_left (congrArg Fin.val hrr)]
      · have hne : blkOf ⟨i.1, hi⟩ ≠ r := fun h => hrr h.symm
        have hne_val : r.1 ≠ (blkOf ⟨i.1, hi⟩).1 := fun h => hrr (Fin.ext h)
        rw [ite_eq_right hne, ite_eq_right hne_val]
    have hSumBlk : ∑ r : Fin k, (PBlk r i).card = k - 1 := by
      rw [Finset.sum_congr rfl (fun r _ => hPBlk_i r)]
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ r_skip)]
      simp only [↓reduceIte, add_zero]
      have hOne : ∑ x ∈ Finset.univ.erase r_skip, (if x.1 = r_skip.1 then 0 else 1) =
          ∑ _x ∈ Finset.univ.erase r_skip, 1 :=
        Finset.sum_congr rfl fun x hx =>
          ite_eq_right (fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h))
      rw [hOne, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r_skip),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    refine mem_TypeJ_of_slices (R := Row i) (by omega) ?_ ?_ r_skip ?_
    · rw [hRCard, hPG0_i, hSumBlk]; omega
    · rw [hRG0, hPG0_i]
    · intro r hr
      have hne_val : r.1 ≠ r_skip.1 := fun h => hr (Fin.ext h)
      rw [hRBlk r, hPBlk_i r, ite_eq_right hne_val]
  · intro i hge
    obtain ⟨hRG0, hRBlk, hRCard⟩ :=
      assemble_row_slices (PG0 i) ((hPG0Sub i).trans Finset.sdiff_subset)
        (fun r => PBlk r i) (fun r => (hPBlkSub r i).trans Finset.sdiff_subset)
    have hPG0_i : (PG0 i).card = 0 := by
      rw [hPG0Card i]; dsimp [szG0]; split_ifs with h; exact False.elim (hge h); rfl
    have hPBlk_i : ∀ r : Fin k, (PBlk r i).card = 1 := by
      intro r
      rw [hPBlkCard r i]; dsimp [szBlk]
      split_ifs with h; exact False.elim (hge h); exact False.elim (hge h); rfl
    refine mem_TypeF_of_slices ?_ ?_
    · rw [hRCard, hPG0_i, zero_add]
      simp_rw [hPBlk_i]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    · intro r; rw [hRBlk r, hPBlk_i r]

/-- Deterministic completion for Case `z = 0`: extends `T` to `T'` of size `k - 1`
with `T' ∩ boardG0 k = ∅` and width `k - 1 - h` (`h = T.card - boardWidth k T`),
picks a reserved missed block `r_star`, and partitions the remainder outside
`T' ∪ (boardG0 k ∪ {Sum.inr (r_star, 0)})` into `h` sets of `TypeD k` and
`k - 1 - h` sets of `TypeF k`, each meeting `boardBlock k r_star` in one nonzero vertex. -/
lemma exists_completion_zero_res {k : ℕ} (hk : 2 ≤ k)
    (T : Finset (BoardVert k)) (hd : T.card < k)
    (hc : 1 ≤ boardWidth k T) (hz : boardRes k T = 0) :
    let h := T.card - boardWidth k T
    ∃ (T' : Finset (BoardVert k)) (r_star : Fin k) (Row : Fin (k - 1) → Finset (BoardVert k)),
      T ⊆ T' ∧
      T'.card = k - 1 ∧
      Disjoint T' (boardG0 k) ∧
      Disjoint T' (boardBlock k r_star) ∧
      (∀ i : Fin (k - 1), Disjoint T' (Row i)) ∧
      (∀ (i : Fin (k - 1)) (hk0 : 0 < k),
        Disjoint (insert (Sum.inr (r_star, ⟨0, hk0⟩)) (boardG0 k)) (Row i)) ∧
      (∀ i j : Fin (k - 1), i ≠ j → Disjoint (Row i) (Row j)) ∧
      (∀ (i : Fin (k - 1)) (hk0 : 0 < k),
        ∃ y_i : Fin k, y_i ≠ ⟨0, hk0⟩ ∧ Row i ∩ boardBlock k r_star = {Sum.inr (r_star, y_i)}) ∧
      ((Finset.univ.filter (fun i : Fin (k - 1) => i.1 < h)).card = h) ∧
      ((Finset.univ.filter (fun i : Fin (k - 1) => ¬ i.1 < h)).card = k - 1 - h) ∧
      (∀ i : Fin (k - 1), i.1 < h → Row i ∈ TypeD k) ∧
      (∀ i : Fin (k - 1), ¬ i.1 < h → Row i ∈ TypeF k) := by
  intro h
  have hk0 : 0 < k := by omega
  let z0 : Fin k := ⟨0, hk0⟩
  let c := boardWidth k T
  have hc_le_d : c ≤ T.card := by
    rw [card_eq_res_add_sum_blocks k T, hz, zero_add]
    dsimp [c, boardWidth]
    calc
      (Finset.univ.filter (fun r : Fin k => (T ∩ boardBlock k r).Nonempty)).card
          = ∑ _r ∈ Finset.univ.filter (fun r : Fin k => (T ∩ boardBlock k r).Nonempty), 1 := by
            simp
      _ ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin k => (T ∩ boardBlock k r).Nonempty),
            (T ∩ boardBlock k r).card :=
          Finset.sum_le_sum fun r hr => Finset.card_pos.mpr (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r : Fin k, (T ∩ boardBlock k r).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hh_le_km1 : h ≤ k - 1 := by dsimp [h]; omega
  let OccT := Finset.univ.filter (fun r : Fin k => (T ∩ boardBlock k r).Nonempty)
  let UnoccT := Finset.univ.filter (fun r : Fin k => ¬ (T ∩ boardBlock k r).Nonempty)
  have hUnoccCard : UnoccT.card = k - c := by
    have hTot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k))) (fun r : Fin k => (T ∩ boardBlock k r).Nonempty)
    change OccT.card + UnoccT.card = (Finset.univ : Finset (Fin k)).card at hTot
    have hOccCard : OccT.card = c := rfl
    rw [hOccCard, Finset.card_univ, Fintype.card_fin] at hTot
    omega
  have hNeed_le : k - 1 - T.card ≤ UnoccT.card := by
    rw [hUnoccCard]; omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hNeed_le
  let Add : Finset (BoardVert k) := U.image (fun r : Fin k => (Sum.inr (r, z0) : BoardVert k))
  have hAddInj : Function.Injective (fun r : Fin k => (Sum.inr (r, z0) : BoardVert k)) := by
    intro r₁ r₂ hEq; exact (Prod.mk.inj (Sum.inr.inj hEq)).1
  have hAddCard : Add.card = k - 1 - T.card := by
    dsimp [Add]; rw [Finset.card_image_of_injective _ hAddInj, hUcard]
  have hDisjTAdd : Disjoint T Add := by
    rw [Finset.disjoint_right]
    intro u huAdd huT
    rcases Finset.mem_image.mp huAdd with ⟨r, hrU, rfl⟩
    have hrNot : ¬ (T ∩ boardBlock k r).Nonempty := (Finset.mem_filter.mp (hUsub hrU)).2
    exact hrNot ⟨Sum.inr (r, z0), Finset.mem_inter.mpr ⟨huT,
      Finset.mem_image_of_mem _ (Finset.mem_univ z0)⟩⟩
  let T' : Finset (BoardVert k) := T ∪ Add
  have hT'_card : T'.card = k - 1 := by
    dsimp [T']; rw [Finset.card_union_of_disjoint hDisjTAdd, hAddCard]; omega
  have hT_disj_G0 : Disjoint T (boardG0 k) :=
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hz)
  have hAdd_disj_G0 : Disjoint Add (boardG0 k) := by
    rw [Finset.disjoint_left]
    intro u huAdd huG0
    rcases Finset.mem_image.mp huAdd with ⟨r, _, rfl⟩
    rcases Finset.mem_image.mp huG0 with ⟨x, _, hEq⟩; cases hEq
  have hT'_disj_G0 : Disjoint T' (boardG0 k) :=
    Finset.disjoint_union_left.mpr ⟨hT_disj_G0, hAdd_disj_G0⟩
  have hT'_res0 : boardRes k T' = 0 :=
    Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hT'_disj_G0)
  let Occ := Finset.univ.filter (fun r : Fin k => (T' ∩ boardBlock k r).Nonempty)
  let Missed := Finset.univ.filter (fun r : Fin k => ¬ (T' ∩ boardBlock k r).Nonempty)
  have hOccEq : Occ = OccT ∪ U := by
    ext r
    simp only [Occ, OccT, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨u, hu⟩
      rcases Finset.mem_inter.mp hu with ⟨huT', huB⟩
      rcases Finset.mem_union.mp huT' with huT | huAdd
      · exact Or.inl ⟨u, Finset.mem_inter.mpr ⟨huT, huB⟩⟩
      · rcases Finset.mem_image.mp huAdd with ⟨r', hr'U, rfl⟩
        rcases Finset.mem_image.mp huB with ⟨y, _, hEq⟩
        have hrr' : r' = r := (Prod.mk.inj (Sum.inr.inj hEq)).1.symm
        exact Or.inr (hrr' ▸ hr'U)
    · rintro (⟨u, hu⟩ | hrU)
      · exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hu).1,
          (Finset.mem_inter.mp hu).2⟩⟩
      · exact ⟨Sum.inr (r, z0), Finset.mem_inter.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hrU),
           Finset.mem_image_of_mem _ (Finset.mem_univ z0)⟩⟩
  have hDisjOccU : Disjoint OccT U := by
    rw [Finset.disjoint_right]
    intro r hrU hrOcc
    exact (Finset.mem_filter.mp (hUsub hrU)).2 (Finset.mem_filter.mp hrOcc).2
  have hOccCard : Occ.card = k - 1 - h := by
    rw [hOccEq, Finset.card_union_of_disjoint hDisjOccU, hUcard]
    have hOccTCard : OccT.card = c := rfl
    rw [hOccTCard]; dsimp [h, c]; omega
  have hMissedCard : Missed.card = h + 1 := by
    have hTot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k))) (fun r : Fin k => (T' ∩ boardBlock k r).Nonempty)
    change Occ.card + Missed.card = (Finset.univ : Finset (Fin k)).card at hTot
    rw [hOccCard, Finset.card_univ, Fintype.card_fin] at hTot
    omega
  obtain ⟨r_star, hr_star⟩ := Finset.card_pos.mp (by rw [hMissedCard]; exact Nat.succ_pos h)
  have hT'_disj_rstar : Disjoint T' (boardBlock k r_star) := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
    exact (Finset.mem_filter.mp hr_star).2
  let M' : Finset (Fin k) := Missed.erase r_star
  have hM'_card : M'.card = h := by
    rw [Finset.card_erase_of_mem hr_star, hMissedCard]; rfl
  have hSumOccSlices : ∑ r ∈ Occ, (T' ∩ boardBlock k r).card = k - 1 := by
    have hTot := card_eq_res_add_sum_blocks k T'
    rw [hT'_card, hT'_res0, zero_add] at hTot
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
      (fun r : Fin k => (T' ∩ boardBlock k r).Nonempty)] at hTot
    have hZero : ∑ r ∈ Missed, (T' ∩ boardBlock k r).card = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
      exact (Finset.mem_filter.mp hr).2
    change (k - 1) = ∑ r ∈ Occ, (T' ∩ boardBlock k r).card +
      ∑ r ∈ Missed, (T' ∩ boardBlock k r).card at hTot
    rw [hZero, add_zero] at hTot
    exact hTot.symm
  have hSumHoles : ∑ r : {x // x ∈ Occ}, ((T' ∩ boardBlock k r.1).card - 1) = h := by
    rw [Finset.univ_eq_attach, Finset.sum_attach Occ (fun r => (T' ∩ boardBlock k r).card - 1)]
    have hAdd1 :
        ∑ r ∈ Occ, ((T' ∩ boardBlock k r).card - 1) + ∑ _r ∈ Occ, 1 =
          ∑ r ∈ Occ, (T' ∩ boardBlock k r).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hpos : 1 ≤ (T' ∩ boardBlock k r).card :=
        Finset.card_pos.mpr (Finset.mem_filter.mp hr).2
      omega
    rw [Finset.sum_const, hOccCard, smul_eq_mul, mul_one, hSumOccSlices] at hAdd1
    omega
  let Holes := Σ r : {x // x ∈ Occ}, Fin ((T' ∩ boardBlock k r.1).card - 1)
  have hHolesCard : Fintype.card Holes = h := by
    dsimp [Holes]; rw [Fintype.card_sigma]
    simpa [Fintype.card_fin] using hSumHoles
  let eHole : Fin h ≃ Holes := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hHolesCard])
  let eDbl : Fin h ≃ {x // x ∈ M'} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hM'_card])
  let Pool : Fin k → Finset (BoardVert k) := fun r =>
    if r = r_star then (boardBlock k r_star).erase (Sum.inr (r_star, z0))
    else boardBlock k r \ T'
  let szBlk : Fin k → Fin (k - 1) → ℕ := fun r i =>
    if hi : i.1 < h then
      if r = (eHole ⟨i.1, hi⟩).1.1 then 0
      else if r = (eDbl ⟨i.1, hi⟩).1 then 2
      else 1
    else 1
  have hOccDisjMissed : Disjoint Occ Missed := by
    rw [Finset.disjoint_left]
    intro r hrO hrM
    exact (Finset.mem_filter.mp hrM).2 (Finset.mem_filter.mp hrO).2
  have hFiltLtCard :
      ((Finset.univ : Finset (Fin (k - 1))).filter (fun i => i.1 < h)).card = h :=
    coreVerts_card (k - 1) h hh_le_km1
  have hFiltGeCard :
      ((Finset.univ : Finset (Fin (k - 1))).filter (fun i => ¬ i.1 < h)).card = k - 1 - h := by
    have hTot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (k - 1)))) (fun i : Fin (k - 1) => i.1 < h)
    rw [hFiltLtCard, Finset.card_univ, Fintype.card_fin] at hTot
    omega
  have hSplitFinH : ∀ f : Fin (k - 1) → ℕ,
      (∀ i : Fin (k - 1), ¬ i.1 < h → f i = 1) →
      ∑ i : Fin (k - 1), f i =
        (∑ j : Fin h, f ⟨j.1, lt_of_lt_of_le j.2 hh_le_km1⟩) + (k - 1 - h) := by
    intro f hf1
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (k - 1)))
      (fun i : Fin (k - 1) => i.1 < h) f]
    congr 1
    · refine Finset.sum_bij
        (fun (i : Fin (k - 1)) hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin h))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ hEq
        have hv : i₁.1 = i₂.1 := by simpa using congrArg Fin.val hEq
        exact Fin.ext hv
      · intro j _
        let i : Fin (k - 1) := ⟨j.1, lt_of_lt_of_le j.2 hh_le_km1⟩
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, j.2⟩, Fin.ext rfl⟩
      · intro i _; exact congrArg f (Fin.ext rfl)
    · calc
        ∑ i ∈ Finset.univ.filter (fun i : Fin (k - 1) => ¬ i.1 < h), f i
            = ∑ _i ∈ Finset.univ.filter (fun i : Fin (k - 1) => ¬ i.1 < h), 1 :=
              Finset.sum_congr rfl fun i hi => hf1 i (Finset.mem_filter.mp hi).2
        _ = k - 1 - h := by rw [Finset.sum_const, hFiltGeCard, smul_eq_mul, mul_one]
  have hSumSzBlk : ∀ r : Fin k, ∑ i : Fin (k - 1), szBlk r i = (Pool r).card := by
    intro r
    rw [hSplitFinH (szBlk r) (fun i hi => by dsimp [szBlk]; exact dite_eq_right hi)]
    have hSimpJ : ∀ j : Fin h,
        szBlk r ⟨j.1, lt_of_lt_of_le j.2 hh_le_km1⟩ =
          if r = (eHole j).1.1 then 0 else if r = (eDbl j).1 then 2 else 1 := by
      intro j
      dsimp [szBlk]
      rw [dite_eq_left j.2]
    simp_rw [hSimpJ]
    by_cases hr_star_eq : r = r_star
    · rw [hr_star_eq]
      have hNotOcc : r_star ∉ Occ := Finset.disjoint_right.mp hOccDisjMissed hr_star
      have hNotM' : r_star ∉ M' := Finset.notMem_erase r_star Missed
      have hAll1 : ∀ j : Fin h,
          (if r_star = (eHole j).1.1 then 0 else if r_star = (eDbl j).1 then 2 else 1) = 1 := by
        intro j
        have hne1 : r_star ≠ (eHole j).1.1 := fun hEq => hNotOcc (hEq ▸ (eHole j).1.2)
        have hne2 : r_star ≠ (eDbl j).1 := fun hEq => hNotM' (hEq ▸ (eDbl j).2)
        rw [ite_eq_right hne1, ite_eq_right hne2]
      rw [Finset.sum_congr rfl (fun j _ => hAll1 j)]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have hMemZ0 : (Sum.inr (r_star, z0) : BoardVert k) ∈ boardBlock k r_star :=
        Finset.mem_image_of_mem _ (Finset.mem_univ z0)
      dsimp [Pool]
      rw [ite_eq_left rfl, Finset.card_erase_of_mem hMemZ0, boardBlock_card k r_star]
      omega
    · dsimp [Pool]
      rw [ite_eq_right hr_star_eq]
      have hPoolCard : (boardBlock k r \ T').card = k - (T' ∩ boardBlock k r).card := by
        have h1 := Finset.card_sdiff_add_card_inter (boardBlock k r) T'
        rw [Finset.inter_comm, boardBlock_card k r] at h1
        omega
      rw [hPoolCard]
      by_cases hrOcc : r ∈ Occ
      · have hNotM' : r ∉ M' := fun hM =>
          Finset.disjoint_left.mp hOccDisjMissed hrOcc (Finset.mem_of_mem_erase hM)
        have hTerm : ∀ j : Fin h,
            (if r = (eHole j).1.1 then 0 else if r = (eDbl j).1 then 2 else 1) =
              if (eHole j).1.1 = r then 0 else 1 := by
          intro j
          have hne2 : r ≠ (eDbl j).1 := fun hEq => hNotM' (hEq ▸ (eDbl j).2)
          by_cases h1 : r = (eHole j).1.1
          · rw [ite_eq_left h1, ite_eq_left h1.symm]
          · have h1' : (eHole j).1.1 ≠ r := fun hEq => h1 hEq.symm
            rw [ite_eq_right h1, ite_eq_right hne2, ite_eq_right h1']
        simp_rw [hTerm]
        let t_r := (T' ∩ boardBlock k r).card
        have ht_r_le : t_r ≤ k - 1 := by
          have : T' ∩ boardBlock k r ⊆ T' := Finset.inter_subset_left
          exact (Finset.card_le_card this).trans_eq hT'_card
        have ht_r_pos : 1 ≤ t_r := Finset.card_pos.mpr (Finset.mem_filter.mp hrOcc).2
        have hZeroCnt :
            ((Finset.univ : Finset (Fin h)).filter (fun j => (eHole j).1.1 = r)).card = t_r - 1 := by
          rw [← Finset.card_range (t_r - 1)]
          refine Finset.card_bij (fun (j : Fin h) _ => (eHole j).2.1) ?_ ?_ ?_
          · intro j hj
            have hhr : (eHole j).1.1 = r := (Finset.mem_filter.mp hj).2
            rcases h_eh : eHole j with ⟨s_j, ⟨m_j, hm_j⟩⟩
            have hs_eq : s_j.1 = r := by rw [← hhr, h_eh]
            rw [hs_eq] at hm_j
            simpa [h_eh] using Finset.mem_range.mpr hm_j
          · intro j₁ hj₁ j₂ hj₂ hval
            have h1_1 : (eHole j₁).1 = ⟨r, hrOcc⟩ := Subtype.ext (Finset.mem_filter.mp hj₁).2
            have h1_2 : (eHole j₂).1 = ⟨r, hrOcc⟩ := Subtype.ext (Finset.mem_filter.mp hj₂).2
            apply eHole.injective
            rcases h_a : eHole j₁ with ⟨s₁, f₁⟩
            rcases h_b : eHole j₂ with ⟨s₂, f₂⟩
            have hv1 : f₁.1 = (eHole j₁).2.1 := by rw [h_a]
            have hv2 : f₂.1 = (eHole j₂).2.1 := by rw [h_b]
            rw [h_a] at h1_1
            rw [h_b] at h1_2
            subst h1_1; subst h1_2
            congr 1
            exact Fin.ext (hv1.trans (hval.trans hv2.symm))
          · intro m hm
            have hmlt : m < (T' ∩ boardBlock k r).card - 1 := Finset.mem_range.mp hm
            let target : Holes := ⟨⟨r, hrOcc⟩, ⟨m, hmlt⟩⟩
            let j := eHole.symm target
            have hj_eq : eHole j = target := eHole.apply_symm_apply target
            refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, ?_⟩
            · rw [hj_eq]
            · rw [hj_eq]
        have hOneCnt :
            ((Finset.univ : Finset (Fin h)).filter (fun j => ¬ (eHole j).1.1 = r)).card =
              h - (t_r - 1) := by
          have hTot := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin h))) (fun j : Fin h => (eHole j).1.1 = r)
          rw [hZeroCnt, Finset.card_univ, Fintype.card_fin] at hTot
          omega
        have htr_sub_le_h : t_r - 1 ≤ h := by
          rw [← hZeroCnt]
          exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin h)
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin h))
          (fun j : Fin h => (eHole j).1.1 = r)]
        have hS0 : ∑ j ∈ Finset.univ.filter (fun j : Fin h => (eHole j).1.1 = r),
            (if (eHole j).1.1 = r then 0 else 1) = 0 :=
          Finset.sum_eq_zero fun j hj => ite_eq_left (Finset.mem_filter.mp hj).2
        have hS1 : ∑ j ∈ Finset.univ.filter (fun j : Fin h => ¬ (eHole j).1.1 = r),
            (if (eHole j).1.1 = r then 0 else 1) = h - (t_r - 1) := by
          calc
            ∑ j ∈ Finset.univ.filter (fun j : Fin h => ¬ (eHole j).1.1 = r),
                (if (eHole j).1.1 = r then 0 else 1)
                = ∑ _j ∈ Finset.univ.filter (fun j : Fin h => ¬ (eHole j).1.1 = r), 1 :=
                  Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.mem_filter.mp hj).2
            _ = h - (t_r - 1) := by rw [Finset.sum_const, hOneCnt, smul_eq_mul, mul_one]
        rw [hS0, hS1, zero_add]
        change (h - (t_r - 1)) + (k - 1 - h) = k - t_r
        omega
      · have hrMissed : r ∈ Missed := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, fun hne => hrOcc ?_⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩
        have hrM' : r ∈ M' := Finset.mem_erase.mpr ⟨hr_star_eq, hrMissed⟩
        have hT'r0 : (T' ∩ boardBlock k r).card = 0 := by
          rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
          exact (Finset.mem_filter.mp hrMissed).2
        let j₀ : Fin h := eDbl.symm ⟨r, hrM'⟩
        have hj₀_eq : (eDbl j₀).1 = r := by
          dsimp [j₀]; rw [eDbl.apply_symm_apply]
        have hj₀_lt_h : 1 ≤ h := by
          have : 0 < M'.card := Finset.card_pos.mpr ⟨r, hrM'⟩
          omega
        have hTerm : ∀ j : Fin h,
            (if r = (eHole j).1.1 then 0 else if r = (eDbl j).1 then 2 else 1) =
              if j = j₀ then 2 else 1 := by
          intro j
          have hne1 : r ≠ (eHole j).1.1 := fun hEq => hrOcc (hEq ▸ (eHole j).1.2)
          rw [ite_eq_right hne1]
          by_cases hjj : j = j₀
          · subst hjj; rw [ite_eq_left hj₀_eq.symm, ite_eq_left rfl]
          · have hne2 : r ≠ (eDbl j).1 := by
              intro hEq
              apply hjj
              apply eDbl.injective
              apply Subtype.ext
              rw [hj₀_eq, hEq]
            rw [ite_eq_right hne2, ite_eq_right hjj]
        simp_rw [hTerm]
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j₀)]
        simp only [↓reduceIte]
        have hRest1 : ∑ x ∈ Finset.univ.erase j₀, (if x = j₀ then 2 else 1) = h - 1 := by
          calc
            ∑ x ∈ Finset.univ.erase j₀, (if x = j₀ then 2 else 1)
                = ∑ _x ∈ Finset.univ.erase j₀, 1 :=
                  Finset.sum_congr rfl fun x hx => ite_eq_right (Finset.mem_erase.mp hx).1
            _ = h - 1 := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
                    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        rw [hRest1, hT'r0]
        omega
  choose PBlk hPBlkSub hPBlkCard hPBlkDisj _ using
    fun r : Fin k => finset_partition_of_sum_card (Pool r) (szBlk r) (hSumSzBlk r)
  let Row : Fin (k - 1) → Finset (BoardVert k) :=
    fun i => Finset.univ.biUnion (fun r : Fin k => PBlk r i)
  have hPBlkSubBlock : ∀ (r : Fin k) (i : Fin (k - 1)), PBlk r i ⊆ boardBlock k r := by
    intro r i
    refine (hPBlkSub r i).trans ?_
    dsimp [Pool]
    by_cases hEq : r = r_star
    · subst hEq; rw [ite_eq_left rfl]; exact Finset.erase_subset _ _
    · rw [ite_eq_right hEq]; exact Finset.sdiff_subset
  refine ⟨T', r_star, Row, Finset.subset_union_left, hT'_card, hT'_disj_G0, hT'_disj_rstar,
    ?_, ?_, ?_, ?_, hFiltLtCard, hFiltGeCard, ?_, ?_⟩
  · intro i
    rw [Finset.disjoint_right]
    intro u huRow huT'
    rcases Finset.mem_biUnion.mp huRow with ⟨r, _, hur⟩
    have huPool := hPBlkSub r i hur
    dsimp [Pool] at huPool
    by_cases hrr : r = r_star
    · subst hrr
      rw [ite_eq_left rfl] at huPool
      exact Finset.disjoint_left.mp hT'_disj_rstar huT' (Finset.mem_of_mem_erase huPool)
    · rw [ite_eq_right hrr] at huPool
      exact (Finset.mem_sdiff.mp huPool).2 huT'
  · intro i hk0'
    have hz0_eq : (⟨0, hk0'⟩ : Fin k) = z0 := rfl
    rw [hz0_eq, Finset.disjoint_left]
    intro u huR0 huRow
    rcases Finset.mem_biUnion.mp huRow with ⟨r, _, hur⟩
    rcases Finset.mem_insert.mp huR0 with rfl | huG0
    · by_cases hrr : r = r_star
      · subst hrr
        have huPool := hPBlkSub r i hur
        dsimp [Pool] at huPool
        rw [ite_eq_left rfl] at huPool
        exact (Finset.mem_erase.mp huPool).1 rfl
      · have huB := hPBlkSubBlock r i hur
        rcases Finset.mem_image.mp huB with ⟨y, _, hEq⟩
        exact hrr (Prod.mk.inj (Sum.inr.inj hEq)).1
    · exact Finset.disjoint_left.mp (boardG0_disjoint_block k r) huG0 (hPBlkSubBlock r i hur)
  · intro i j hij
    rw [Finset.disjoint_left]
    intro u hui huj
    rcases Finset.mem_biUnion.mp hui with ⟨r₁, _, hur₁⟩
    rcases Finset.mem_biUnion.mp huj with ⟨r₂, _, hur₂⟩
    by_cases hrr : r₁ = r₂
    · subst hrr
      exact Finset.disjoint_left.mp (hPBlkDisj r₁ i j hij) hur₁ hur₂
    · exact Finset.disjoint_left.mp (boardBlock_disjoint k hrr)
        (hPBlkSubBlock r₁ i hur₁) (hPBlkSubBlock r₂ j hur₂)
  · intro i hk0'
    have hz0_eq : (⟨0, hk0'⟩ : Fin k) = z0 := rfl
    rw [hz0_eq]
    obtain ⟨_, hRBlk, _⟩ :=
      assemble_row_slices (∅ : Finset (BoardVert k)) (Finset.empty_subset _)
        (fun r => PBlk r i) (fun r => hPBlkSubBlock r i)
    rw [Finset.empty_union] at hRBlk
    have hCard1 : (PBlk r_star i).card = 1 := by
      rw [hPBlkCard r_star i]
      dsimp [szBlk]
      by_cases hi : i.1 < h
      · rw [dite_eq_left hi]
        have hNotOcc : r_star ∉ Occ := Finset.disjoint_right.mp hOccDisjMissed hr_star
        have hNotM' : r_star ∉ M' := Finset.notMem_erase r_star Missed
        have hne1 : r_star ≠ (eHole ⟨i.1, hi⟩).1.1 := fun hEq => hNotOcc (hEq ▸ (eHole ⟨i.1, hi⟩).1.2)
        have hne2 : r_star ≠ (eDbl ⟨i.1, hi⟩).1 := fun hEq => hNotM' (hEq ▸ (eDbl ⟨i.1, hi⟩).2)
        rw [ite_eq_right hne1, ite_eq_right hne2]
      · rw [dite_eq_right hi]
    obtain ⟨u, huEq⟩ := Finset.card_eq_one.mp hCard1
    have huMem : u ∈ PBlk r_star i := huEq ▸ Finset.mem_singleton_self u
    have huPool := hPBlkSub r_star i huMem
    dsimp [Pool] at huPool
    rw [ite_eq_left rfl] at huPool
    rcases Finset.mem_erase.mp huPool with ⟨huNe0, huB⟩
    rcases Finset.mem_image.mp huB with ⟨y_i, _, rfl⟩
    have hyNe : y_i ≠ z0 := fun hy => huNe0 (by rw [hy])
    refine ⟨y_i, hyNe, ?_⟩
    rw [hRBlk r_star, huEq]
  · intro i hi
    obtain ⟨_, hRBlk, hRCard⟩ :=
      assemble_row_slices (∅ : Finset (BoardVert k)) (Finset.empty_subset _)
        (fun r => PBlk r i) (fun r => hPBlkSubBlock r i)
    rw [Finset.empty_union] at hRBlk hRCard
    rw [Finset.card_empty, zero_add] at hRCard
    let r_skip := (eHole ⟨i.1, hi⟩).1.1
    let r_dbl := (eDbl ⟨i.1, hi⟩).1
    have hr_skip_Occ : r_skip ∈ Occ := (eHole ⟨i.1, hi⟩).1.2
    have hr_dbl_M' : r_dbl ∈ M' := (eDbl ⟨i.1, hi⟩).2
    have hne_dbl_skip : r_dbl ≠ r_skip := by
      intro hEq
      exact Finset.disjoint_left.mp hOccDisjMissed hr_skip_Occ
        (Finset.mem_of_mem_erase (hEq ▸ hr_dbl_M'))
    have hPBlk_i : ∀ r : Fin k,
        (PBlk r i).card = if r = r_skip then 0 else if r = r_dbl then 2 else 1 := by
      intro r
      rw [hPBlkCard r i]
      dsimp [szBlk, r_skip, r_dbl]
      rw [dite_eq_left hi]
    have hSumK : ∑ r : Fin k, (PBlk r i).card = k := by
      simp_rw [hPBlk_i]
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ r_skip)]
      simp only [↓reduceIte, add_zero]
      have hr_dbl_mem : r_dbl ∈ (Finset.univ : Finset (Fin k)).erase r_skip :=
        Finset.mem_erase.mpr ⟨hne_dbl_skip, Finset.mem_univ r_dbl⟩
      rw [← Finset.sum_erase_add (Finset.univ.erase r_skip) _ hr_dbl_mem]
      rw [ite_eq_right hne_dbl_skip, ite_eq_left rfl]
      have hRest1 : ∑ x ∈ (Finset.univ.erase r_skip).erase r_dbl,
          (if x = r_skip then 0 else if x = r_dbl then 2 else 1) = k - 2 := by
        calc
          ∑ x ∈ (Finset.univ.erase r_skip).erase r_dbl,
              (if x = r_skip then 0 else if x = r_dbl then 2 else 1)
              = ∑ _x ∈ (Finset.univ.erase r_skip).erase r_dbl, 1 := by
                refine Finset.sum_congr rfl fun x hx => ?_
                have hx1 : x ≠ r_dbl := (Finset.mem_erase.mp hx).1
                have hx2 : x ≠ r_skip := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                rw [ite_eq_right hx2, ite_eq_right hx1]
          _ = k - 2 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem hr_dbl_mem,
                  Finset.card_erase_of_mem (Finset.mem_univ r_skip),
                  Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
                omega
      rw [hRest1]; omega
    refine @mem_TypeD_of_slices k hk (Row i) ?_ r_skip r_dbl hne_dbl_skip ?_ ?_
    · rw [hRCard, hSumK]
    · rw [hRBlk r_dbl, hPBlk_i r_dbl, ite_eq_right hne_dbl_skip, ite_eq_left rfl]
    · intro r hr1 hr2
      rw [hRBlk r, hPBlk_i r, ite_eq_right hr1, ite_eq_right hr2]
  · intro i hge
    obtain ⟨_, hRBlk, hRCard⟩ :=
      assemble_row_slices (∅ : Finset (BoardVert k)) (Finset.empty_subset _)
        (fun r => PBlk r i) (fun r => hPBlkSubBlock r i)
    rw [Finset.empty_union] at hRBlk hRCard
    rw [Finset.card_empty, zero_add] at hRCard
    have hPBlk_i : ∀ r : Fin k, (PBlk r i).card = 1 := by
      intro r
      rw [hPBlkCard r i]; dsimp [szBlk]; exact dite_eq_right hge
    refine @mem_TypeF_of_slices k (Row i) ?_ ?_
    · rw [hRCard]; simp_rw [hPBlk_i]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    · intro r; rw [hRBlk r, hPBlk_i r]

/-! ### Orbit-Symmetry Averaging Bounds (1) and (2) and Load Summation -/

def indA {k : ℕ} (A : Finset (Finset (BoardVert k))) (S : Finset (BoardVert k)) : ℝ :=
  if S ∈ A then 1 else 0

def indNotA {k : ℕ} (A : Finset (Finset (BoardVert k))) (S : Finset (BoardVert k)) : ℝ :=
  if S ∉ A then 1 else 0

lemma indA_nonneg {k : ℕ} (A : Finset (Finset (BoardVert k))) (S : Finset (BoardVert k)) :
    0 ≤ indA A S := by
  dsimp [indA]; split_ifs <;> norm_num

lemma indNotA_nonneg {k : ℕ} (A : Finset (Finset (BoardVert k)))
    (S : Finset (BoardVert k)) : 0 ≤ indNotA A S := by
  dsimp [indNotA]; split_ifs <;> norm_num

lemma sum_indNotA {k : ℕ} (Orb A : Finset (Finset (BoardVert k))) :
    ∑ S ∈ Orb, indNotA A S = ((Orb \ A).card : ℝ) := by
  dsimp [indNotA]
  rw [← Finset.sum_filter]
  have hEq : Orb.filter (fun S => S ∉ A) = Orb \ A := by
    ext S; simp [Finset.mem_sdiff]
  rw [hEq, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma indA_le_sum_indNotA {k : ℕ} {A : Finset (Finset (BoardVert k))}
    (hSys : IsAbstractBoardSystem k A)
    {T : Finset (BoardVert k)}
    (AllSets : Fin (k + 1) → Finset (BoardVert k))
    (hNonempty : ∀ i : Fin (k + 1), (AllSets i).Nonempty)
    (hDisj : ∀ i j : Fin (k + 1), i ≠ j → Disjoint (AllSets i) (AllSets j))
    (Check : Finset (Fin (k + 1)))
    (hUncheckedInA : T ∈ A → ∀ i : Fin (k + 1), i ∉ Check → AllSets i ∈ A) :
    indA A T ≤ ∑ i ∈ Check, indNotA A (AllSets i) := by
  by_cases hTA : T ∈ A
  · have hExMissing : ∃ i ∈ Check, AllSets i ∉ A := by
      by_contra hAllIn
      push Not at hAllIn
      have hMemAll : ∀ i : Fin (k + 1), AllSets i ∈ A := by
        intro i
        by_cases hi : i ∈ Check
        · exact hAllIn i hi
        · exact hUncheckedInA hTA i hi
      have hInj : Function.Injective AllSets := by
        intro i j hEq
        by_contra hij
        have hD := hDisj i j hij
        rw [hEq, Finset.disjoint_self_iff_empty] at hD
        exact (Finset.not_nonempty_iff_eq_empty.mpr hD) (hNonempty j)
      refine hSys.matchingFree ⟨Finset.univ.image AllSets, ?_, ?_, ?_⟩
      · intro S hS
        rcases Finset.mem_image.mp hS with ⟨i, _, rfl⟩
        exact hMemAll i
      · intro S₁ hS₁ S₂ hS₂ hne
        rcases Finset.mem_image.mp hS₁ with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp hS₂ with ⟨j, _, rfl⟩
        exact hDisj i j (fun h => hne (congrArg AllSets h))
      · rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
    rcases hExMissing with ⟨i₀, hi₀Check, hi₀NotA⟩
    dsimp [indA]
    rw [ite_eq_left hTA]
    have h1 : (1 : ℝ) = indNotA A (AllSets i₀) := by
      dsimp [indNotA]; rw [ite_eq_left hi₀NotA]
    rw [h1]
    exact Finset.single_le_sum (fun i _ => indNotA_nonneg A (AllSets i)) hi₀Check
  · dsimp [indA]
    rw [ite_eq_right hTA]
    exact Finset.sum_nonneg fun i _ => indNotA_nonneg A (AllSets i)

/-- Precomposes the permutation in block `r_star` with `η : Equiv.Perm (Fin k)`. -/
def tweakSym {k : ℕ} (r_star : Fin k) (η : Equiv.Perm (Fin k))
    (γ : BoardSym k) : BoardSym k :=
  (γ.1, γ.2.1, Function.update γ.2.2 r_star (η.trans (γ.2.2 r_star)))

lemma tweakSym_image_eq_of_disjoint {k : ℕ} (r_star : Fin k) (η : Equiv.Perm (Fin k))
    (γ : BoardSym k) {S : Finset (BoardVert k)} (hDisj : Disjoint S (boardBlock k r_star)) :
    S.image (symAct (tweakSym r_star η γ)) = S.image (symAct γ) := by
  refine Finset.image_congr fun u hu => ?_
  cases u with
  | inl x => rfl
  | inr ry =>
    rcases ry with ⟨r, y⟩
    have hne : r ≠ r_star := by
      intro hEq
      exact Finset.disjoint_left.mp hDisj hu
        (hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ y))
    rw [symAct_inr, symAct_inr]
    dsimp [tweakSym]
    rw [Function.update_of_ne hne]

lemma tweakSym_image_eq_of_fixed_point {k : ℕ} (r_star : Fin k) (η : Equiv.Perm (Fin k))
    (γ : BoardSym k) {S : Finset (BoardVert k)} {y₀ : Fin k}
    (hSlice : S ∩ boardBlock k r_star = {Sum.inr (r_star, y₀)})
    (hFix : η y₀ = y₀) :
    S.image (symAct (tweakSym r_star η γ)) = S.image (symAct γ) := by
  refine Finset.image_congr fun u hu => ?_
  cases u with
  | inl x => rfl
  | inr ry =>
    rcases ry with ⟨r, y⟩
    rw [symAct_inr, symAct_inr]
    dsimp [tweakSym]
    by_cases hrr : r = r_star
    · rw [hrr, Function.update_self]
      have huInter : (Sum.inr (r_star, y) : BoardVert k) ∈ S ∩ boardBlock k r_star :=
        Finset.mem_inter.mpr ⟨hrr ▸ hu, Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩
      rw [hSlice, Finset.mem_singleton] at huInter
      have hy : y = y₀ := (Prod.mk.inj (Sum.inr.inj huInter)).2
      rw [hy]
      simp [hFix]
    · rw [Function.update_of_ne hrr]

/-- Bound (1) for `z = boardRes k T > 0`:
`|Γ|⁻¹ ∑_{γ ∈ Γ} 1_A(γ(T)) ≤ (z + 1) f + (k - 1 - z) g`. -/
lemma orbit_bound_pos_res {k : ℕ} (hk : 2 ≤ k)
    {A : Finset (Finset (BoardVert k))} (hSys : IsAbstractBoardSystem k A)
    {T : Finset (BoardVert k)} (hd : T.card < k) (hz : 0 < boardRes k T) :
    ((TypeF k).card : ℝ) * ((TypeJ k).card : ℝ) *
        ∑ γ : BoardSym k, indA A (T.image (symAct γ)) ≤
      (Fintype.card (BoardSym k) : ℝ) *
        ((((boardRes k T + 1 : ℕ) : ℝ) * (((TypeF k) \ A).card : ℝ) * ((TypeJ k).card : ℝ)) +
         ((((k - 1 - boardRes k T : ℕ)) : ℝ) * (((TypeJ k) \ A).card : ℝ) * ((TypeF k).card : ℝ))) := by
  obtain ⟨T', Row, hTT', hT'card, hDisjT'Row, hDisjRows, hCardLt, hCardGe, hRowJ, hRowF⟩ :=
    exists_completion_pos_res hk T hd hz
  have hPointwise : ∀ γ : BoardSym k,
      indA A (T.image (symAct γ)) ≤
        ∑ i : Fin k, indNotA A ((Row i).image (symAct γ)) := by
    intro γ
    let AllSets : Fin (k + 1) → Finset (BoardVert k) := fun idx =>
      if idx.1 = 0 then T'.image (symAct γ)
      else (Row ⟨idx.1 - 1, by omega⟩).image (symAct γ)
    have hNonempty : ∀ idx : Fin (k + 1), (AllSets idx).Nonempty := by
      intro idx
      dsimp [AllSets]
      by_cases h0 : idx.1 = 0
      · rw [ite_eq_left h0]
        refine Finset.Nonempty.image ?_ _
        refine Finset.card_pos.mp ?_
        rw [hT'card]; omega
      · rw [ite_eq_right h0]
        refine Finset.Nonempty.image ?_ _
        refine Finset.card_pos.mp ?_
        let i : Fin k := ⟨idx.1 - 1, by omega⟩
        by_cases hi : i.1 < k - 1 - boardRes k T
        · rw [(typeJ_props (by omega) (hRowJ i hi)).1]; omega
        · rw [(typeF_props (hRowF i hi)).1]; omega
    have hDisjAll : ∀ a b : Fin (k + 1), a ≠ b → Disjoint (AllSets a) (AllSets b) := by
      intro a b hab
      have hDisjImg : ∀ X Y : Finset (BoardVert k), Disjoint X Y →
          Disjoint (X.image (symAct γ)) (Y.image (symAct γ)) := by
        intro X Y hD
        rw [Finset.disjoint_left] at hD ⊢
        intro u hu₁ hu₂
        rcases Finset.mem_image.mp hu₁ with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hu₂ with ⟨y, hy, hEq⟩
        exact hD hx ((symAct γ).injective hEq.symm ▸ hy)
      dsimp [AllSets]
      by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
      · exfalso; exact hab (Fin.ext (ha0.trans hb0.symm))
      · rw [ite_eq_left ha0, ite_eq_right hb0]
        exact hDisjImg _ _ (hDisjT'Row _)
      · rw [ite_eq_right ha0, ite_eq_left hb0]
        exact (hDisjImg _ _ (hDisjT'Row _)).symm
      · rw [ite_eq_right ha0, ite_eq_right hb0]
        have hne_i : (⟨a.1 - 1, by omega⟩ : Fin k) ≠ ⟨b.1 - 1, by omega⟩ := by
          intro hEq
          have hv : a.1 - 1 = b.1 - 1 := congrArg Fin.val hEq
          exact hab (Fin.ext (by omega))
        exact hDisjImg _ _ (hDisjRows _ _ hne_i)
    let Check : Finset (Fin (k + 1)) := Finset.univ.filter (fun idx => idx.1 ≠ 0)
    have hUnchecked : T.image (symAct γ) ∈ A →
        ∀ idx : Fin (k + 1), idx ∉ Check → AllSets idx ∈ A := by
      intro hTA idx hNotCheck
      have h0 : idx.1 = 0 := by
        by_contra hne
        exact hNotCheck (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hne⟩)
      dsimp [AllSets]
      rw [ite_eq_left h0]
      refine hSys.upward hTA (Finset.image_subset_image hTT') ?_
      rw [Finset.card_image_of_injective _ (symAct γ).injective, hT'card]; omega
    have hIneq := indA_le_sum_indNotA hSys AllSets hNonempty hDisjAll Check hUnchecked
    have hSumEq :
        ∑ idx ∈ Check, indNotA A (AllSets idx) =
          ∑ i : Fin k, indNotA A ((Row i).image (symAct γ)) := by
      refine Finset.sum_bij
        (fun idx _ => (⟨idx.1 - 1, by omega⟩ : Fin k))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hEq
        have hva : a.1 ≠ 0 := (Finset.mem_filter.mp ha).2
        have hvb : b.1 ≠ 0 := (Finset.mem_filter.mp hb).2
        have hv : a.1 - 1 = b.1 - 1 := congrArg Fin.val hEq
        exact Fin.ext (by omega)
      · intro i _
        let idx : Fin (k + 1) := ⟨i.1 + 1, by omega⟩
        refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, by dsimp [idx]; omega⟩, ?_⟩
        exact Fin.ext rfl
      · intro idx hidx
        have hne0 : idx.1 ≠ 0 := (Finset.mem_filter.mp hidx).2
        dsimp [AllSets]
        rw [ite_eq_right hne0]
    rwa [hSumEq] at hIneq
  -- Sum over γ : BoardSym k
  have hSumGamma :
      ∑ γ : BoardSym k, indA A (T.image (symAct γ)) ≤
        ∑ i : Fin k, ∑ γ : BoardSym k, indNotA A ((Row i).image (symAct γ)) := by
    calc
      ∑ γ : BoardSym k, indA A (T.image (symAct γ))
          ≤ ∑ γ : BoardSym k, ∑ i : Fin k, indNotA A ((Row i).image (symAct γ)) :=
            Finset.sum_le_sum fun γ _ => hPointwise γ
      _ = ∑ i : Fin k, ∑ γ : BoardSym k, indNotA A ((Row i).image (symAct γ)) :=
            Finset.sum_comm
  have hFJ_pos : 0 ≤ ((TypeF k).card : ℝ) * ((TypeJ k).card : ℝ) := by positivity
  have hScaled :
      ((TypeF k).card : ℝ) * ((TypeJ k).card : ℝ) *
          ∑ γ : BoardSym k, indA A (T.image (symAct γ)) ≤
        ∑ i : Fin k,
          ((TypeF k).card : ℝ) * ((TypeJ k).card : ℝ) *
            ∑ γ : BoardSym k, indNotA A ((Row i).image (symAct γ)) := by
    calc
      ((TypeF k).card : ℝ) * ((TypeJ k).card : ℝ) *
          ∑ γ : BoardSym k, indA A (T.image (symAct γ))
          ≤ ((TypeF k).card : ℝ) * ((TypeJ k).card : ℝ) *
              ∑ i : Fin k, ∑ γ : BoardSym k, indNotA A ((Row i).image (symAct γ)) :=
            mul_le_mul_of_nonneg_left hSumGamma hFJ_pos
      _ = ∑ i : Fin k,
            ((TypeF k).card : ℝ) * ((TypeJ k).card : ℝ) *
              ∑ γ : BoardSym k, indNotA A ((Row i).image (symAct γ)) := by
            rw [Finset.mul_sum]
  refine hScaled.trans (le_of_eq ?_)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
    (fun i : Fin k => i.1 < k - 1 - boardRes k T)]
  have hPartJ :
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < k - 1 - boardRes k T),
          ((TypeF k).card : ℝ) * ((TypeJ k).card : ℝ) *
            ∑ γ : BoardSym k, indNotA A ((Row i).image (symAct γ)) =
        (Fintype.card (BoardSym k) : ℝ) *
          ((((k - 1 - boardRes k T : ℕ)) : ℝ) * (((TypeJ k) \ A).card : ℝ) * ((TypeF k).card : ℝ)) := by
    obtain ⟨hClosedJ, hTransJ⟩ := typeJ_closed_and_trans hk
    have hEach : ∀ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < k - 1 - boardRes k T),
        ((TypeF k).card : ℝ) * ((TypeJ k).card : ℝ) *
            ∑ γ : BoardSym k, indNotA A ((Row i).image (symAct γ)) =
          ((TypeF k).card : ℝ) *
            ((Fintype.card (BoardSym k) : ℝ) * (((TypeJ k) \ A).card : ℝ)) := by
      intro i hi
      have hMemJ := hRowJ i (Finset.mem_filter.mp hi).2
      have hOrb := transitive_orbit_sum (TypeJ k) hClosedJ hTransJ (indNotA A) hMemJ
      rw [sum_indNotA] at hOrb
      calc
        ((TypeF k).card : ℝ) * ((TypeJ k).card : ℝ) *
            ∑ γ : BoardSym k, indNotA A ((Row i).image (symAct γ))
            = ((TypeF k).card : ℝ) * (((TypeJ k).card : ℝ) *
                ∑ γ : BoardSym k, indNotA A ((Row i).image (symAct γ))) := by ring
        _ = ((TypeF k).card : ℝ) *
              ((Fintype.card (BoardSym k) : ℝ) * (((TypeJ k) \ A).card : ℝ)) := by rw [hOrb]
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, hCardLt, nsmul_eq_mul]
    ring
  have hPartF :
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < k - 1 - boardRes k T),
          ((TypeF k).card : ℝ) * ((TypeJ k).card : ℝ) *
            ∑ γ : BoardSym k, indNotA A ((Row i).image (symAct γ)) =
        (Fintype.card (BoardSym k) : ℝ) *
          ((((boardRes k T + 1 : ℕ) : ℝ) * (((TypeF k) \ A).card : ℝ) * ((TypeJ k).card : ℝ))) := by
    obtain ⟨hClosedF, hTransF⟩ := typeF_closed_and_trans k
    have hEach : ∀ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < k - 1 - boardRes k T),
        ((TypeF k).card : ℝ) * ((TypeJ k).card : ℝ) *
            ∑ γ : BoardSym k, indNotA A ((Row i).image (symAct γ)) =
          ((TypeJ k).card : ℝ) *
            ((Fintype.card (BoardSym k) : ℝ) * (((TypeF k) \ A).card : ℝ)) := by
      intro i hi
      have hMemF := hRowF i (Finset.mem_filter.mp hi).2
      have hOrb := transitive_orbit_sum (TypeF k) hClosedF hTransF (indNotA A) hMemF
      rw [sum_indNotA] at hOrb
      calc
        ((TypeF k).card : ℝ) * ((TypeJ k).card : ℝ) *
            ∑ γ : BoardSym k, indNotA A ((Row i).image (symAct γ))
            = ((TypeJ k).card : ℝ) * (((TypeF k).card : ℝ) *
                ∑ γ : BoardSym k, indNotA A ((Row i).image (symAct γ))) := by ring
        _ = ((TypeJ k).card : ℝ) *
              ((Fintype.card (BoardSym k) : ℝ) * (((TypeF k) \ A).card : ℝ)) := by rw [hOrb]
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, hCardGe, nsmul_eq_mul]
    ring
  rw [hPartJ, hPartF]
  ring

/-- Bound (2) for `z = boardRes k T = 0` (`h = T.card - boardWidth k T`):
`(k - 1) |Γ|⁻¹ ∑_{γ ∈ Γ} 1_A(γ(T)) ≤ k ((k - 1 - h) f + h ℓ)`. -/
lemma orbit_bound_zero_res {k : ℕ} (hk : 2 ≤ k)
    {A : Finset (Finset (BoardVert k))} (hSys : IsAbstractBoardSystem k A)
    {T : Finset (BoardVert k)} (hd : T.card < k)
    (hc : 1 ≤ boardWidth k T) (hz : boardRes k T = 0) :
    let h := T.card - boardWidth k T
    (((k - 1 : ℕ) : ℝ) * ((TypeF k).card : ℝ) * ((TypeD k).card : ℝ)) *
        ∑ γ : BoardSym k, indA A (T.image (symAct γ)) ≤
      (Fintype.card (BoardSym k) : ℝ) * (k : ℝ) *
        (((((k - 1 - h : ℕ)) : ℝ) * (((TypeF k) \ A).card : ℝ) * ((TypeD k).card : ℝ)) +
         (((h : ℕ) : ℝ) * (((TypeD k) \ A).card : ℝ) * ((TypeF k).card : ℝ))) := by
  intro h
  have hk0 : 0 < k := by omega
  let z0 : Fin k := ⟨0, hk0⟩
  obtain ⟨T', r_star, Row, hTT', hT'card, hT'disjG0, hT'disjRstar,
    hDisjT'Row, hDisjR0Row, hDisjRows, hRowUniqueRstar, hCardLt, hCardGe, hRowD, hRowF⟩ :=
    exists_completion_zero_res hk T hd hc hz
  have hTdisjRstar : Disjoint T (boardBlock k r_star) := hT'disjRstar.mono_left hTT'
  let R0 : Finset (BoardVert k) := insert (Sum.inr (r_star, z0)) (boardG0 k)
  let Stab : Finset (BoardSym k) :=
    Finset.univ.filter (fun γ : BoardSym k => γ.2.2 r_star z0 = z0)
  -- Bijection φ : Stab ×ˢ univ → univ sending (γ, x) ↦ tweakSym r_star (Equiv.swap z0 x) γ
  let phiCoset : BoardSym k × Fin k → BoardSym k :=
    fun p => tweakSym r_star (Equiv.swap z0 p.2) p.1
  have hPhiCosetInj : ∀ ⦃p₁ p₂ : BoardSym k × Fin k⦄,
      p₁ ∈ Stab ×ˢ (Finset.univ : Finset (Fin k)) →
      p₂ ∈ Stab ×ˢ (Finset.univ : Finset (Fin k)) →
      phiCoset p₁ = phiCoset p₂ → p₁ = p₂ := by
    intro p₁ p₂ hp₁ hp₂ hEq
    have hStab₁ : p₁.1.2.2 r_star z0 = z0 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
    have hStab₂ : p₂.1.2.2 r_star z0 = z0 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
    have hAtX₁ : (phiCoset p₁).2.2 r_star p₁.2 = z0 := by
      dsimp [phiCoset, tweakSym]
      rw [Function.update_self]
      simp [Equiv.swap_apply_right, hStab₁]
    have hAtX₂ : (phiCoset p₂).2.2 r_star p₂.2 = z0 := by
      dsimp [phiCoset, tweakSym]
      rw [Function.update_self]
      simp [Equiv.swap_apply_right, hStab₂]
    have hxEq : p₁.2 = p₂.2 := by
      rw [hEq] at hAtX₁
      exact (phiCoset p₂).2.2 r_star |>.injective (hAtX₁.trans hAtX₂.symm)
    rcases p₁ with ⟨γ₁, x₁⟩
    rcases p₂ with ⟨γ₂, x₂⟩
    dsimp at hxEq
    subst hxEq
    refine Prod.ext ?_ rfl
    rcases γ₁ with ⟨σ₁, π₁, τ₁⟩
    rcases γ₂ with ⟨σ₂, π₂, τ₂⟩
    have h1 : σ₁ = σ₂ := congrArg Prod.fst hEq
    have h2 : π₁ = π₂ := congrArg (fun g : BoardSym k => g.2.1) hEq
    have h3 : Function.update τ₁ r_star ((Equiv.swap z0 x₁).trans (τ₁ r_star)) =
        Function.update τ₂ r_star ((Equiv.swap z0 x₁).trans (τ₂ r_star)) :=
      congrArg (fun g : BoardSym k => g.2.2) hEq
    subst h1; subst h2
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext r
    by_cases hrr : r = r_star
    · subst hrr
      have hrEq := congrFun h3 r
      simp only [Function.update_self] at hrEq
      apply Equiv.ext
      intro y
      have hyEq := Equiv.congr_fun hrEq (Equiv.swap z0 x₁ y)
      simpa [Equiv.swap_apply_self] using hyEq
    · have hrEq := congrFun h3 r
      simpa [Function.update_of_ne hrr] using hrEq
  have hPhiCosetSurj : ∀ η : BoardSym k,
      ∃ p ∈ Stab ×ˢ (Finset.univ : Finset (Fin k)), phiCoset p = η := by
    intro η
    let x : Fin k := (η.2.2 r_star).symm z0
    let γ : BoardSym k := tweakSym r_star (Equiv.swap z0 x) η
    have hγStab : γ ∈ Stab := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ γ, ?_⟩
      dsimp [γ, tweakSym, x]
      rw [Function.update_self]
      simp [Equiv.swap_apply_left]
    refine ⟨(γ, x), Finset.mem_product.mpr ⟨hγStab, Finset.mem_univ x⟩, ?_⟩
    rcases η with ⟨σ, π, τ⟩
    dsimp [phiCoset, γ, tweakSym]
    congr 2
    funext r
    by_cases hrr : r = r_star
    · subst hrr
      simp only [Function.update_self]
      ext y
      simp [Equiv.swap_apply_self]
    · simp [Function.update_of_ne hrr]
  -- 1. Relate full Γ-sum on T to Stab-sum on T: ∑_{η ∈ Γ} = k * ∑_{γ ∈ Stab}
  have hSumT_eq :
      ∑ η : BoardSym k, indA A (T.image (symAct η)) =
        (k : ℝ) * ∑ γ ∈ Stab, indA A (T.image (symAct γ)) := by
    have hBijSum :
        ∑ p ∈ Stab ×ˢ (Finset.univ : Finset (Fin k)),
            indA A (T.image (symAct (phiCoset p))) =
          ∑ η ∈ (Finset.univ : Finset (BoardSym k)), indA A (T.image (symAct η)) := by
      refine Finset.sum_bij (fun p _ => phiCoset p) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ hEq; exact hPhiCosetInj hp₁ hp₂ hEq
      · intro η _; rcases hPhiCosetSurj η with ⟨p, hp, hpeq⟩; exact ⟨p, hp, hpeq⟩
      · intro _ _; rfl
    rw [← hBijSum, Finset.sum_product]
    have hInner : ∀ γ ∈ Stab,
        ∑ x ∈ (Finset.univ : Finset (Fin k)),
            indA A (T.image (symAct (phiCoset (γ, x)))) =
          (k : ℝ) * indA A (T.image (symAct γ)) := by
      intro γ _
      have hConst : ∀ x ∈ (Finset.univ : Finset (Fin k)),
          indA A (T.image (symAct (phiCoset (γ, x)))) = indA A (T.image (symAct γ)) := by
        intro x _
        dsimp [phiCoset]
        rw [tweakSym_image_eq_of_disjoint r_star (Equiv.swap z0 x) γ hTdisjRstar]
      rw [Finset.sum_congr rfl hConst, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hInner, ← Finset.mul_sum]
  -- 2. Relate Stab-sum on each Row i to full Γ-sum on Row i: (k - 1) * ∑_{γ ∈ Stab} ≤ ∑_{η ∈ Γ}
  have hSumRow_le : ∀ i : Fin (k - 1),
      ((k - 1 : ℕ) : ℝ) * ∑ γ ∈ Stab, indNotA A ((Row i).image (symAct γ)) ≤
        ∑ η : BoardSym k, indNotA A ((Row i).image (symAct η)) := by
    intro i
    obtain ⟨y_i, hy_ne0, hSlice_i⟩ := hRowUniqueRstar i hk0
    let GoodX : Finset (Fin k) := (Finset.univ : Finset (Fin k)).erase y_i
    have hGoodCard : GoodX.card = k - 1 := by
      dsimp [GoodX]
      rw [Finset.card_erase_of_mem (Finset.mem_univ y_i), Finset.card_univ, Fintype.card_fin]
    have hBijSum :
        ∑ p ∈ Stab ×ˢ (Finset.univ : Finset (Fin k)),
            indNotA A ((Row i).image (symAct (phiCoset p))) =
          ∑ η : BoardSym k, indNotA A ((Row i).image (symAct η)) := by
      refine Finset.sum_bij (fun p _ => phiCoset p) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ hEq; exact hPhiCosetInj hp₁ hp₂ hEq
      · intro η _; rcases hPhiCosetSurj η with ⟨p, hp, hpeq⟩; exact ⟨p, hp, hpeq⟩
      · intro _ _; rfl
    have hSubProd : Stab ×ˢ GoodX ⊆ Stab ×ˢ (Finset.univ : Finset (Fin k)) :=
      Finset.product_subset_product_right (Finset.erase_subset y_i Finset.univ)
    have hLeSub :
        ∑ p ∈ Stab ×ˢ GoodX, indNotA A ((Row i).image (symAct (phiCoset p))) ≤
          ∑ p ∈ Stab ×ˢ (Finset.univ : Finset (Fin k)),
            indNotA A ((Row i).image (symAct (phiCoset p))) :=
      Finset.sum_le_sum_of_subset_of_nonneg hSubProd
        (fun p _ _ => indNotA_nonneg A ((Row i).image (symAct (phiCoset p))))
    have hEvalGood :
        ∑ p ∈ Stab ×ˢ GoodX, indNotA A ((Row i).image (symAct (phiCoset p))) =
          ((k - 1 : ℕ) : ℝ) * ∑ γ ∈ Stab, indNotA A ((Row i).image (symAct γ)) := by
      rw [Finset.sum_product]
      have hInner : ∀ γ ∈ Stab,
          ∑ x ∈ GoodX, indNotA A ((Row i).image (symAct (phiCoset (γ, x)))) =
            ((k - 1 : ℕ) : ℝ) * indNotA A ((Row i).image (symAct γ)) := by
        intro γ _
        have hConst : ∀ x ∈ GoodX,
            indNotA A ((Row i).image (symAct (phiCoset (γ, x)))) =
              indNotA A ((Row i).image (symAct γ)) := by
          intro x hx
          have hx_ne : y_i ≠ x := fun hEq => (Finset.mem_erase.mp hx).1 hEq.symm
          have hFix : Equiv.swap z0 x y_i = y_i :=
            Equiv.swap_apply_of_ne_of_ne hy_ne0 hx_ne
          dsimp [phiCoset]
          rw [tweakSym_image_eq_of_fixed_point r_star (Equiv.swap z0 x) γ hSlice_i hFix]
        rw [Finset.sum_congr rfl hConst, Finset.sum_const, hGoodCard, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hInner, ← Finset.mul_sum]
    linarith
  -- 3. Pointwise matching inequality for γ ∈ Stab
  have hPointwiseStab : ∀ γ ∈ Stab,
      indA A (T.image (symAct γ)) ≤
        ∑ i : Fin (k - 1), indNotA A ((Row i).image (symAct γ)) := by
    intro γ hγStab
    have hFix0 : γ.2.2 r_star z0 = z0 := (Finset.mem_filter.mp hγStab).2
    let AllSets : Fin (k + 1) → Finset (BoardVert k) := fun idx =>
      if idx.1 = 0 then T'.image (symAct γ)
      else if idx.1 = 1 then R0.image (symAct γ)
      else
        have hlt : idx.1 - 2 < k - 1 := by omega
        (Row ⟨idx.1 - 2, hlt⟩).image (symAct γ)
    have hDisjT'R0 : Disjoint T' R0 := by
      dsimp [R0]
      rw [Finset.disjoint_insert_right]
      refine ⟨?_, hT'disjG0⟩
      intro hMem
      exact Finset.disjoint_left.mp hT'disjRstar hMem
        (Finset.mem_image_of_mem _ (Finset.mem_univ z0))
    have hNonempty : ∀ idx : Fin (k + 1), (AllSets idx).Nonempty := by
      intro idx
      dsimp [AllSets]
      by_cases h0 : idx.1 = 0
      · rw [ite_eq_left h0]
        exact (Finset.card_pos.mp (by rw [hT'card]; omega)).image _
      · rw [ite_eq_right h0]
        by_cases h1 : idx.1 = 1
        · rw [ite_eq_left h1]
          exact ⟨symAct γ (Sum.inr (r_star, z0)),
            Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)⟩
        · rw [ite_eq_right h1]
          refine Finset.Nonempty.image ?_ _
          refine Finset.card_pos.mp ?_
          let i : Fin (k - 1) := ⟨idx.1 - 2, by omega⟩
          by_cases hi : i.1 < h
          · rw [(typeD_props hk (hRowD i hi)).1]; omega
          · rw [(typeF_props (hRowF i hi)).1]; omega
    have hDisjAll : ∀ a b : Fin (k + 1), a ≠ b → Disjoint (AllSets a) (AllSets b) := by
      intro a b hab
      have hDisjImg : ∀ X Y : Finset (BoardVert k), Disjoint X Y →
          Disjoint (X.image (symAct γ)) (Y.image (symAct γ)) := by
        intro X Y hD
        rw [Finset.disjoint_left] at hD ⊢
        intro u hu₁ hu₂
        rcases Finset.mem_image.mp hu₁ with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hu₂ with ⟨y, hy, hEq⟩
        exact hD hx ((symAct γ).injective hEq.symm ▸ hy)
      dsimp [AllSets]
      by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
      · exfalso; exact hab (Fin.ext (ha0.trans hb0.symm))
      · rw [ite_eq_left ha0, ite_eq_right hb0]
        by_cases hb1 : b.1 = 1
        · rw [ite_eq_left hb1]; exact hDisjImg _ _ hDisjT'R0
        · rw [ite_eq_right hb1]; exact hDisjImg _ _ (hDisjT'Row _)
      · rw [ite_eq_right ha0, ite_eq_left hb0]
        by_cases ha1 : a.1 = 1
        · rw [ite_eq_left ha1]; exact (hDisjImg _ _ hDisjT'R0).symm
        · rw [ite_eq_right ha1]; exact (hDisjImg _ _ (hDisjT'Row _)).symm
      · rw [ite_eq_right ha0, ite_eq_right hb0]
        by_cases ha1 : a.1 = 1 <;> by_cases hb1 : b.1 = 1
        · exfalso; exact hab (Fin.ext (ha1.trans hb1.symm))
        · rw [ite_eq_left ha1, ite_eq_right hb1]
          exact hDisjImg _ _ (hDisjR0Row _ hk0)
        · rw [ite_eq_right ha1, ite_eq_left hb1]
          exact (hDisjImg _ _ (hDisjR0Row _ hk0)).symm
        · rw [ite_eq_right ha1, ite_eq_right hb1]
          have hne_i : (⟨a.1 - 2, by omega⟩ : Fin (k - 1)) ≠ ⟨b.1 - 2, by omega⟩ := by
            intro hEq
            have hv : a.1 - 2 = b.1 - 2 := congrArg Fin.val hEq
            exact hab (Fin.ext (by omega))
          exact hDisjImg _ _ (hDisjRows _ _ hne_i)
    let Check : Finset (Fin (k + 1)) := Finset.univ.filter (fun idx => 2 ≤ idx.1)
    have hR0ImgInA : R0.image (symAct γ) ∈ A := by
      have hImgEq : R0.image (symAct γ) = insert (Sum.inr (γ.2.1 r_star, z0)) (boardG0 k) := by
        dsimp [R0]
        rw [Finset.image_insert, symAct_inr, hFix0]
        congr 1
        ext u
        simp only [boardG0, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨v, ⟨x, rfl⟩, rfl⟩
          exact ⟨γ.1 x, rfl⟩
        · rintro ⟨x', rfl⟩
          exact ⟨Sum.inl (γ.1.symm x'), ⟨γ.1.symm x', rfl⟩, by simp⟩
      rw [hImgEq]
      exact hSys.zero_edges (γ.2.1 r_star) hk0
    have hUnchecked : T.image (symAct γ) ∈ A →
        ∀ idx : Fin (k + 1), idx ∉ Check → AllSets idx ∈ A := by
      intro hTA idx hNotCheck
      have hlt2 : idx.1 < 2 := by
        by_contra hge
        exact hNotCheck (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, by omega⟩)
      dsimp [AllSets]
      by_cases h0 : idx.1 = 0
      · rw [ite_eq_left h0]
        refine hSys.upward hTA (Finset.image_subset_image hTT') ?_
        rw [Finset.card_image_of_injective _ (symAct γ).injective, hT'card]; omega
      · have h1 : idx.1 = 1 := by omega
        rw [ite_eq_right h0, ite_eq_left h1]
        exact hR0ImgInA
    have hIneq := indA_le_sum_indNotA hSys AllSets hNonempty hDisjAll Check hUnchecked
    have hSumEq :
        ∑ idx ∈ Check, indNotA A (AllSets idx) =
          ∑ i : Fin (k - 1), indNotA A ((Row i).image (symAct γ)) := by
      refine Finset.sum_bij
        (fun idx hidx =>
          have hge2 : 2 ≤ idx.1 := (Finset.mem_filter.mp hidx).2
          (⟨idx.1 - 2, by omega⟩ : Fin (k - 1)))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hEq
        have ha2 : 2 ≤ a.1 := (Finset.mem_filter.mp ha).2
        have hb2 : 2 ≤ b.1 := (Finset.mem_filter.mp hb).2
        have hv : a.1 - 2 = b.1 - 2 := by simpa using congrArg Fin.val hEq
        exact Fin.ext (by omega)
      · intro i _
        let idx : Fin (k + 1) := ⟨i.1 + 2, by omega⟩
        refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, by dsimp [idx]; omega⟩, ?_⟩
        exact Fin.ext rfl
      · intro idx hidx
        have hge2 : 2 ≤ idx.1 := (Finset.mem_filter.mp hidx).2
        dsimp [AllSets]
        rw [ite_eq_right (by omega : idx.1 ≠ 0), ite_eq_right (by omega : idx.1 ≠ 1)]
    rwa [hSumEq] at hIneq
  -- 4. Combine Stab sum with hSumT_eq, hSumRow_le, and transitive_orbit_sum
  have hStabBound :
      ((k - 1 : ℕ) : ℝ) * ∑ γ ∈ Stab, indA A (T.image (symAct γ)) ≤
        ∑ i : Fin (k - 1), ∑ η : BoardSym k, indNotA A ((Row i).image (symAct η)) := by
    calc
      ((k - 1 : ℕ) : ℝ) * ∑ γ ∈ Stab, indA A (T.image (symAct γ))
          ≤ ((k - 1 : ℕ) : ℝ) *
              ∑ γ ∈ Stab, ∑ i : Fin (k - 1), indNotA A ((Row i).image (symAct γ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hPointwiseStab) (by positivity)
      _ = ∑ i : Fin (k - 1),
            ((k - 1 : ℕ) : ℝ) * ∑ γ ∈ Stab, indNotA A ((Row i).image (symAct γ)) := by
            rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ i : Fin (k - 1), ∑ η : BoardSym k, indNotA A ((Row i).image (symAct η)) :=
            Finset.sum_le_sum fun i _ => hSumRow_le i
  have hFullBound :
      ((k - 1 : ℕ) : ℝ) * ∑ η : BoardSym k, indA A (T.image (symAct η)) ≤
        (k : ℝ) * ∑ i : Fin (k - 1), ∑ η : BoardSym k, indNotA A ((Row i).image (symAct η)) := by
    rw [hSumT_eq]
    calc
      ((k - 1 : ℕ) : ℝ) * ((k : ℝ) * ∑ γ ∈ Stab, indA A (T.image (symAct γ)))
          = (k : ℝ) * (((k - 1 : ℕ) : ℝ) * ∑ γ ∈ Stab, indA A (T.image (symAct γ))) := by ring
      _ ≤ (k : ℝ) * ∑ i : Fin (k - 1), ∑ η : BoardSym k, indNotA A ((Row i).image (symAct η)) :=
            mul_le_mul_of_nonneg_left hStabBound (by positivity)
  have hFD_pos : 0 ≤ ((TypeF k).card : ℝ) * ((TypeD k).card : ℝ) := by positivity
  have hScaled :
      (((k - 1 : ℕ) : ℝ) * ((TypeF k).card : ℝ) * ((TypeD k).card : ℝ)) *
          ∑ η : BoardSym k, indA A (T.image (symAct η)) ≤
        (k : ℝ) * ∑ i : Fin (k - 1),
          ((TypeF k).card : ℝ) * ((TypeD k).card : ℝ) *
            ∑ η : BoardSym k, indNotA A ((Row i).image (symAct η)) := by
    calc
      (((k - 1 : ℕ) : ℝ) * ((TypeF k).card : ℝ) * ((TypeD k).card : ℝ)) *
          ∑ η : BoardSym k, indA A (T.image (symAct η))
          = (((TypeF k).card : ℝ) * ((TypeD k).card : ℝ)) *
              (((k - 1 : ℕ) : ℝ) * ∑ η : BoardSym k, indA A (T.image (symAct η))) := by ring
      _ ≤ (((TypeF k).card : ℝ) * ((TypeD k).card : ℝ)) *
            ((k : ℝ) * ∑ i : Fin (k - 1), ∑ η : BoardSym k, indNotA A ((Row i).image (symAct η))) :=
          mul_le_mul_of_nonneg_left hFullBound hFD_pos
      _ = (k : ℝ) * ∑ i : Fin (k - 1),
            ((TypeF k).card : ℝ) * ((TypeD k).card : ℝ) *
              ∑ η : BoardSym k, indNotA A ((Row i).image (symAct η)) := by
          rw [← mul_assoc, mul_comm (((TypeF k).card : ℝ) * ((TypeD k).card : ℝ)) (k : ℝ),
            mul_assoc, Finset.mul_sum]
  refine hScaled.trans (le_of_eq ?_)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (k - 1)))
    (fun i : Fin (k - 1) => i.1 < h)]
  obtain ⟨hClosedD, hTransD⟩ := typeD_closed_and_trans hk
  obtain ⟨hClosedF, hTransF⟩ := typeF_closed_and_trans k
  have hPartD :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (k - 1) => i.1 < h),
          ((TypeF k).card : ℝ) * ((TypeD k).card : ℝ) *
            ∑ η : BoardSym k, indNotA A ((Row i).image (symAct η)) =
        (Fintype.card (BoardSym k) : ℝ) *
          (((h : ℕ) : ℝ) * (((TypeD k) \ A).card : ℝ) * ((TypeF k).card : ℝ)) := by
    have hEach : ∀ i ∈ Finset.univ.filter (fun i : Fin (k - 1) => i.1 < h),
        ((TypeF k).card : ℝ) * ((TypeD k).card : ℝ) *
            ∑ η : BoardSym k, indNotA A ((Row i).image (symAct η)) =
          ((TypeF k).card : ℝ) *
            ((Fintype.card (BoardSym k) : ℝ) * (((TypeD k) \ A).card : ℝ)) := by
      intro i hi
      have hMemD := hRowD i (Finset.mem_filter.mp hi).2
      have hOrb := transitive_orbit_sum (TypeD k) hClosedD hTransD (indNotA A) hMemD
      rw [sum_indNotA] at hOrb
      calc
        ((TypeF k).card : ℝ) * ((TypeD k).card : ℝ) *
            ∑ η : BoardSym k, indNotA A ((Row i).image (symAct η))
            = ((TypeF k).card : ℝ) * (((TypeD k).card : ℝ) *
                ∑ η : BoardSym k, indNotA A ((Row i).image (symAct η))) := by ring
        _ = ((TypeF k).card : ℝ) *
              ((Fintype.card (BoardSym k) : ℝ) * (((TypeD k) \ A).card : ℝ)) := by rw [hOrb]
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, hCardLt, nsmul_eq_mul]
    ring
  have hPartF :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (k - 1) => ¬ i.1 < h),
          ((TypeF k).card : ℝ) * ((TypeD k).card : ℝ) *
            ∑ η : BoardSym k, indNotA A ((Row i).image (symAct η)) =
        (Fintype.card (BoardSym k) : ℝ) *
          ((((k - 1 - h : ℕ)) : ℝ) * (((TypeF k) \ A).card : ℝ) * ((TypeD k).card : ℝ)) := by
    have hEach : ∀ i ∈ Finset.univ.filter (fun i : Fin (k - 1) => ¬ i.1 < h),
        ((TypeF k).card : ℝ) * ((TypeD k).card : ℝ) *
            ∑ η : BoardSym k, indNotA A ((Row i).image (symAct η)) =
          ((TypeD k).card : ℝ) *
            ((Fintype.card (BoardSym k) : ℝ) * (((TypeF k) \ A).card : ℝ)) := by
      intro i hi
      have hMemF := hRowF i (Finset.mem_filter.mp hi).2
      have hOrb := transitive_orbit_sum (TypeF k) hClosedF hTransF (indNotA A) hMemF
      rw [sum_indNotA] at hOrb
      calc
        ((TypeF k).card : ℝ) * ((TypeD k).card : ℝ) *
            ∑ η : BoardSym k, indNotA A ((Row i).image (symAct η))
            = ((TypeD k).card : ℝ) * (((TypeF k).card : ℝ) *
                ∑ η : BoardSym k, indNotA A ((Row i).image (symAct η))) := by ring
        _ = ((TypeD k).card : ℝ) *
              ((Fintype.card (BoardSym k) : ℝ) * (((TypeF k) \ A).card : ℝ)) := by rw [hOrb]
    rw [Finset.sum_congr rfl hEach, Finset.sum_const, hCardGe, nsmul_eq_mul]
    ring
  rw [hPartD, hPartF]
  ring

/-! ### Short-Set Load Bounds and Reduction to Three Total-Charge Inequalities -/

def ShortBoardSets (k : ℕ) : Finset (Finset (BoardVert k)) :=
  Finset.univ.filter (fun T => T.card < k ∧ 1 ≤ boardWidth k T)

noncomputable def coefF (k : ℕ) (T : Finset (BoardVert k)) : ℝ :=
  if 0 < boardRes k T then ((boardRes k T + 1 : ℕ) : ℝ)
  else ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * (((k - 1 - (T.card - boardWidth k T) : ℕ)) : ℝ)

noncomputable def coefJ (k : ℕ) (T : Finset (BoardVert k)) : ℝ :=
  if 0 < boardRes k T then (((k - 1 - boardRes k T : ℕ)) : ℝ) else 0

noncomputable def coefD (k : ℕ) (T : Finset (BoardVert k)) : ℝ :=
  if 0 < boardRes k T then 0
  else ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * (((T.card - boardWidth k T : ℕ)) : ℝ)

def HasValidBoardLoads (k s b : ℕ) : Prop :=
  (∑ T ∈ ShortBoardSets k,
      boardWeight s k b (boardWidth k T) T.card * coefF k T ≤ ((k ^ k : ℕ) : ℝ)) ∧
  (∑ T ∈ ShortBoardSets k,
      boardWeight s k b (boardWidth k T) T.card * coefJ k T ≤
    (((k - 1) * k ^ k : ℕ) : ℝ) / ((s - k + 1 : ℕ) : ℝ)) ∧
  (∑ T ∈ ShortBoardSets k,
      boardWeight s k b (boardWidth k T) T.card * coefD k T ≤
    (((k - 1) ^ 2 * k ^ k : ℕ) : ℝ) / (2 * ((s - k + 1 : ℕ) : ℝ)))

lemma boardWeight_nonneg (s k b c d : ℕ) : 0 ≤ boardWeight s k b c d := by
  dsimp [boardWeight]; positivity

lemma board_inequality_of_valid_loads
    {k s b : ℕ} (hk : 2 ≤ k) (hks : k ≤ s)
    (hLoads : HasValidBoardLoads k s b)
    (A : Finset (Finset (BoardVert k)))
    (hSys : IsAbstractBoardSystem k A) :
    ∑ T ∈ A.filter (fun X => X.card < k),
        boardWeight s k b (boardWidth k T) T.card ≤
      ∑ Y ∈ ((Finset.univ : Finset (BoardVert k)).powersetCard k) \ A,
        boardWeight s k b (boardWidth k Y) k := by
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 0 < k - 1 := by omega
    exact_mod_cast this
  have hCardF_eq : ((TypeF k).card : ℝ) = ((k ^ k : ℕ) : ℝ) := by
    rw [card_TypeF]
  have hCardJ_eq : ((TypeJ k).card : ℝ) = (((k - 1) * k ^ k : ℕ) : ℝ) := by
    rw [card_TypeJ hk]
  have hCardD_eq : 2 * ((TypeD k).card : ℝ) = (((k - 1) ^ 2 * k ^ k : ℕ) : ℝ) := by
    exact_mod_cast two_mul_card_TypeD hk
  have hCardF_pos : (0 : ℝ) < ((TypeF k).card : ℝ) := by
    rw [hCardF_eq]; exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero k (by omega))
  have hCardJ_pos : (0 : ℝ) < ((TypeJ k).card : ℝ) := by
    rw [hCardJ_eq]
    have : 0 < (k - 1) * k ^ k := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (pow_ne_zero k (by omega)))
    exact_mod_cast this
  have hCardD_pos : (0 : ℝ) < ((TypeD k).card : ℝ) := by
    have : (0 : ℝ) < 2 * ((TypeD k).card : ℝ) := by
      rw [hCardD_eq]
      have hpos : 0 < (k - 1) ^ 2 * k ^ k :=
        Nat.mul_pos (pow_pos (by omega) 2) (Nat.pos_of_ne_zero (pow_ne_zero k (by omega)))
      exact_mod_cast hpos
    linarith
  have hGamma_pos : (0 : ℝ) < (Fintype.card (BoardSym k) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  let f : ℝ := (((TypeF k) \ A).card : ℝ) / ((TypeF k).card : ℝ)
  let g : ℝ := (((TypeJ k) \ A).card : ℝ) / ((TypeJ k).card : ℝ)
  let ℓ : ℝ := (((TypeD k) \ A).card : ℝ) / ((TypeD k).card : ℝ)
  have hf_nonneg : 0 ≤ f := by dsimp [f]; positivity
  have hg_nonneg : 0 ≤ g := by dsimp [g]; positivity
  have hℓ_nonneg : 0 ≤ ℓ := by dsimp [ℓ]; positivity
  -- Unified per-short-set orbit average bound
  have hOrbitBound : ∀ T ∈ ShortBoardSets k,
      (∑ γ : BoardSym k, indA A (T.image (symAct γ))) / (Fintype.card (BoardSym k) : ℝ) ≤
        coefF k T * f + coefJ k T * g + coefD k T * ℓ := by
    intro T hT
    rcases Finset.mem_filter.mp hT with ⟨_, hd, hc⟩
    by_cases hz : 0 < boardRes k T
    · have hB1 := orbit_bound_pos_res hk hSys hd hz
      dsimp [coefF, coefJ, coefD, f, g, ℓ]
      rw [ite_eq_left hz, ite_eq_left hz, ite_eq_left hz]
      rw [div_le_iff₀ hGamma_pos]
      have hDiv :
          (((TypeF k).card : ℝ) * ((TypeJ k).card : ℝ)) *
              (((boardRes k T + 1 : ℕ) : ℝ) * ((((TypeF k) \ A).card : ℝ) / ((TypeF k).card : ℝ)) +
               (((k - 1 - boardRes k T : ℕ) : ℝ) * ((((TypeJ k) \ A).card : ℝ) / ((TypeJ k).card : ℝ))) +
               0 * ((((TypeD k) \ A).card : ℝ) / ((TypeD k).card : ℝ))) *
              (Fintype.card (BoardSym k) : ℝ) =
            (Fintype.card (BoardSym k) : ℝ) *
              ((((boardRes k T + 1 : ℕ) : ℝ) * (((TypeF k) \ A).card : ℝ) * ((TypeJ k).card : ℝ)) +
               ((((k - 1 - boardRes k T : ℕ)) : ℝ) * (((TypeJ k) \ A).card : ℝ) * ((TypeF k).card : ℝ))) := by
        have hFne : ((TypeF k).card : ℝ) ≠ 0 := ne_of_gt hCardF_pos
        have hJne : ((TypeJ k).card : ℝ) ≠ 0 := ne_of_gt hCardJ_pos
        field_simp [hFne, hJne]
        ring
      have hFJ_pos : (0 : ℝ) < ((TypeF k).card : ℝ) * ((TypeJ k).card : ℝ) :=
        mul_pos hCardF_pos hCardJ_pos
      nlinarith [hB1, hDiv]
    · have hz0 : boardRes k T = 0 := by omega
      have hB2 := orbit_bound_zero_res hk hSys hd hc hz0
      dsimp [coefF, coefJ, coefD, f, g, ℓ]
      rw [ite_eq_right hz, ite_eq_right hz, ite_eq_right hz]
      rw [div_le_iff₀ hGamma_pos]
      have hFne : ((TypeF k).card : ℝ) ≠ 0 := ne_of_gt hCardF_pos
      have hDne : ((TypeD k).card : ℝ) ≠ 0 := ne_of_gt hCardD_pos
      have hk1ne : ((k - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk1_pos
      let h := T.card - boardWidth k T
      have hDiv :
          (((k - 1 : ℕ) : ℝ) * ((TypeF k).card : ℝ) * ((TypeD k).card : ℝ)) *
              ((((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * (((k - 1 - h : ℕ)) : ℝ) *
                  ((((TypeF k) \ A).card : ℝ) / ((TypeF k).card : ℝ)) +
                0 * ((((TypeJ k) \ A).card : ℝ) / ((TypeJ k).card : ℝ)) +
                ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) * ((h : ℕ) : ℝ) *
                  ((((TypeD k) \ A).card : ℝ) / ((TypeD k).card : ℝ))) *
                (Fintype.card (BoardSym k) : ℝ)) =
            (Fintype.card (BoardSym k) : ℝ) * (k : ℝ) *
              (((((k - 1 - h : ℕ)) : ℝ) * (((TypeF k) \ A).card : ℝ) * ((TypeD k).card : ℝ)) +
               (((h : ℕ) : ℝ) * (((TypeD k) \ A).card : ℝ) * ((TypeF k).card : ℝ))) := by
        field_simp [hFne, hDne, hk1ne]
        ring
      have hKFD_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) * ((TypeF k).card : ℝ) * ((TypeD k).card : ℝ) :=
        mul_pos (mul_pos hk1_pos hCardF_pos) hCardD_pos
      nlinarith [hB2, hDiv]
  -- Symmetrize LHS over BoardSym k
  have hFiltEq :
      A.filter (fun X => X.card < k) = (ShortBoardSets k).filter (fun T => T ∈ A) := by
    ext T
    simp only [ShortBoardSets, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hTA, hd⟩; exact ⟨⟨hd, hSys.pos_width hTA⟩, hTA⟩
    · rintro ⟨⟨hd, _⟩, hTA⟩; exact ⟨hTA, hd⟩
  have hShortSym :
      ∑ T ∈ A.filter (fun X => X.card < k),
          boardWeight s k b (boardWidth k T) T.card =
        ∑ T ∈ ShortBoardSets k,
          boardWeight s k b (boardWidth k T) T.card *
            ((∑ γ : BoardSym k, indA A (T.image (symAct γ))) /
              (Fintype.card (BoardSym k) : ℝ)) := by
    rw [hFiltEq]
    have hIndSum :
        ∑ T ∈ (ShortBoardSets k).filter (fun T => T ∈ A),
            boardWeight s k b (boardWidth k T) T.card =
          ∑ T ∈ ShortBoardSets k,
            boardWeight s k b (boardWidth k T) T.card * indA A T := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      dsimp [indA]; split_ifs <;> ring
    rw [hIndSum]
    have hPerGamma : ∀ γ : BoardSym k,
        ∑ T ∈ ShortBoardSets k, boardWeight s k b (boardWidth k T) T.card * indA A T =
          ∑ T ∈ ShortBoardSets k,
            boardWeight s k b (boardWidth k T) T.card * indA A (T.image (symAct γ)) := by
      intro γ
      refine (Finset.sum_bij (fun T _ => T.image (symAct γ)) ?_ ?_ ?_ ?_).symm
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨_, hd, hc⟩
        obtain ⟨hC, hW, _⟩ := symAct_preserves_width_res_card γ T
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC.symm ▸ hd, hW.symm ▸ hc⟩
      · intro T₁ _ T₂ _ hEq
        ext u
        constructor
        · intro hu
          have hmem : symAct γ u ∈ T₂.image (symAct γ) := by
            rw [← hEq]; exact Finset.mem_image_of_mem _ hu
          rcases Finset.mem_image.mp hmem with ⟨w, hw, hwEq⟩
          rw [← (symAct γ).injective hwEq]; exact hw
        · intro hu
          have hmem : symAct γ u ∈ T₁.image (symAct γ) := by
            rw [hEq]; exact Finset.mem_image_of_mem _ hu
          rcases Finset.mem_image.mp hmem with ⟨w, hw, hwEq⟩
          rw [← (symAct γ).injective hwEq]; exact hw
      · intro T' hT'
        rcases Finset.mem_filter.mp hT' with ⟨_, hd', hc'⟩
        let γ_inv : BoardSym k :=
          (γ.1.symm, γ.2.1.symm, fun r' => (γ.2.2 (γ.2.1.symm r')).symm)
        let T₀ := T'.image (symAct γ_inv)
        have hComp : T₀.image (symAct γ) = T' := by
          dsimp [T₀]
          rw [image_symAct_comp]
          have hId : ∀ u : BoardVert k, symAct (symComp γ_inv γ) u = u := by
            intro u
            rw [← symAct_comp]
            cases u with
            | inl x => simp [γ_inv]
            | inr ry =>
              rcases ry with ⟨r', y'⟩
              simp [γ_inv]
          ext u
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨w, hw, rfl⟩; rwa [hId w]
          · intro hu; exact ⟨u, hu, hId u⟩
        obtain ⟨hC, hW, _⟩ := symAct_preserves_width_res_card γ_inv T'
        refine ⟨T₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC.symm ▸ hd', hW.symm ▸ hc'⟩, hComp⟩
      · intro T _
        obtain ⟨hC, hW, _⟩ := symAct_preserves_width_res_card γ T
        rw [hC, hW]
    have hGammaNe : (Fintype.card (BoardSym k) : ℝ) ≠ 0 := ne_of_gt hGamma_pos
    calc
      ∑ T ∈ ShortBoardSets k, boardWeight s k b (boardWidth k T) T.card * indA A T
          = (∑ _γ : BoardSym k,
              ∑ T ∈ ShortBoardSets k, boardWeight s k b (boardWidth k T) T.card * indA A T) /
              (Fintype.card (BoardSym k) : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hGammaNe]
      _ = (∑ γ : BoardSym k,
            ∑ T ∈ ShortBoardSets k,
              boardWeight s k b (boardWidth k T) T.card * indA A (T.image (symAct γ))) /
            (Fintype.card (BoardSym k) : ℝ) := by
            congr 1
            exact Finset.sum_congr rfl fun γ _ => hPerGamma γ
      _ = ∑ T ∈ ShortBoardSets k,
            boardWeight s k b (boardWidth k T) T.card *
              ((∑ γ : BoardSym k, indA A (T.image (symAct γ))) /
                (Fintype.card (BoardSym k) : ℝ)) := by
            rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [← Finset.mul_sum, ← div_eq_mul_inv, mul_div_assoc]
  -- Apply load bounds and compare with missing TypeF, TypeJ, TypeD weights
  let u_nat : ℕ := s - k + 1
  have hu_pos : (0 : ℝ) < (u_nat : ℝ) := by
    have : 0 < u_nat := by dsimp [u_nat]; omega
    exact_mod_cast this
  have hStep1 :
      ∑ T ∈ A.filter (fun X => X.card < k),
          boardWeight s k b (boardWidth k T) T.card ≤
        (((TypeF k) \ A).card : ℝ) * 1 +
        (((TypeJ k) \ A).card : ℝ) * (1 / (u_nat : ℝ)) +
        (((TypeD k) \ A).card : ℝ) * (1 / (u_nat : ℝ)) := by
    rw [hShortSym]
    calc
      ∑ T ∈ ShortBoardSets k,
          boardWeight s k b (boardWidth k T) T.card *
            ((∑ γ : BoardSym k, indA A (T.image (symAct γ))) / (Fintype.card (BoardSym k) : ℝ))
          ≤ ∑ T ∈ ShortBoardSets k,
              boardWeight s k b (boardWidth k T) T.card *
                (coefF k T * f + coefJ k T * g + coefD k T * ℓ) := by
            refine Finset.sum_le_sum fun T hT => ?_
            exact mul_le_mul_of_nonneg_left (hOrbitBound T hT)
              (boardWeight_nonneg s k b (boardWidth k T) T.card)
      _ = f * (∑ T ∈ ShortBoardSets k, boardWeight s k b (boardWidth k T) T.card * coefF k T) +
          g * (∑ T ∈ ShortBoardSets k, boardWeight s k b (boardWidth k T) T.card * coefJ k T) +
          ℓ * (∑ T ∈ ShortBoardSets k, boardWeight s k b (boardWidth k T) T.card * coefD k T) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
            have h1 : ∑ x ∈ ShortBoardSets k, boardWeight s k b (boardWidth k x) x.card * (coefF k x * f) =
                f * ∑ x ∈ ShortBoardSets k, boardWeight s k b (boardWidth k x) x.card * coefF k x := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
            have h2 : ∑ x ∈ ShortBoardSets k, boardWeight s k b (boardWidth k x) x.card * (coefJ k x * g) =
                g * ∑ x ∈ ShortBoardSets k, boardWeight s k b (boardWidth k x) x.card * coefJ k x := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
            have h3 : ∑ x ∈ ShortBoardSets k, boardWeight s k b (boardWidth k x) x.card * (coefD k x * ℓ) =
                ℓ * ∑ x ∈ ShortBoardSets k, boardWeight s k b (boardWidth k x) x.card * coefD k x := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
            rw [h1, h2, h3]
      _ ≤ f * ((k ^ k : ℕ) : ℝ) +
          g * ((((k - 1) * k ^ k : ℕ) : ℝ) / (u_nat : ℝ)) +
          ℓ * ((((k - 1) ^ 2 * k ^ k : ℕ) : ℝ) / (2 * (u_nat : ℝ))) := by
            have hL1 := mul_le_mul_of_nonneg_left hLoads.1 hf_nonneg
            have hL2 := mul_le_mul_of_nonneg_left hLoads.2.1 hg_nonneg
            have hL3 := mul_le_mul_of_nonneg_left hLoads.2.2 hℓ_nonneg
            dsimp [u_nat]
            linarith
      _ = (((TypeF k) \ A).card : ℝ) * 1 +
          (((TypeJ k) \ A).card : ℝ) * (1 / (u_nat : ℝ)) +
          (((TypeD k) \ A).card : ℝ) * (1 / (u_nat : ℝ)) := by
            dsimp [f, g, ℓ]
            rw [← hCardF_eq, ← hCardJ_eq, ← hCardD_eq]
            have hFne : ((TypeF k).card : ℝ) ≠ 0 := ne_of_gt hCardF_pos
            have hJne : ((TypeJ k).card : ℝ) ≠ 0 := ne_of_gt hCardJ_pos
            have hDne : ((TypeD k).card : ℝ) ≠ 0 := ne_of_gt hCardD_pos
            have hUne : (u_nat : ℝ) ≠ 0 := ne_of_gt hu_pos
            field_simp [hFne, hJne, hDne, hUne]
  -- Show TypeF \ A, TypeJ \ A, TypeD \ A are pairwise disjoint subsets of powersetCard k \ A
  have hDisjFJ : Disjoint (TypeF k \ A) (TypeJ k \ A) := by
    rw [Finset.disjoint_left]
    intro Y hYF hYJ
    have h1 := (typeF_props (Finset.mem_sdiff.mp hYF).1).2.2
    have h2 := (typeJ_props (by omega) (Finset.mem_sdiff.mp hYJ).1).2.2
    omega
  have hDisjFD : Disjoint (TypeF k \ A) (TypeD k \ A) := by
    rw [Finset.disjoint_left]
    intro Y hYF hYD
    have h1 := (typeF_props (Finset.mem_sdiff.mp hYF).1).2.1
    have h2 := (typeD_props hk (Finset.mem_sdiff.mp hYD).1).2.1
    omega
  have hDisjJD : Disjoint (TypeJ k \ A) (TypeD k \ A) := by
    rw [Finset.disjoint_left]
    intro Y hYJ hYD
    have h1 := (typeJ_props (by omega) (Finset.mem_sdiff.mp hYJ).1).2.2
    have h2 := (typeD_props hk (Finset.mem_sdiff.mp hYD).1).2.2
    omega
  have hSubPow :
      (TypeF k \ A) ∪ (TypeJ k \ A) ∪ (TypeD k \ A) ⊆
        ((Finset.univ : Finset (BoardVert k)).powersetCard k) \ A := by
    intro Y hY
    rcases Finset.mem_union.mp hY with hFJ | hD
    · rcases Finset.mem_union.mp hFJ with hF | hJ
      · exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (typeF_props (Finset.mem_sdiff.mp hF).1).1⟩,
           (Finset.mem_sdiff.mp hF).2⟩
      · exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (typeJ_props (by omega) (Finset.mem_sdiff.mp hJ).1).1⟩,
           (Finset.mem_sdiff.mp hJ).2⟩
    · exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (typeD_props hk (Finset.mem_sdiff.mp hD).1).1⟩,
         (Finset.mem_sdiff.mp hD).2⟩
  have hWtF : ∀ Y ∈ TypeF k \ A, boardWeight s k b (boardWidth k Y) k = 1 := by
    intro Y hY
    rw [(typeF_props (Finset.mem_sdiff.mp hY).1).2.1]
    dsimp [boardWeight]
    rw [Nat.sub_self, Nat.choose_zero_right, Nat.choose_zero_right]
    norm_num
  have hChoose1 : (s - (k - 1)).choose (k - (k - 1)) = u_nat := by
    have hk_sub : k - (k - 1) = 1 := by omega
    have hs_sub : s - (k - 1) = u_nat := by dsimp [u_nat]; omega
    rw [hk_sub, hs_sub, Nat.choose_one_right]
  have hWtJ : ∀ Y ∈ TypeJ k \ A, boardWeight s k b (boardWidth k Y) k = 1 / (u_nat : ℝ) := by
    intro Y hY
    rw [(typeJ_props (by omega) (Finset.mem_sdiff.mp hY).1).2.1]
    dsimp [boardWeight]
    rw [Nat.sub_self, Nat.choose_zero_right, hChoose1, Nat.cast_one]
  have hWtD : ∀ Y ∈ TypeD k \ A, boardWeight s k b (boardWidth k Y) k = 1 / (u_nat : ℝ) := by
    intro Y hY
    rw [(typeD_props hk (Finset.mem_sdiff.mp hY).1).2.1]
    dsimp [boardWeight]
    rw [Nat.sub_self, Nat.choose_zero_right, hChoose1, Nat.cast_one]
  have hStep2 :
      (((TypeF k) \ A).card : ℝ) * 1 +
      (((TypeJ k) \ A).card : ℝ) * (1 / (u_nat : ℝ)) +
      (((TypeD k) \ A).card : ℝ) * (1 / (u_nat : ℝ)) =
        ∑ Y ∈ (TypeF k \ A) ∪ (TypeJ k \ A) ∪ (TypeD k \ A),
          boardWeight s k b (boardWidth k Y) k := by
    have hDisjFJ_D : Disjoint ((TypeF k \ A) ∪ (TypeJ k \ A)) (TypeD k \ A) :=
      Finset.disjoint_union_left.mpr ⟨hDisjFD, hDisjJD⟩
    rw [Finset.sum_union hDisjFJ_D, Finset.sum_union hDisjFJ,
      Finset.sum_congr rfl hWtF, Finset.sum_congr rfl hWtJ, Finset.sum_congr rfl hWtD,
      Finset.sum_const, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
  refine hStep1.trans ?_
  rw [hStep2]
  exact Finset.sum_le_sum_of_subset_of_nonneg hSubPow
    (fun Y _ _ => boardWeight_nonneg s k b (boardWidth k Y) k)

lemma erdosMatchingNum_eq_of_valid_loads
    (k s n : ℕ) (hk : 2 ≤ k) (hks : k ≤ s) (hn : k * (s + 1) ≤ n)
    (hLoads : HasValidBoardLoads k s (n - (k * (s + 1) - 1))) :
    erdosMatchingNum k n s = (k * (s + 1) - 1).choose k := by
  refine upper_bound_of_board_inequality k s n hk hks hn ?_
  intro A hSys _
  exact board_inequality_of_valid_loads hk hks hLoads A hSys

end TruthMines.Results.ErdosMatchingNearPerfect
