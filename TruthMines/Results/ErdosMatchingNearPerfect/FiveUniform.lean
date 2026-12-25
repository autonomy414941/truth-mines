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
public import TruthMines.Results.ErdosMatchingNearPerfect.ExponentialWindow

/-!
# Exact five-uniform orbit polynomial slack certificate for k = 5 and all s >= 138.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ErdosMatchingNearPerfect

open scoped BigOperators

/-! ## Exact Five-Uniform Calculation (`k = 5, s ≥ 138`) -/

def toSlices5 (T : Finset (BoardVert 5)) :
    Finset (Fin 4) × (Fin 5 → Finset (Fin 5)) :=
  (Finset.univ.filter (fun x : Fin 4 => (Sum.inl x : BoardVert 5) ∈ T),
   fun r : Fin 5 => Finset.univ.filter (fun y : Fin 5 => (Sum.inr (r, y) : BoardVert 5) ∈ T))

def fromSlices5 (p : Finset (Fin 4) × (Fin 5 → Finset (Fin 5))) :
    Finset (BoardVert 5) :=
  p.1.image Sum.inl ∪
    Finset.univ.biUnion (fun r : Fin 5 =>
      (p.2 r).image (fun y : Fin 5 => (Sum.inr (r, y) : BoardVert 5)))

lemma fromSlices5_toSlices5 (T : Finset (BoardVert 5)) :
    fromSlices5 (toSlices5 T) = T := by
  ext u
  simp only [fromSlices5, toSlices5, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_biUnion]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨r, y, hy, rfl⟩)
    · exact hx
    · exact hy
  · intro hu
    cases u with
    | inl x => exact Or.inl ⟨x, hu, rfl⟩
    | inr ry => exact Or.inr ⟨ry.1, ry.2, hu, rfl⟩

lemma toSlices5_fromSlices5 (p : Finset (Fin 4) × (Fin 5 → Finset (Fin 5))) :
    toSlices5 (fromSlices5 p) = p := by
  rcases p with ⟨Z, B⟩
  refine Prod.ext ?_ ?_
  · ext x
    simp only [toSlices5, fromSlices5, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
    constructor
    · rintro (⟨x', hx', hEq⟩ | ⟨r, y, _, hEq⟩)
      · exact Sum.inl.inj hEq ▸ hx'
      · cases hEq
    · intro hx; exact Or.inl ⟨x, hx, rfl⟩
  · funext r
    ext y
    simp only [toSlices5, fromSlices5, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
    constructor
    · rintro (⟨x, _, hEq⟩ | ⟨r', y', hy', hEq⟩)
      · cases hEq
      · have hprod := Prod.mk.inj (Sum.inr.inj hEq)
        have hrr : r' = r := hprod.1
        subst hrr
        exact hprod.2 ▸ hy'
    · intro hy; exact Or.inr ⟨r, y, hy, rfl⟩

lemma toSlices5_invariants (T : Finset (BoardVert 5)) :
    boardRes 5 T = (toSlices5 T).1.card ∧
    boardWidth 5 T =
      (Finset.univ.filter (fun r : Fin 5 => ((toSlices5 T).2 r).Nonempty)).card ∧
    T.card = (toSlices5 T).1.card + ∑ r : Fin 5, ((toSlices5 T).2 r).card := by
  have hRes : (T ∩ boardG0 5) = ((toSlices5 T).1).image Sum.inl := by
    ext u
    simp only [toSlices5, boardG0, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨huT, ⟨x, rfl⟩⟩; exact ⟨x, huT, rfl⟩
    · rintro ⟨x, huT, rfl⟩; exact ⟨huT, ⟨x, rfl⟩⟩
  have hBlk : ∀ r : Fin 5,
      T ∩ boardBlock 5 r =
        ((toSlices5 T).2 r).image (fun y : Fin 5 => (Sum.inr (r, y) : BoardVert 5)) := by
    intro r
    ext u
    simp only [toSlices5, boardBlock, Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨huT, ⟨y, rfl⟩⟩; exact ⟨y, huT, rfl⟩
    · rintro ⟨y, huT, rfl⟩; exact ⟨huT, ⟨y, rfl⟩⟩
  have hBlkCard : ∀ r : Fin 5, (T ∩ boardBlock 5 r).card = ((toSlices5 T).2 r).card := by
    intro r
    have hinj : Function.Injective (fun y : Fin 5 => (Sum.inr (r, y) : BoardVert 5)) := by
      intro y₁ y₂ h; exact (Prod.mk.inj (Sum.inr.inj h)).2
    rw [hBlk r, Finset.card_image_of_injective _ hinj]
  have hResCard : boardRes 5 T = (toSlices5 T).1.card := by
    dsimp [boardRes]
    rw [hRes, Finset.card_image_of_injective _ Sum.inl_injective]
  refine ⟨hResCard, ?_, ?_⟩
  · dsimp [boardWidth]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Finset.card_pos, hBlkCard r]
  · rw [card_eq_res_add_sum_blocks 5 T, hResCard]
    congr 1
    exact Finset.sum_congr rfl fun r _ => hBlkCard r

def blockCount5 : ℕ → ℕ → ℕ → ℕ
  | 0, c, sz => if c = 0 ∧ sz = 0 then 1 else 0
  | m + 1, c, sz =>
      ∑ t ∈ Finset.range 6,
        (5 : ℕ).choose t *
          (if t = 0 then blockCount5 m c sz
           else if 1 ≤ c ∧ t ≤ sz then blockCount5 m (c - 1) (sz - t)
           else 0)

lemma card_blockTuples5 :
    ∀ (m c sz : ℕ),
      ((Finset.univ : Finset (Fin m → Finset (Fin 5))).filter
        (fun B =>
          (Finset.univ.filter (fun r : Fin m => (B r).Nonempty)).card = c ∧
          (∑ r : Fin m, (B r).card) = sz)).card =
      blockCount5 m c sz
  | 0, c, sz => by
      dsimp [blockCount5]
      by_cases hcs : c = 0 ∧ sz = 0
      · rw [ite_eq_left hcs]
        have hEq :
            (Finset.univ : Finset (Fin 0 → Finset (Fin 5))).filter
              (fun B =>
                (Finset.univ.filter (fun r : Fin 0 => (B r).Nonempty)).card = c ∧
                (∑ r : Fin 0, (B r).card) = sz) =
            Finset.univ := by
          ext B
          simp [hcs.1, hcs.2]
        rw [hEq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
      · rw [ite_eq_right hcs]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro B hB
        rcases (Finset.mem_filter.mp hB).2 with ⟨hc, hsz⟩
        simp at hc hsz
        exact hcs ⟨hc.symm, hsz.symm⟩
  | m + 1, c, sz => by
      -- Split B : Fin (m + 1) → Finset (Fin 5) into (S₀, B') : Finset (Fin 5) × (Fin m → Finset (Fin 5))
      let consB : Finset (Fin 5) × (Fin m → Finset (Fin 5)) → (Fin (m + 1) → Finset (Fin 5)) :=
        fun p i => if h0 : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
      let unconsB : (Fin (m + 1) → Finset (Fin 5)) → Finset (Fin 5) × (Fin m → Finset (Fin 5)) :=
        fun B => (B ⟨0, Nat.succ_pos m⟩, fun j : Fin m => B ⟨j.1 + 1, by omega⟩)
      have hLeftInv : ∀ p, unconsB (consB p) = p := by
        intro p
        rcases p with ⟨S₀, B'⟩
        refine Prod.ext rfl ?_
        funext j; dsimp [unconsB, consB]
      have hRightInv : ∀ B, consB (unconsB B) = B := by
        intro B
        funext i
        dsimp [consB, unconsB]
        by_cases h0 : i.1 = 0
        · rw [dite_eq_left h0]; congr 1; exact Fin.ext h0.symm
        · rw [dite_eq_right h0]; congr 1; exact Fin.ext (by dsimp; omega)
      have hConsSum : ∀ p : Finset (Fin 5) × (Fin m → Finset (Fin 5)),
          ∑ i : Fin (m + 1), (consB p i).card = p.1.card + ∑ j : Fin m, (p.2 j).card := by
        intro p
        rw [Fin.sum_univ_succ]
        congr 1
      have hConsWidth : ∀ p : Finset (Fin 5) × (Fin m → Finset (Fin 5)),
          (Finset.univ.filter (fun i : Fin (m + 1) => (consB p i).Nonempty)).card =
            (if p.1.card = 0 then 0 else 1) +
            (Finset.univ.filter (fun j : Fin m => (p.2 j).Nonempty)).card := by
        intro p
        have hInd : ∀ X : Finset (Fin 5), (if X.Nonempty then (1 : ℕ) else 0) =
            if X.card = 0 then 0 else 1 := by
          intro X
          by_cases hne : X.Nonempty
          · have hc0 : X.card ≠ 0 := Nat.ne_of_gt (Finset.card_pos.mpr hne)
            rw [ite_eq_left hne, ite_eq_right hc0]
          · have hc0 : X.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
            rw [ite_eq_right hne, ite_eq_left hc0]
        have hCardAsSum : ∀ {n_len : ℕ} (F_tup : Fin n_len → Finset (Fin 5)),
            (Finset.univ.filter (fun i : Fin n_len => (F_tup i).Nonempty)).card =
              ∑ i : Fin n_len, (if (F_tup i).card = 0 then 0 else 1) := by
          intro n_len F_tup
          calc
            (Finset.univ.filter (fun i : Fin n_len => (F_tup i).Nonempty)).card
                = ∑ _i ∈ Finset.univ.filter (fun i : Fin n_len => (F_tup i).Nonempty), 1 := by simp
            _ = ∑ i : Fin n_len, (if (F_tup i).Nonempty then 1 else 0) := by
                  rw [Finset.sum_filter]
            _ = ∑ i : Fin n_len, (if (F_tup i).card = 0 then 0 else 1) :=
                  Finset.sum_congr rfl fun i _ => hInd (F_tup i)
        rw [hCardAsSum (consB p), hCardAsSum p.2, Fin.sum_univ_succ]
        rfl
      -- Biject filtered Fin (m+1)-tuples with filtered pairs (S₀, B')
      let TargetPairs :=
        ((Finset.univ : Finset (Finset (Fin 5))) ×ˢ
          (Finset.univ : Finset (Fin m → Finset (Fin 5)))).filter
          (fun p =>
            (if p.1.card = 0 then 0 else 1) +
              (Finset.univ.filter (fun j : Fin m => (p.2 j).Nonempty)).card = c ∧
            p.1.card + (∑ j : Fin m, (p.2 j).card) = sz)
      have hBijPairs :
          ((Finset.univ : Finset (Fin (m + 1) → Finset (Fin 5))).filter
            (fun B =>
              (Finset.univ.filter (fun r : Fin (m + 1) => (B r).Nonempty)).card = c ∧
              (∑ r : Fin (m + 1), (B r).card) = sz)).card =
          TargetPairs.card := by
        refine Finset.card_bij (fun B _ => unconsB B) ?_ ?_ ?_
        · intro B hB
          rcases (Finset.mem_filter.mp hB).2 with ⟨hcB, hszB⟩
          have h1 := hConsWidth (unconsB B)
          have h2 := hConsSum (unconsB B)
          rw [hRightInv B] at h1 h2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
             h1.symm.trans hcB, h2.symm.trans hszB⟩
        · intro B₁ _ B₂ _ hEq
          have := congrArg consB hEq
          rwa [hRightInv B₁, hRightInv B₂] at this
        · intro p hp
          rcases (Finset.mem_filter.mp hp).2 with ⟨hcp, hszp⟩
          refine ⟨consB p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hLeftInv p⟩
          · rw [hConsWidth p]; exact hcp
          · rw [hConsSum p]; exact hszp
      rw [hBijPairs]
      -- Partition TargetPairs by t = p.1.card ∈ Finset.range 6
      have hPartT :
          TargetPairs.card =
            ∑ t ∈ Finset.range 6,
              (TargetPairs.filter (fun p => p.1.card = t)).card := by
        symm
        have hDisjT : ((Finset.range 6 : Set ℕ)).PairwiseDisjoint
            (fun t => TargetPairs.filter (fun p => p.1.card = t)) := by
          intro t₁ _ t₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hUnionT :
            (Finset.range 6).biUnion (fun t => TargetPairs.filter (fun p => p.1.card = t)) =
              TargetPairs := by
          ext p
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          constructor
          · rintro ⟨_, _, hp, _⟩; exact hp
          · intro hp
            have hle5 : p.1.card ≤ 5 :=
              (Finset.card_le_univ p.1).trans_eq (Fintype.card_fin 5)
            exact ⟨p.1.card, by omega, hp, rfl⟩
        rw [← Finset.card_biUnion hDisjT, hUnionT]
      rw [hPartT]
      dsimp [blockCount5]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht_le5 : t ≤ 5 := by have := Finset.mem_range.mp ht; omega
      by_cases ht0 : t = 0
      · subst ht0
        simp only [↓reduceIte]
        have hProdEq :
            TargetPairs.filter (fun p => p.1.card = 0) =
              ((Finset.univ : Finset (Fin 5)).powersetCard 0) ×ˢ
                ((Finset.univ : Finset (Fin m → Finset (Fin 5))).filter
                  (fun B' =>
                    (Finset.univ.filter (fun j : Fin m => (B' j).Nonempty)).card = c ∧
                    (∑ j : Fin m, (B' j).card) = sz)) := by
          ext p
          simp only [TargetPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and, Finset.mem_powersetCard, Finset.subset_univ]
          constructor
          · rintro ⟨⟨hc, hsz⟩, hp0⟩
            rw [hp0] at hc hsz
            simpa [hp0] using And.intro hc hsz
          · rintro ⟨hp0, hc, hsz⟩
            rw [hp0]
            simpa using And.intro hc hsz
        rw [hProdEq, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, card_blockTuples5 m c sz]
      · rw [ite_eq_right ht0]
        by_cases hcond : 1 ≤ c ∧ t ≤ sz
        · rw [ite_eq_left hcond]
          have hProdEq :
              TargetPairs.filter (fun p => p.1.card = t) =
                ((Finset.univ : Finset (Fin 5)).powersetCard t) ×ˢ
                  ((Finset.univ : Finset (Fin m → Finset (Fin 5))).filter
                    (fun B' =>
                      (Finset.univ.filter (fun j : Fin m => (B' j).Nonempty)).card = c - 1 ∧
                      (∑ j : Fin m, (B' j).card) = sz - t)) := by
            ext p
            simp only [TargetPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
              true_and, Finset.mem_powersetCard, Finset.subset_univ]
            constructor
            · rintro ⟨⟨hc, hsz⟩, hpt⟩
              rw [hpt, ite_eq_right ht0] at hc
              rw [hpt] at hsz
              refine ⟨hpt, by omega, by omega⟩
            · rintro ⟨hpt, hc', hsz'⟩
              rw [hpt, ite_eq_right ht0]
              refine ⟨⟨by omega, by omega⟩, rfl⟩
          rw [hProdEq, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, card_blockTuples5 m (c - 1) (sz - t)]
        · rw [ite_eq_right hcond, mul_zero]
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpT, hpt⟩
          rcases (Finset.mem_filter.mp hpT).2 with ⟨hc, hsz⟩
          rw [hpt, ite_eq_right ht0] at hc
          rw [hpt] at hsz
          exact hcond ⟨by omega, by omega⟩

def intCoef5 (idx z c d : ℕ) : ℕ :=
  if 0 < z then
    match idx with
    | 0 => 4 * (z + 1)
    | 1 => 4 * (4 - z)
    | _ => 0
  else
    match idx with
    | 0 => 5 * (4 - (d - c))
    | 1 => 0
    | _ => 5 * (d - c)

def rawCharge5 (idx d c : ℕ) : ℕ :=
  ∑ z ∈ Finset.range (d - c + 1),
    (4 : ℕ).choose z * blockCount5 5 c (d - z) * intCoef5 idx z c d

lemma four_mul_coefs_eq_intCoef5 (T : Finset (BoardVert 5)) :
    4 * coefF 5 T = ((intCoef5 0 (boardRes 5 T) (boardWidth 5 T) T.card : ℕ) : ℝ) ∧
    4 * coefJ 5 T = ((intCoef5 1 (boardRes 5 T) (boardWidth 5 T) T.card : ℕ) : ℝ) ∧
    4 * coefD 5 T = ((intCoef5 2 (boardRes 5 T) (boardWidth 5 T) T.card : ℕ) : ℝ) := by
  by_cases hz : 0 < boardRes 5 T
  · simp only [coefF, coefJ, coefD, intCoef5, ite_eq_left hz]
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  · simp only [coefF, coefJ, coefD, intCoef5, ite_eq_right hz]
    exact ⟨by norm_num; ring, by norm_num, by norm_num; ring⟩

lemma sum_shortBoardSets5_eq_rawCharge5 (s b : ℕ) :
    let pairs10 : Finset (ℕ × ℕ) :=
      (Finset.Icc 1 4 ×ˢ Finset.Icc 1 4).filter (fun p => p.2 ≤ p.1)
    (4 * ∑ T ∈ ShortBoardSets 5, boardWeight s 5 b (boardWidth 5 T) T.card * coefF 5 T =
      ∑ p ∈ pairs10, ((rawCharge5 0 p.1 p.2 : ℕ) : ℝ) * boardWeight s 5 b p.2 p.1) ∧
    (4 * ∑ T ∈ ShortBoardSets 5, boardWeight s 5 b (boardWidth 5 T) T.card * coefJ 5 T =
      ∑ p ∈ pairs10, ((rawCharge5 1 p.1 p.2 : ℕ) : ℝ) * boardWeight s 5 b p.2 p.1) ∧
    (4 * ∑ T ∈ ShortBoardSets 5, boardWeight s 5 b (boardWidth 5 T) T.card * coefD 5 T =
      ∑ p ∈ pairs10, ((rawCharge5 2 p.1 p.2 : ℕ) : ℝ) * boardWeight s 5 b p.2 p.1) := by
  classical
  intro pairs10
  have hResPlusWidth : ∀ T : Finset (BoardVert 5),
      boardRes 5 T + boardWidth 5 T ≤ T.card := by
    intro T
    obtain ⟨hR, hW, hC⟩ := toSlices5_invariants T
    rw [hR, hW, hC]
    have hLe :
        (Finset.univ.filter (fun r : Fin 5 => ((toSlices5 T).2 r).Nonempty)).card ≤
          ∑ r : Fin 5, ((toSlices5 T).2 r).card := by
      calc
        (Finset.univ.filter (fun r : Fin 5 => ((toSlices5 T).2 r).Nonempty)).card
            = ∑ _r ∈ Finset.univ.filter (fun r : Fin 5 => ((toSlices5 T).2 r).Nonempty), 1 := by
              simp
        _ ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin 5 => ((toSlices5 T).2 r).Nonempty),
              ((toSlices5 T).2 r).card :=
            Finset.sum_le_sum fun r hr => Finset.card_pos.mpr (Finset.mem_filter.mp hr).2
        _ ≤ ∑ r : Fin 5, ((toSlices5 T).2 r).card :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    omega
  -- Fiber cardinality for fixed (d, c, z) with 1 ≤ c ≤ d ≤ 4 and z ≤ d - c
  have hFiberCard : ∀ (d c z : ℕ), 1 ≤ c → c ≤ d → d ≤ 4 → z ≤ d - c →
      ((ShortBoardSets 5).filter
        (fun T => T.card = d ∧ boardWidth 5 T = c ∧ boardRes 5 T = z)).card =
      (4 : ℕ).choose z * blockCount5 5 c (d - z) := by
    intro d c z hc1 hcd hd4 hz_le
    let Target :=
      ((Finset.univ : Finset (Fin 4)).powersetCard z) ×ˢ
        ((Finset.univ : Finset (Fin 5 → Finset (Fin 5))).filter
          (fun B =>
            (Finset.univ.filter (fun r : Fin 5 => (B r).Nonempty)).card = c ∧
            (∑ r : Fin 5, (B r).card) = d - z))
    have hBij :
        ((ShortBoardSets 5).filter
          (fun T => T.card = d ∧ boardWidth 5 T = c ∧ boardRes 5 T = z)).card =
        Target.card := by
      refine Finset.card_bij (fun T _ => toSlices5 T) ?_ ?_ ?_
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨_, hTd, hWc, hRz⟩
        obtain ⟨hR, hW, hC⟩ := toSlices5_invariants T
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hR.symm.trans hRz⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW.symm.trans hWc, ?_⟩
          have : z + ∑ r : Fin 5, ((toSlices5 T).2 r).card = d := by
            rw [← hRz, hR, ← hC, hTd]
          omega
      · intro T₁ _ T₂ _ hEq
        have := congrArg fromSlices5 hEq
        rwa [fromSlices5_toSlices5 T₁, fromSlices5_toSlices5 T₂] at this
      · intro q hq
        rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
        have hqz : q.1.card = z := (Finset.mem_powersetCard.mp hq1).2
        rcases (Finset.mem_filter.mp hq2).2 with ⟨hqc, hqsz⟩
        let T := fromSlices5 q
        have hEqQ : toSlices5 T = q := toSlices5_fromSlices5 q
        obtain ⟨hR, hW, hC⟩ := toSlices5_invariants T
        rw [hEqQ] at hR hW hC
        have hTd : T.card = d := by rw [hC, hqz, hqsz]; omega
        have hWc : boardWidth 5 T = c := hW.trans hqc
        have hRz : boardRes 5 T = z := hR.trans hqz
        refine ⟨T, Finset.mem_filter.mpr ⟨?_, hTd, hWc, hRz⟩, hEqQ⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ T, by omega, by omega⟩
    rw [hBij, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, card_blockTuples5 5 c (d - z)]
  -- Unified sum identity for any idx ∈ {0, 1, 2}
  have hUnified : ∀ idx : ℕ,
      ∑ T ∈ ShortBoardSets 5,
          boardWeight s 5 b (boardWidth 5 T) T.card *
            ((intCoef5 idx (boardRes 5 T) (boardWidth 5 T) T.card : ℕ) : ℝ) =
        ∑ p ∈ pairs10, ((rawCharge5 idx p.1 p.2 : ℕ) : ℝ) * boardWeight s 5 b p.2 p.1 := by
    intro idx
    -- Step 1: partition ShortBoardSets 5 over p = (d, c) ∈ pairs10
    have hDisjP : ((pairs10 : Set (ℕ × ℕ))).PairwiseDisjoint
        (fun p => (ShortBoardSets 5).filter (fun T => T.card = p.1 ∧ boardWidth 5 T = p.2)) := by
      intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro T h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨hd1, hc1⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨hd2, hc2⟩
      exact hne (Prod.ext (hd1.symm.trans hd2) (hc1.symm.trans hc2))
    have hUnionP :
        pairs10.biUnion
          (fun p => (ShortBoardSets 5).filter (fun T => T.card = p.1 ∧ boardWidth 5 T = p.2)) =
        ShortBoardSets 5 := by
      ext T
      simp only [Finset.mem_biUnion, Finset.mem_filter, pairs10, Finset.mem_product,
        Finset.mem_Icc]
      constructor
      · rintro ⟨_, _, hTS, _, _⟩; exact hTS
      · intro hTS
        rcases Finset.mem_filter.mp hTS with ⟨_, hd_lt, hc_pos⟩
        have hRW := hResPlusWidth T
        exact ⟨(T.card, boardWidth 5 T),
          ⟨⟨⟨by omega, by omega⟩, ⟨hc_pos, by omega⟩⟩, by omega⟩,
          hTS, rfl, rfl⟩
    rw [← hUnionP, Finset.sum_biUnion hDisjP]
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases Finset.mem_filter.mp hp with ⟨hpProd, hcd⟩
    rcases Finset.mem_product.mp hpProd with ⟨hdIcc, hcIcc⟩
    have hc1 : 1 ≤ p.2 := (Finset.mem_Icc.mp hcIcc).1
    have hd4 : p.1 ≤ 4 := (Finset.mem_Icc.mp hdIcc).2
    -- Step 2: partition each (d, c) slice over z ∈ Finset.range (p.1 - p.2 + 1)
    let SliceDC := (ShortBoardSets 5).filter (fun T => T.card = p.1 ∧ boardWidth 5 T = p.2)
    have hDisjZ : ((Finset.range (p.1 - p.2 + 1) : Set ℕ)).PairwiseDisjoint
        (fun z => SliceDC.filter (fun T => boardRes 5 T = z)) := by
      intro z₁ _ z₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro T h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hUnionZ :
        (Finset.range (p.1 - p.2 + 1)).biUnion
          (fun z => SliceDC.filter (fun T => boardRes 5 T = z)) = SliceDC := by
      ext T
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hT, _⟩; exact hT
      · intro hT
        rcases Finset.mem_filter.mp hT with ⟨_, hd_eq, hc_eq⟩
        have hRW := hResPlusWidth T
        exact ⟨boardRes 5 T, by omega, hT, rfl⟩
    change ∑ T ∈ SliceDC, _ = _
    rw [← hUnionZ, Finset.sum_biUnion hDisjZ]
    dsimp [rawCharge5]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hz_le : z ≤ p.1 - p.2 := by have := Finset.mem_range.mp hz; omega
    have hConstZ : ∀ T ∈ SliceDC.filter (fun T => boardRes 5 T = z),
        boardWeight s 5 b (boardWidth 5 T) T.card *
          ((intCoef5 idx (boardRes 5 T) (boardWidth 5 T) T.card : ℕ) : ℝ) =
        boardWeight s 5 b p.2 p.1 * ((intCoef5 idx z p.2 p.1 : ℕ) : ℝ) := by
      intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTdc, hRz⟩
      rcases (Finset.mem_filter.mp hTdc).2 with ⟨hTd, hWc⟩
      rw [hTd, hWc, hRz]
    rw [Finset.sum_congr rfl hConstZ, Finset.sum_const, nsmul_eq_mul]
    have hMerge :
        SliceDC.filter (fun T => boardRes 5 T = z) =
          (ShortBoardSets 5).filter
            (fun T => T.card = p.1 ∧ boardWidth 5 T = p.2 ∧ boardRes 5 T = z) := by
      ext T
      constructor
      · intro hT
        rcases Finset.mem_filter.mp hT with ⟨hTdc, hz_eq⟩
        rcases Finset.mem_filter.mp hTdc with ⟨hTS, hd_eq, hc_eq⟩
        exact Finset.mem_filter.mpr ⟨hTS, hd_eq, hc_eq, hz_eq⟩
      · intro hT
        rcases Finset.mem_filter.mp hT with ⟨hTS, hd_eq, hc_eq, hz_eq⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hTS, hd_eq, hc_eq⟩, hz_eq⟩
    rw [hMerge, hFiberCard p.1 p.2 z hc1 hcd hd4 hz_le]
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.mul_sum, ← hUnified 0]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← (four_mul_coefs_eq_intCoef5 T).1]; ring
  · rw [Finset.mul_sum, ← hUnified 1]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← (four_mul_coefs_eq_intCoef5 T).2.1]; ring
  · rw [Finset.mul_sum, ← hUnified 2]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← (four_mul_coefs_eq_intCoef5 T).2.2]; ring

lemma descFactorial_split5 {s c : ℕ} (hc1 : 1 ≤ c) (hc4 : c ≤ 4) (_hs5 : 5 ≤ s) :
    ((s - c).choose (5 - c) : ℝ) * (((5 - c).factorial : ℕ) : ℝ) *
      ((s.descFactorial c : ℕ) : ℝ) = ((s.descFactorial 5 : ℕ) : ℝ) := by
  have hSplit : ∀ (n a b : ℕ), n.descFactorial (a + b) = n.descFactorial a * (n - a).descFactorial b := by
    intro n a b
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Nat.add_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, ih]
      have hSub : n - (a + b) = (n - a) - b := by omega
      rw [hSub]; ring
  have hNat : (s - c).choose (5 - c) * (5 - c).factorial * s.descFactorial c = s.descFactorial 5 := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose (s - c) (5 - c)
    have h2 := hSplit s c (5 - c)
    have hadd : c + (5 - c) = 5 := by omega
    rw [hadd] at h2
    nlinarith
  exact_mod_cast hNat

lemma choose_poly_real {b : ℕ} (hb4 : 4 ≤ b) :
    ((b.choose 1 : ℕ) : ℝ) = (b : ℝ) ∧
    2 * ((b.choose 2 : ℕ) : ℝ) = (b : ℝ) * ((b : ℝ) - 1) ∧
    6 * ((b.choose 3 : ℕ) : ℝ) = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) ∧
    24 * ((b.choose 4 : ℕ) : ℝ) = (b : ℝ) * ((b : ℝ) - 1) * ((b : ℝ) - 2) * ((b : ℝ) - 3) := by
  have hSub : ∀ i : ℕ, i ≤ 3 → ((b - i : ℕ) : ℝ) = (b : ℝ) - (i : ℝ) := by
    intro i hi; exact Nat.cast_sub (by omega)
  refine ⟨by simp, ?_, ?_, ?_⟩
  · have h := Nat.descFactorial_eq_factorial_mul_choose b 2
    rw [Nat.descFactorial_succ, Nat.descFactorial_one] at h
    have hR : (((b - 1) * b : ℕ) : ℝ) = (((2 : ℕ).factorial * b.choose 2 : ℕ) : ℝ) :=
      congrArg Nat.cast h
    push_cast at hR
    rw [hSub 1 (by omega)] at hR
    have hf : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num
    rw [hf] at hR; rw [← hR]; push_cast; ring
  · have h := Nat.descFactorial_eq_factorial_mul_choose b 3
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at h
    have hR : (((b - 2) * ((b - 1) * b) : ℕ) : ℝ) = (((3 : ℕ).factorial * b.choose 3 : ℕ) : ℝ) :=
      congrArg Nat.cast h
    push_cast at hR
    rw [hSub 1 (by omega), hSub 2 (by omega)] at hR
    have hf : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
    rw [hf] at hR; rw [← hR]; push_cast; ring
  · have h := Nat.descFactorial_eq_factorial_mul_choose b 4
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_one] at h
    have hR : (((b - 3) * ((b - 2) * ((b - 1) * b)) : ℕ) : ℝ) =
        (((4 : ℕ).factorial * b.choose 4 : ℕ) : ℝ) :=
      congrArg Nat.cast h
    push_cast at hR
    rw [hSub 1 (by omega), hSub 2 (by omega), hSub 3 (by omega)] at hR
    have hf : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
    rw [hf] at hR; rw [← hR]; push_cast; ring

lemma descFactorial_poly_real {s : ℕ} (hs5 : 5 ≤ s) :
    ((s.descFactorial 1 : ℕ) : ℝ) = (s : ℝ) ∧
    ((s.descFactorial 2 : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) ∧
    ((s.descFactorial 3 : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 2) ∧
    ((s.descFactorial 4 : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 2) * ((s : ℝ) - 3) ∧
    ((s.descFactorial 5 : ℕ) : ℝ) =
      (s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 2) * ((s : ℝ) - 3) * ((s : ℝ) - 4) := by
  have hSub : ∀ i : ℕ, i ≤ 4 → ((s - i : ℕ) : ℝ) = (s : ℝ) - (i : ℝ) := by
    intro i hi; exact Nat.cast_sub (by omega)
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · rw [Nat.descFactorial_succ, Nat.descFactorial_one]; push_cast
    rw [hSub 1 (by omega)]; ring
  · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one]; push_cast
    rw [hSub 1 (by omega), hSub 2 (by omega)]; ring
  · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_one]; push_cast
    rw [hSub 1 (by omega), hSub 2 (by omega), hSub 3 (by omega)]; ring
  · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_one]; push_cast
    rw [hSub 1 (by omega), hSub 2 (by omega), hSub 3 (by omega), hSub 4 (by omega)]; ring

-- Explicit real polynomial expressions for the cleared losses and total
noncomputable def totalPoly5 (S : ℝ) : ℝ :=
  100000 * (S * (S - 1) * (S - 2) * (S - 3) * (S - 4))

noncomputable def lossPoly5_F (S B : ℝ) : ℝ :=
  let c1 := B
  let c2 := B * (B - 1) / 2
  let c3 := B * (B - 1) * (B - 2) / 6
  let c4 := B * (B - 1) * (B - 2) * (B - 3) / 24
  let d1 := S
  let d2 := S * (S - 1)
  let d3 := S * (S - 1) * (S - 2)
  let d4 := S * (S - 1) * (S - 2) * (S - 3)
  8 * (500 * c4 * 24 * d1 +
       1550 * c3 * 24 * d1 + 5000 * c3 * 6 * d2 +
       3900 * c2 * 24 * d1 + 23000 * c2 * 6 * d2 + 25000 * c2 * 2 * d3 +
       6925 * c1 * 24 * d1 + 70000 * c1 * 6 * d2 + 152500 * c1 * 2 * d3 + 62500 * c1 * 1 * d4)

noncomputable def lossPoly5_J (S B : ℝ) : ℝ :=
  let c1 := B
  let c2 := B * (B - 1) / 2
  let c3 := B * (B - 1) * (B - 2) / 6
  let d1 := S
  let d2 := S * (S - 1)
  let d3 := S * (S - 1) * (S - 2)
  (2 * (S - 4)) *
    (1200 * c3 * 24 * d1 +
     3600 * c2 * 24 * d1 + 12000 * c2 * 6 * d2 +
     5200 * c1 * 24 * d1 + 60000 * c1 * 6 * d2 + 60000 * c1 * 2 * d3)

noncomputable def lossPoly5_D (S B : ℝ) : ℝ :=
  let c1 := B
  let c2 := B * (B - 1) / 2
  let c3 := B * (B - 1) * (B - 2) / 6
  let d1 := S
  let d2 := S * (S - 1)
  let d3 := S * (S - 1) * (S - 2)
  (S - 4) *
    (250 * c3 * 24 * d1 +
     500 * c2 * 24 * d1 + 5000 * c2 * 6 * d2 +
     375 * c1 * 24 * d1 + 20000 * c1 * 6 * d2 + 37500 * c1 * 2 * d3)

lemma poly_slacks5_nonneg {s : ℕ} (hs : 138 ≤ s) :
    let b := 1 + (s + 1) / 6
    lossPoly5_F (s : ℝ) (b : ℝ) ≤ totalPoly5 (s : ℝ) ∧
    lossPoly5_J (s : ℝ) (b : ℝ) ≤ totalPoly5 (s : ℝ) ∧
    lossPoly5_D (s : ℝ) (b : ℝ) ≤ totalPoly5 (s : ℝ) := by
  intro b
  let m : ℕ := s - 138
  let r : ℕ := m % 6
  let x : ℕ := m / 6
  have hm_eq : m = 6 * x + r := (Nat.div_add_mod m 6).symm
  have hr_lt : r < 6 := Nat.mod_lt m (by norm_num)
  have hs_eq : s = (138 + r) + 6 * x := by omega
  let X : ℝ := (x : ℝ)
  have hX : 0 ≤ X := Nat.cast_nonneg x
  -- Case split on the 6 residue classes r ∈ {0, 1, 2, 3, 4, 5}
  have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hr_cases with hr | hr | hr | hr | hr | hr
  · -- r = 0: s = 138 + 6 * x, b = 24 + x
    have hs' : (s : ℝ) = 138 + 6 * X := by
      have : s = 138 + 6 * x := by omega
      rw [this]; push_cast; ring
    have hb' : (b : ℝ) = 24 + X := by
      have : b = 24 + x := by dsimp [b]; omega
      rw [this]; push_cast; ring
    rw [hs', hb']
    refine ⟨?_, ?_, ?_⟩
    · suffices 0 ≤ totalPoly5 (138 + 6 * X) - lossPoly5_F (138 + 6 * X) (24 + X) by linarith
      have hId : totalPoly5 (138 + 6 * X) - lossPoly5_F (138 + 6 * X) (24 + X) =
          34801255987200 + 29396204534400 * X + 4472748753600 * X ^ 2 +
          278598830400 * X ^ 3 + 7903118400 * X ^ 4 + 84936000 * X ^ 5 := by
        dsimp [totalPoly5, lossPoly5_F]; ring
      rw [hId]; positivity
    · suffices 0 ≤ totalPoly5 (138 + 6 * X) - lossPoly5_J (138 + 6 * X) (24 + X) by linarith
      have hId : totalPoly5 (138 + 6 * X) - lossPoly5_J (138 + 6 * X) (24 + X) =
          2519149005388800 + 563719912588800 * X + 50439137068800 * X ^ 2 +
          2255703667200 * X ^ 3 + 50421024000 * X ^ 4 + 450662400 * X ^ 5 := by
        dsimp [totalPoly5, lossPoly5_J]; ring
      rw [hId]; positivity
    · suffices 0 ≤ totalPoly5 (138 + 6 * X) - lossPoly5_D (138 + 6 * X) (24 + X) by linarith
      have hId : totalPoly5 (138 + 6 * X) - lossPoly5_D (138 + 6 * X) (24 + X) =
          4002589849536000 + 885159923352000 * X + 78296021544000 * X ^ 2 +
          3462621636000 * X ^ 3 + 76562808000 * X ^ 4 + 677124000 * X ^ 5 := by
        dsimp [totalPoly5, lossPoly5_D]; ring
      rw [hId]; positivity
  · -- r = 1: s = 139 + 6 * x, b = 24 + x
    have hs' : (s : ℝ) = 139 + 6 * X := by
      have : s = 139 + 6 * x := by omega
      rw [this]; push_cast; ring
    have hb' : (b : ℝ) = 24 + X := by
      have : b = 24 + x := by dsimp [b]; omega
      rw [this]; push_cast; ring
    rw [hs', hb']
    refine ⟨?_, ?_, ?_⟩
    · suffices 0 ≤ totalPoly5 (139 + 6 * X) - lossPoly5_F (139 + 6 * X) (24 + X) by linarith
      have hId : totalPoly5 (139 + 6 * X) - lossPoly5_F (139 + 6 * X) (24 + X) =
          75114608985600 + 37010999430400 * X + 5008864496800 * X ^ 2 +
          295286916800 * X ^ 3 + 8097034400 * X ^ 4 + 84936000 * X ^ 5 := by
        dsimp [totalPoly5, lossPoly5_F]; ring
      rw [hId]; positivity
    · suffices 0 ≤ totalPoly5 (139 + 6 * X) - lossPoly5_J (139 + 6 * X) (24 + X) by linarith
      have hId : totalPoly5 (139 + 6 * X) - lossPoly5_J (139 + 6 * X) (24 + X) =
          2630542671936000 + 583508724105600 * X + 51757105046400 * X ^ 2 +
          2294707276800 * X ^ 3 + 50853772800 * X ^ 4 + 450662400 * X ^ 5 := by
        dsimp [totalPoly5, lossPoly5_J]; ring
      rw [hId]; positivity
    · suffices 0 ≤ totalPoly5 (139 + 6 * X) - lossPoly5_D (139 + 6 * X) (24 + X) by linarith
      have hId : totalPoly5 (139 + 6 * X) - lossPoly5_D (139 + 6 * X) (24 + X) =
          4157105175720000 + 912384869607000 * X + 80094788475000 * X ^ 2 +
          3515439573000 * X ^ 3 + 77144376000 * X ^ 4 + 677124000 * X ^ 5 := by
        dsimp [totalPoly5, lossPoly5_D]; ring
      rw [hId]; positivity
  · -- r = 2: s = 140 + 6 * x, b = 24 + x
    have hs' : (s : ℝ) = 140 + 6 * X := by
      have : s = 140 + 6 * x := by omega
      rw [this]; push_cast; ring
    have hb' : (b : ℝ) = 24 + X := by
      have : b = 24 + x := by dsimp [b]; omega
      rw [this]; push_cast; ring
    rw [hs', hb']
    refine ⟨?_, ?_, ?_⟩
    · suffices 0 ≤ totalPoly5 (140 + 6 * X) - lossPoly5_F (140 + 6 * X) (24 + X) by linarith
      have hId : totalPoly5 (140 + 6 * X) - lossPoly5_F (140 + 6 * X) (24 + X) =
          117706288896000 + 44934358758400 * X + 5558889776000 * X ^ 2 +
          312183723200 * X ^ 3 + 8290950400 * X ^ 4 + 84936000 * X ^ 5 := by
        dsimp [totalPoly5, lossPoly5_F]; ring
      rw [hId]; positivity
    · suffices 0 ≤ totalPoly5 (140 + 6 * X) - lossPoly5_J (140 + 6 * X) (24 + X) by linarith
      have hId : totalPoly5 (140 + 6 * X) - lossPoly5_J (140 + 6 * X) (24 + X) =
          2745729428736000 + 603799642790400 * X + 53097224774400 * X ^ 2 +
          2334036595200 * X ^ 3 + 51286521600 * X ^ 4 + 450662400 * X ^ 5 := by
        dsimp [totalPoly5, lossPoly5_J]; ring
      rw [hId]; positivity
    · suffices 0 ≤ totalPoly5 (140 + 6 * X) - lossPoly5_D (140 + 6 * X) (24 + X) by linarith
      have hId : totalPoly5 (140 + 6 * X) - lossPoly5_D (140 + 6 * X) (24 + X) =
          4316346827520000 + 940231874048000 * X + 81920845296000 * X ^ 2 +
          3568656568000 * X ^ 3 + 77725944000 * X ^ 4 + 677124000 * X ^ 5 := by
        dsimp [totalPoly5, lossPoly5_D]; ring
      rw [hId]; positivity
  · -- r = 3: s = 141 + 6 * x, b = 24 + x
    have hs' : (s : ℝ) = 141 + 6 * X := by
      have : s = 141 + 6 * x := by omega
      rw [this]; push_cast; ring
    have hb' : (b : ℝ) = 24 + X := by
      have : b = 24 + x := by dsimp [b]; omega
      rw [this]; push_cast; ring
    rw [hs', hb']
    refine ⟨?_, ?_, ?_⟩
    · suffices 0 ≤ totalPoly5 (141 + 6 * X) - lossPoly5_F (141 + 6 * X) (24 + X) by linarith
      have hId : totalPoly5 (141 + 6 * X) - lossPoly5_F (141 + 6 * X) (24 + X) =
          162648973958400 + 53172727478400 * X + 6122967391200 * X ^ 2 +
          329289249600 * X ^ 3 + 8484866400 * X ^ 4 + 84936000 * X ^ 5 := by
        dsimp [totalPoly5, lossPoly5_F]; ring
      rw [hId]; positivity
    · suffices 0 ≤ totalPoly5 (141 + 6 * X) - lossPoly5_J (141 + 6 * X) (24 + X) by linarith
      have hId : totalPoly5 (141 + 6 * X) - lossPoly5_J (141 + 6 * X) (24 + X) =
          2864803327084800 + 624600921139200 * X + 54459677260800 * X ^ 2 +
          2373691622400 * X ^ 3 + 51719270400 * X ^ 4 + 450662400 * X ^ 5 := by
        dsimp [totalPoly5, lossPoly5_J]; ring
      rw [hId]; positivity
    · suffices 0 ≤ totalPoly5 (141 + 6 * X) - lossPoly5_D (141 + 6 * X) (24 + X) by linarith
      have hId : totalPoly5 (141 + 6 * X) - lossPoly5_D (141 + 6 * X) (24 + X) =
          4480422223176000 + 968710324575000 * X + 83774397117000 * X ^ 2 +
          3622272621000 * X ^ 3 + 78307512000 * X ^ 4 + 677124000 * X ^ 5 := by
        dsimp [totalPoly5, lossPoly5_D]; ring
      rw [hId]; positivity
  · -- r = 4: s = 142 + 6 * x, b = 24 + x
    have hs' : (s : ℝ) = 142 + 6 * X := by
      have : s = 142 + 6 * x := by omega
      rw [this]; push_cast; ring
    have hb' : (b : ℝ) = 24 + X := by
      have : b = 24 + x := by dsimp [b]; omega
      rw [this]; push_cast; ring
    rw [hs', hb']
    refine ⟨?_, ?_, ?_⟩
    · suffices 0 ≤ totalPoly5 (142 + 6 * X) - lossPoly5_F (142 + 6 * X) (24 + X) by linarith
      have hId : totalPoly5 (142 + 6 * X) - lossPoly5_F (142 + 6 * X) (24 + X) =
          210016710412800 + 61732610550400 * X + 6701240142400 * X ^ 2 +
          346603496000 * X ^ 3 + 8678782400 * X ^ 4 + 84936000 * X ^ 5 := by
        dsimp [totalPoly5, lossPoly5_F]; ring
      rw [hId]; positivity
    · suffices 0 ≤ totalPoly5 (142 + 6 * X) - lossPoly5_J (142 + 6 * X) (24 + X) by linarith
      have hId : totalPoly5 (142 + 6 * X) - lossPoly5_J (142 + 6 * X) (24 + X) =
          2987859936038400 + 645920877888000 * X + 55844643513600 * X ^ 2 +
          2413672358400 * X ^ 3 + 52152019200 * X ^ 4 + 450662400 * X ^ 5 := by
        dsimp [totalPoly5, lossPoly5_J]; ring
      rw [hId]; positivity
    · suffices 0 ≤ totalPoly5 (142 + 6 * X) - lossPoly5_D (142 + 6 * X) (24 + X) by linarith
      have hId : totalPoly5 (142 + 6 * X) - lossPoly5_D (142 + 6 * X) (24 + X) =
          4649440393728000 + 997829679288000 * X + 85655649048000 * X ^ 2 +
          3676287732000 * X ^ 3 + 78889080000 * X ^ 4 + 677124000 * X ^ 5 := by
        dsimp [totalPoly5, lossPoly5_D]; ring
      rw [hId]; positivity
  · -- r = 5: s = 143 + 6 * x, b = 25 + x
    have hs' : (s : ℝ) = 143 + 6 * X := by
      have : s = 143 + 6 * x := by omega
      rw [this]; push_cast; ring
    have hb' : (b : ℝ) = 25 + X := by
      have : b = 25 + x := by dsimp [b]; omega
      rw [this]; push_cast; ring
    rw [hs', hb']
    refine ⟨?_, ?_, ?_⟩
    · suffices 0 ≤ totalPoly5 (143 + 6 * X) - lossPoly5_F (143 + 6 * X) (25 + X) by linarith
      have hId : totalPoly5 (143 + 6 * X) - lossPoly5_F (143 + 6 * X) (25 + X) =
          22998810120000 + 30802008484800 * X + 4783862712800 * X ^ 2 +
          293805633600 * X ^ 3 + 8133882400 * X ^ 4 + 84936000 * X ^ 5 := by
        dsimp [totalPoly5, lossPoly5_F]; ring
      rw [hId]; positivity
    · suffices 0 ≤ totalPoly5 (143 + 6 * X) - lossPoly5_J (143 + 6 * X) (25 + X) by linarith
      have hId : totalPoly5 (143 + 6 * X) - lossPoly5_J (143 + 6 * X) (25 + X) =
          3007291510080000 + 649564585363200 * X + 56098653408000 * X ^ 2 +
          2421485491200 * X ^ 3 + 52241587200 * X ^ 4 + 450662400 * X ^ 5 := by
        dsimp [totalPoly5, lossPoly5_J]; ring
      rw [hId]; positivity
    · suffices 0 ≤ totalPoly5 (143 + 6 * X) - lossPoly5_D (143 + 6 * X) (25 + X) by linarith
      have hId : totalPoly5 (143 + 6 * X) - lossPoly5_D (143 + 6 * X) (25 + X) =
          4791253949625000 + 1022134315220000 * X + 87217606344000 * X ^ 2 +
          3720898957000 * X ^ 3 + 79366860000 * X ^ 4 + 677124000 * X ^ 5 := by
        dsimp [totalPoly5, lossPoly5_D]; ring
      rw [hId]; positivity

lemma rawCharge5_values :
    rawCharge5 0 1 1 = 500 ∧
    rawCharge5 0 2 1 = 1550 ∧ rawCharge5 0 2 2 = 5000 ∧
    rawCharge5 0 3 1 = 3900 ∧ rawCharge5 0 3 2 = 23000 ∧ rawCharge5 0 3 3 = 25000 ∧
    rawCharge5 0 4 1 = 6925 ∧ rawCharge5 0 4 2 = 70000 ∧ rawCharge5 0 4 3 = 152500 ∧
      rawCharge5 0 4 4 = 62500 ∧
    rawCharge5 1 1 1 = 0 ∧
    rawCharge5 1 2 1 = 1200 ∧ rawCharge5 1 2 2 = 0 ∧
    rawCharge5 1 3 1 = 3600 ∧ rawCharge5 1 3 2 = 12000 ∧ rawCharge5 1 3 3 = 0 ∧
    rawCharge5 1 4 1 = 5200 ∧ rawCharge5 1 4 2 = 60000 ∧ rawCharge5 1 4 3 = 60000 ∧
      rawCharge5 1 4 4 = 0 ∧
    rawCharge5 2 1 1 = 0 ∧
    rawCharge5 2 2 1 = 250 ∧ rawCharge5 2 2 2 = 0 ∧
    rawCharge5 2 3 1 = 500 ∧ rawCharge5 2 3 2 = 5000 ∧ rawCharge5 2 3 3 = 0 ∧
    rawCharge5 2 4 1 = 375 ∧ rawCharge5 2 4 2 = 20000 ∧ rawCharge5 2 4 3 = 37500 ∧
      rawCharge5 2 4 4 = 0 := by
  decide

lemma pairs10_sum_expand (f : ℕ → ℕ → ℝ) :
    ∑ p ∈ (Finset.Icc 1 4 ×ˢ Finset.Icc 1 4).filter (fun p => p.2 ≤ p.1), f p.1 p.2 =
      f 1 1 + (f 2 1 + f 2 2) + (f 3 1 + f 3 2 + f 3 3) +
      (f 4 1 + f 4 2 + f 4 3 + f 4 4) := by
  have hSet :
      ((Finset.Icc 1 4 ×ˢ Finset.Icc 1 4).filter (fun p => p.2 ≤ p.1) : Finset (ℕ × ℕ)) =
        {(1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (4, 3), (4, 4)} := by
    decide
  rw [hSet]
  simp only [Finset.sum_insert (by decide : (1, 1) ∉ ({(2, 1), (2, 2), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (4, 3), (4, 4)} : Finset (ℕ × ℕ))),
    Finset.sum_insert (by decide : (2, 1) ∉ ({(2, 2), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (4, 3), (4, 4)} : Finset (ℕ × ℕ))),
    Finset.sum_insert (by decide : (2, 2) ∉ ({(3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (4, 3), (4, 4)} : Finset (ℕ × ℕ))),
    Finset.sum_insert (by decide : (3, 1) ∉ ({(3, 2), (3, 3), (4, 1), (4, 2), (4, 3), (4, 4)} : Finset (ℕ × ℕ))),
    Finset.sum_insert (by decide : (3, 2) ∉ ({(3, 3), (4, 1), (4, 2), (4, 3), (4, 4)} : Finset (ℕ × ℕ))),
    Finset.sum_insert (by decide : (3, 3) ∉ ({(4, 1), (4, 2), (4, 3), (4, 4)} : Finset (ℕ × ℕ))),
    Finset.sum_insert (by decide : (4, 1) ∉ ({(4, 2), (4, 3), (4, 4)} : Finset (ℕ × ℕ))),
    Finset.sum_insert (by decide : (4, 2) ∉ ({(4, 3), (4, 4)} : Finset (ℕ × ℕ))),
    Finset.sum_insert (by decide : (4, 3) ∉ ({(4, 4)} : Finset (ℕ × ℕ))),
    Finset.sum_singleton]
  ring

lemma valid_loads_five_uniform {s b : ℕ}
    (hs : 138 ≤ s) (hb_max : b ≤ 1 + (s + 1) / 6) :
    HasValidBoardLoads 5 s b := by
  let bmax : ℕ := 1 + (s + 1) / 6
  have hbmax_ge4 : 4 ≤ bmax := by dsimp [bmax]; omega
  have hs5 : 5 ≤ s := by omega
  -- Monotonicity of boardWeight in b ≤ bmax
  have hMono : ∀ T ∈ ShortBoardSets 5,
      boardWeight s 5 b (boardWidth 5 T) T.card ≤
        boardWeight s 5 bmax (boardWidth 5 T) T.card := by
    intro T _
    dsimp [boardWeight]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Nat.choose_le_choose (5 - T.card) hb_max
  -- Suffices to check HasValidBoardLoads 5 s bmax
  suffices hAtMax : HasValidBoardLoads 5 s bmax by
    refine ⟨?_, ?_, ?_⟩
    · refine (Finset.sum_le_sum fun T hT => ?_).trans hAtMax.1
      have hC_nonneg : 0 ≤ coefF 5 T := by
        dsimp [coefF]; split_ifs <;> positivity
      exact mul_le_mul_of_nonneg_right (hMono T hT) hC_nonneg
    · refine (Finset.sum_le_sum fun T hT => ?_).trans hAtMax.2.1
      have hC_nonneg : 0 ≤ coefJ 5 T := by
        dsimp [coefJ]; split_ifs <;> positivity
      exact mul_le_mul_of_nonneg_right (hMono T hT) hC_nonneg
    · refine (Finset.sum_le_sum fun T hT => ?_).trans hAtMax.2.2
      have hC_nonneg : 0 ≤ coefD 5 T := by
        dsimp [coefD]; split_ifs <;> positivity
      exact mul_le_mul_of_nonneg_right (hMono T hT) hC_nonneg
  -- Evaluate rawCharge5 sums at bmax and clear denominators by (s.descFactorial 5 : ℝ)
  obtain ⟨hSumF, hSumJ, hSumD⟩ := sum_shortBoardSets5_eq_rawCharge5 s bmax
  obtain ⟨hC1, hC2, hC3, hC4⟩ := choose_poly_real hbmax_ge4
  obtain ⟨hD1, hD2, hD3, hD4, hD5⟩ := descFactorial_poly_real hs5
  obtain ⟨hSlackF, hSlackJ, hSlackD⟩ := poly_slacks5_nonneg hs
  have hDesc5_pos : (0 : ℝ) < ((s.descFactorial 5 : ℕ) : ℝ) := by
    rw [hD5]
    have hsR : (138 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    refine mul_pos (mul_pos (mul_pos (mul_pos (by linarith) (by linarith))
      (by linarith)) (by linarith)) (by linarith)
  have hDesc5_ne : ((s.descFactorial 5 : ℕ) : ℝ) ≠ 0 := ne_of_gt hDesc5_pos
  have hu_eq : ((s - 5 + 1 : ℕ) : ℝ) = (s : ℝ) - 4 := by
    have h1 : s - 5 + 1 = s - 4 := by omega
    rw [h1, Nat.cast_sub (by omega)]; norm_num
  have hu_pos : (0 : ℝ) < (s : ℝ) - 4 := by
    have : (138 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hTermClear : ∀ (d c : ℕ), 1 ≤ c → c ≤ 4 →
      ((s.descFactorial 5 : ℕ) : ℝ) * boardWeight s 5 bmax c d =
        ((bmax.choose (5 - d) : ℕ) : ℝ) * (((5 - c).factorial : ℕ) : ℝ) *
          ((s.descFactorial c : ℕ) : ℝ) := by
    intro d c hc1 hc4
    have hSp := descFactorial_split5 hc1 hc4 hs5
    dsimp only [boardWeight]
    have hChPos : (0 : ℝ) < ((s - c).choose (5 - c) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hChNe : ((s - c).choose (5 - c) : ℝ) ≠ 0 := ne_of_gt hChPos
    rw [← hSp]
    field_simp [hChNe]
  obtain ⟨v011, v021, v022, v031, v032, v033, v041, v042, v043, v044,
          v111, v121, v122, v131, v132, v133, v141, v142, v143, v144,
          v211, v221, v222, v231, v232, v233, v241, v242, v243, v244⟩ := rawCharge5_values
  have hCh2 : ((bmax.choose 2 : ℕ) : ℝ) = (bmax : ℝ) * ((bmax : ℝ) - 1) / 2 := by linarith
  have hCh3 : ((bmax.choose 3 : ℕ) : ℝ) = (bmax : ℝ) * ((bmax : ℝ) - 1) * ((bmax : ℝ) - 2) / 6 := by linarith
  have hCh4 : ((bmax.choose 4 : ℕ) : ℝ) =
      (bmax : ℝ) * ((bmax : ℝ) - 1) * ((bmax : ℝ) - 2) * ((bmax : ℝ) - 3) / 24 := by linarith
  have hF1 : (((5 - 1).factorial : ℕ) : ℝ) = 24 := by
    have : (5 - 1).factorial = 24 := rfl; rw [this]; norm_num
  have hF2 : (((5 - 2).factorial : ℕ) : ℝ) = 6 := by
    have : (5 - 2).factorial = 6 := rfl; rw [this]; norm_num
  have hF3 : (((5 - 3).factorial : ℕ) : ℝ) = 2 := by
    have : (5 - 3).factorial = 2 := rfl; rw [this]; norm_num
  have hF4 : (((5 - 4).factorial : ℕ) : ℝ) = 1 := by
    have : (5 - 4).factorial = 1 := rfl; rw [this]; norm_num
  have hTotEq : 100000 * ((s.descFactorial 5 : ℕ) : ℝ) = totalPoly5 (s : ℝ) := by
    dsimp only [totalPoly5]; rw [hD5]
  refine ⟨?_, ?_, ?_⟩
  · -- Type F load ≤ 5^5 = 3125
    have hExpand :
        8 * ((s.descFactorial 5 : ℕ) : ℝ) *
          (4 * ∑ T ∈ ShortBoardSets 5, boardWeight s 5 bmax (boardWidth 5 T) T.card * coefF 5 T) =
        lossPoly5_F (s : ℝ) (bmax : ℝ) := by
      rw [hSumF, pairs10_sum_expand (fun d c => ((rawCharge5 0 d c : ℕ) : ℝ) * boardWeight s 5 bmax c d)]
      rw [v011, v021, v022, v031, v032, v033, v041, v042, v043, v044]
      simp only [mul_add]
      have hMulTerm : ∀ (r d c : ℕ), 1 ≤ c → c ≤ 4 →
          8 * ((s.descFactorial 5 : ℕ) : ℝ) * (((r : ℕ) : ℝ) * boardWeight s 5 bmax c d) =
            8 * ((r : ℕ) : ℝ) *
              (((bmax.choose (5 - d) : ℕ) : ℝ) * (((5 - c).factorial : ℕ) : ℝ) *
                ((s.descFactorial c : ℕ) : ℝ)) := by
        intro r d c hc1 hc4
        calc
          8 * ((s.descFactorial 5 : ℕ) : ℝ) * (((r : ℕ) : ℝ) * boardWeight s 5 bmax c d)
              = 8 * ((r : ℕ) : ℝ) * (((s.descFactorial 5 : ℕ) : ℝ) * boardWeight s 5 bmax c d) := by ring
          _ = _ := by rw [hTermClear d c hc1 hc4]
      rw [hMulTerm 500 1 1 (by omega) (by omega),
          hMulTerm 1550 2 1 (by omega) (by omega),
          hMulTerm 5000 2 2 (by omega) (by omega),
          hMulTerm 3900 3 1 (by omega) (by omega),
          hMulTerm 23000 3 2 (by omega) (by omega),
          hMulTerm 25000 3 3 (by omega) (by omega),
          hMulTerm 6925 4 1 (by omega) (by omega),
          hMulTerm 70000 4 2 (by omega) (by omega),
          hMulTerm 152500 4 3 (by omega) (by omega),
          hMulTerm 62500 4 4 (by omega) (by omega)]
      simp only [hF1, hF2, hF3, hF4, Nat.reduceSub, hC1, hCh2, hCh3, hCh4, hD1, hD2, hD3, hD4]
      dsimp only [lossPoly5_F]
      norm_num
      ring
    have hTarget : (((5 ^ 5 : ℕ) : ℝ)) = 3125 := by norm_num
    rw [hTarget]
    have hScaled :
        32 * ((s.descFactorial 5 : ℕ) : ℝ) *
          (∑ T ∈ ShortBoardSets 5, boardWeight s 5 bmax (boardWidth 5 T) T.card * coefF 5 T) ≤
        32 * ((s.descFactorial 5 : ℕ) : ℝ) * 3125 := by
      have hL : 32 * ((s.descFactorial 5 : ℕ) : ℝ) *
          (∑ T ∈ ShortBoardSets 5, boardWeight s 5 bmax (boardWidth 5 T) T.card * coefF 5 T) =
          lossPoly5_F (s : ℝ) (bmax : ℝ) := by linarith [hExpand]
      have hR : 32 * ((s.descFactorial 5 : ℕ) : ℝ) * 3125 = totalPoly5 (s : ℝ) := by
        linarith [hTotEq]
      linarith [hSlackF]
    exact le_of_mul_le_mul_left hScaled (by positivity)
  · -- Type J load ≤ 4 * 5^5 / (s - 4) = 12500 / (s - 4)
    have hExpand :
        (2 * ((s : ℝ) - 4)) * ((s.descFactorial 5 : ℕ) : ℝ) *
          (4 * ∑ T ∈ ShortBoardSets 5, boardWeight s 5 bmax (boardWidth 5 T) T.card * coefJ 5 T) =
        lossPoly5_J (s : ℝ) (bmax : ℝ) := by
      rw [hSumJ, pairs10_sum_expand (fun d c => ((rawCharge5 1 d c : ℕ) : ℝ) * boardWeight s 5 bmax c d)]
      rw [v111, v121, v122, v131, v132, v133, v141, v142, v143, v144]
      simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, mul_add]
      have hMulTerm : ∀ (r d c : ℕ), 1 ≤ c → c ≤ 4 →
          (2 * ((s : ℝ) - 4)) * ((s.descFactorial 5 : ℕ) : ℝ) *
              (((r : ℕ) : ℝ) * boardWeight s 5 bmax c d) =
            (2 * ((s : ℝ) - 4)) * ((r : ℕ) : ℝ) *
              (((bmax.choose (5 - d) : ℕ) : ℝ) * (((5 - c).factorial : ℕ) : ℝ) *
                ((s.descFactorial c : ℕ) : ℝ)) := by
        intro r d c hc1 hc4
        calc
          (2 * ((s : ℝ) - 4)) * ((s.descFactorial 5 : ℕ) : ℝ) *
              (((r : ℕ) : ℝ) * boardWeight s 5 bmax c d)
              = (2 * ((s : ℝ) - 4)) * ((r : ℕ) : ℝ) *
                  (((s.descFactorial 5 : ℕ) : ℝ) * boardWeight s 5 bmax c d) := by ring
          _ = _ := by rw [hTermClear d c hc1 hc4]
      rw [hMulTerm 1200 2 1 (by omega) (by omega),
          hMulTerm 3600 3 1 (by omega) (by omega),
          hMulTerm 12000 3 2 (by omega) (by omega),
          hMulTerm 5200 4 1 (by omega) (by omega),
          hMulTerm 60000 4 2 (by omega) (by omega),
          hMulTerm 60000 4 3 (by omega) (by omega)]
      simp only [hF1, hF2, hF3, Nat.reduceSub, hC1, hCh2, hCh3, hD1, hD2, hD3]
      dsimp only [lossPoly5_J]
      norm_num
      ring
    have hTarget : ((((5 - 1) * 5 ^ 5 : ℕ) : ℝ)) = 12500 := by norm_num
    rw [hTarget, hu_eq, le_div_iff₀ hu_pos]
    have hScaled :
        (8 * ((s.descFactorial 5 : ℕ) : ℝ)) *
          ((∑ T ∈ ShortBoardSets 5, boardWeight s 5 bmax (boardWidth 5 T) T.card * coefJ 5 T) *
            ((s : ℝ) - 4)) ≤
        (8 * ((s.descFactorial 5 : ℕ) : ℝ)) * 12500 := by
      have hL : (8 * ((s.descFactorial 5 : ℕ) : ℝ)) *
          ((∑ T ∈ ShortBoardSets 5, boardWeight s 5 bmax (boardWidth 5 T) T.card * coefJ 5 T) *
            ((s : ℝ) - 4)) = lossPoly5_J (s : ℝ) (bmax : ℝ) := by
        calc
          (8 * ((s.descFactorial 5 : ℕ) : ℝ)) *
              ((∑ T ∈ ShortBoardSets 5, boardWeight s 5 bmax (boardWidth 5 T) T.card * coefJ 5 T) *
                ((s : ℝ) - 4))
              = (2 * ((s : ℝ) - 4)) * ((s.descFactorial 5 : ℕ) : ℝ) *
                  (4 * ∑ T ∈ ShortBoardSets 5,
                    boardWeight s 5 bmax (boardWidth 5 T) T.card * coefJ 5 T) := by ring
          _ = lossPoly5_J (s : ℝ) (bmax : ℝ) := hExpand
      have hR : (8 * ((s.descFactorial 5 : ℕ) : ℝ)) * 12500 = totalPoly5 (s : ℝ) := by
        linarith [hTotEq]
      linarith [hSlackJ]
    exact le_of_mul_le_mul_left hScaled (by positivity)
  · -- Type D load ≤ 4^2 * 5^5 / (2 * (s - 4)) = 25000 / (s - 4)
    have hExpand :
        ((s : ℝ) - 4) * ((s.descFactorial 5 : ℕ) : ℝ) *
          (4 * ∑ T ∈ ShortBoardSets 5, boardWeight s 5 bmax (boardWidth 5 T) T.card * coefD 5 T) =
        lossPoly5_D (s : ℝ) (bmax : ℝ) := by
      rw [hSumD, pairs10_sum_expand (fun d c => ((rawCharge5 2 d c : ℕ) : ℝ) * boardWeight s 5 bmax c d)]
      rw [v211, v221, v222, v231, v232, v233, v241, v242, v243, v244]
      simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, mul_add]
      have hMulTerm : ∀ (r d c : ℕ), 1 ≤ c → c ≤ 4 →
          ((s : ℝ) - 4) * ((s.descFactorial 5 : ℕ) : ℝ) *
              (((r : ℕ) : ℝ) * boardWeight s 5 bmax c d) =
            ((s : ℝ) - 4) * ((r : ℕ) : ℝ) *
              (((bmax.choose (5 - d) : ℕ) : ℝ) * (((5 - c).factorial : ℕ) : ℝ) *
                ((s.descFactorial c : ℕ) : ℝ)) := by
        intro r d c hc1 hc4
        calc
          ((s : ℝ) - 4) * ((s.descFactorial 5 : ℕ) : ℝ) *
              (((r : ℕ) : ℝ) * boardWeight s 5 bmax c d)
              = ((s : ℝ) - 4) * ((r : ℕ) : ℝ) *
                  (((s.descFactorial 5 : ℕ) : ℝ) * boardWeight s 5 bmax c d) := by ring
          _ = _ := by rw [hTermClear d c hc1 hc4]
      rw [hMulTerm 250 2 1 (by omega) (by omega),
          hMulTerm 500 3 1 (by omega) (by omega),
          hMulTerm 5000 3 2 (by omega) (by omega),
          hMulTerm 375 4 1 (by omega) (by omega),
          hMulTerm 20000 4 2 (by omega) (by omega),
          hMulTerm 37500 4 3 (by omega) (by omega)]
      simp only [hF1, hF2, hF3, Nat.reduceSub, hC1, hCh2, hCh3, hD1, hD2, hD3]
      dsimp only [lossPoly5_D]
      norm_num
      ring
    have hTarget : ((((5 - 1) ^ 2 * 5 ^ 5 : ℕ) : ℝ)) = 50000 := by norm_num
    rw [hTarget, hu_eq, le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hu_pos)]
    have hScaled :
        (2 * ((s.descFactorial 5 : ℕ) : ℝ)) *
          ((∑ T ∈ ShortBoardSets 5, boardWeight s 5 bmax (boardWidth 5 T) T.card * coefD 5 T) *
            (2 * ((s : ℝ) - 4))) ≤
        (2 * ((s.descFactorial 5 : ℕ) : ℝ)) * 50000 := by
      have hL : (2 * ((s.descFactorial 5 : ℕ) : ℝ)) *
          ((∑ T ∈ ShortBoardSets 5, boardWeight s 5 bmax (boardWidth 5 T) T.card * coefD 5 T) *
            (2 * ((s : ℝ) - 4))) = lossPoly5_D (s : ℝ) (bmax : ℝ) := by
        calc
          (2 * ((s.descFactorial 5 : ℕ) : ℝ)) *
              ((∑ T ∈ ShortBoardSets 5, boardWeight s 5 bmax (boardWidth 5 T) T.card * coefD 5 T) *
                (2 * ((s : ℝ) - 4)))
              = ((s : ℝ) - 4) * ((s.descFactorial 5 : ℕ) : ℝ) *
                  (4 * ∑ T ∈ ShortBoardSets 5,
                    boardWeight s 5 bmax (boardWidth 5 T) T.card * coefD 5 T) := by ring
          _ = lossPoly5_D (s : ℝ) (bmax : ℝ) := hExpand
      have hR : (2 * ((s.descFactorial 5 : ℕ) : ℝ)) * 50000 = totalPoly5 (s : ℝ) := by
        linarith [hTotEq]
      linarith [hSlackD]
    exact le_of_mul_le_mul_left hScaled (by positivity)

/-- **Five-Uniform Corollary.**
For every `s ≥ 138` and every `n` with `5 * (s + 1) ≤ n ≤ 5 * (s + 1) + (s + 1) / 6`,
`erdosMatchingNum 5 n s = (5 * s + 4).choose 5`. -/
theorem erdos_matching_five_uniform
    (s n : ℕ)
    (hs : 138 ≤ s)
    (hn_low : 5 * (s + 1) ≤ n)
    (hn_high : n ≤ 5 * (s + 1) + (s + 1) / 6) :
    erdosMatchingNum 5 n s = (5 * s + 4).choose 5 := by
  have hm_eq : 5 * (s + 1) - 1 = 5 * s + 4 := by omega
  rw [← hm_eq]
  refine erdosMatchingNum_eq_of_valid_loads 5 s n (by omega) (by omega) hn_low ?_
  refine valid_loads_five_uniform hs ?_
  omega

/-- Direct hypergraph upper-bound form of `erdos_matching_five_uniform` for any `5`-uniform
`(s + 1)`-matching-free hypergraph `F` on `Fin n`. -/
theorem erdos_matching_five_uniform_upper_bound
    (s n : ℕ)
    (hs : 138 ≤ s)
    (hn_low : 5 * (s + 1) ≤ n)
    (hn_high : n ≤ 5 * (s + 1) + (s + 1) / 6)
    (F : Finset (Finset (Fin n)))
    (hUniform : IsUniform 5 F) (hFree : IsMatchingFree (s + 1) F) :
    F.card ≤ (5 * s + 4).choose 5 := by
  rw [← erdos_matching_five_uniform s n hs hn_low hn_high]
  exact card_le_erdosMatchingNum hUniform hFree


theorem erdosMatchingNearPerfectExponential_aux : Claim.erdosMatchingNearPerfectExponential :=
  erdos_matching_near_perfect

theorem erdosMatchingQuadraticWindow_aux : Claim.erdosMatchingQuadraticWindow :=
  erdos_matching_quadratic_window

theorem erdosMatchingFiveUniformWindow_aux : Claim.erdosMatchingFiveUniformWindow :=
  erdos_matching_five_uniform

end TruthMines.Results.ErdosMatchingNearPerfect
