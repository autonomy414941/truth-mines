module

public import TruthMines.Results.DoubleBroomWeakSaturation.Defs
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

/-!
# Structural Barriers Against Minimum Weak Saturation of Double Brooms

This module establishes the two exact obstructions in the complete classification of minimum weakly
saturated double brooms `B(leftLeaves, rightLeaves, spineLen)`:

1. **Even-backbone bipartition barrier** (`not_isMinimumWeaklySaturated_evenBackbone`):
   for all `leftLeaves ≥ 2`, `rightLeaves ≥ 2`, and `halfSpine ≥ 1`, the double broom
   `doubleBroom leftLeaves rightLeaves (2 * halfSpine)` is NOT minimum weakly saturated.
   For any number of isolates, the complete bipartite graph `evenBipartiteBarrier` placing the
   `halfSpine + 1` even spine vertices on one side and all remaining vertices on the other side is
   `doubleBroom`-closed and proper.

2. **Double-star degree barrier** (`not_isMinimumWeaklySaturated_doubleStar`):
   for all `leftLeaves ≥ 3` and `rightLeaves ≥ 3`, the double star `doubleBroom leftLeaves rightLeaves 1`
   is NOT minimum weakly saturated. For any number of isolates, the graph `doubleStarBarrier` in
   which only the two spine centers are universal is `doubleBroom`-closed and proper, because any
   missing edge creates adjacent vertices of degree `3`, whereas every edge of the double star has
   an endpoint of degree at least `4`.
-/

set_option autoImplicit false

namespace TruthMines.Results.DoubleBroomWeakSaturation

open SimpleGraph

section EvenBackboneBarrier

/-- Side indicator for the bipartition barrier on `DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine) ⊕ Fin isolates`:
`true` on the `halfSpine + 1` even-indexed spine vertices and `false` elsewhere. -/
def inEvenSide {leftLeaves rightLeaves halfSpine isolates : ℕ} :
    DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine) ⊕ Fin isolates → Bool
  | Sum.inl (.spine idx) => decide (Even idx.val)
  | _ => false

/-- Complete bipartite graph between the `halfSpine + 1` even spine vertices and all remaining
vertices. -/
def evenBipartiteBarrier (leftLeaves rightLeaves halfSpine isolates : ℕ) :
    SimpleGraph (DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine) ⊕ Fin isolates) where
  Adj u v := inEvenSide u ≠ inEvenSide v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

lemma embedWithIsolates_le_evenBipartiteBarrier (leftLeaves rightLeaves halfSpine isolates : ℕ) :
    embedWithIsolates (doubleBroom leftLeaves rightLeaves (2 * halfSpine)) isolates ≤
      evenBipartiteBarrier leftLeaves rightLeaves halfSpine isolates := by
  intro u v huv
  cases u with
  | inr j => exact (embedWithIsolates_adj_inr_left huv).elim
  | inl a =>
    cases v with
    | inr j => exact (embedWithIsolates_adj_inr_right huv).elim
    | inl b =>
      change inEvenSide (Sum.inl a) ≠ inEvenSide (Sum.inl b)
      cases a with
      | spine idxA =>
        cases b with
        | spine idxB =>
          simp only [inEvenSide, ne_eq, decide_eq_decide]
          rcases huv with h | h
          · intro hiff
            have hpar : Even idxB.val ↔ ¬ Even idxA.val := h ▸ Nat.even_add_one
            tauto
          · intro hiff
            have hpar : Even idxA.val ↔ ¬ Even idxB.val := h ▸ Nat.even_add_one
            tauto
        | leftLeaf _ =>
          have hzero : idxA.val = 0 := huv
          simp [inEvenSide, hzero]
        | rightLeaf _ =>
          have hend : idxA.val = 2 * halfSpine := huv
          simp [inEvenSide, hend]
      | leftLeaf _ =>
        cases b with
        | spine idxB =>
          have hzero : idxB.val = 0 := huv
          simp [inEvenSide, hzero]
        | leftLeaf _ => exact huv.elim
        | rightLeaf _ => exact huv.elim
      | rightLeaf _ =>
        cases b with
        | spine idxB =>
          have hend : idxB.val = 2 * halfSpine := huv
          simp [inEvenSide, hend]
        | leftLeaf _ => exact huv.elim
        | rightLeaf _ => exact huv.elim

lemma evenBipartiteBarrier_ne_top (leftLeaves rightLeaves halfSpine isolates : ℕ)
    (hhalf : 1 ≤ halfSpine) :
    evenBipartiteBarrier leftLeaves rightLeaves halfSpine isolates ≠ ⊤ := by
  intro htop
  let u : DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine) ⊕ Fin isolates :=
    Sum.inl (.spine ⟨0, by omega⟩)
  let v : DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine) ⊕ Fin isolates :=
    Sum.inl (.spine ⟨2, by omega⟩)
  have hne : u ≠ v := by
    intro h
    have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj (Sum.inl.inj h))
    dsimp at hv
    omega
  have hadjTop : (⊤ : SimpleGraph _).Adj u v := hne
  rw [← htop] at hadjTop
  have heq : inEvenSide u = inEvenSide v := by
    simp [u, v, inEvenSide]
  exact hadjTop heq

lemma card_inEvenSide (leftLeaves rightLeaves halfSpine isolates : ℕ) :
    (Finset.univ.filter (fun v : DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine) ⊕ Fin isolates =>
      inEvenSide v = true)).card = halfSpine + 1 := by
  have hbij :
      (Finset.univ : Finset (Fin (halfSpine + 1))).card =
        (Finset.univ.filter (fun v : DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine) ⊕ Fin isolates =>
          inEvenSide v = true)).card := by
    refine Finset.card_bij
      (fun idx _ => Sum.inl (DoubleBroomVertex.spine ⟨2 * idx.val, by omega⟩)) ?_ ?_ ?_
    · intro idx _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [inEvenSide]⟩
    · intro idxA _ idxB _ heq
      have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj (Sum.inl.inj heq))
      dsimp at hv
      exact Fin.ext (by omega)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      cases v with
      | inr j => simp [inEvenSide] at hv
      | inl w =>
        cases w with
        | leftLeaf _ => simp [inEvenSide] at hv
        | rightLeaf _ => simp [inEvenSide] at hv
        | spine idx =>
          simp only [inEvenSide, decide_eq_true_eq] at hv
          rcases hv with ⟨halfVal, htwice⟩
          refine ⟨⟨halfVal, by omega⟩, Finset.mem_univ _, ?_⟩
          congr 2
          ext
          dsimp
          omega
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

/-- Canonical proper 2-coloring of `doubleBroom leftLeaves rightLeaves (2 * halfSpine)`. -/
def canonColor {leftLeaves rightLeaves halfSpine : ℕ} :
    DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine) → Bool
  | .spine idx => decide (Even idx.val)
  | .leftLeaf _ => false
  | .rightLeaf _ => false

lemma canonColor_ne_of_adj {leftLeaves rightLeaves halfSpine : ℕ}
    {u v : DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine)}
    (hadj : (doubleBroom leftLeaves rightLeaves (2 * halfSpine)).Adj u v) :
    canonColor u ≠ canonColor v := by
  have h := embedWithIsolates_le_evenBipartiteBarrier leftLeaves rightLeaves halfSpine 0
    (show (embedWithIsolates (doubleBroom leftLeaves rightLeaves (2 * halfSpine)) 0).Adj
      (Sum.inl u) (Sum.inl v) from hadj)
  cases u <;> cases v <;> (simp [evenBipartiteBarrier, inEvenSide, canonColor] at h ⊢; try exact h)

private lemma bool_beq_eq_of_ne {a b c d : Bool} (hab : a ≠ b) (hcd : c ≠ d) :
    (a == c) = (b == d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private lemma bool_beq_ne_of_eq_ne {a b c d : Bool} (hab : a = b) (hcd : c ≠ d) :
    (a == c) ≠ (b == d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private lemma bool_eq_true_of_beq_true {a c : Bool} (hbeq : (a == c) = true) (hc : c = true) :
    a = true := by
  cases a <;> cases c <;> simp_all

private lemma bool_eq_true_of_beq_false {a c : Bool} (hbeq : (a == c) = false) (hc : c = false) :
    a = true := by
  cases a <;> cases c <;> simp_all

private lemma agree_spine_eq_of_avoid
    {leftLeaves rightLeaves halfSpine : ℕ}
    {agree : DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine) → Bool}
    {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ 2 * halfSpine)
    (havoid : ∀ (pos : ℕ) (_ : lo ≤ pos) (_ : pos < hi),
      agree (.spine ⟨pos, by omega⟩) = agree (.spine ⟨pos + 1, by omega⟩)) :
    agree (.spine ⟨lo, by omega⟩) = agree (.spine ⟨hi, by omega⟩) := by
  induction hi with
  | zero =>
    have hzero : lo = 0 := by omega
    subst hzero
    rfl
  | succ prev ih =>
    by_cases heq : lo = prev + 1
    · subst heq
      rfl
    · have hle : lo ≤ prev := by omega
      have hih := ih hle (by omega) (fun pos hge hlt => havoid pos hge (by omega))
      exact hih.trans (havoid prev hle (by omega))

/-- `evenBipartiteBarrier` is `(doubleBroom leftLeaves rightLeaves (2 * halfSpine))`-closed
whenever `leftLeaves ≥ 2`, `rightLeaves ≥ 2`, and `halfSpine ≥ 1`. -/
theorem isClosed_evenBipartiteBarrier {leftLeaves rightLeaves halfSpine isolates : ℕ}
    (hleft : 2 ≤ leftLeaves) (hright : 2 ≤ rightLeaves) (hhalf : 1 ≤ halfSpine) :
    IsClosed (doubleBroom leftLeaves rightLeaves (2 * halfSpine))
      (evenBipartiteBarrier leftLeaves rightLeaves halfSpine isolates) := by
  intro x y _ hnotAdj hcopy
  have hxySide : inEvenSide x = inEvenSide y := by
    by_contra hne
    exact hnotAdj hne
  rcases hcopy with ⟨emb, hhom, uEdge, vEdge, hadjEdge, heqEdge⟩
  let agree : DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine) → Bool :=
    fun w => (inEvenSide (emb w) == canonColor w)
  have hEdgeSameSide : inEvenSide (emb uEdge) = inEvenSide (emb vEdge) := by
    rcases Sym2.eq_iff.mp heqEdge with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hu, hv, hxySide]
    · rw [hu, hv, hxySide]
  have hEdgeAgreeNe : agree uEdge ≠ agree vEdge :=
    bool_beq_ne_of_eq_ne hEdgeSameSide (canonColor_ne_of_adj hadjEdge)
  have hOtherAgreeEq : ∀ a b,
      (doubleBroom leftLeaves rightLeaves (2 * halfSpine)).Adj a b →
      s(a, b) ≠ s(uEdge, vEdge) →
      agree a = agree b := by
    intro a b hab hnePair
    have hadjAdd := hhom a b hab
    rw [addEdge_adj] at hadjAdd
    have hsideNe : inEvenSide (emb a) ≠ inEvenSide (emb b) := by
      rcases hadjAdd with hbar | ⟨hpair, _⟩
      · exact hbar
      · exfalso
        rw [← heqEdge] at hpair
        rcases Sym2.eq_iff.mp hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact hnePair (by rw [emb.injective ha, emb.injective hb])
        · exact hnePair (by rw [emb.injective ha, emb.injective hb, Sym2.eq_swap])
    exact bool_beq_eq_of_ne hsideNe (canonColor_ne_of_adj hab)
  have hBound :
      (Finset.univ.filter (fun w => inEvenSide (emb w) = true)).card ≤ halfSpine + 1 := by
    rw [← card_inEvenSide leftLeaves rightLeaves halfSpine isolates]
    refine Finset.card_le_card_of_injOn emb ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw
    · intro a _ b _ heq
      exact emb.injective heq
  have hNeedContradiction :
      ∀ {ι : Type} [Fintype ι] (witness : ι → DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine)),
        Function.Injective witness →
        (∀ idx, inEvenSide (emb (witness idx)) = true) →
        halfSpine + 2 ≤ Fintype.card ι → False := by
    intro ι _ witness hinj hmem hcard
    have hle : (Finset.univ : Finset ι).card ≤
        (Finset.univ.filter (fun w => inEvenSide (emb w) = true)).card := by
      refine Finset.card_le_card_of_injOn witness ?_ ?_
      · intro idx _
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hmem idx
      · intro a _ b _ heq
        exact hinj heq
    rw [Finset.card_univ] at hle
    omega
  have hLeftCut : ∀ (leafIdx : Fin leftLeaves),
      s(uEdge, vEdge) = s(.leftLeaf leafIdx, .spine ⟨0, by omega⟩) → False := by
    intro leafIdx hcut
    have hspineAll : ∀ idx : Fin (2 * halfSpine + 1),
        agree (.spine ⟨0, by omega⟩) = agree (.spine idx) := by
      intro idx
      refine agree_spine_eq_of_avoid (Nat.zero_le idx.val) (Nat.lt_succ_iff.mp idx.isLt) ?_
      intro pos _ hlt
      apply hOtherAgreeEq (.spine ⟨pos, by omega⟩) (.spine ⟨pos + 1, by omega⟩) (Or.inl rfl)
      rw [hcut]
      intro hpair
      rcases Sym2.eq_iff.mp hpair with ⟨hA, _⟩ | ⟨_, hB⟩
      · cases hA
      · cases hB
    have hleafNe : agree (.leftLeaf leafIdx) ≠ agree (.spine ⟨0, by omega⟩) := by
      rcases Sym2.eq_iff.mp hcut with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hEdgeAgreeNe
      · exact hEdgeAgreeNe.symm
    have hrightAll : ∀ rIdx : Fin rightLeaves,
        agree (.rightLeaf rIdx) = agree (.spine ⟨0, by omega⟩) := by
      intro rIdx
      have hadjR : (doubleBroom leftLeaves rightLeaves (2 * halfSpine)).Adj
          (.rightLeaf rIdx) (.spine ⟨2 * halfSpine, by omega⟩) := rfl
      have hneR : s((DoubleBroomVertex.rightLeaf rIdx : DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine)),
          .spine ⟨2 * halfSpine, by omega⟩) ≠ s(uEdge, vEdge) := by
        rw [hcut]
        intro hpair
        rcases Sym2.eq_iff.mp hpair with ⟨hA, _⟩ | ⟨hA, _⟩ <;> cases hA
      exact (hOtherAgreeEq _ _ hadjR hneR).trans (hspineAll ⟨2 * halfSpine, by omega⟩).symm
    cases hroot : agree (.spine ⟨0, by omega⟩) with
    | true =>
      let witness : Fin (halfSpine + 1) ⊕ Unit →
          DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine)
        | Sum.inl j => .spine ⟨2 * j.val, by omega⟩
        | Sum.inr () => .leftLeaf leafIdx
      refine hNeedContradiction witness ?_ ?_ (by simp [Fintype.card_sum])
      · rintro (a | ⟨⟩) (b | ⟨⟩) heq
        · have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj heq)
          dsimp at hv
          exact congrArg Sum.inl (Fin.ext (by omega))
        · cases heq
        · cases heq
        · rfl
      · rintro (j | ⟨⟩)
        · have hagree : agree (.spine ⟨2 * j.val, by omega⟩) = true :=
            (hspineAll ⟨2 * j.val, by omega⟩).symm.trans hroot
          exact bool_eq_true_of_beq_true hagree (by simp [canonColor])
        · have hagree : agree (.leftLeaf leafIdx) = false := by
            rw [hroot] at hleafNe
            cases hval : agree (.leftLeaf leafIdx) <;> simp_all
          exact bool_eq_true_of_beq_false hagree rfl
    | false =>
      let witness : Fin halfSpine ⊕ Fin rightLeaves →
          DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine)
        | Sum.inl j => .spine ⟨2 * j.val + 1, by omega⟩
        | Sum.inr j => .rightLeaf j
      refine hNeedContradiction witness ?_ ?_ (by simp [Fintype.card_sum]; omega)
      · rintro (a | a) (b | b) heq
        · have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj heq)
          dsimp at hv
          exact congrArg Sum.inl (Fin.ext (by omega))
        · cases heq
        · cases heq
        · exact congrArg Sum.inr (DoubleBroomVertex.rightLeaf.inj heq)
      · rintro (j | j)
        · have hagree : agree (.spine ⟨2 * j.val + 1, by omega⟩) = false :=
            (hspineAll ⟨2 * j.val + 1, by omega⟩).symm.trans hroot
          have hcanon : canonColor (.spine ⟨2 * j.val + 1, by omega⟩ :
              DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine)) = false := by
            simp [canonColor]
          exact bool_eq_true_of_beq_false hagree hcanon
        · have hagree : agree (.rightLeaf j) = false := (hrightAll j).trans hroot
          exact bool_eq_true_of_beq_false hagree rfl
  have hRightCut : ∀ (leafIdx : Fin rightLeaves),
      s(uEdge, vEdge) = s(.rightLeaf leafIdx, .spine ⟨2 * halfSpine, by omega⟩) → False := by
    intro leafIdx hcut
    have hspineAll : ∀ idx : Fin (2 * halfSpine + 1),
        agree (.spine ⟨0, by omega⟩) = agree (.spine idx) := by
      intro idx
      refine agree_spine_eq_of_avoid (Nat.zero_le idx.val) (Nat.lt_succ_iff.mp idx.isLt) ?_
      intro pos _ hlt
      apply hOtherAgreeEq (.spine ⟨pos, by omega⟩) (.spine ⟨pos + 1, by omega⟩) (Or.inl rfl)
      rw [hcut]
      intro hpair
      rcases Sym2.eq_iff.mp hpair with ⟨hA, _⟩ | ⟨_, hB⟩
      · cases hA
      · cases hB
    have hleafNe : agree (.rightLeaf leafIdx) ≠ agree (.spine ⟨0, by omega⟩) := by
      have hneEnd : agree (.rightLeaf leafIdx) ≠ agree (.spine ⟨2 * halfSpine, by omega⟩) := by
        rcases Sym2.eq_iff.mp hcut with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hEdgeAgreeNe
        · exact hEdgeAgreeNe.symm
      rwa [← hspineAll ⟨2 * halfSpine, by omega⟩] at hneEnd
    have hleftAll : ∀ lIdx : Fin leftLeaves,
        agree (.leftLeaf lIdx) = agree (.spine ⟨0, by omega⟩) := by
      intro lIdx
      have hadjL : (doubleBroom leftLeaves rightLeaves (2 * halfSpine)).Adj
          (.leftLeaf lIdx) (.spine ⟨0, by omega⟩) := rfl
      have hneL : s((DoubleBroomVertex.leftLeaf lIdx : DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine)),
          .spine ⟨0, by omega⟩) ≠ s(uEdge, vEdge) := by
        rw [hcut]
        intro hpair
        rcases Sym2.eq_iff.mp hpair with ⟨hA, _⟩ | ⟨hA, _⟩ <;> cases hA
      exact hOtherAgreeEq _ _ hadjL hneL
    cases hroot : agree (.spine ⟨0, by omega⟩) with
    | true =>
      let witness : Fin (halfSpine + 1) ⊕ Unit →
          DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine)
        | Sum.inl j => .spine ⟨2 * j.val, by omega⟩
        | Sum.inr () => .rightLeaf leafIdx
      refine hNeedContradiction witness ?_ ?_ (by simp [Fintype.card_sum])
      · rintro (a | ⟨⟩) (b | ⟨⟩) heq
        · have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj heq)
          dsimp at hv
          exact congrArg Sum.inl (Fin.ext (by omega))
        · cases heq
        · cases heq
        · rfl
      · rintro (j | ⟨⟩)
        · have hagree : agree (.spine ⟨2 * j.val, by omega⟩) = true :=
            (hspineAll ⟨2 * j.val, by omega⟩).symm.trans hroot
          exact bool_eq_true_of_beq_true hagree (by simp [canonColor])
        · have hagree : agree (.rightLeaf leafIdx) = false := by
            rw [hroot] at hleafNe
            cases hval : agree (.rightLeaf leafIdx) <;> simp_all
          exact bool_eq_true_of_beq_false hagree rfl
    | false =>
      let witness : Fin halfSpine ⊕ Fin leftLeaves →
          DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine)
        | Sum.inl j => .spine ⟨2 * j.val + 1, by omega⟩
        | Sum.inr j => .leftLeaf j
      refine hNeedContradiction witness ?_ ?_ (by simp [Fintype.card_sum]; omega)
      · rintro (a | a) (b | b) heq
        · have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj heq)
          dsimp at hv
          exact congrArg Sum.inl (Fin.ext (by omega))
        · cases heq
        · cases heq
        · exact congrArg Sum.inr (DoubleBroomVertex.leftLeaf.inj heq)
      · rintro (j | j)
        · have hagree : agree (.spine ⟨2 * j.val + 1, by omega⟩) = false :=
            (hspineAll ⟨2 * j.val + 1, by omega⟩).symm.trans hroot
          have hcanon : canonColor (.spine ⟨2 * j.val + 1, by omega⟩ :
              DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine)) = false := by
            simp [canonColor]
          exact bool_eq_true_of_beq_false hagree hcanon
        · have hagree : agree (.leftLeaf j) = false := (hleftAll j).trans hroot
          exact bool_eq_true_of_beq_false hagree rfl
  have hSpineCut : ∀ (cut : ℕ) (hcutLt : cut < 2 * halfSpine),
      s(uEdge, vEdge) = s(.spine ⟨cut, by omega⟩, .spine ⟨cut + 1, by omega⟩) → False := by
    intro cut hcutLt hcut
    have hcutNe : agree (.spine ⟨cut, by omega⟩) ≠ agree (.spine ⟨cut + 1, by omega⟩) := by
      rcases Sym2.eq_iff.mp hcut with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hEdgeAgreeNe
      · exact hEdgeAgreeNe.symm
    have hleCut : ∀ (pos : ℕ) (hpos : pos ≤ cut),
        agree (.spine ⟨pos, by omega⟩) = agree (.spine ⟨cut, by omega⟩) := by
      intro pos hpos
      refine agree_spine_eq_of_avoid hpos (by omega) ?_
      intro step _ hlt
      apply hOtherAgreeEq (.spine ⟨step, by omega⟩) (.spine ⟨step + 1, by omega⟩) (Or.inl rfl)
      rw [hcut]
      intro hpair
      rcases Sym2.eq_iff.mp hpair with ⟨hA, _⟩ | ⟨hA, _⟩
      · have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj hA)
        dsimp at hv
        omega
      · have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj hA)
        dsimp at hv
        omega
    have hgeCut : ∀ (pos : ℕ) (hlo : cut + 1 ≤ pos) (hhi : pos ≤ 2 * halfSpine),
        agree (.spine ⟨cut + 1, by omega⟩) = agree (.spine ⟨pos, by omega⟩) := by
      intro pos hlo hhi
      refine agree_spine_eq_of_avoid hlo hhi ?_
      intro step hge _
      apply hOtherAgreeEq (.spine ⟨step, by omega⟩) (.spine ⟨step + 1, by omega⟩) (Or.inl rfl)
      rw [hcut]
      intro hpair
      rcases Sym2.eq_iff.mp hpair with ⟨hA, _⟩ | ⟨_, hB⟩
      · have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj hA)
        dsimp at hv
        omega
      · have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj hB)
        dsimp at hv
        omega
    have hleftAll : ∀ lIdx : Fin leftLeaves,
        agree (.leftLeaf lIdx) = agree (.spine ⟨cut, by omega⟩) := by
      intro lIdx
      have hneL : s((DoubleBroomVertex.leftLeaf lIdx : DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine)),
          .spine ⟨0, by omega⟩) ≠ s(uEdge, vEdge) := by
        rw [hcut]
        intro hpair
        rcases Sym2.eq_iff.mp hpair with ⟨hA, _⟩ | ⟨hA, _⟩ <;> cases hA
      exact (hOtherAgreeEq (.leftLeaf lIdx) (.spine ⟨0, by omega⟩) rfl hneL).trans
        (hleCut 0 (Nat.zero_le cut))
    have hrightAll : ∀ rIdx : Fin rightLeaves,
        agree (.rightLeaf rIdx) = agree (.spine ⟨cut + 1, by omega⟩) := by
      intro rIdx
      have hneR : s((DoubleBroomVertex.rightLeaf rIdx : DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine)),
          .spine ⟨2 * halfSpine, by omega⟩) ≠ s(uEdge, vEdge) := by
        rw [hcut]
        intro hpair
        rcases Sym2.eq_iff.mp hpair with ⟨hA, _⟩ | ⟨hA, _⟩ <;> cases hA
      exact (hOtherAgreeEq (.rightLeaf rIdx) (.spine ⟨2 * halfSpine, by omega⟩) rfl hneR).trans
        (hgeCut (2 * halfSpine) (by omega) le_rfl).symm
    cases hleftBit : agree (.spine ⟨cut, by omega⟩) with
    | true =>
      have hrightBit : agree (.spine ⟨cut + 1, by omega⟩) = false := by
        rw [hleftBit] at hcutNe
        cases hval : agree (.spine ⟨cut + 1, by omega⟩) <;> simp_all
      let witness : Fin (cut / 2 + 1) ⊕ (Fin (halfSpine - (cut + 1) / 2) ⊕ Fin rightLeaves) →
          DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine)
        | Sum.inl j => .spine ⟨2 * j.val, by omega⟩
        | Sum.inr (Sum.inl j) => .spine ⟨2 * ((cut + 1) / 2 + j.val) + 1, by omega⟩
        | Sum.inr (Sum.inr j) => .rightLeaf j
      refine hNeedContradiction witness ?_ ?_ (by simp [Fintype.card_sum]; omega)
      · rintro (a | a | a) (b | b | b) heq
        · have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj heq)
          dsimp at hv
          exact congrArg Sum.inl (Fin.ext (by omega))
        · have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj heq)
          dsimp at hv
          omega
        · cases heq
        · have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj heq)
          dsimp at hv
          omega
        · have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj heq)
          dsimp at hv
          exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
        · cases heq
        · cases heq
        · cases heq
        · exact congrArg (Sum.inr ∘ Sum.inr) (DoubleBroomVertex.rightLeaf.inj heq)
      · rintro (j | j | j)
        · have hagree : agree (.spine ⟨2 * j.val, by omega⟩) = true :=
            (hleCut (2 * j.val) (by omega)).trans hleftBit
          exact bool_eq_true_of_beq_true hagree (by simp [canonColor])
        · have hagree : agree (.spine ⟨2 * ((cut + 1) / 2 + j.val) + 1, by omega⟩) = false :=
            (hgeCut (2 * ((cut + 1) / 2 + j.val) + 1) (by omega) (by omega)).symm.trans hrightBit
          have hcanon : canonColor (.spine ⟨2 * ((cut + 1) / 2 + j.val) + 1, by omega⟩ :
              DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine)) = false := by
            simp [canonColor]
          exact bool_eq_true_of_beq_false hagree hcanon
        · have hagree : agree (.rightLeaf j) = false := (hrightAll j).trans hrightBit
          exact bool_eq_true_of_beq_false hagree rfl
    | false =>
      have hrightBit : agree (.spine ⟨cut + 1, by omega⟩) = true := by
        rw [hleftBit] at hcutNe
        cases hval : agree (.spine ⟨cut + 1, by omega⟩) <;> simp_all
      let witness : Fin ((cut + 1) / 2) ⊕ (Fin (halfSpine - cut / 2) ⊕ Fin leftLeaves) →
          DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine)
        | Sum.inl j => .spine ⟨2 * j.val + 1, by omega⟩
        | Sum.inr (Sum.inl j) => .spine ⟨2 * (cut / 2 + 1 + j.val), by omega⟩
        | Sum.inr (Sum.inr j) => .leftLeaf j
      refine hNeedContradiction witness ?_ ?_ (by simp [Fintype.card_sum]; omega)
      · rintro (a | a | a) (b | b | b) heq
        · have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj heq)
          dsimp at hv
          exact congrArg Sum.inl (Fin.ext (by omega))
        · have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj heq)
          dsimp at hv
          omega
        · cases heq
        · have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj heq)
          dsimp at hv
          omega
        · have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj heq)
          dsimp at hv
          exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
        · cases heq
        · cases heq
        · cases heq
        · exact congrArg (Sum.inr ∘ Sum.inr) (DoubleBroomVertex.leftLeaf.inj heq)
      · rintro (j | j | j)
        · have hagree : agree (.spine ⟨2 * j.val + 1, by omega⟩) = false :=
            (hleCut (2 * j.val + 1) (by omega)).trans hleftBit
          have hcanon : canonColor (.spine ⟨2 * j.val + 1, by omega⟩ :
              DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine)) = false := by
            simp [canonColor]
          exact bool_eq_true_of_beq_false hagree hcanon
        · have hagree : agree (.spine ⟨2 * (cut / 2 + 1 + j.val), by omega⟩) = true :=
            (hgeCut (2 * (cut / 2 + 1 + j.val)) (by omega) (by omega)).symm.trans hrightBit
          exact bool_eq_true_of_beq_true hagree (by simp [canonColor])
        · have hagree : agree (.leftLeaf j) = false := (hleftAll j).trans hleftBit
          exact bool_eq_true_of_beq_false hagree rfl
  cases uEdge with
  | spine idxA =>
    cases vEdge with
    | spine idxB =>
      rcases hadjEdge with hlt | hgt
      · exact hSpineCut idxA.val (by omega) (by
          exact congrArg₂ Sym2.mk
            (congrArg DoubleBroomVertex.spine (Fin.ext rfl))
            (congrArg DoubleBroomVertex.spine (Fin.ext (by dsimp; omega))))
      · exact hSpineCut idxB.val (by omega) (by
          rw [Sym2.eq_swap]
          exact congrArg₂ Sym2.mk
            (congrArg DoubleBroomVertex.spine (Fin.ext rfl))
            (congrArg DoubleBroomVertex.spine (Fin.ext (by dsimp; omega))))
    | leftLeaf leafIdx =>
      exact hLeftCut leafIdx (by
        rw [Sym2.eq_swap]
        congr 1
        exact congrArg DoubleBroomVertex.spine (Fin.ext hadjEdge))
    | rightLeaf leafIdx =>
      exact hRightCut leafIdx (by
        rw [Sym2.eq_swap]
        congr 1
        exact congrArg DoubleBroomVertex.spine (Fin.ext hadjEdge))
  | leftLeaf leafIdx =>
    cases vEdge with
    | spine idxB =>
      exact hLeftCut leafIdx (by
        congr 1
        exact congrArg DoubleBroomVertex.spine (Fin.ext hadjEdge))
    | leftLeaf _ => exact hadjEdge.elim
    | rightLeaf _ => exact hadjEdge.elim
  | rightLeaf leafIdx =>
    cases vEdge with
    | spine idxB =>
      exact hRightCut leafIdx (by
        congr 1
        exact congrArg DoubleBroomVertex.spine (Fin.ext hadjEdge))
    | leftLeaf _ => exact hadjEdge.elim
    | rightLeaf _ => exact hadjEdge.elim

/-- **Even-backbone barrier**: whenever `leftLeaves ≥ 2`, `rightLeaves ≥ 2`, and `halfSpine ≥ 1`,
the even-backbone double broom `doubleBroom leftLeaves rightLeaves (2 * halfSpine)` is NOT minimum
weakly saturated. -/
theorem not_isMinimumWeaklySaturated_evenBackbone {leftLeaves rightLeaves halfSpine : ℕ}
    (hleft : 2 ≤ leftLeaves) (hright : 2 ≤ rightLeaves) (hhalf : 1 ≤ halfSpine) :
    ¬ IsMinimumWeaklySaturated (doubleBroom leftLeaves rightLeaves (2 * halfSpine)) := by
  rw [isMinimumWeaklySaturated_iff_exists_embedWithIsolates (doubleBroom_has_edge (by omega))]
  rintro ⟨isolates, hsat⟩
  exact not_weaklySaturated_of_le_closed
    (embedWithIsolates_le_evenBipartiteBarrier leftLeaves rightLeaves halfSpine isolates)
    (isClosed_evenBipartiteBarrier hleft hright hhalf)
    (evenBipartiteBarrier_ne_top leftLeaves rightLeaves halfSpine isolates hhalf)
    hsat

end EvenBackboneBarrier

section DoubleStarBarrier

/-- Indicator for the two universal spine centers in `DoubleBroomVertex leftLeaves rightLeaves 1 ⊕ Fin isolates`. -/
def isStarHub {leftLeaves rightLeaves isolates : ℕ} :
    DoubleBroomVertex leftLeaves rightLeaves 1 ⊕ Fin isolates → Prop
  | Sum.inl (.spine _) => True
  | _ => False

/-- Barrier graph for double stars: the two spine centers are adjacent to every other vertex, and
all remaining vertices form an independent set. -/
def doubleStarBarrier (leftLeaves rightLeaves isolates : ℕ) :
    SimpleGraph (DoubleBroomVertex leftLeaves rightLeaves 1 ⊕ Fin isolates) where
  Adj u v := u ≠ v ∧ (isStarHub u ∨ isStarHub v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma embedWithIsolates_le_doubleStarBarrier (leftLeaves rightLeaves isolates : ℕ) :
    embedWithIsolates (doubleBroom leftLeaves rightLeaves 1) isolates ≤
      doubleStarBarrier leftLeaves rightLeaves isolates := by
  intro u v huv
  refine ⟨(embedWithIsolates (doubleBroom leftLeaves rightLeaves 1) isolates).ne_of_adj huv, ?_⟩
  cases u with
  | inr j => exact (embedWithIsolates_adj_inr_left huv).elim
  | inl a =>
    cases v with
    | inr j => exact (embedWithIsolates_adj_inr_right huv).elim
    | inl b =>
      cases a with
      | spine _ => exact Or.inl trivial
      | leftLeaf _ =>
        cases b with
        | spine _ => exact Or.inr trivial
        | leftLeaf _ => exact huv.elim
        | rightLeaf _ => exact huv.elim
      | rightLeaf _ =>
        cases b with
        | spine _ => exact Or.inr trivial
        | leftLeaf _ => exact huv.elim
        | rightLeaf _ => exact huv.elim

lemma doubleStarBarrier_ne_top {leftLeaves rightLeaves isolates : ℕ}
    (hleft : 1 ≤ leftLeaves) (hright : 1 ≤ rightLeaves) :
    doubleStarBarrier leftLeaves rightLeaves isolates ≠ ⊤ := by
  intro htop
  let u : DoubleBroomVertex leftLeaves rightLeaves 1 ⊕ Fin isolates :=
    Sum.inl (.leftLeaf ⟨0, hleft⟩)
  let v : DoubleBroomVertex leftLeaves rightLeaves 1 ⊕ Fin isolates :=
    Sum.inl (.rightLeaf ⟨0, hright⟩)
  have hne : u ≠ v := by intro h; dsimp [u, v] at h; cases h
  have hadj : (⊤ : SimpleGraph _).Adj u v := hne
  rw [← htop] at hadj
  rcases hadj.2 with hu | hv
  · exact hu
  · exact hv

lemma doubleStar_spine_degree_ge_four {leftLeaves rightLeaves : ℕ}
    (hleft : 3 ≤ leftLeaves) (hright : 3 ≤ rightLeaves)
    (idx : Fin 2) :
    4 ≤ (doubleBroom leftLeaves rightLeaves 1).degree (.spine idx) := by
  classical
  fin_cases idx
  · let witness : Fin leftLeaves ⊕ Unit → DoubleBroomVertex leftLeaves rightLeaves 1
      | Sum.inl j => .leftLeaf j
      | Sum.inr () => .spine ⟨1, by omega⟩
    have hle : (Finset.univ : Finset (Fin leftLeaves ⊕ Unit)).card ≤
        ((doubleBroom leftLeaves rightLeaves 1).neighborFinset (.spine ⟨0, by omega⟩)).card := by
      refine Finset.card_le_card_of_injOn witness ?_ ?_
      · rintro (j | ⟨⟩) _
        · rw [Finset.mem_coe, mem_neighborFinset]; exact rfl
        · rw [Finset.mem_coe, mem_neighborFinset]; exact Or.inl rfl
      · rintro (a | ⟨⟩) _ (b | ⟨⟩) _ heq
        · exact congrArg Sum.inl (DoubleBroomVertex.leftLeaf.inj heq)
        · cases heq
        · cases heq
        · rfl
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hle
    change 4 ≤ ((doubleBroom leftLeaves rightLeaves 1).neighborFinset (.spine ⟨0, by omega⟩)).card
    omega
  · let witness : Fin rightLeaves ⊕ Unit → DoubleBroomVertex leftLeaves rightLeaves 1
      | Sum.inl j => .rightLeaf j
      | Sum.inr () => .spine ⟨0, by omega⟩
    have hle : (Finset.univ : Finset (Fin rightLeaves ⊕ Unit)).card ≤
        ((doubleBroom leftLeaves rightLeaves 1).neighborFinset (.spine ⟨1, by omega⟩)).card := by
      refine Finset.card_le_card_of_injOn witness ?_ ?_
      · rintro (j | ⟨⟩) _
        · rw [Finset.mem_coe, mem_neighborFinset]; exact rfl
        · rw [Finset.mem_coe, mem_neighborFinset]; exact Or.inr rfl
      · rintro (a | ⟨⟩) _ (b | ⟨⟩) _ heq
        · exact congrArg Sum.inl (DoubleBroomVertex.rightLeaf.inj heq)
        · cases heq
        · cases heq
        · rfl
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at hle
    change 4 ≤ ((doubleBroom leftLeaves rightLeaves 1).neighborFinset (.spine ⟨1, by omega⟩)).card
    omega

/-- `doubleStarBarrier` is `(doubleBroom leftLeaves rightLeaves 1)`-closed whenever
`leftLeaves ≥ 3` and `rightLeaves ≥ 3`. -/
theorem isClosed_doubleStarBarrier {leftLeaves rightLeaves isolates : ℕ}
    (hleft : 3 ≤ leftLeaves) (hright : 3 ≤ rightLeaves) :
    IsClosed (doubleBroom leftLeaves rightLeaves 1)
      (doubleStarBarrier leftLeaves rightLeaves isolates) := by
  classical
  intro x y hxy hnotAdj hcopy
  have hnotHubX : ¬ isStarHub x := fun hx => hnotAdj ⟨hxy, Or.inl hx⟩
  have hnotHubY : ¬ isStarHub y := fun hy => hnotAdj ⟨hxy, Or.inr hy⟩
  rcases hcopy with ⟨emb, hhom, uEdge, vEdge, hadjEdge, heqEdge⟩
  have hdegBound : ∀ target partner : DoubleBroomVertex leftLeaves rightLeaves 1 ⊕ Fin isolates,
      ¬ isStarHub target →
      s(target, partner) = s(x, y) →
      (addEdge (doubleStarBarrier leftLeaves rightLeaves isolates) x y).degree target ≤ 3 := by
    intro target partner hnotHub hpair
    let hubA : DoubleBroomVertex leftLeaves rightLeaves 1 ⊕ Fin isolates := Sum.inl (.spine ⟨0, by omega⟩)
    let hubB : DoubleBroomVertex leftLeaves rightLeaves 1 ⊕ Fin isolates := Sum.inl (.spine ⟨1, by omega⟩)
    have hsub : (addEdge (doubleStarBarrier leftLeaves rightLeaves isolates) x y).neighborFinset target ⊆
        {hubA, hubB, partner} := by
      intro w hw
      rw [mem_neighborFinset, addEdge_adj] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hw with ⟨_, hhub⟩ | ⟨hwpair, _⟩
      · rcases hhub with ht | hwHub
        · exact (hnotHub ht).elim
        · cases w with
          | inr _ => exact hwHub.elim
          | inl a =>
            cases a with
            | leftLeaf _ => exact hwHub.elim
            | rightLeaf _ => exact hwHub.elim
            | spine idx =>
              fin_cases idx
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
      · rw [← hpair] at hwpair
        rcases Sym2.eq_iff.mp hwpair with ⟨_, rfl⟩ | ⟨ht, hw'⟩
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inr (ht ▸ hw'))
    have hcard := Finset.card_le_card hsub
    have htriple : ({hubA, hubB, partner} : Finset _).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    exact hcard.trans htriple
  have hdegLe : ∀ w : DoubleBroomVertex leftLeaves rightLeaves 1,
      (doubleBroom leftLeaves rightLeaves 1).degree w ≤
        (addEdge (doubleStarBarrier leftLeaves rightLeaves isolates) x y).degree (emb w) := by
    intro w
    refine Finset.card_le_card_of_injOn emb ?_ ?_
    · intro z hz
      simp only [Finset.mem_coe, mem_neighborFinset] at hz ⊢
      exact hhom w z hz
    · intro a _ b _ heq
      exact emb.injective heq
  have hspineEnd : (∃ idx : Fin 2, uEdge = .spine idx) ∨ (∃ idx : Fin 2, vEdge = .spine idx) := by
    cases uEdge with
    | spine idx => exact Or.inl ⟨idx, rfl⟩
    | leftLeaf _ =>
      cases vEdge with
      | spine idx => exact Or.inr ⟨idx, rfl⟩
      | leftLeaf _ => exact hadjEdge.elim
      | rightLeaf _ => exact hadjEdge.elim
    | rightLeaf _ =>
      cases vEdge with
      | spine idx => exact Or.inr ⟨idx, rfl⟩
      | leftLeaf _ => exact hadjEdge.elim
      | rightLeaf _ => exact hadjEdge.elim
  rcases hspineEnd with ⟨idx, rfl⟩ | ⟨idx, rfl⟩
  · have hgeFour : 4 ≤ (doubleBroom leftLeaves rightLeaves 1).degree (.spine idx) :=
      doubleStar_spine_degree_ge_four hleft hright idx
    have hnotHub : ¬ isStarHub (emb (.spine idx)) := by
      rcases Sym2.eq_iff.mp heqEdge with ⟨hu, _⟩ | ⟨hu, _⟩
      · exact hu ▸ hnotHubX
      · exact hu ▸ hnotHubY
    have hleThree := hdegBound (emb (.spine idx)) (emb vEdge) hnotHub heqEdge
    have hmono := hdegLe (.spine idx)
    omega
  · have hgeFour : 4 ≤ (doubleBroom leftLeaves rightLeaves 1).degree (.spine idx) :=
      doubleStar_spine_degree_ge_four hleft hright idx
    have hnotHub : ¬ isStarHub (emb (.spine idx)) := by
      rcases Sym2.eq_iff.mp heqEdge with ⟨_, hv⟩ | ⟨_, hv⟩
      · exact hv ▸ hnotHubY
      · exact hv ▸ hnotHubX
    have hleThree := hdegBound (emb (.spine idx)) (emb uEdge) hnotHub (by rw [Sym2.eq_swap]; exact heqEdge)
    have hmono := hdegLe (.spine idx)
    omega

/-- **Double-star degree barrier**: whenever `leftLeaves ≥ 3` and `rightLeaves ≥ 3`, the double
star `doubleBroom leftLeaves rightLeaves 1` is NOT minimum weakly saturated. -/
theorem not_isMinimumWeaklySaturated_doubleStar {leftLeaves rightLeaves : ℕ}
    (hleft : 3 ≤ leftLeaves) (hright : 3 ≤ rightLeaves) :
    ¬ IsMinimumWeaklySaturated (doubleBroom leftLeaves rightLeaves 1) := by
  rw [isMinimumWeaklySaturated_iff_exists_embedWithIsolates (doubleBroom_has_edge le_rfl)]
  rintro ⟨isolates, hsat⟩
  exact not_weaklySaturated_of_le_closed
    (embedWithIsolates_le_doubleStarBarrier leftLeaves rightLeaves isolates)
    (isClosed_doubleStarBarrier hleft hright)
    (doubleStarBarrier_ne_top (by omega) (by omega))
    hsat

end DoubleStarBarrier

end TruthMines.Results.DoubleBroomWeakSaturation
