module

public import TruthMines.Results.DoubleBroomWeakSaturation.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Constructive Weak-Saturation Percolation for Double Brooms

This module establishes the three constructive families in the complete classification of minimum
weakly saturated double brooms `B(leftLeaves, rightLeaves, spineLen)`:

1. **Single-leaf brooms (`singleLeaf_isTotallyMinimumWeaklySaturated`)**:
   for every `rightLeaves ≥ 1`, `spineLen ≥ 2`, and every `isolates : ℕ`,
   `embedWithIsolates (doubleBroom 1 rightLeaves spineLen) isolates` weakly saturates to `⊤`.
   In particular, every even-backbone single-leaf broom `doubleBroom 1 rightLeaves (2 * halfSpine)`
   (`rightLeaves ≥ 1`, `halfSpine ≥ 1`) is **totally minimum weakly saturated**, refuting Vasquez's
   Conjecture 10 (`arXiv:2609.01851`, `\label{con:double-broom}`).

2. **Odd-backbone double brooms (`oddBackbone_isMinimumWeaklySaturated`)**:
   for every `leftLeaves ≥ 1`, `rightLeaves ≥ 1`, `halfSpine ≥ 1`, and `isolates ≥ 1`,
   `embedWithIsolates (doubleBroom leftLeaves rightLeaves (2 * halfSpine + 1)) isolates` weakly
   saturates to `⊤` via an explicit `+2`-rotation around an odd cycle of length `2 * halfSpine + 3`.

3. **Small double stars (`doubleStar_smallLeft_isMinimumWeaklySaturated`)**:
   for every `1 ≤ leftLeaves ≤ 2`, `rightLeaves ≥ 1`, and `isolates ≥ 1`,
   `embedWithIsolates (doubleBroom leftLeaves rightLeaves 1) isolates` weakly saturates to `⊤`.
-/

set_option autoImplicit false

namespace TruthMines.Results.DoubleBroomWeakSaturation

open SimpleGraph

section WitnessBuilder

/-- Construct a `CreatesCopy (doubleBroom leftLeaves rightLeaves spineLen) G x y` witness from
injective, pairwise-disjoint placements of the spine vertices, left leaves, and right leaves. -/
lemma createsCopy_doubleBroom {β : Type*} {leftLeaves rightLeaves spineLen : ℕ}
    {G : SimpleGraph β} {x y : β}
    (spineMap : Fin (spineLen + 1) → β)
    (leftMap : Fin leftLeaves → β)
    (rightMap : Fin rightLeaves → β)
    (hSpineInj : Function.Injective spineMap)
    (hLeftInj : Function.Injective leftMap)
    (hRightInj : Function.Injective rightMap)
    (hSpineLeft : ∀ idx leafIdx, spineMap idx ≠ leftMap leafIdx)
    (hSpineRight : ∀ idx leafIdx, spineMap idx ≠ rightMap leafIdx)
    (hLeftRight : ∀ leftIdx rightIdx, leftMap leftIdx ≠ rightMap rightIdx)
    (hSpineAdj : ∀ idx : Fin spineLen,
      (addEdge G x y).Adj (spineMap idx.castSucc) (spineMap idx.succ))
    (hLeftAdj : ∀ leafIdx : Fin leftLeaves,
      (addEdge G x y).Adj (spineMap ⟨0, Nat.succ_pos _⟩) (leftMap leafIdx))
    (hRightAdj : ∀ leafIdx : Fin rightLeaves,
      (addEdge G x y).Adj (spineMap ⟨spineLen, Nat.lt_succ_self _⟩) (rightMap leafIdx))
    (hUses :
      (∃ idx : Fin spineLen, s(spineMap idx.castSucc, spineMap idx.succ) = s(x, y)) ∨
      (∃ leafIdx : Fin leftLeaves, s(spineMap ⟨0, Nat.succ_pos _⟩, leftMap leafIdx) = s(x, y)) ∨
      (∃ leafIdx : Fin rightLeaves, s(spineMap ⟨spineLen, Nat.lt_succ_self _⟩, rightMap leafIdx) = s(x, y))) :
    CreatesCopy (doubleBroom leftLeaves rightLeaves spineLen) G x y := by
  let toVert : DoubleBroomVertex leftLeaves rightLeaves spineLen → β
    | .spine idx => spineMap idx
    | .leftLeaf leafIdx => leftMap leafIdx
    | .rightLeaf leafIdx => rightMap leafIdx
  have hInj : Function.Injective toVert := by
    intro u v heq
    cases u with
    | spine idxA =>
      cases v with
      | spine idxB => exact congrArg DoubleBroomVertex.spine (hSpineInj heq)
      | leftLeaf leafIdx => exact (hSpineLeft idxA leafIdx heq).elim
      | rightLeaf leafIdx => exact (hSpineRight idxA leafIdx heq).elim
    | leftLeaf leafA =>
      cases v with
      | spine idxB => exact (hSpineLeft idxB leafA heq.symm).elim
      | leftLeaf leafB => exact congrArg DoubleBroomVertex.leftLeaf (hLeftInj heq)
      | rightLeaf leafB => exact (hLeftRight leafA leafB heq).elim
    | rightLeaf leafA =>
      cases v with
      | spine idxB => exact (hSpineRight idxB leafA heq.symm).elim
      | leftLeaf leafB => exact (hLeftRight leafB leafA heq.symm).elim
      | rightLeaf leafB => exact congrArg DoubleBroomVertex.rightLeaf (hRightInj heq)
  refine ⟨⟨toVert, hInj⟩, ?_, ?_⟩
  · intro u v huv
    cases u with
    | spine idxA =>
      cases v with
      | spine idxB =>
        rcases huv with hlt | hgt
        · have hidx : idxA.val < spineLen := by omega
          have hstep := hSpineAdj ⟨idxA.val, hidx⟩
          have hA : (⟨idxA.val, hidx⟩ : Fin spineLen).castSucc = idxA := Fin.ext rfl
          have hB : (⟨idxA.val, hidx⟩ : Fin spineLen).succ = idxB := Fin.ext (by simp [hlt])
          simpa [toVert, hA, hB] using hstep
        · have hidx : idxB.val < spineLen := by omega
          have hstep := (hSpineAdj ⟨idxB.val, hidx⟩).symm
          have hB : (⟨idxB.val, hidx⟩ : Fin spineLen).castSucc = idxB := Fin.ext rfl
          have hA : (⟨idxB.val, hidx⟩ : Fin spineLen).succ = idxA := Fin.ext (by simp [hgt])
          simpa [toVert, hA, hB] using hstep
      | leftLeaf leafIdx =>
        have hzero : idxA = ⟨0, Nat.succ_pos _⟩ := Fin.ext huv
        simpa [toVert, hzero] using hLeftAdj leafIdx
      | rightLeaf leafIdx =>
        have hend : idxA = ⟨spineLen, Nat.lt_succ_self _⟩ := Fin.ext huv
        simpa [toVert, hend] using hRightAdj leafIdx
    | leftLeaf leafIdx =>
      cases v with
      | spine idxB =>
        have hzero : idxB = ⟨0, Nat.succ_pos _⟩ := Fin.ext huv
        simpa [toVert, hzero] using (hLeftAdj leafIdx).symm
      | leftLeaf _ => exact huv.elim
      | rightLeaf _ => exact huv.elim
    | rightLeaf leafIdx =>
      cases v with
      | spine idxB =>
        have hend : idxB = ⟨spineLen, Nat.lt_succ_self _⟩ := Fin.ext huv
        simpa [toVert, hend] using (hRightAdj leafIdx).symm
      | leftLeaf _ => exact huv.elim
      | rightLeaf _ => exact huv.elim
  · rcases hUses with ⟨idx, hpair⟩ | ⟨leafIdx, hpair⟩ | ⟨leafIdx, hpair⟩
    · exact ⟨.spine idx.castSucc, .spine idx.succ, Or.inl rfl, hpair⟩
    · exact ⟨.spine ⟨0, Nat.succ_pos _⟩, .leftLeaf leafIdx, rfl, hpair⟩
    · exact ⟨.spine ⟨spineLen, Nat.lt_succ_self _⟩, .rightLeaf leafIdx, rfl, hpair⟩

/-- Specialized witness builder for single-leaf brooms `doubleBroom 1 rightLeaves spineLen`, where
`backbonePath : Fin (spineLen + 2) → β` places the unique left leaf at `0` and the spine at
`1, ..., spineLen + 1`. -/
lemma createsCopy_singleLeaf {β : Type*} {rightLeaves spineLen : ℕ}
    {G : SimpleGraph β} {x y : β}
    (backbonePath : Fin (spineLen + 2) → β)
    (leafMap : Fin rightLeaves → β)
    (hPathInj : Function.Injective backbonePath)
    (hLeafInj : Function.Injective leafMap)
    (hDisj : ∀ idx leafIdx, backbonePath idx ≠ leafMap leafIdx)
    (hPathAdj : ∀ idx : Fin (spineLen + 1),
      (addEdge G x y).Adj (backbonePath idx.castSucc) (backbonePath idx.succ))
    (hLeafAdj : ∀ leafIdx : Fin rightLeaves,
      (addEdge G x y).Adj (backbonePath ⟨spineLen + 1, Nat.lt_succ_self _⟩) (leafMap leafIdx))
    (hUses :
      (∃ idx : Fin (spineLen + 1), s(backbonePath idx.castSucc, backbonePath idx.succ) = s(x, y)) ∨
      (∃ leafIdx : Fin rightLeaves,
        s(backbonePath ⟨spineLen + 1, Nat.lt_succ_self _⟩, leafMap leafIdx) = s(x, y))) :
    CreatesCopy (doubleBroom 1 rightLeaves spineLen) G x y := by
  refine createsCopy_doubleBroom
    (fun idx => backbonePath idx.succ)
    (fun _ => backbonePath ⟨0, Nat.succ_pos _⟩)
    leafMap
    (fun a b h => Fin.succ_injective _ (hPathInj h))
    (fun a b _ => Subsingleton.elim a b)
    hLeafInj
    (fun idx _ h => by
      have := hPathInj h
      exact (Fin.succ_ne_zero idx) (by simp at this))
    (fun idx leafIdx => hDisj idx.succ leafIdx)
    (fun _ leafIdx => hDisj ⟨0, Nat.succ_pos _⟩ leafIdx)
    (fun idx => by
      have h := hPathAdj idx.succ
      simpa using h)
    (fun _ => by
      have h := (hPathAdj ⟨0, Nat.succ_pos _⟩).symm
      simpa using h)
    (fun leafIdx => by
      have h := hLeafAdj leafIdx
      simpa using h)
    ?_
  rcases hUses with ⟨idx, hpair⟩ | ⟨leafIdx, hpair⟩
  · by_cases hzero : idx.val = 0
    · right
      left
      refine ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
      have hidx : idx = ⟨0, Nat.succ_pos _⟩ := Fin.ext hzero
      subst hidx
      simpa [Sym2.eq_swap] using hpair
    · left
      refine ⟨⟨idx.val - 1, by omega⟩, ?_⟩
      have hA : (⟨idx.val - 1, by omega⟩ : Fin spineLen).castSucc.succ = idx.castSucc :=
        Fin.ext (by dsimp; omega)
      have hB : (⟨idx.val - 1, by omega⟩ : Fin spineLen).succ.succ = idx.succ :=
        Fin.ext (by dsimp; omega)
      rw [hA, hB]
      exact hpair
  · right
    right
    exact ⟨leafIdx, by simpa using hpair⟩

end WitnessBuilder

section SingleLeafPercolation

/-- Path labeling of the single left leaf and `spineLen + 1` spine vertices of
`DoubleBroomVertex 1 rightLeaves spineLen ⊕ Fin isolates`. -/
def singleLeafPathVert {rightLeaves spineLen isolates : ℕ}
    (idx : Fin (spineLen + 2)) :
    DoubleBroomVertex 1 rightLeaves spineLen ⊕ Fin isolates :=
  if hzero : idx.val = 0 then
    Sum.inl (.leftLeaf ⟨0, Nat.succ_pos _⟩)
  else
    Sum.inl (.spine ⟨idx.val - 1, by omega⟩)

lemma singleLeafPathVert_injective {rightLeaves spineLen isolates : ℕ} :
    Function.Injective (singleLeafPathVert (rightLeaves := rightLeaves)
      (spineLen := spineLen) (isolates := isolates)) := by
  intro a b heq
  unfold singleLeafPathVert at heq
  split_ifs at heq with ha hb hb
  · exact Fin.ext (ha.trans hb.symm)
  · cases heq
  · cases heq
  · have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj (Sum.inl.inj heq))
    dsimp at hv
    exact Fin.ext (by omega)

lemma singleLeafPathVert_ne_rightLeaf {rightLeaves spineLen isolates : ℕ}
    (idx : Fin (spineLen + 2)) (leafIdx : Fin rightLeaves) :
    singleLeafPathVert (isolates := isolates) idx ≠ Sum.inl (.rightLeaf leafIdx) := by
  unfold singleLeafPathVert
  split_ifs <;> intro h <;> cases h

lemma singleLeafPathVert_ne_isolate {rightLeaves spineLen isolates : ℕ}
    (idx : Fin (spineLen + 2)) (isoIdx : Fin isolates) :
    singleLeafPathVert (rightLeaves := rightLeaves) (spineLen := spineLen) idx ≠ Sum.inr isoIdx := by
  unfold singleLeafPathVert
  split_ifs <;> intro h <;> cases h

lemma singleLeafPathVert_end {rightLeaves spineLen isolates : ℕ} :
    singleLeafPathVert (rightLeaves := rightLeaves) (spineLen := spineLen) (isolates := isolates)
      ⟨spineLen + 1, Nat.lt_succ_self _⟩ = Sum.inl (.spine ⟨spineLen, Nat.lt_succ_self _⟩) := by
  unfold singleLeafPathVert
  simp

lemma singleLeaf_init_adj_path_succ {rightLeaves spineLen isolates : ℕ}
    (idx : Fin (spineLen + 1)) :
    (embedWithIsolates (doubleBroom 1 rightLeaves spineLen) isolates).Adj
      (singleLeafPathVert idx.castSucc) (singleLeafPathVert idx.succ) := by
  unfold singleLeafPathVert
  split_ifs with hA hB hB
  · simp at hB
  · rw [embedWithIsolates_adj_inl_inl]
    change (idx.succ.val - 1) = 0
    simp only [Fin.val_castSucc] at hA
    simp only [Fin.val_succ]
    omega
  · simp at hB
  · rw [embedWithIsolates_adj_inl_inl]
    left
    simp only [Fin.val_castSucc] at hA
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega

lemma singleLeaf_init_adj_end_rightLeaf {rightLeaves spineLen isolates : ℕ}
    (leafIdx : Fin rightLeaves) :
    (embedWithIsolates (doubleBroom 1 rightLeaves spineLen) isolates).Adj
      (singleLeafPathVert ⟨spineLen + 1, Nat.lt_succ_self _⟩) (Sum.inl (.rightLeaf leafIdx)) := by
  rw [singleLeafPathVert_end]
  rfl

/-- Fan graph: initial single-leaf broom plus all fan edges `pathVert 0 — pathVert j`. -/
def singleLeafFanGraph (rightLeaves spineLen isolates : ℕ) :
    SimpleGraph (DoubleBroomVertex 1 rightLeaves spineLen ⊕ Fin isolates) where
  Adj u v :=
    (embedWithIsolates (doubleBroom 1 rightLeaves spineLen) isolates).Adj u v ∨
    (u = singleLeafPathVert ⟨0, Nat.succ_pos _⟩ ∧
      ∃ j : Fin (spineLen + 2), 2 ≤ j.val ∧ v = singleLeafPathVert j) ∨
    (v = singleLeafPathVert ⟨0, Nat.succ_pos _⟩ ∧
      ∃ j : Fin (spineLen + 2), 2 ≤ j.val ∧ u = singleLeafPathVert j)
  symm := ⟨by
    intro u v h
    rcases h with hinit | hfwd | hrev
    · exact Or.inl hinit.symm
    · exact Or.inr (Or.inr hfwd)
    · exact Or.inr (Or.inl hrev)⟩
  loopless := ⟨by
    intro u h
    rcases h with hinit | ⟨hu, j, hj, hv⟩ | ⟨hu, j, hj, hv⟩
    · exact (embedWithIsolates (doubleBroom 1 rightLeaves spineLen) isolates).loopless.irrefl u hinit
    · have heq := singleLeafPathVert_injective (hu.symm.trans hv)
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
    · have heq := singleLeafPathVert_injective (hu.symm.trans hv)
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega⟩

/-- Path-clique graph: `singleLeafFanGraph` plus a complete clique on all `spineLen + 2` path vertices. -/
def singleLeafCliquePathGraph (rightLeaves spineLen isolates : ℕ) :
    SimpleGraph (DoubleBroomVertex 1 rightLeaves spineLen ⊕ Fin isolates) where
  Adj u v :=
    (singleLeafFanGraph rightLeaves spineLen isolates).Adj u v ∨
    (u ≠ v ∧ (∃ a : Fin (spineLen + 2), u = singleLeafPathVert a) ∧
      (∃ b : Fin (spineLen + 2), v = singleLeafPathVert b))
  symm := ⟨by
    intro u v h
    rcases h with hfan | ⟨hne, ha, hb⟩
    · exact Or.inl hfan.symm
    · exact Or.inr ⟨hne.symm, hb, ha⟩⟩
  loopless := ⟨by
    intro u h
    rcases h with hfan | ⟨hne, _, _⟩
    · exact (singleLeafFanGraph rightLeaves spineLen isolates).loopless.irrefl u hfan
    · exact hne rfl⟩

/-- Hub-star graph: `singleLeafCliquePathGraph` plus all edges joining the hub
`pathVert (spineLen + 1)` to every other vertex (including isolates). -/
def singleLeafHubGraph (rightLeaves spineLen isolates : ℕ) :
    SimpleGraph (DoubleBroomVertex 1 rightLeaves spineLen ⊕ Fin isolates) where
  Adj u v :=
    (singleLeafCliquePathGraph rightLeaves spineLen isolates).Adj u v ∨
    (u ≠ v ∧ (u = singleLeafPathVert ⟨spineLen + 1, Nat.lt_succ_self _⟩ ∨
      v = singleLeafPathVert ⟨spineLen + 1, Nat.lt_succ_self _⟩))
  symm := ⟨by
    intro u v h
    rcases h with hcl | ⟨hne, hor⟩
    · exact Or.inl hcl.symm
    · exact Or.inr ⟨hne.symm, hor.symm⟩⟩
  loopless := ⟨by
    intro u h
    rcases h with hcl | ⟨hne, _⟩
    · exact (singleLeafCliquePathGraph rightLeaves spineLen isolates).loopless.irrefl u hcl
    · exact hne rfl⟩

/-- Path-join graph: every path vertex is adjacent to every other vertex in the host graph. -/
def singleLeafJoinGraph (rightLeaves spineLen isolates : ℕ) :
    SimpleGraph (DoubleBroomVertex 1 rightLeaves spineLen ⊕ Fin isolates) where
  Adj u v :=
    u ≠ v ∧ ((∃ i : Fin (spineLen + 2), u = singleLeafPathVert i) ∨
      (∃ i : Fin (spineLen + 2), v = singleLeafPathVert i))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Helper involution on `Fin (spineLen + 2)` reversing the prefix `< bound`. -/
private def reversePrefix {spineLen : ℕ} (bound : ℕ) (hbound : bound ≤ spineLen + 2)
    (idx : Fin (spineLen + 2)) : Fin (spineLen + 2) :=
  if hlt : idx.val < bound then ⟨bound - 1 - idx.val, by omega⟩ else idx

private lemma reversePrefix_involutive {spineLen : ℕ} (bound : ℕ) (hbound : bound ≤ spineLen + 2) :
    Function.Involutive (reversePrefix (spineLen := spineLen) bound hbound) := by
  intro idx
  unfold reversePrefix
  by_cases hA : idx.val < bound
  · simp only [hA, ↓reduceDIte]
    have hB : bound - 1 - idx.val < bound := by omega
    simp only [hB, ↓reduceDIte]
    ext; dsimp; omega
  · simp only [hA, ↓reduceDIte]

/-- Helper involution on `Fin (spineLen + 2)` reversing `[0, lo)` and `[lo, hi)` separately. -/
private def reverseTwoBlocks {spineLen : ℕ} (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ spineLen + 2)
    (idx : Fin (spineLen + 2)) : Fin (spineLen + 2) :=
  if hA : idx.val < lo then ⟨lo - 1 - idx.val, by omega⟩
  else if hB : idx.val < hi then ⟨lo + hi - 1 - idx.val, by omega⟩
  else idx

private lemma reverseTwoBlocks_involutive {spineLen : ℕ} (lo hi : ℕ)
    (hlo : lo ≤ hi) (hhi : hi ≤ spineLen + 2) :
    Function.Involutive (reverseTwoBlocks (spineLen := spineLen) lo hi hlo hhi) := by
  intro idx
  unfold reverseTwoBlocks
  by_cases hA : idx.val < lo
  · simp only [hA, ↓reduceDIte]
    have hA' : lo - 1 - idx.val < lo := by omega
    simp only [hA', ↓reduceDIte]
    ext; dsimp; omega
  · simp only [hA, ↓reduceDIte]
    by_cases hB : idx.val < hi
    · simp only [hB, ↓reduceDIte]
      have hnotA' : ¬ (lo + hi - 1 - idx.val < lo) := by omega
      have hB' : lo + hi - 1 - idx.val < hi := by omega
      simp only [hnotA', hB', ↓reduceDIte]
      ext; dsimp; omega
    · simp only [hA, hB, ↓reduceDIte]

/-- Every single-leaf double broom `B(1, rightLeaves, spineLen)` with `rightLeaves ≥ 1`
and `spineLen ≥ 2` self-percolates with ANY number `isolates : ℕ` of isolated vertices. -/
theorem singleLeaf_embedWithIsolates_weaklySaturated {rightLeaves spineLen : ℕ}
    (hright : 1 ≤ rightLeaves) (hspine : 2 ≤ spineLen) (isolates : ℕ) :
    WeaklySaturated (doubleBroom 1 rightLeaves spineLen)
      (embedWithIsolates (doubleBroom 1 rightLeaves spineLen) isolates) := by
  let H := doubleBroom 1 rightLeaves spineLen
  let Ginit := embedWithIsolates H isolates
  let Gfan := singleLeafFanGraph rightLeaves spineLen isolates
  let Gcl := singleLeafCliquePathGraph rightLeaves spineLen isolates
  let Ghub := singleLeafHubGraph rightLeaves spineLen isolates
  let Gjoin := singleLeafJoinGraph rightLeaves spineLen isolates
  -- Add fan edges from the path start: Ginit -> Gfan
  have hFan : PercolatesTo H Ginit Gfan := by
    refine percolatesTo_of_forall_createsCopy (fun _ _ h => Or.inl h) ?_
    have hfanEdge : ∀ (j : Fin (spineLen + 2)), 2 ≤ j.val →
        CreatesCopy H Ginit (singleLeafPathVert ⟨0, Nat.succ_pos _⟩) (singleLeafPathVert j) := by
      intro j hj
      let perm := reversePrefix (spineLen := spineLen) j.val (by omega)
      refine createsCopy_singleLeaf (fun t => singleLeafPathVert (perm t))
        (fun leafIdx => Sum.inl (.rightLeaf leafIdx))
        (singleLeafPathVert_injective.comp
          (reversePrefix_involutive (spineLen := spineLen) j.val (by omega)).injective)
        (fun _ _ h => DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj h))
        (fun t leafIdx => singleLeafPathVert_ne_rightLeaf (perm t) leafIdx)
        ?_ ?_ ?_
      · intro t
        rw [addEdge_adj]
        by_cases hlt : t.val + 1 < j.val
        · left
          have hA : perm t.castSucc = ⟨j.val - 1 - t.val, by omega⟩ := by
            simp [perm, reversePrefix, Nat.lt_of_succ_lt hlt]
          have hB : perm t.succ = ⟨j.val - 1 - (t.val + 1), by omega⟩ := by
            simp [perm, reversePrefix, hlt]
          rw [hA, hB]
          have hstep := (singleLeaf_init_adj_path_succ (rightLeaves := rightLeaves)
            (spineLen := spineLen) (isolates := isolates) ⟨j.val - 2 - t.val, by omega⟩).symm
          have hEqA : (⟨j.val - 2 - t.val, by omega⟩ : Fin (spineLen + 1)).castSucc =
              ⟨j.val - 1 - (t.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          have hEqB : (⟨j.val - 2 - t.val, by omega⟩ : Fin (spineLen + 1)).succ =
              ⟨j.val - 1 - t.val, by omega⟩ := Fin.ext (by dsimp; omega)
          simpa [hEqA, hEqB] using hstep
        · by_cases heq : t.val + 1 = j.val
          · right
            have hA : perm t.castSucc = ⟨0, Nat.succ_pos _⟩ := by
              simp only [perm, reversePrefix, Fin.val_castSucc, show t.val < j.val by omega, ↓reduceDIte]
              ext; dsimp; omega
            have hB : perm t.succ = j := by
              simp only [perm, reversePrefix, Fin.val_succ, show ¬ t.val + 1 < j.val by omega, ↓reduceDIte]
              exact Fin.ext heq
            rw [hA, hB]
            refine ⟨rfl, fun h => ?_⟩
            have hv := congrArg Fin.val (singleLeafPathVert_injective h)
            dsimp at hv
            omega
          · left
            have hA : perm t.castSucc = t.castSucc := by
              simp [perm, reversePrefix, show ¬ t.val < j.val by omega]
            have hB : perm t.succ = t.succ := by
              simp [perm, reversePrefix, show ¬ t.val + 1 < j.val by omega]
            rw [hA, hB]
            exact singleLeaf_init_adj_path_succ t
      · intro leafIdx
        rw [addEdge_adj]
        left
        have hend : perm ⟨spineLen + 1, Nat.lt_succ_self _⟩ = ⟨spineLen + 1, Nat.lt_succ_self _⟩ := by
          simp [perm, reversePrefix, show ¬ spineLen + 1 < j.val by omega]
        rw [hend]
        exact singleLeaf_init_adj_end_rightLeaf leafIdx
      · left
        refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
        have hA : perm (⟨j.val - 1, by omega⟩ : Fin (spineLen + 1)).castSucc = ⟨0, Nat.succ_pos _⟩ := by
          simp only [perm, reversePrefix, Fin.val_castSucc, show j.val - 1 < j.val by omega, ↓reduceDIte]
          ext; dsimp; omega
        have hB : perm (⟨j.val - 1, by omega⟩ : Fin (spineLen + 1)).succ = j := by
          simp only [perm, reversePrefix, Fin.val_succ, show ¬ (j.val - 1) + 1 < j.val by omega, ↓reduceDIte]
          ext; dsimp; omega
        rw [hA, hB]
    intro x y hfan hnot
    rcases hfan with hinit | ⟨rfl, j, hj, rfl⟩ | ⟨rfl, j, hj, rfl⟩
    · exact (hnot hinit).elim
    · exact hfanEdge j hj
    · exact (hfanEdge j hj).symm
  -- Complete the clique on the path vertices: Gfan -> Gcl
  have hPathClique : PercolatesTo H Gfan Gcl := by
    refine percolatesTo_of_forall_createsCopy (fun _ _ h => Or.inl h) ?_
    have hchord : ∀ (a b : Fin (spineLen + 2)), 1 ≤ a.val → a.val + 2 ≤ b.val →
        CreatesCopy H Gfan (singleLeafPathVert a) (singleLeafPathVert b) := by
      intro a b ha hab
      let perm := reverseTwoBlocks (spineLen := spineLen) a.val b.val (by omega) (by omega)
      refine createsCopy_singleLeaf (fun t => singleLeafPathVert (perm t))
        (fun leafIdx => Sum.inl (.rightLeaf leafIdx))
        (singleLeafPathVert_injective.comp
          (reverseTwoBlocks_involutive (spineLen := spineLen) a.val b.val (by omega) (by omega)).injective)
        (fun _ _ h => DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj h))
        (fun t leafIdx => singleLeafPathVert_ne_rightLeaf (perm t) leafIdx)
        ?_ ?_ ?_
      · intro t
        rw [addEdge_adj]
        by_cases hltA : t.val + 1 < a.val
        · left; left
          have hA : perm t.castSucc = ⟨a.val - 1 - t.val, by omega⟩ := by
            simp [perm, reverseTwoBlocks, Nat.lt_of_succ_lt hltA]
          have hB : perm t.succ = ⟨a.val - 1 - (t.val + 1), by omega⟩ := by
            simp [perm, reverseTwoBlocks, hltA]
          rw [hA, hB]
          have hstep := (singleLeaf_init_adj_path_succ (rightLeaves := rightLeaves)
            (spineLen := spineLen) (isolates := isolates) ⟨a.val - 2 - t.val, by omega⟩).symm
          have hEqA : (⟨a.val - 2 - t.val, by omega⟩ : Fin (spineLen + 1)).castSucc =
              ⟨a.val - 1 - (t.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          have hEqB : (⟨a.val - 2 - t.val, by omega⟩ : Fin (spineLen + 1)).succ =
              ⟨a.val - 1 - t.val, by omega⟩ := Fin.ext (by dsimp; omega)
          simpa [hEqA, hEqB] using hstep
        · by_cases heqA : t.val + 1 = a.val
          · left; right; left
            have hA : perm t.castSucc = ⟨0, Nat.succ_pos _⟩ := by
              simp only [perm, reverseTwoBlocks, Fin.val_castSucc, show t.val < a.val by omega, ↓reduceDIte]
              ext; dsimp; omega
            have hB : perm t.succ = ⟨b.val - 1, by omega⟩ := by
              simp only [perm, reverseTwoBlocks, Fin.val_succ,
                show ¬ t.val + 1 < a.val by omega, show t.val + 1 < b.val by omega, ↓reduceDIte]
              ext; dsimp; omega
            rw [hA, hB]
            exact ⟨rfl, ⟨b.val - 1, by omega⟩, by dsimp; omega, rfl⟩
          · by_cases hltB : t.val + 1 < b.val
            · left; left
              have hA : perm t.castSucc = ⟨a.val + b.val - 1 - t.val, by omega⟩ := by
                simp [perm, reverseTwoBlocks, show ¬ t.val < a.val by omega, show t.val < b.val by omega]
              have hB : perm t.succ = ⟨a.val + b.val - 1 - (t.val + 1), by omega⟩ := by
                simp [perm, reverseTwoBlocks, show ¬ t.val + 1 < a.val by omega, hltB]
              rw [hA, hB]
              have hstep := (singleLeaf_init_adj_path_succ (rightLeaves := rightLeaves)
                (spineLen := spineLen) (isolates := isolates)
                ⟨a.val + b.val - 2 - t.val, by omega⟩).symm
              have hEqA : (⟨a.val + b.val - 2 - t.val, by omega⟩ : Fin (spineLen + 1)).castSucc =
                  ⟨a.val + b.val - 1 - (t.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
              have hEqB : (⟨a.val + b.val - 2 - t.val, by omega⟩ : Fin (spineLen + 1)).succ =
                  ⟨a.val + b.val - 1 - t.val, by omega⟩ := Fin.ext (by dsimp; omega)
              simpa [hEqA, hEqB] using hstep
            · by_cases heqB : t.val + 1 = b.val
              · right
                have hA : perm t.castSucc = a := by
                  simp only [perm, reverseTwoBlocks, Fin.val_castSucc,
                    show ¬ t.val < a.val by omega, show t.val < b.val by omega, ↓reduceDIte]
                  ext; dsimp; omega
                have hB : perm t.succ = b := by
                  simp only [perm, reverseTwoBlocks, Fin.val_succ,
                    show ¬ t.val + 1 < a.val by omega, show ¬ t.val + 1 < b.val by omega, ↓reduceDIte]
                  exact Fin.ext heqB
                rw [hA, hB]
                refine ⟨rfl, fun h => ?_⟩
                have hv := congrArg Fin.val (singleLeafPathVert_injective h)
                omega
              · left; left
                have hA : perm t.castSucc = t.castSucc := by
                  simp [perm, reverseTwoBlocks, show ¬ t.val < a.val by omega, show ¬ t.val < b.val by omega]
                have hB : perm t.succ = t.succ := by
                  simp [perm, reverseTwoBlocks, show ¬ t.val + 1 < a.val by omega, show ¬ t.val + 1 < b.val by omega]
                rw [hA, hB]
                exact singleLeaf_init_adj_path_succ t
      · intro leafIdx
        rw [addEdge_adj]
        left; left
        have hend : perm ⟨spineLen + 1, Nat.lt_succ_self _⟩ = ⟨spineLen + 1, Nat.lt_succ_self _⟩ := by
          simp [perm, reverseTwoBlocks, show ¬ spineLen + 1 < a.val by omega,
            show ¬ spineLen + 1 < b.val by omega]
        rw [hend]
        exact singleLeaf_init_adj_end_rightLeaf leafIdx
      · left
        refine ⟨⟨b.val - 1, by omega⟩, ?_⟩
        have hA : perm (⟨b.val - 1, by omega⟩ : Fin (spineLen + 1)).castSucc = a := by
          simp only [perm, reverseTwoBlocks, Fin.val_castSucc,
            show ¬ b.val - 1 < a.val by omega, show b.val - 1 < b.val by omega, ↓reduceDIte]
          ext; dsimp; omega
        have hB : perm (⟨b.val - 1, by omega⟩ : Fin (spineLen + 1)).succ = b := by
          simp only [perm, reverseTwoBlocks, Fin.val_succ,
            show ¬ (b.val - 1) + 1 < a.val by omega, show ¬ (b.val - 1) + 1 < b.val by omega, ↓reduceDIte]
          ext; dsimp; omega
        rw [hA, hB]
    intro x y hcl hnot
    rcases hcl with hfan | ⟨hne, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
    · exact (hnot hfan).elim
    · have hneVal : a.val ≠ b.val := fun h => hne (congrArg singleLeafPathVert (Fin.ext h))
      have hnotAdjInit : ¬ (a.val + 1 = b.val ∨ b.val + 1 = a.val) := by
        rintro (hlt | hgt)
        · apply hnot; left
          have h := singleLeaf_init_adj_path_succ (rightLeaves := rightLeaves)
            (spineLen := spineLen) (isolates := isolates) ⟨a.val, by omega⟩
          have hA : (⟨a.val, by omega⟩ : Fin (spineLen + 1)).castSucc = a := Fin.ext rfl
          have hB : (⟨a.val, by omega⟩ : Fin (spineLen + 1)).succ = b := Fin.ext (by simp [hlt])
          simpa [hA, hB] using h
        · apply hnot; left
          have h := (singleLeaf_init_adj_path_succ (rightLeaves := rightLeaves)
            (spineLen := spineLen) (isolates := isolates) ⟨b.val, by omega⟩).symm
          have hB : (⟨b.val, by omega⟩ : Fin (spineLen + 1)).castSucc = b := Fin.ext rfl
          have hA : (⟨b.val, by omega⟩ : Fin (spineLen + 1)).succ = a := Fin.ext (by simp [hgt])
          simpa [hA, hB] using h
      have haZero : a.val ≠ 0 := by
        intro hz
        apply hnot; right; left
        exact ⟨congrArg singleLeafPathVert (Fin.ext hz), b, by omega, rfl⟩
      have hbZero : b.val ≠ 0 := by
        intro hz
        apply hnot; right; right
        exact ⟨congrArg singleLeafPathVert (Fin.ext hz), a, by omega, rfl⟩
      by_cases hlt : a.val < b.val
      · exact hchord a b (by omega) (by omega)
      · exact (hchord b a (by omega) (by omega)).symm
  -- Make the hub adjacent to all remaining vertices: Gcl -> Ghub
  have hHubStar : PercolatesTo H Gcl Ghub := by
    refine percolatesTo_of_forall_createsCopy (fun _ _ h => Or.inl h) ?_
    have hhubIso : ∀ z : Fin isolates,
        CreatesCopy H Gcl (singleLeafPathVert ⟨spineLen + 1, Nat.lt_succ_self _⟩) (Sum.inr z) := by
      intro z
      refine createsCopy_singleLeaf singleLeafPathVert
        (fun leafIdx => if leafIdx.val = 0 then Sum.inr z else Sum.inl (.rightLeaf leafIdx))
        singleLeafPathVert_injective
        ?_ ?_ ?_ ?_ ?_
      · intro a b heq
        dsimp only at heq
        by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
          simp only [ha, hb, ↓reduceIte] at heq
        · exact Fin.ext (ha.trans hb.symm)
        · cases heq
        · cases heq
        · exact DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj heq)
      · intro t leafIdx
        split_ifs
        · exact singleLeafPathVert_ne_isolate t z
        · exact singleLeafPathVert_ne_rightLeaf t leafIdx
      · intro t
        rw [addEdge_adj]
        left; left; left
        exact singleLeaf_init_adj_path_succ t
      · intro leafIdx
        rw [addEdge_adj]
        split_ifs with hzero
        · right
          exact ⟨rfl, singleLeafPathVert_ne_isolate _ z⟩
        · left; left; left
          exact singleLeaf_init_adj_end_rightLeaf leafIdx
      · right
        refine ⟨⟨0, hright⟩, ?_⟩
        simp
    intro x y hhub hnot
    rcases hhub with hcl | ⟨hne, hhubEnd⟩
    · exact (hnot hcl).elim
    · rcases hhubEnd with rfl | rfl
      · cases y with
        | inr z => exact hhubIso z
        | inl w =>
          exfalso; apply hnot
          cases w with
          | rightLeaf leafIdx =>
            left; left
            exact singleLeaf_init_adj_end_rightLeaf leafIdx
          | leftLeaf leafIdx =>
            right
            refine ⟨hne, ⟨⟨spineLen + 1, Nat.lt_succ_self _⟩, rfl⟩, ⟨⟨0, Nat.succ_pos _⟩, ?_⟩⟩
            have hzero : leafIdx = ⟨0, Nat.succ_pos _⟩ := Subsingleton.elim _ _
            subst hzero
            simp [singleLeafPathVert]
          | spine idx =>
            right
            refine ⟨hne, ⟨⟨spineLen + 1, Nat.lt_succ_self _⟩, rfl⟩, ⟨⟨idx.val + 1, by omega⟩, ?_⟩⟩
            simp [singleLeafPathVert]
      · cases x with
        | inr z => exact (hhubIso z).symm
        | inl w =>
          exfalso; apply hnot
          cases w with
          | rightLeaf leafIdx =>
            left; left
            exact (singleLeaf_init_adj_end_rightLeaf leafIdx).symm
          | leftLeaf leafIdx =>
            right
            refine ⟨hne, ⟨⟨0, Nat.succ_pos _⟩, ?_⟩, ⟨⟨spineLen + 1, Nat.lt_succ_self _⟩, rfl⟩⟩
            have hzero : leafIdx = ⟨0, Nat.succ_pos _⟩ := Subsingleton.elim _ _
            subst hzero
            simp [singleLeafPathVert]
          | spine idx =>
            right
            refine ⟨hne, ⟨⟨idx.val + 1, by omega⟩, ?_⟩, ⟨⟨spineLen + 1, Nat.lt_succ_self _⟩, rfl⟩⟩
            simp [singleLeafPathVert]
  -- Join every path vertex to all outside vertices: Ghub -> Gjoin
  have hHubLeJoin : Ghub ≤ Gjoin := by
    intro u v huv
    refine ⟨Ghub.ne_of_adj huv, ?_⟩
    rcases huv with ((hinit | ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩) | ⟨_, ha, _⟩) | ⟨_, hor⟩
    · cases u with
      | inr _ => exact (embedWithIsolates_adj_inr_left hinit).elim
      | inl a =>
        cases v with
        | inr _ => exact (embedWithIsolates_adj_inr_right hinit).elim
        | inl b =>
          cases a with
          | spine idx =>
            left
            exact ⟨⟨idx.val + 1, by omega⟩, by simp [singleLeafPathVert]⟩
          | leftLeaf leafIdx =>
            left
            have hzero : leafIdx = ⟨0, Nat.succ_pos _⟩ := Subsingleton.elim _ _
            subst hzero
            exact ⟨⟨0, Nat.succ_pos _⟩, by simp [singleLeafPathVert]⟩
          | rightLeaf _ =>
            cases b with
            | spine idx =>
              right
              exact ⟨⟨idx.val + 1, by omega⟩, by simp [singleLeafPathVert]⟩
            | leftLeaf _ => exact hinit.elim
            | rightLeaf _ => exact hinit.elim
    · exact Or.inl ⟨⟨0, Nat.succ_pos _⟩, rfl⟩
    · exact Or.inr ⟨⟨0, Nat.succ_pos _⟩, rfl⟩
    · exact Or.inl ha
    · rcases hor with rfl | rfl
      · exact Or.inl ⟨⟨spineLen + 1, Nat.lt_succ_self _⟩, rfl⟩
      · exact Or.inr ⟨⟨spineLen + 1, Nat.lt_succ_self _⟩, rfl⟩
  have hPathJoin : PercolatesTo H Ghub Gjoin := by
    refine percolatesTo_of_forall_createsCopy hHubLeJoin ?_
    have hjoinPair : ∀ (i : Fin (spineLen + 1)) (y : DoubleBroomVertex 1 rightLeaves spineLen ⊕ Fin isolates),
        (∀ t : Fin (spineLen + 2), y ≠ singleLeafPathVert t) →
        CreatesCopy H Ghub (singleLeafPathVert i.castSucc) y := by
      intro i y hyNotPath
      let spare : Fin (spineLen + 1) := i.succAbove ⟨spineLen - 1, by omega⟩
      have hspareNe : spare ≠ i := Fin.succAbove_ne i _
      let backbone : Fin (spineLen + 2) → DoubleBroomVertex 1 rightLeaves spineLen ⊕ Fin isolates :=
        fun t =>
          if htZero : t.val = 0 then y
          else if htNext : t.val = 1 then singleLeafPathVert i.castSucc
          else if htEnd : t.val = spineLen + 1 then singleLeafPathVert ⟨spineLen + 1, Nat.lt_succ_self _⟩
          else singleLeafPathVert (i.succAbove ⟨t.val - 2, by omega⟩).castSucc
      have hBackInj : Function.Injective backbone := by
        intro a b heq
        unfold backbone at heq
        split_ifs at heq with haZ hbZ hbO hbE haO hbZ' hbO' hbE' haE hbZ'' hbO'' hbE''
        · exact Fin.ext (haZ.trans hbZ.symm)
        · exact (hyNotPath _ heq).elim
        · exact (hyNotPath _ heq).elim
        · exact (hyNotPath _ heq).elim
        · exact (hyNotPath _ heq.symm).elim
        · exact Fin.ext (haO.trans hbO'.symm)
        · have hv := congrArg Fin.val (singleLeafPathVert_injective heq)
          dsimp at hv; omega
        · have hsucc := Fin.castSucc_injective _ (singleLeafPathVert_injective heq)
          exact (Fin.succAbove_ne i _ hsucc.symm).elim
        · exact (hyNotPath _ heq.symm).elim
        · have hv := congrArg Fin.val (singleLeafPathVert_injective heq)
          dsimp at hv; omega
        · exact Fin.ext (haE.trans hbE''.symm)
        · have hv := congrArg Fin.val (singleLeafPathVert_injective heq)
          have hlt := (i.succAbove ⟨b.val - 2, by omega⟩).isLt
          dsimp at hv; omega
        · exact (hyNotPath _ heq.symm).elim
        · have hsucc := Fin.castSucc_injective _ (singleLeafPathVert_injective heq)
          exact (Fin.succAbove_ne i _ hsucc).elim
        · have hv := congrArg Fin.val (singleLeafPathVert_injective heq)
          have hlt := (i.succAbove ⟨a.val - 2, by omega⟩).isLt
          dsimp at hv; omega
        · have hsucc := Fin.castSucc_injective _ (singleLeafPathVert_injective heq)
          have hfin := Fin.succAbove_right_injective hsucc
          have hv := congrArg Fin.val hfin
          dsimp at hv
          exact Fin.ext (by omega)
      let leaves : Fin rightLeaves → DoubleBroomVertex 1 rightLeaves spineLen ⊕ Fin isolates :=
        fun leafIdx =>
          if Sum.inl (.rightLeaf leafIdx) = y then singleLeafPathVert spare.castSucc
          else Sum.inl (.rightLeaf leafIdx)
      have hLeafInj : Function.Injective leaves := by
        intro a b heq
        unfold leaves at heq
        split_ifs at heq with ha hb hb
        · exact DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj (ha.trans hb.symm))
        · exact (singleLeafPathVert_ne_rightLeaf _ _ heq).elim
        · exact (singleLeafPathVert_ne_rightLeaf _ _ heq.symm).elim
        · exact DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj heq)
      have hDisj : ∀ t leafIdx, backbone t ≠ leaves leafIdx := by
        intro t leafIdx heq
        unfold backbone leaves at heq
        split_ifs at heq with htZ hly htO hlyO htE hlyE hlyM
        · exact hyNotPath _ heq
        · exact hly heq.symm
        · have hsucc := Fin.castSucc_injective _ (singleLeafPathVert_injective heq)
          exact hspareNe hsucc.symm
        · exact singleLeafPathVert_ne_rightLeaf _ _ heq
        · have hv := congrArg Fin.val (singleLeafPathVert_injective heq)
          have hlt := spare.isLt
          dsimp at hv; omega
        · exact singleLeafPathVert_ne_rightLeaf _ _ heq
        · have hsucc := Fin.castSucc_injective _ (singleLeafPathVert_injective heq)
          have hfin := Fin.succAbove_right_injective hsucc
          have hv := congrArg Fin.val hfin
          dsimp at hv; omega
        · exact singleLeafPathVert_ne_rightLeaf _ _ heq
      have hBackIsPath : ∀ t : Fin (spineLen + 2), 1 ≤ t.val →
          ∃ pIdx : Fin (spineLen + 2), backbone t = singleLeafPathVert pIdx := by
        intro t ht
        unfold backbone
        split_ifs with hZ hO hE
        · omega
        · exact ⟨i.castSucc, rfl⟩
        · exact ⟨⟨spineLen + 1, Nat.lt_succ_self _⟩, rfl⟩
        · exact ⟨(i.succAbove ⟨t.val - 2, by omega⟩).castSucc, rfl⟩
      refine createsCopy_singleLeaf backbone leaves hBackInj hLeafInj hDisj ?_ ?_ ?_
      · intro t
        rw [addEdge_adj]
        by_cases hzero : t.val = 0
        · right
          have hA : backbone t.castSucc = y := by
            unfold backbone
            simp only [Fin.val_castSucc, hzero, ↓reduceDIte]
          have hB : backbone t.succ = singleLeafPathVert i.castSucc := by
            unfold backbone
            simp only [Fin.val_succ, hzero, zero_add, Nat.one_ne_zero, ↓reduceDIte]
          rw [hA, hB]
          exact ⟨Sym2.eq_swap, fun h => hyNotPath i.castSucc h⟩
        · left; left; right
          have hne : backbone t.castSucc ≠ backbone t.succ := fun h => by
            have := hBackInj h
            have hv := congrArg Fin.val this
            simp at hv
          exact ⟨hne, hBackIsPath t.castSucc (by simp only [Fin.val_castSucc]; omega),
            hBackIsPath t.succ (by simp only [Fin.val_succ]; omega)⟩
      · intro leafIdx
        rw [addEdge_adj]
        left; right
        have hend : backbone ⟨spineLen + 1, Nat.lt_succ_self _⟩ =
            singleLeafPathVert ⟨spineLen + 1, Nat.lt_succ_self _⟩ := by
          unfold backbone
          simp only [show spineLen + 1 ≠ 0 by omega, show spineLen + 1 ≠ 1 by omega, ↓reduceDIte]
        rw [hend]
        refine ⟨?_, Or.inl rfl⟩
        exact fun h => hDisj ⟨spineLen + 1, Nat.lt_succ_self _⟩ leafIdx (hend.symm ▸ h)
      · left
        refine ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
        simp [backbone, Sym2.eq_swap]
    intro x y hjoin hnot
    rcases hjoin with ⟨hne, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩
    · by_cases hy : ∃ t : Fin (spineLen + 2), y = singleLeafPathVert t
      · exfalso; apply hnot; left; right
        exact ⟨hne, ⟨i, rfl⟩, hy⟩
      · push Not at hy
        by_cases hiEnd : i.val = spineLen + 1
        · exfalso; apply hnot; right
          exact ⟨hne, Or.inl (congrArg singleLeafPathVert (Fin.ext hiEnd))⟩
        · have hlt : i.val < spineLen + 1 := by omega
          have hiEq : (⟨i.val, hlt⟩ : Fin (spineLen + 1)).castSucc = i := Fin.ext rfl
          rw [← hiEq]
          exact hjoinPair ⟨i.val, hlt⟩ y hy
    · by_cases hx : ∃ t : Fin (spineLen + 2), x = singleLeafPathVert t
      · exfalso; apply hnot; left; right
        exact ⟨hne, hx, ⟨i, rfl⟩⟩
      · push Not at hx
        by_cases hiEnd : i.val = spineLen + 1
        · exfalso; apply hnot; right
          exact ⟨hne, Or.inr (congrArg singleLeafPathVert (Fin.ext hiEnd))⟩
        · have hlt : i.val < spineLen + 1 := by omega
          have hiEq : (⟨i.val, hlt⟩ : Fin (spineLen + 1)).castSucc = i := Fin.ext rfl
          rw [← hiEq]
          exact (hjoinPair ⟨i.val, hlt⟩ x hx).symm
  -- Complete remaining edges outside the path: Gjoin -> ⊤
  have hCompleteClique : PercolatesTo H Gjoin ⊤ := by
    refine percolatesTo_of_forall_createsCopy (fun _ _ h => h.1) ?_
    intro x y hxy hnot
    have hxNotPath : ∀ t : Fin (spineLen + 2), x ≠ singleLeafPathVert t := by
      intro t ht
      exact hnot ⟨hxy, Or.inl ⟨t, ht⟩⟩
    have hyNotPath : ∀ t : Fin (spineLen + 2), y ≠ singleLeafPathVert t := by
      intro t ht
      exact hnot ⟨hxy, Or.inr ⟨t, ht⟩⟩
    let backbone : Fin (spineLen + 2) → DoubleBroomVertex 1 rightLeaves spineLen ⊕ Fin isolates :=
      fun t =>
        if htZero : t.val = 0 then x
        else if htNext : t.val = 1 then y
        else if htEnd : t.val = spineLen + 1 then singleLeafPathVert ⟨spineLen + 1, Nat.lt_succ_self _⟩
        else singleLeafPathVert ⟨t.val - 2, by omega⟩
    have hBackInj : Function.Injective backbone := by
      intro a b heq
      unfold backbone at heq
      split_ifs at heq with haZ hbZ hbO hbE haO hbZ' hbO' hbE' haE hbZ'' hbO'' hbE''
      · exact Fin.ext (haZ.trans hbZ.symm)
      · exact (hxy heq).elim
      · exact (hxNotPath _ heq).elim
      · exact (hxNotPath _ heq).elim
      · exact (hxy heq.symm).elim
      · exact Fin.ext (haO.trans hbO'.symm)
      · exact (hyNotPath _ heq).elim
      · exact (hyNotPath _ heq).elim
      · exact (hxNotPath _ heq.symm).elim
      · exact (hyNotPath _ heq.symm).elim
      · exact Fin.ext (haE.trans hbE''.symm)
      · have hv := congrArg Fin.val (singleLeafPathVert_injective heq)
        dsimp at hv; omega
      · exact (hxNotPath _ heq.symm).elim
      · exact (hyNotPath _ heq.symm).elim
      · have hv := congrArg Fin.val (singleLeafPathVert_injective heq)
        dsimp at hv; omega
      · have hv := congrArg Fin.val (singleLeafPathVert_injective heq)
        dsimp at hv; exact Fin.ext (by omega)
    let leaves : Fin rightLeaves → DoubleBroomVertex 1 rightLeaves spineLen ⊕ Fin isolates :=
      fun leafIdx =>
        if Sum.inl (.rightLeaf leafIdx) = x then singleLeafPathVert ⟨spineLen - 1, by omega⟩
        else if Sum.inl (.rightLeaf leafIdx) = y then singleLeafPathVert ⟨spineLen, by omega⟩
        else Sum.inl (.rightLeaf leafIdx)
    have hLeafInj : Function.Injective leaves := by
      intro a b heq
      unfold leaves at heq
      split_ifs at heq with haX hbX hbY haY hbX' hbY'
      · exact DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj (haX.trans hbX.symm))
      · have hv := congrArg Fin.val (singleLeafPathVert_injective heq)
        dsimp at hv; omega
      · exact (singleLeafPathVert_ne_rightLeaf _ _ heq).elim
      · have hv := congrArg Fin.val (singleLeafPathVert_injective heq)
        dsimp at hv; omega
      · exact DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj (haY.trans hbY'.symm))
      · exact (singleLeafPathVert_ne_rightLeaf _ _ heq).elim
      · exact (singleLeafPathVert_ne_rightLeaf _ _ heq.symm).elim
      · exact (singleLeafPathVert_ne_rightLeaf _ _ heq.symm).elim
      · exact DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj heq)
    have hDisj : ∀ t leafIdx, backbone t ≠ leaves leafIdx := by
      intro t leafIdx heq
      unfold backbone leaves at heq
      split_ifs at heq with htZ hX hY htO hXO hYO htE hXE hYE hXM hYM
      · exact hxNotPath _ heq
      · exact hxNotPath _ heq
      · exact hX heq.symm
      · exact hyNotPath _ heq
      · exact hyNotPath _ heq
      · exact hYO heq.symm
      · have hv := congrArg Fin.val (singleLeafPathVert_injective heq)
        dsimp at hv; omega
      · have hv := congrArg Fin.val (singleLeafPathVert_injective heq)
        dsimp at hv; omega
      · exact singleLeafPathVert_ne_rightLeaf _ _ heq
      · have hv := congrArg Fin.val (singleLeafPathVert_injective heq)
        dsimp at hv; omega
      · have hv := congrArg Fin.val (singleLeafPathVert_injective heq)
        dsimp at hv; omega
      · exact singleLeafPathVert_ne_rightLeaf _ _ heq
    refine createsCopy_singleLeaf backbone leaves hBackInj hLeafInj hDisj ?_ ?_ ?_
    · intro t
      rw [addEdge_adj]
      by_cases hzero : t.val = 0
      · right
        have hA : backbone t.castSucc = x := by
          unfold backbone
          simp only [Fin.val_castSucc, hzero, ↓reduceDIte]
        have hB : backbone t.succ = y := by
          unfold backbone
          simp only [Fin.val_succ, hzero, zero_add, Nat.one_ne_zero, ↓reduceDIte]
        rw [hA, hB]
        exact ⟨rfl, hxy⟩
      · left
        have hne : backbone t.castSucc ≠ backbone t.succ := fun h => by
          have hv := congrArg Fin.val (hBackInj h)
          simp at hv
        refine ⟨hne, Or.inr ?_⟩
        unfold backbone
        split_ifs with hZ hO hE
        · simp at hZ
        · simp only [Fin.val_succ] at hO; omega
        · exact ⟨⟨spineLen + 1, Nat.lt_succ_self _⟩, rfl⟩
        · exact ⟨⟨(t.succ).val - 2, by omega⟩, rfl⟩
    · intro leafIdx
      rw [addEdge_adj]
      left
      have hend : backbone ⟨spineLen + 1, Nat.lt_succ_self _⟩ =
          singleLeafPathVert ⟨spineLen + 1, Nat.lt_succ_self _⟩ := by
        unfold backbone
        simp only [show spineLen + 1 ≠ 0 by omega, show spineLen + 1 ≠ 1 by omega, ↓reduceDIte]
      rw [hend]
      refine ⟨fun h => hDisj ⟨spineLen + 1, Nat.lt_succ_self _⟩ leafIdx (hend.symm ▸ h),
        Or.inl ⟨⟨spineLen + 1, Nat.lt_succ_self _⟩, rfl⟩⟩
    · left
      refine ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
      simp [backbone]
  exact (((hFan.trans hPathClique).trans hHubStar).trans hPathJoin).trans hCompleteClique
    |>.weaklySaturated

/-- Every single-leaf double broom `B(1, rightLeaves, spineLen)` with `rightLeaves ≥ 1` and
`spineLen ≥ 2` is **totally minimum weakly saturated**. -/
theorem singleLeaf_isTotallyMinimumWeaklySaturated {rightLeaves spineLen : ℕ}
    (hright : 1 ≤ rightLeaves) (hspine : 2 ≤ spineLen) :
    IsTotallyMinimumWeaklySaturated (doubleBroom 1 rightLeaves spineLen) := by
  rw [isTotallyMinimumWeaklySaturated_iff_forall_embedWithIsolates (doubleBroom_has_edge (by omega))]
  intro isolates
  exact singleLeaf_embedWithIsolates_weaklySaturated hright hspine isolates

end SingleLeafPercolation

section OddBackbonePercolation

/-- Map the odd cycle `ZMod (2 * halfSpine + 3)` into the spine together with the base isolate
`Sum.inr ⟨0, hisolates⟩`. -/
def oddCycleVert {leftLeaves rightLeaves halfSpine isolates : ℕ} (hisolates : 1 ≤ isolates)
    (pos : ZMod (2 * halfSpine + 3)) :
    DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine + 1) ⊕ Fin isolates :=
  if hlt : pos.val < 2 * halfSpine + 2 then
    Sum.inl (.spine ⟨pos.val, hlt⟩)
  else
    Sum.inr ⟨0, hisolates⟩

lemma oddCycleVert_injective {leftLeaves rightLeaves halfSpine isolates : ℕ}
    (hisolates : 1 ≤ isolates) :
    Function.Injective (oddCycleVert (leftLeaves := leftLeaves) (rightLeaves := rightLeaves)
      (halfSpine := halfSpine) hisolates) := by
  intro a b heq
  unfold oddCycleVert at heq
  by_cases ha : a.val < 2 * halfSpine + 2
  · by_cases hb : b.val < 2 * halfSpine + 2
    · simp only [ha, hb, ↓reduceDIte] at heq
      have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj (Sum.inl.inj heq))
      exact ZMod.val_injective (2 * halfSpine + 3) hv
    · simp only [ha, hb, ↓reduceDIte] at heq
      cases heq
  · by_cases hb : b.val < 2 * halfSpine + 2
    · simp only [ha, hb, ↓reduceDIte] at heq
      cases heq
    · have haLt := a.val_lt
      have hbLt := b.val_lt
      exact ZMod.val_injective (2 * halfSpine + 3) (by omega)

lemma oddCycleVert_ne_leftLeaf {leftLeaves rightLeaves halfSpine isolates : ℕ}
    (hisolates : 1 ≤ isolates) (pos : ZMod (2 * halfSpine + 3)) (leafIdx : Fin leftLeaves) :
    oddCycleVert (rightLeaves := rightLeaves) hisolates pos ≠ Sum.inl (.leftLeaf leafIdx) := by
  unfold oddCycleVert
  split_ifs <;> intro h <;> cases h

lemma oddCycleVert_ne_rightLeaf {leftLeaves rightLeaves halfSpine isolates : ℕ}
    (hisolates : 1 ≤ isolates) (pos : ZMod (2 * halfSpine + 3)) (leafIdx : Fin rightLeaves) :
    oddCycleVert (leftLeaves := leftLeaves) hisolates pos ≠ Sum.inl (.rightLeaf leafIdx) := by
  unfold oddCycleVert
  split_ifs <;> intro h <;> cases h

lemma oddCycleVert_zero {leftLeaves rightLeaves halfSpine isolates : ℕ}
    (hisolates : 1 ≤ isolates) :
    oddCycleVert (leftLeaves := leftLeaves) (rightLeaves := rightLeaves)
      (halfSpine := halfSpine) hisolates 0 = Sum.inl (.spine ⟨0, Nat.succ_pos _⟩) := by
  unfold oddCycleVert
  simp

lemma oddCycleVert_spineEnd {leftLeaves rightLeaves halfSpine isolates : ℕ}
    (hisolates : 1 ≤ isolates) :
    oddCycleVert (leftLeaves := leftLeaves) (rightLeaves := rightLeaves)
      (halfSpine := halfSpine) hisolates ((2 * halfSpine + 1 : ℕ) : ZMod (2 * halfSpine + 3)) =
      Sum.inl (.spine ⟨2 * halfSpine + 1, Nat.lt_succ_self _⟩) := by
  have hval : ((2 * halfSpine + 1 : ℕ) : ZMod (2 * halfSpine + 3)).val = 2 * halfSpine + 1 :=
    ZMod.val_natCast_of_lt (by omega)
  unfold oddCycleVert
  rw [dite_eq_left (by omega)]
  congr 2
  exact Fin.ext hval

lemma oddCycleVert_baseIsolate {leftLeaves rightLeaves halfSpine isolates : ℕ}
    (hisolates : 1 ≤ isolates) :
    oddCycleVert (leftLeaves := leftLeaves) (rightLeaves := rightLeaves)
      (halfSpine := halfSpine) hisolates ((2 * halfSpine + 2 : ℕ) : ZMod (2 * halfSpine + 3)) =
      Sum.inr ⟨0, hisolates⟩ := by
  have hval : ((2 * halfSpine + 2 : ℕ) : ZMod (2 * halfSpine + 3)).val = 2 * halfSpine + 2 :=
    ZMod.val_natCast_of_lt (by omega)
  unfold oddCycleVert
  rw [dite_eq_right (by omega)]

lemma zmod_neg_two_eq {halfSpine : ℕ} :
    (-2 : ZMod (2 * halfSpine + 3)) = ((2 * halfSpine + 1 : ℕ) : ZMod (2 * halfSpine + 3)) := by
  have hzero : ((2 * halfSpine + 3 : ℕ) : ZMod (2 * halfSpine + 3)) = 0 :=
    ZMod.natCast_self (2 * halfSpine + 3)
  have hsplit : ((2 * halfSpine + 3 : ℕ) : ZMod (2 * halfSpine + 3)) =
      ((2 * halfSpine + 1 : ℕ) : ZMod (2 * halfSpine + 3)) + 2 := by
    push_cast
    ring
  rw [hsplit] at hzero
  exact eq_sub_of_add_eq' (by simpa [add_comm] using hzero) |>.trans (by ring) |> Eq.symm

lemma zmod_neg_one_eq {halfSpine : ℕ} :
    (-1 : ZMod (2 * halfSpine + 3)) = ((2 * halfSpine + 2 : ℕ) : ZMod (2 * halfSpine + 3)) := by
  have hzero : ((2 * halfSpine + 3 : ℕ) : ZMod (2 * halfSpine + 3)) = 0 :=
    ZMod.natCast_self (2 * halfSpine + 3)
  have hsplit : ((2 * halfSpine + 3 : ℕ) : ZMod (2 * halfSpine + 3)) =
      ((2 * halfSpine + 2 : ℕ) : ZMod (2 * halfSpine + 3)) + 1 := by
    push_cast
    ring
  rw [hsplit] at hzero
  exact eq_sub_of_add_eq' (by simpa [add_comm] using hzero) |>.trans (by ring) |> Eq.symm

/-- Vertices belonging to the odd cycle `C = {spine 0, ..., spine (2k+1), zBase}`. -/
def inOddCycle {leftLeaves rightLeaves halfSpine isolates : ℕ} (hisolates : 1 ≤ isolates)
    (v : DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine + 1) ⊕ Fin isolates) : Prop :=
  ∃ pos : ZMod (2 * halfSpine + 3), v = oddCycleVert hisolates pos

/-- Odd-backbone broom with isolates attached to both spine endpoints `spine 0` and `spine (2k+1)`. -/
def oddIsolatesAttachedGraph (leftLeaves rightLeaves halfSpine isolates : ℕ) :
    SimpleGraph (DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine + 1) ⊕ Fin isolates) where
  Adj u v :=
    (embedWithIsolates (doubleBroom leftLeaves rightLeaves (2 * halfSpine + 1)) isolates).Adj u v ∨
    ((u = Sum.inl (.spine ⟨0, Nat.succ_pos _⟩) ∨
      u = Sum.inl (.spine ⟨2 * halfSpine + 1, Nat.lt_succ_self _⟩)) ∧ ∃ z : Fin isolates, v = Sum.inr z) ∨
    ((v = Sum.inl (.spine ⟨0, Nat.succ_pos _⟩) ∨
      v = Sum.inl (.spine ⟨2 * halfSpine + 1, Nat.lt_succ_self _⟩)) ∧ ∃ z : Fin isolates, u = Sum.inr z)
  symm := ⟨by
    intro u v h
    rcases h with hinit | hfwd | hrev
    · exact Or.inl hinit.symm
    · exact Or.inr (Or.inr hfwd)
    · exact Or.inr (Or.inl hrev)⟩
  loopless := ⟨by
    intro u h
    rcases h with hinit | ⟨hspine, z, hz⟩ | ⟨hspine, z, hz⟩
    · exact (embedWithIsolates (doubleBroom leftLeaves rightLeaves (2 * halfSpine + 1)) isolates).loopless.irrefl u hinit
    · rcases hspine with hA | hB
      · rw [hz] at hA; cases hA
      · rw [hz] at hB; cases hB
    · rcases hspine with hA | hB
      · rw [hz] at hA; cases hA
      · rw [hz] at hB; cases hB⟩

/-- `oddIsolatesAttachedGraph` plus cross edges from `spine 0` to all right leaves and from
`spine (2k+1)` to all left leaves. -/
def oddCrossJoinedGraph (leftLeaves rightLeaves halfSpine isolates : ℕ) :
    SimpleGraph (DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine + 1) ⊕ Fin isolates) where
  Adj u v :=
    (oddIsolatesAttachedGraph leftLeaves rightLeaves halfSpine isolates).Adj u v ∨
    (u = Sum.inl (.spine ⟨0, Nat.succ_pos _⟩) ∧ ∃ leafIdx : Fin rightLeaves, v = Sum.inl (.rightLeaf leafIdx)) ∨
    (v = Sum.inl (.spine ⟨0, Nat.succ_pos _⟩) ∧ ∃ leafIdx : Fin rightLeaves, u = Sum.inl (.rightLeaf leafIdx)) ∨
    (u = Sum.inl (.spine ⟨2 * halfSpine + 1, Nat.lt_succ_self _⟩) ∧
      ∃ leafIdx : Fin leftLeaves, v = Sum.inl (.leftLeaf leafIdx)) ∨
    (v = Sum.inl (.spine ⟨2 * halfSpine + 1, Nat.lt_succ_self _⟩) ∧
      ∃ leafIdx : Fin leftLeaves, u = Sum.inl (.leftLeaf leafIdx))
  symm := ⟨by
    intro u v h
    rcases h with hA | hB | hC | hD | hE
    · exact Or.inl hA.symm
    · exact Or.inr (Or.inr (Or.inl hB))
    · exact Or.inr (Or.inl hC)
    · exact Or.inr (Or.inr (Or.inr (Or.inr hD)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hE)))⟩
  loopless := ⟨by
    intro u h
    rcases h with hA | ⟨hL, _, hR⟩ | ⟨hL, _, hR⟩ | ⟨hL, _, hR⟩ | ⟨hL, _, hR⟩
    · exact (oddIsolatesAttachedGraph leftLeaves rightLeaves halfSpine isolates).loopless.irrefl u hA
    · rw [hL] at hR; cases hR
    · rw [hL] at hR; cases hR
    · rw [hL] at hR; cases hR
    · rw [hL] at hR; cases hR⟩

/-- Intermediate graph after `rotCount` `+2`-rotations around the odd cycle. -/
def oddRotGraph {leftLeaves rightLeaves halfSpine isolates : ℕ} (hisolates : 1 ≤ isolates)
    (rotCount : ℕ) :
    SimpleGraph (DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine + 1) ⊕ Fin isolates) where
  Adj u v :=
    (oddCrossJoinedGraph leftLeaves rightLeaves halfSpine isolates).Adj u v ∨
    ((∃ rotIdx : ℕ, rotIdx ≤ rotCount ∧
      u = oddCycleVert hisolates ((2 * rotIdx : ℕ) : ZMod (2 * halfSpine + 3))) ∧
      ¬ inOddCycle hisolates v) ∨
    ((∃ rotIdx : ℕ, rotIdx ≤ rotCount ∧
      v = oddCycleVert hisolates ((2 * rotIdx : ℕ) : ZMod (2 * halfSpine + 3))) ∧
      ¬ inOddCycle hisolates u)
  symm := ⟨by
    intro u v h
    rcases h with hA | hB | hC
    · exact Or.inl hA.symm
    · exact Or.inr (Or.inr hB)
    · exact Or.inr (Or.inl hC)⟩
  loopless := ⟨by
    intro u h
    rcases h with hA | ⟨⟨rotIdx, _, hu⟩, hnot⟩ | ⟨⟨rotIdx, _, hu⟩, hnot⟩
    · exact (oddCrossJoinedGraph leftLeaves rightLeaves halfSpine isolates).loopless.irrefl u hA
    · exact hnot ⟨_, hu⟩
    · exact hnot ⟨_, hu⟩⟩

/-- Odd-cycle join graph: every vertex of the odd cycle `C` is adjacent to every other vertex in
the host graph. -/
def oddCycleCliqueGraph {leftLeaves rightLeaves halfSpine isolates : ℕ} (hisolates : 1 ≤ isolates) :
    SimpleGraph (DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine + 1) ⊕ Fin isolates) where
  Adj u v := u ≠ v ∧ (inOddCycle hisolates u ∨ inOddCycle hisolates v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma oddIsolatesAttached_adj_cycle_succ {leftLeaves rightLeaves halfSpine isolates : ℕ}
    (hisolates : 1 ≤ isolates) (pos : ZMod (2 * halfSpine + 3)) :
    (oddIsolatesAttachedGraph leftLeaves rightLeaves halfSpine isolates).Adj
      (oddCycleVert hisolates pos) (oddCycleVert hisolates (pos + 1)) := by
  have hltMod := pos.val_lt
  by_cases hltSpine : pos.val < 2 * halfSpine + 1
  · left
    have hvalNext : (pos + 1).val = pos.val + 1 := by
      have hcast : ((pos.val + 1 : ℕ) : ZMod (2 * halfSpine + 3)) = pos + 1 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [← hcast]
      exact ZMod.val_natCast_of_lt (by omega)
    unfold oddCycleVert
    simp only [show pos.val < 2 * halfSpine + 2 by omega, hvalNext,
      show pos.val + 1 < 2 * halfSpine + 2 by omega, ↓reduceDIte]
    exact Or.inl rfl
  · by_cases hEnd : pos.val = 2 * halfSpine + 1
    · right; left
      have hpos : pos = ((2 * halfSpine + 1 : ℕ) : ZMod (2 * halfSpine + 3)) := by
        apply ZMod.val_injective
        rw [hEnd, ZMod.val_natCast_of_lt (by omega)]
      have hnext : pos + 1 = ((2 * halfSpine + 2 : ℕ) : ZMod (2 * halfSpine + 3)) := by
        rw [hpos]; push_cast; ring
      rw [hnext, hpos, oddCycleVert_spineEnd, oddCycleVert_baseIsolate]
      exact ⟨Or.inr rfl, ⟨0, hisolates⟩, rfl⟩
    · right; right
      have hBase : pos.val = 2 * halfSpine + 2 := by omega
      have hpos : pos = ((2 * halfSpine + 2 : ℕ) : ZMod (2 * halfSpine + 3)) := by
        apply ZMod.val_injective
        rw [hBase, ZMod.val_natCast_of_lt (by omega)]
      have hnext : pos + 1 = 0 := by
        rw [hpos]
        have hzero := ZMod.natCast_self (2 * halfSpine + 3)
        have hsplit : ((2 * halfSpine + 3 : ℕ) : ZMod (2 * halfSpine + 3)) =
            ((2 * halfSpine + 2 : ℕ) : ZMod (2 * halfSpine + 3)) + 1 := by
          push_cast; ring
        rw [← hsplit, hzero]
      rw [hnext, hpos, oddCycleVert_zero, oddCycleVert_baseIsolate]
      exact ⟨Or.inl rfl, ⟨0, hisolates⟩, rfl⟩

lemma oddCrossJoined_adj_zero_offCycle {leftLeaves rightLeaves halfSpine isolates : ℕ}
    (hisolates : 1 ≤ isolates)
    {w : DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine + 1) ⊕ Fin isolates}
    (hnot : ¬ inOddCycle hisolates w) :
    (oddCrossJoinedGraph leftLeaves rightLeaves halfSpine isolates).Adj
      (oddCycleVert hisolates 0) w := by
  rw [oddCycleVert_zero]
  cases w with
  | inr z =>
    left; right; left
    exact ⟨Or.inl rfl, z, rfl⟩
  | inl a =>
    cases a with
    | leftLeaf leafIdx =>
      left; left
      rfl
    | rightLeaf leafIdx =>
      right; left
      exact ⟨rfl, leafIdx, rfl⟩
    | spine idx =>
      exfalso
      apply hnot
      refine ⟨(idx.val : ZMod (2 * halfSpine + 3)), ?_⟩
      have hval : (idx.val : ZMod (2 * halfSpine + 3)).val = idx.val :=
        ZMod.val_natCast_of_lt (by omega)
      unfold oddCycleVert
      simp only [hval, idx.isLt, ↓reduceDIte]

lemma oddCrossJoined_adj_negTwo_offCycle {leftLeaves rightLeaves halfSpine isolates : ℕ}
    (hisolates : 1 ≤ isolates)
    {w : DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine + 1) ⊕ Fin isolates}
    (hnot : ¬ inOddCycle hisolates w) :
    (oddCrossJoinedGraph leftLeaves rightLeaves halfSpine isolates).Adj
      (oddCycleVert hisolates (-2)) w := by
  rw [zmod_neg_two_eq, oddCycleVert_spineEnd]
  cases w with
  | inr z =>
    left; right; left
    exact ⟨Or.inr rfl, z, rfl⟩
  | inl a =>
    cases a with
    | rightLeaf leafIdx =>
      left; left
      rfl
    | leftLeaf leafIdx =>
      right; right; right; left
      exact ⟨rfl, leafIdx, rfl⟩
    | spine idx =>
      exfalso
      apply hnot
      refine ⟨(idx.val : ZMod (2 * halfSpine + 3)), ?_⟩
      have hval : (idx.val : ZMod (2 * halfSpine + 3)).val = idx.val :=
        ZMod.val_natCast_of_lt (by omega)
      unfold oddCycleVert
      simp only [hval, idx.isLt, ↓reduceDIte]

/-- Every odd-backbone double broom `B(leftLeaves, rightLeaves, 2 * halfSpine + 1)`
with `leftLeaves ≥ 1`, `rightLeaves ≥ 1`, `halfSpine ≥ 1` self-percolates with any `isolates ≥ 1`
isolated vertices. -/
theorem oddBackbone_embedWithIsolates_weaklySaturated
    {leftLeaves rightLeaves halfSpine isolates : ℕ}
    (hleft : 1 ≤ leftLeaves) (hright : 1 ≤ rightLeaves)
    (hhalf : 1 ≤ halfSpine) (hisolates : 1 ≤ isolates) :
    WeaklySaturated (doubleBroom leftLeaves rightLeaves (2 * halfSpine + 1))
      (embedWithIsolates (doubleBroom leftLeaves rightLeaves (2 * halfSpine + 1)) isolates) := by
  let H := doubleBroom leftLeaves rightLeaves (2 * halfSpine + 1)
  let Ginit := embedWithIsolates H isolates
  let Gattached := oddIsolatesAttachedGraph leftLeaves rightLeaves halfSpine isolates
  let Gcrossed := oddCrossJoinedGraph leftLeaves rightLeaves halfSpine isolates
  let Gcl := oddCycleCliqueGraph (leftLeaves := leftLeaves) (rightLeaves := rightLeaves)
    (halfSpine := halfSpine) hisolates
  -- Attach isolates to spine endpoints: Ginit -> Gattached
  have hAttachIsolates : PercolatesTo H Ginit Gattached := by
    refine percolatesTo_of_forall_createsCopy (fun _ _ h => Or.inl h) ?_
    have hattachLeft : ∀ z : Fin isolates,
        CreatesCopy H Ginit (Sum.inl (.spine ⟨0, Nat.succ_pos _⟩)) (Sum.inr z) := by
      intro z
      refine createsCopy_doubleBroom
        (fun idx => Sum.inl (.spine idx))
        (fun leafIdx => if leafIdx.val = 0 then Sum.inr z else Sum.inl (.leftLeaf leafIdx))
        (fun leafIdx => Sum.inl (.rightLeaf leafIdx))
        (fun _ _ h => DoubleBroomVertex.spine.inj (Sum.inl.inj h))
        ?_
        (fun _ _ h => DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj h))
        ?_
        (fun _ _ h => by cases h)
        ?_
        (fun idx => by rw [addEdge_adj]; left; exact Or.inl rfl)
        ?_
        (fun _ => by rw [addEdge_adj]; left; rfl)
        (Or.inr (Or.inl ⟨⟨0, hleft⟩, by simp⟩))
      · intro a b heq
        dsimp only at heq
        by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
          simp only [ha, hb, ↓reduceIte] at heq
        · exact Fin.ext (ha.trans hb.symm)
        · cases heq
        · cases heq
        · exact DoubleBroomVertex.leftLeaf.inj (Sum.inl.inj heq)
      · intro idx leafIdx
        split_ifs <;> intro h <;> cases h
      · intro lIdx rIdx
        split_ifs <;> intro h <;> cases h
      · intro leafIdx
        rw [addEdge_adj]
        split_ifs with hz
        · right; exact ⟨rfl, fun h => by cases h⟩
        · left; rfl
    have hattachRight : ∀ z : Fin isolates,
        CreatesCopy H Ginit (Sum.inl (.spine ⟨2 * halfSpine + 1, Nat.lt_succ_self _⟩)) (Sum.inr z) := by
      intro z
      refine createsCopy_doubleBroom
        (fun idx => Sum.inl (.spine idx))
        (fun leafIdx => Sum.inl (.leftLeaf leafIdx))
        (fun leafIdx => if leafIdx.val = 0 then Sum.inr z else Sum.inl (.rightLeaf leafIdx))
        (fun _ _ h => DoubleBroomVertex.spine.inj (Sum.inl.inj h))
        (fun _ _ h => DoubleBroomVertex.leftLeaf.inj (Sum.inl.inj h))
        ?_
        (fun _ _ h => by cases h)
        ?_
        ?_
        (fun idx => by rw [addEdge_adj]; left; exact Or.inl rfl)
        (fun _ => by rw [addEdge_adj]; left; rfl)
        ?_
        (Or.inr (Or.inr ⟨⟨0, hright⟩, by simp⟩))
      · intro a b heq
        dsimp only at heq
        by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
          simp only [ha, hb, ↓reduceIte] at heq
        · exact Fin.ext (ha.trans hb.symm)
        · cases heq
        · cases heq
        · exact DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj heq)
      · intro idx leafIdx
        split_ifs <;> intro h <;> cases h
      · intro lIdx rIdx
        split_ifs <;> intro h <;> cases h
      · intro leafIdx
        rw [addEdge_adj]
        split_ifs with hz
        · right; exact ⟨rfl, fun h => by cases h⟩
        · left; rfl
    intro x y hattached hnot
    rcases hattached with hinit | ⟨hspine, z, rfl⟩ | ⟨hspine, z, rfl⟩
    · exact (hnot hinit).elim
    · rcases hspine with rfl | rfl
      · exact hattachLeft z
      · exact hattachRight z
    · rcases hspine with rfl | rfl
      · exact (hattachLeft z).symm
      · exact (hattachRight z).symm
  -- Add cross edges between spine endpoints and opposite leaves: Gattached -> Gcrossed
  have hCrossJoin : PercolatesTo H Gattached Gcrossed := by
    refine percolatesTo_of_forall_createsCopy (fun _ _ h => Or.inl h) ?_
    let zBase : DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine + 1) ⊕ Fin isolates :=
      Sum.inr ⟨0, hisolates⟩
    have hcrossRight : ∀ leafIdx : Fin rightLeaves,
        CreatesCopy H Gattached (Sum.inl (.spine ⟨0, Nat.succ_pos _⟩)) (Sum.inl (.rightLeaf leafIdx)) := by
      intro leafIdx
      refine createsCopy_doubleBroom
        (fun idx => Sum.inl (.spine idx))
        (fun lIdx => if lIdx.val = 0 then Sum.inl (.rightLeaf leafIdx) else Sum.inl (.leftLeaf lIdx))
        (fun rIdx => if rIdx = leafIdx then zBase else Sum.inl (.rightLeaf rIdx))
        (fun _ _ h => DoubleBroomVertex.spine.inj (Sum.inl.inj h))
        ?_ ?_ ?_ ?_ ?_
        (fun idx => by rw [addEdge_adj]; left; left; exact Or.inl rfl)
        ?_ ?_
        (Or.inr (Or.inl ⟨⟨0, hleft⟩, by simp⟩))
      · intro a b heq
        dsimp only at heq
        by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
          simp only [ha, hb, ↓reduceIte] at heq
        · exact Fin.ext (ha.trans hb.symm)
        · cases heq
        · cases heq
        · exact DoubleBroomVertex.leftLeaf.inj (Sum.inl.inj heq)
      · intro a b heq
        dsimp only at heq
        by_cases ha : a = leafIdx <;> by_cases hb : b = leafIdx <;>
          simp only [ha, hb, ↓reduceIte] at heq
        · exact ha.trans hb.symm
        · dsimp [zBase] at heq; cases heq
        · dsimp [zBase] at heq; cases heq
        · exact DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj heq)
      · intro idx lIdx; split_ifs <;> intro h <;> cases h
      · intro idx rIdx; split_ifs <;> intro h <;> (try dsimp [zBase] at h) <;> cases h
      · intro lIdx rIdx
        split_ifs with hl hr hr
        · intro h; dsimp [zBase] at h; cases h
        · intro h; exact hr (DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj h)).symm
        · intro h; dsimp [zBase] at h; cases h
        · intro h; cases h
      · intro lIdx
        rw [addEdge_adj]
        split_ifs with hz
        · right; exact ⟨rfl, fun h => by cases h⟩
        · left; left; rfl
      · intro rIdx
        rw [addEdge_adj]
        left
        split_ifs with hr
        · right; left; exact ⟨Or.inr rfl, ⟨0, hisolates⟩, rfl⟩
        · left; rfl
    have hcrossLeft : ∀ leafIdx : Fin leftLeaves,
        CreatesCopy H Gattached (Sum.inl (.spine ⟨2 * halfSpine + 1, Nat.lt_succ_self _⟩))
          (Sum.inl (.leftLeaf leafIdx)) := by
      intro leafIdx
      refine createsCopy_doubleBroom
        (fun idx => Sum.inl (.spine idx))
        (fun lIdx => if lIdx = leafIdx then zBase else Sum.inl (.leftLeaf lIdx))
        (fun rIdx => if rIdx.val = 0 then Sum.inl (.leftLeaf leafIdx) else Sum.inl (.rightLeaf rIdx))
        (fun _ _ h => DoubleBroomVertex.spine.inj (Sum.inl.inj h))
        ?_ ?_ ?_ ?_ ?_
        (fun idx => by rw [addEdge_adj]; left; left; exact Or.inl rfl)
        ?_ ?_
        (Or.inr (Or.inr ⟨⟨0, hright⟩, by simp⟩))
      · intro a b heq
        dsimp only at heq
        by_cases ha : a = leafIdx <;> by_cases hb : b = leafIdx <;>
          simp only [ha, hb, ↓reduceIte] at heq
        · exact ha.trans hb.symm
        · dsimp [zBase] at heq; cases heq
        · dsimp [zBase] at heq; cases heq
        · exact DoubleBroomVertex.leftLeaf.inj (Sum.inl.inj heq)
      · intro a b heq
        dsimp only at heq
        by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
          simp only [ha, hb, ↓reduceIte] at heq
        · exact Fin.ext (ha.trans hb.symm)
        · cases heq
        · cases heq
        · exact DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj heq)
      · intro idx lIdx; split_ifs <;> intro h <;> (try dsimp [zBase] at h) <;> cases h
      · intro idx rIdx; split_ifs <;> intro h <;> cases h
      · intro lIdx rIdx
        split_ifs with hl hr hr
        · intro h; dsimp [zBase] at h; cases h
        · intro h; dsimp [zBase] at h; cases h
        · intro h; exact hl (DoubleBroomVertex.leftLeaf.inj (Sum.inl.inj h))
        · intro h; cases h
      · intro lIdx
        rw [addEdge_adj]
        left
        split_ifs with hl
        · right; left; exact ⟨Or.inl rfl, ⟨0, hisolates⟩, rfl⟩
        · left; rfl
      · intro rIdx
        rw [addEdge_adj]
        split_ifs with hz
        · right; exact ⟨rfl, fun h => by cases h⟩
        · left; left; rfl
    intro x y hcrossed hnot
    rcases hcrossed with hattached | ⟨rfl, rIdx, rfl⟩ | ⟨rfl, rIdx, rfl⟩ | ⟨rfl, lIdx, rfl⟩ | ⟨rfl, lIdx, rfl⟩
    · exact (hnot hattached).elim
    · exact hcrossRight rIdx
    · exact (hcrossRight rIdx).symm
    · exact hcrossLeft lIdx
    · exact (hcrossLeft lIdx).symm
  -- (+2)-rotation around the odd cycle ZMod (2 * halfSpine + 3)
  have hRotAdvance : ∀ rotCount : ℕ,
      PercolatesTo H (oddRotGraph (leftLeaves := leftLeaves) (rightLeaves := rightLeaves)
        (halfSpine := halfSpine) hisolates rotCount)
        (oddRotGraph (leftLeaves := leftLeaves) (rightLeaves := rightLeaves)
        (halfSpine := halfSpine) hisolates (rotCount + 1)) := by
    intro rotCount
    let Gcur := oddRotGraph (leftLeaves := leftLeaves) (rightLeaves := rightLeaves)
      (halfSpine := halfSpine) hisolates rotCount
    let Gnext := oddRotGraph (leftLeaves := leftLeaves) (rightLeaves := rightLeaves)
      (halfSpine := halfSpine) hisolates (rotCount + 1)
    have hle : Gcur ≤ Gnext := by
      intro u v huv
      rcases huv with hcrossed | ⟨⟨s, hs, hu⟩, hnot⟩ | ⟨⟨s, hs, hv⟩, hnot⟩
      · exact Or.inl hcrossed
      · exact Or.inr (Or.inl ⟨⟨s, by omega, hu⟩, hnot⟩)
      · exact Or.inr (Or.inr ⟨⟨s, by omega, hv⟩, hnot⟩)
    refine percolatesTo_of_forall_createsCopy hle ?_
    let basePos : ZMod (2 * halfSpine + 3) := ((2 * rotCount : ℕ) : ZMod (2 * halfSpine + 3))
    have hbaseAdjOff : ∀ w, ¬ inOddCycle hisolates w →
        Gcur.Adj (oddCycleVert hisolates basePos) w := by
      intro w hnot
      exact Or.inr (Or.inl ⟨⟨rotCount, le_rfl, rfl⟩, hnot⟩)
    have hprevAdjOff : ∀ w, ¬ inOddCycle hisolates w →
        Gcur.Adj (oddCycleVert hisolates (basePos - 2)) w := by
      intro w hnot
      cases rotCount with
      | zero =>
        have hpos : basePos - 2 = -2 := by simp [basePos]
        rw [hpos]
        exact Or.inl (oddCrossJoined_adj_negTwo_offCycle hisolates hnot)
      | succ prev =>
        have hpos : basePos - 2 = ((2 * prev : ℕ) : ZMod (2 * halfSpine + 3)) := by
          simp only [basePos]
          push_cast
          ring
        rw [hpos]
        exact Or.inr (Or.inl ⟨⟨prev, Nat.le_succ prev, rfl⟩, hnot⟩)
    have hrotVert : ∀ w, ¬ inOddCycle hisolates w →
        CreatesCopy H Gcur (oddCycleVert hisolates (basePos + 2)) w := by
      intro w hwNot
      let spineMap : Fin (2 * halfSpine + 2) →
          DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine + 1) ⊕ Fin isolates :=
        fun idx =>
          if hzero : idx.val = 0 then oddCycleVert hisolates basePos
          else if hidxNext : idx.val = 1 then w
          else oddCycleVert hisolates (basePos + (idx.val : ZMod (2 * halfSpine + 3)))
      have hSpineInj : Function.Injective spineMap := by
        intro a b heq
        unfold spineMap at heq
        split_ifs at heq with haZ hbZ hbO haO hbZ' hbO'
        · exact Fin.ext (haZ.trans hbZ.symm)
        · exact (hwNot ⟨basePos, heq.symm⟩).elim
        · have hmod := oddCycleVert_injective hisolates heq
          have hbZero : (b.val : ZMod (2 * halfSpine + 3)) = 0 := by
            have := congrArg (fun z => z - basePos) hmod
            simpa using this.symm
          have hv := congrArg ZMod.val hbZero
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
          omega
        · exact (hwNot ⟨basePos, heq⟩).elim
        · exact Fin.ext (haO.trans hbO'.symm)
        · exact (hwNot ⟨_, heq⟩).elim
        · have hmod := oddCycleVert_injective hisolates heq
          have haZero : (a.val : ZMod (2 * halfSpine + 3)) = 0 := by
            have := congrArg (fun z => z - basePos) hmod
            simpa using this
          have hv := congrArg ZMod.val haZero
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv
          omega
        · exact (hwNot ⟨_, heq.symm⟩).elim
        · have hmod := oddCycleVert_injective hisolates heq
          have hab : (a.val : ZMod (2 * halfSpine + 3)) = (b.val : ZMod (2 * halfSpine + 3)) := by
            have := congrArg (fun z => z - basePos) hmod
            simpa using this
          have hv := congrArg ZMod.val hab
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
          exact Fin.ext hv
      let spareVert := oddCycleVert (leftLeaves := leftLeaves) (rightLeaves := rightLeaves)
        (halfSpine := halfSpine) hisolates (basePos - 1)
      have hSpareNotSpine : ∀ idx : Fin (2 * halfSpine + 2), spineMap idx ≠ spareVert := by
        intro idx heq
        unfold spineMap at heq
        split_ifs at heq with hZ hO
        · have hmod := oddCycleVert_injective hisolates heq
          have hunitZero : (1 : ZMod (2 * halfSpine + 3)) = 0 := by
            have := congrArg (fun z => basePos - z) hmod
            simpa using this.symm
          have hv := congrArg ZMod.val hunitZero
          have hvalUnit : (1 : ZMod (2 * halfSpine + 3)).val = 1 := by
            simpa using ZMod.val_natCast_of_lt (show 1 < 2 * halfSpine + 3 by omega)
          rw [hvalUnit, ZMod.val_zero] at hv
          omega
        · exact hwNot ⟨basePos - 1, heq⟩
        · have hmod := oddCycleVert_injective hisolates heq
          have heqNeg : (idx.val : ZMod (2 * halfSpine + 3)) = -1 := by
            have := congrArg (fun z => z - basePos) hmod
            simpa using this
          rw [zmod_neg_one_eq] at heqNeg
          have hv := congrArg ZMod.val heqNeg
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
          omega
      let leftMap : Fin leftLeaves →
          DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine + 1) ⊕ Fin isolates :=
        fun lIdx => if Sum.inl (.leftLeaf lIdx) = w then spareVert else Sum.inl (.leftLeaf lIdx)
      let rightMap : Fin rightLeaves →
          DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine + 1) ⊕ Fin isolates :=
        fun rIdx => if Sum.inl (.rightLeaf rIdx) = w then spareVert else Sum.inl (.rightLeaf rIdx)
      have hSpineEndVal : spineMap ⟨2 * halfSpine + 1, Nat.lt_succ_self _⟩ =
          oddCycleVert hisolates (basePos - 2) := by
        unfold spineMap
        simp only [show 2 * halfSpine + 1 ≠ 0 by omega, show 2 * halfSpine + 1 ≠ 1 by omega, ↓reduceDIte]
        congr 1
        rw [← zmod_neg_two_eq]
        ring
      refine createsCopy_doubleBroom spineMap leftMap rightMap hSpineInj ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro a b heq
        unfold leftMap at heq
        split_ifs at heq with ha hb hb
        · exact DoubleBroomVertex.leftLeaf.inj (Sum.inl.inj (ha.trans hb.symm))
        · exact (oddCycleVert_ne_leftLeaf hisolates _ _ heq).elim
        · exact (oddCycleVert_ne_leftLeaf hisolates _ _ heq.symm).elim
        · exact DoubleBroomVertex.leftLeaf.inj (Sum.inl.inj heq)
      · intro a b heq
        unfold rightMap at heq
        split_ifs at heq with ha hb hb
        · exact DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj (ha.trans hb.symm))
        · exact (oddCycleVert_ne_rightLeaf hisolates _ _ heq).elim
        · exact (oddCycleVert_ne_rightLeaf hisolates _ _ heq.symm).elim
        · exact DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj heq)
      · intro idx lIdx heq
        unfold leftMap at heq
        split_ifs at heq with hl
        · exact hSpareNotSpine idx heq
        · unfold spineMap at heq
          split_ifs at heq with hZ hO
          · exact oddCycleVert_ne_leftLeaf hisolates _ _ heq
          · exact hl heq.symm
          · exact oddCycleVert_ne_leftLeaf hisolates _ _ heq
      · intro idx rIdx heq
        unfold rightMap at heq
        split_ifs at heq with hr
        · exact hSpareNotSpine idx heq
        · unfold spineMap at heq
          split_ifs at heq with hZ hO
          · exact oddCycleVert_ne_rightLeaf hisolates _ _ heq
          · exact hr heq.symm
          · exact oddCycleVert_ne_rightLeaf hisolates _ _ heq
      · intro lIdx rIdx heq
        unfold leftMap rightMap at heq
        split_ifs at heq with hl hr hr
        · have hlr := hl.trans hr.symm
          cases hlr
        · exact oddCycleVert_ne_rightLeaf hisolates _ _ heq
        · exact oddCycleVert_ne_leftLeaf hisolates _ _ heq.symm
        · cases heq
      · intro idx
        rw [addEdge_adj]
        by_cases hZ : idx.val = 0
        · left
          have hA : spineMap idx.castSucc = oddCycleVert hisolates basePos := by
            unfold spineMap; simp only [Fin.val_castSucc, hZ, ↓reduceDIte]
          have hB : spineMap idx.succ = w := by
            unfold spineMap; simp only [Fin.val_succ, hZ, zero_add, Nat.one_ne_zero, ↓reduceDIte]
          rw [hA, hB]
          exact hbaseAdjOff w hwNot
        · by_cases hO : idx.val = 1
          · right
            have hA : spineMap idx.castSucc = w := by
              unfold spineMap; simp only [Fin.val_castSucc, hO, Nat.one_ne_zero, ↓reduceDIte]
            have hB : spineMap idx.succ = oddCycleVert hisolates (basePos + 2) := by
              unfold spineMap
              simp only [Fin.val_succ, hO, show 1 + 1 ≠ 0 by omega, show 1 + 1 ≠ 1 by omega, ↓reduceDIte]
              norm_num
            rw [hA, hB]
            exact ⟨Sym2.eq_swap, fun h => hwNot ⟨basePos + 2, h⟩⟩
          · left; left; left
            have hA : spineMap idx.castSucc =
                oddCycleVert hisolates (basePos + (idx.val : ZMod (2 * halfSpine + 3))) := by
              unfold spineMap; simp only [Fin.val_castSucc, hZ, hO, ↓reduceDIte]
            have hB : spineMap idx.succ =
                oddCycleVert hisolates (basePos + (idx.val : ZMod (2 * halfSpine + 3)) + 1) := by
              unfold spineMap
              simp only [Fin.val_succ, show idx.val + 1 ≠ 0 by omega,
                show idx.val + 1 ≠ 1 by omega, ↓reduceDIte]
              congr 1; push_cast; ring
            rw [hA, hB]
            exact oddIsolatesAttached_adj_cycle_succ hisolates _
      · intro lIdx
        rw [addEdge_adj]
        left
        have hzero : spineMap ⟨0, Nat.succ_pos _⟩ = oddCycleVert hisolates basePos := by
          simp [spineMap]
        rw [hzero]
        unfold leftMap
        split_ifs with hl
        · left; left
          have hsucc := (oddIsolatesAttached_adj_cycle_succ (leftLeaves := leftLeaves)
            (rightLeaves := rightLeaves) (halfSpine := halfSpine) hisolates (basePos - 1)).symm
          simpa [spareVert, sub_add_cancel] using hsucc
        · exact hbaseAdjOff (Sum.inl (.leftLeaf lIdx)) (by
            rintro ⟨pos, hpos⟩
            exact oddCycleVert_ne_leftLeaf hisolates pos lIdx hpos.symm)
      · intro rIdx
        rw [addEdge_adj]
        left
        rw [hSpineEndVal]
        unfold rightMap
        split_ifs with hr
        · left; left
          have hsucc := oddIsolatesAttached_adj_cycle_succ (leftLeaves := leftLeaves)
            (rightLeaves := rightLeaves) (halfSpine := halfSpine) hisolates (basePos - 2)
          have hsub : basePos - 2 + 1 = basePos - 1 := by ring
          simpa [spareVert, hsub] using hsucc
        · exact hprevAdjOff (Sum.inl (.rightLeaf rIdx)) (by
            rintro ⟨pos, hpos⟩
            exact oddCycleVert_ne_rightLeaf hisolates pos rIdx hpos.symm)
      · left
        refine ⟨⟨1, by omega⟩, ?_⟩
        have hA : spineMap (⟨1, by omega⟩ : Fin (2 * halfSpine + 1)).castSucc = w := by
          simp [spineMap]
        have hB : spineMap (⟨1, by omega⟩ : Fin (2 * halfSpine + 1)).succ =
            oddCycleVert hisolates (basePos + 2) := by
          simp [spineMap]
        rw [hA, hB, Sym2.eq_swap]
    intro x y hnext hnot
    rcases hnext with hcrossed | ⟨⟨s, hs, rfl⟩, hnotY⟩ | ⟨⟨s, hs, rfl⟩, hnotX⟩
    · exact (hnot (Or.inl hcrossed)).elim
    · by_cases hleS : s ≤ rotCount
      · exact (hnot (Or.inr (Or.inl ⟨⟨s, hleS, rfl⟩, hnotY⟩))).elim
      · have hsEq : s = rotCount + 1 := by omega
        subst hsEq
        have hcast : ((2 * (rotCount + 1) : ℕ) : ZMod (2 * halfSpine + 3)) = basePos + 2 := by
          simp only [basePos]; push_cast; ring
        rw [hcast]
        exact hrotVert y hnotY
    · by_cases hleS : s ≤ rotCount
      · exact (hnot (Or.inr (Or.inr ⟨⟨s, hleS, rfl⟩, hnotX⟩))).elim
      · have hsEq : s = rotCount + 1 := by omega
        subst hsEq
        have hcast : ((2 * (rotCount + 1) : ℕ) : ZMod (2 * halfSpine + 3)) = basePos + 2 := by
          simp only [basePos]; push_cast; ring
        rw [hcast]
        exact (hrotVert x hnotX).symm
  have hRotZeroEq : oddRotGraph (leftLeaves := leftLeaves) (rightLeaves := rightLeaves)
      (halfSpine := halfSpine) hisolates 0 = Gcrossed := by
    ext u v
    constructor
    · rintro (hcrossed | ⟨⟨s, hs, rfl⟩, hnot⟩ | ⟨⟨s, hs, rfl⟩, hnot⟩)
      · exact hcrossed
      · have hz : s = 0 := by omega
        subst hz
        simpa using oddCrossJoined_adj_zero_offCycle hisolates hnot
      · have hz : s = 0 := by omega
        subst hz
        simpa using (oddCrossJoined_adj_zero_offCycle hisolates hnot).symm
    · exact Or.inl
  have hRotIter : ∀ count : ℕ,
      PercolatesTo H Gcrossed (oddRotGraph (leftLeaves := leftLeaves) (rightLeaves := rightLeaves)
        (halfSpine := halfSpine) hisolates count) := by
    intro count
    induction count with
    | zero =>
      rw [hRotZeroEq]
      exact PercolatesTo.refl Gcrossed
    | succ prev ih =>
      exact ih.trans (hRotAdvance prev)
  let GrotFull := oddRotGraph (leftLeaves := leftLeaves) (rightLeaves := rightLeaves)
    (halfSpine := halfSpine) hisolates (2 * halfSpine + 2)
  have hRotFull : PercolatesTo H Gcrossed GrotFull := hRotIter (2 * halfSpine + 2)
  have hRotFullAdjOff : ∀ (pos : ZMod (2 * halfSpine + 3)) (w),
      ¬ inOddCycle hisolates w → GrotFull.Adj (oddCycleVert hisolates pos) w := by
    intro pos w hnot
    let rotIdx : ℕ := (((halfSpine + 2 : ℕ) : ZMod (2 * halfSpine + 3)) * pos).val
    have hrotIdxLe : rotIdx ≤ 2 * halfSpine + 2 := by
      have hlt := (((halfSpine + 2 : ℕ) : ZMod (2 * halfSpine + 3)) * pos).val_lt
      omega
    have htwice : ((2 * rotIdx : ℕ) : ZMod (2 * halfSpine + 3)) = pos := by
      have hvalEq : (rotIdx : ZMod (2 * halfSpine + 3)) =
          ((halfSpine + 2 : ℕ) : ZMod (2 * halfSpine + 3)) * pos :=
        ZMod.natCast_zmod_val _
      calc
        ((2 * rotIdx : ℕ) : ZMod (2 * halfSpine + 3))
            = 2 * (rotIdx : ZMod (2 * halfSpine + 3)) := by push_cast; rfl
        _ = (2 * ((halfSpine + 2 : ℕ) : ZMod (2 * halfSpine + 3))) * pos := by
              rw [hvalEq]; ring
        _ = (((2 * halfSpine + 3 : ℕ) : ZMod (2 * halfSpine + 3)) + 1) * pos := by
              push_cast; ring
        _ = pos := by rw [ZMod.natCast_self, zero_add, one_mul]
    right; left
    exact ⟨⟨rotIdx, hrotIdxLe, by rw [htwice]⟩, hnot⟩
  -- Make the odd cycle C a clique: GrotFull -> Gcl
  have hRotFullLeCl : GrotFull ≤ Gcl := by
    intro u v huv
    refine ⟨GrotFull.ne_of_adj huv, ?_⟩
    have hcrossedInCycle : ∀ {a b}, Gcrossed.Adj a b → inOddCycle hisolates a ∨ inOddCycle hisolates b := by
      intro a b hab
      rcases hab with (hinit | ⟨hsp, _, _⟩ | ⟨hsp, _, _⟩) | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
      · cases a with
        | inr _ => exact (embedWithIsolates_adj_inr_left hinit).elim
        | inl uA =>
          cases b with
          | inr _ => exact (embedWithIsolates_adj_inr_right hinit).elim
          | inl uB =>
            cases uA with
            | spine idx =>
              left
              refine ⟨(idx.val : ZMod (2 * halfSpine + 3)), ?_⟩
              unfold oddCycleVert
              simp [ZMod.val_natCast_of_lt (show idx.val < 2 * halfSpine + 3 by omega), idx.isLt]
            | leftLeaf _ =>
              cases uB with
              | spine idx =>
                right
                refine ⟨(idx.val : ZMod (2 * halfSpine + 3)), ?_⟩
                unfold oddCycleVert
                simp [ZMod.val_natCast_of_lt (show idx.val < 2 * halfSpine + 3 by omega), idx.isLt]
              | leftLeaf _ => exact hinit.elim
              | rightLeaf _ => exact hinit.elim
            | rightLeaf _ =>
              cases uB with
              | spine idx =>
                right
                refine ⟨(idx.val : ZMod (2 * halfSpine + 3)), ?_⟩
                unfold oddCycleVert
                simp [ZMod.val_natCast_of_lt (show idx.val < 2 * halfSpine + 3 by omega), idx.isLt]
              | leftLeaf _ => exact hinit.elim
              | rightLeaf _ => exact hinit.elim
      · rcases hsp with rfl | rfl
        · exact Or.inl ⟨0, (oddCycleVert_zero hisolates).symm⟩
        · exact Or.inl ⟨((2 * halfSpine + 1 : ℕ) : ZMod (2 * halfSpine + 3)),
            (oddCycleVert_spineEnd hisolates).symm⟩
      · rcases hsp with rfl | rfl
        · exact Or.inr ⟨0, (oddCycleVert_zero hisolates).symm⟩
        · exact Or.inr ⟨((2 * halfSpine + 1 : ℕ) : ZMod (2 * halfSpine + 3)),
            (oddCycleVert_spineEnd hisolates).symm⟩
      · exact Or.inl ⟨0, (oddCycleVert_zero hisolates).symm⟩
      · exact Or.inr ⟨0, (oddCycleVert_zero hisolates).symm⟩
      · exact Or.inl ⟨((2 * halfSpine + 1 : ℕ) : ZMod (2 * halfSpine + 3)),
          (oddCycleVert_spineEnd hisolates).symm⟩
      · exact Or.inr ⟨((2 * halfSpine + 1 : ℕ) : ZMod (2 * halfSpine + 3)),
          (oddCycleVert_spineEnd hisolates).symm⟩
    rcases huv with hcrossed | ⟨⟨s, _, hu⟩, _⟩ | ⟨⟨s, _, hv⟩, _⟩
    · exact hcrossedInCycle hcrossed
    · exact Or.inl ⟨_, hu⟩
    · exact Or.inr ⟨_, hv⟩
  have hCycleClique : PercolatesTo H GrotFull Gcl := by
    refine percolatesTo_of_forall_createsCopy hRotFullLeCl ?_
    have hchord : ∀ posA posB : ZMod (2 * halfSpine + 3),
        oddCycleVert (leftLeaves := leftLeaves) (rightLeaves := rightLeaves)
          (halfSpine := halfSpine) hisolates posA ≠
        oddCycleVert hisolates posB →
        ¬ GrotFull.Adj (oddCycleVert hisolates posA) (oddCycleVert hisolates posB) →
        CreatesCopy H GrotFull (oddCycleVert hisolates posA) (oddCycleVert hisolates posB) := by
      intro posA posB hne hnot
      let diff : ℕ := (posB - posA).val
      have hdiffGe : 2 ≤ diff := by
        have hnePos : posA ≠ posB := fun h => hne (congrArg (oddCycleVert hisolates) h)
        have hneSucc : posB ≠ posA + 1 := by
          intro h
          apply hnot; left; left
          rw [h]
          exact oddIsolatesAttached_adj_cycle_succ hisolates posA
        have hdiffNeZero : diff ≠ 0 := by
          intro hz
          have hsub : posB - posA = 0 := ZMod.val_injective _ (by simpa [diff] using hz)
          exact hnePos (sub_eq_zero.mp hsub).symm
        have hdiffNeUnit : diff ≠ 1 := by
          intro ho
          have hsub : posB - posA = 1 := by
            apply ZMod.val_injective
            have hvalUnit : (1 : ZMod (2 * halfSpine + 3)).val = 1 := by
              simpa using ZMod.val_natCast_of_lt (show 1 < 2 * halfSpine + 3 by omega)
            rw [hvalUnit]
            exact ho
          exact hneSucc (by
            have := congrArg (fun z => z + posA) hsub
            simpa [sub_add_cancel, add_comm] using this)
        omega
      have hdiffLe : diff ≤ 2 * halfSpine + 1 := by
        have hlt := (posB - posA).val_lt
        have hnePrev : posA ≠ posB + 1 := by
          intro h
          apply hnot; left; left
          rw [h]
          exact (oddIsolatesAttached_adj_cycle_succ hisolates posB).symm
        have hdiffNeMax : diff ≠ 2 * halfSpine + 2 := by
          intro hmax
          have hsub : posB - posA = -1 := by
            rw [zmod_neg_one_eq]
            apply ZMod.val_injective
            rw [ZMod.val_natCast_of_lt (by omega)]
            exact hmax
          have hadd : posA = posB + 1 := by
            have := congrArg (fun z => z + posA + 1) hsub
            simpa [sub_add_cancel] using this.symm
          exact hnePrev hadd
        omega
      let perm := reversePrefix (spineLen := 2 * halfSpine) diff (by omega)
      let spineMap : Fin (2 * halfSpine + 2) →
          DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine + 1) ⊕ Fin isolates :=
        fun idx => oddCycleVert hisolates (posA + ((perm idx).val : ZMod (2 * halfSpine + 3)))
      have hSpineInj : Function.Injective spineMap := by
        intro a b heq
        have hmod := oddCycleVert_injective hisolates heq
        have hpeq : ((perm a).val : ZMod (2 * halfSpine + 3)) =
            ((perm b).val : ZMod (2 * halfSpine + 3)) := by
          have := congrArg (fun z => z - posA) hmod
          simpa using this
        have hv := congrArg ZMod.val hpeq
        have haLt := (perm a).isLt
        have hbLt := (perm b).isLt
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
        exact (reversePrefix_involutive diff (by omega)).injective (Fin.ext hv)
      refine createsCopy_doubleBroom spineMap
        (fun lIdx => Sum.inl (.leftLeaf lIdx))
        (fun rIdx => Sum.inl (.rightLeaf rIdx))
        hSpineInj
        (fun _ _ h => DoubleBroomVertex.leftLeaf.inj (Sum.inl.inj h))
        (fun _ _ h => DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj h))
        (fun idx lIdx => oddCycleVert_ne_leftLeaf hisolates _ lIdx)
        (fun idx rIdx => oddCycleVert_ne_rightLeaf hisolates _ rIdx)
        (fun _ _ h => by cases h)
        ?_
        (fun lIdx => by
          rw [addEdge_adj]; left
          exact hRotFullAdjOff _ _ (by rintro ⟨p, hp⟩; exact oddCycleVert_ne_leftLeaf hisolates p lIdx hp.symm))
        (fun rIdx => by
          rw [addEdge_adj]; left
          exact hRotFullAdjOff _ _ (by rintro ⟨p, hp⟩; exact oddCycleVert_ne_rightLeaf hisolates p rIdx hp.symm))
        ?_
      · intro idx
        rw [addEdge_adj]
        by_cases hlt : idx.val + 1 < diff
        · left; left; left
          have hA : (perm idx.castSucc).val = diff - 1 - idx.val := by
            simp [perm, reversePrefix, Nat.lt_of_succ_lt hlt]
          have hB : (perm idx.succ).val = diff - 1 - (idx.val + 1) := by
            simp [perm, reversePrefix, hlt]
          have hsucc := (oddIsolatesAttached_adj_cycle_succ (leftLeaves := leftLeaves)
            (rightLeaves := rightLeaves) (halfSpine := halfSpine) hisolates
            (posA + ((diff - 1 - (idx.val + 1) : ℕ) : ZMod (2 * halfSpine + 3)))).symm
          have hEq : posA + ((diff - 1 - (idx.val + 1) : ℕ) : ZMod (2 * halfSpine + 3)) + 1 =
              posA + ((diff - 1 - idx.val : ℕ) : ZMod (2 * halfSpine + 3)) := by
            have hnat : diff - 1 - (idx.val + 1) + 1 = diff - 1 - idx.val := by omega
            rw [add_assoc]
            congr 1
            calc
              ((diff - 1 - (idx.val + 1) : ℕ) : ZMod (2 * halfSpine + 3)) + 1
                  = (((diff - 1 - (idx.val + 1) + 1 : ℕ)) : ZMod (2 * halfSpine + 3)) := by
                      push_cast; rfl
              _ = ((diff - 1 - idx.val : ℕ) : ZMod (2 * halfSpine + 3)) := by rw [hnat]
          simpa [spineMap, hA, hB, hEq] using hsucc
        · by_cases heq : idx.val + 1 = diff
          · right
            have hA : (perm idx.castSucc).val = 0 := by
              simp only [perm, reversePrefix, Fin.val_castSucc, show idx.val < diff by omega, ↓reduceDIte]
              omega
            have hB : (perm idx.succ).val = diff := by
              simp only [perm, reversePrefix, Fin.val_succ, show ¬ idx.val + 1 < diff by omega, ↓reduceDIte]
              exact heq
            have hposB : posA + (diff : ZMod (2 * halfSpine + 3)) = posB := by
              simp only [diff, ZMod.natCast_zmod_val, add_sub_cancel]
            simp only [spineMap, hA, hB, Nat.cast_zero, add_zero, hposB]
            exact ⟨trivial, hne⟩
          · left; left; left
            have hA : (perm idx.castSucc).val = idx.val := by
              simp [perm, reversePrefix, show ¬ idx.val < diff by omega]
            have hB : (perm idx.succ).val = idx.val + 1 := by
              simp [perm, reversePrefix, show ¬ idx.val + 1 < diff by omega]
            have hsucc := oddIsolatesAttached_adj_cycle_succ (leftLeaves := leftLeaves)
              (rightLeaves := rightLeaves) (halfSpine := halfSpine) hisolates
              (posA + (idx.val : ZMod (2 * halfSpine + 3)))
            simpa [spineMap, hA, hB, add_assoc] using hsucc
      · left
        refine ⟨⟨diff - 1, by omega⟩, ?_⟩
        have hA : (perm (⟨diff - 1, by omega⟩ : Fin (2 * halfSpine + 1)).castSucc).val = 0 := by
          simp only [perm, reversePrefix, Fin.val_castSucc, show diff - 1 < diff by omega, ↓reduceDIte]
          omega
        have hB : (perm (⟨diff - 1, by omega⟩ : Fin (2 * halfSpine + 1)).succ).val = diff := by
          simp only [perm, reversePrefix, Fin.val_succ, show ¬ (diff - 1) + 1 < diff by omega, ↓reduceDIte]
          omega
        have hposB : posA + (diff : ZMod (2 * halfSpine + 3)) = posB := by
          simp only [diff, ZMod.natCast_zmod_val, add_sub_cancel]
        simp only [spineMap, hA, hB, Nat.cast_zero, add_zero, hposB]
    intro x y hcl hnot
    rcases hcl with ⟨hne, ⟨posA, rfl⟩ | ⟨posB, rfl⟩⟩
    · by_cases hyIn : inOddCycle hisolates y
      · rcases hyIn with ⟨posB, rfl⟩
        exact hchord posA posB hne hnot
      · exact (hnot (hRotFullAdjOff posA y hyIn)).elim
    · by_cases hxIn : inOddCycle hisolates x
      · rcases hxIn with ⟨posA, rfl⟩
        exact hchord posA posB hne hnot
      · exact (hnot (hRotFullAdjOff posB x hxIn).symm).elim
  -- Complete remaining edges outside the odd cycle: Gcl -> ⊤
  have hCompleteClique : PercolatesTo H Gcl ⊤ := by
    refine percolatesTo_of_forall_createsCopy (fun _ _ h => h.1) ?_
    intro x y hxy hnot
    have hxNot : ¬ inOddCycle hisolates x := fun hx => hnot ⟨hxy, Or.inl hx⟩
    have hyNot : ¬ inOddCycle hisolates y := fun hy => hnot ⟨hxy, Or.inr hy⟩
    let spineMap : Fin (2 * halfSpine + 2) →
        DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine + 1) ⊕ Fin isolates :=
      fun idx =>
        if hZ : idx.val = 0 then oddCycleVert hisolates 0
        else if hO : idx.val = 1 then x
        else if hT : idx.val = 2 then y
        else oddCycleVert hisolates ((idx.val - 2 : ℕ) : ZMod (2 * halfSpine + 3))
    have hSpineInj : Function.Injective spineMap := by
      intro a b heq
      unfold spineMap at heq
      split_ifs at heq with haZ hbZ hbO hbT haO hbZ' hbO' hbT' haT hbZ'' hbO'' hbT''
      · exact Fin.ext (haZ.trans hbZ.symm)
      · exact (hxNot ⟨0, heq.symm⟩).elim
      · exact (hyNot ⟨0, heq.symm⟩).elim
      · have hmod := oddCycleVert_injective hisolates heq
        have hv := congrArg ZMod.val hmod
        rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv
        omega
      · exact (hxNot ⟨0, heq⟩).elim
      · exact Fin.ext (haO.trans hbO'.symm)
      · exact (hxy heq).elim
      · exact (hxNot ⟨_, heq⟩).elim
      · exact (hyNot ⟨0, heq⟩).elim
      · exact (hxy heq.symm).elim
      · exact Fin.ext (haT.trans hbT''.symm)
      · exact (hyNot ⟨_, heq⟩).elim
      · have hmod := oddCycleVert_injective hisolates heq
        have hv := congrArg ZMod.val hmod
        rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv
        omega
      · exact (hxNot ⟨_, heq.symm⟩).elim
      · exact (hyNot ⟨_, heq.symm⟩).elim
      · have hmod := oddCycleVert_injective hisolates heq
        have hv := congrArg ZMod.val hmod
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
        exact Fin.ext (by omega)
    let spareA := oddCycleVert (leftLeaves := leftLeaves) (rightLeaves := rightLeaves)
      (halfSpine := halfSpine) hisolates ((2 * halfSpine : ℕ) : ZMod (2 * halfSpine + 3))
    let spareB := oddCycleVert (leftLeaves := leftLeaves) (rightLeaves := rightLeaves)
      (halfSpine := halfSpine) hisolates ((2 * halfSpine + 1 : ℕ) : ZMod (2 * halfSpine + 3))
    have hSpareNe : spareA ≠ spareB := by
      intro h
      have hmod := oddCycleVert_injective hisolates h
      have hv := congrArg ZMod.val hmod
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      omega
    have hSpareNotSpine : ∀ (idx : Fin (2 * halfSpine + 2)) (val : ℕ),
        (val = 2 * halfSpine ∨ val = 2 * halfSpine + 1) →
        spineMap idx ≠ oddCycleVert hisolates (val : ZMod (2 * halfSpine + 3)) := by
      intro idx val hval heq
      unfold spineMap at heq
      split_ifs at heq with hZ hO hT
      · have hmod := oddCycleVert_injective hisolates heq
        have hv := congrArg ZMod.val hmod
        rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv
        omega
      · exact hxNot ⟨_, heq⟩
      · exact hyNot ⟨_, heq⟩
      · have hmod := oddCycleVert_injective hisolates heq
        have hv := congrArg ZMod.val hmod
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
        omega
    let leftMap : Fin leftLeaves →
        DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine + 1) ⊕ Fin isolates :=
      fun lIdx =>
        if Sum.inl (.leftLeaf lIdx) = x then spareA
        else if Sum.inl (.leftLeaf lIdx) = y then spareB
        else Sum.inl (.leftLeaf lIdx)
    let rightMap : Fin rightLeaves →
        DoubleBroomVertex leftLeaves rightLeaves (2 * halfSpine + 1) ⊕ Fin isolates :=
      fun rIdx =>
        if Sum.inl (.rightLeaf rIdx) = x then spareA
        else if Sum.inl (.rightLeaf rIdx) = y then spareB
        else Sum.inl (.rightLeaf rIdx)
    refine createsCopy_doubleBroom spineMap leftMap rightMap hSpineInj ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro a b heq
      unfold leftMap at heq
      split_ifs at heq with haX hbX hbY haY hbX' hbY'
      · exact DoubleBroomVertex.leftLeaf.inj (Sum.inl.inj (haX.trans hbX.symm))
      · exact (hSpareNe heq).elim
      · exact (oddCycleVert_ne_leftLeaf hisolates _ _ heq).elim
      · exact (hSpareNe heq.symm).elim
      · exact DoubleBroomVertex.leftLeaf.inj (Sum.inl.inj (haY.trans hbY'.symm))
      · exact (oddCycleVert_ne_leftLeaf hisolates _ _ heq).elim
      · exact (oddCycleVert_ne_leftLeaf hisolates _ _ heq.symm).elim
      · exact (oddCycleVert_ne_leftLeaf hisolates _ _ heq.symm).elim
      · exact DoubleBroomVertex.leftLeaf.inj (Sum.inl.inj heq)
    · intro a b heq
      unfold rightMap at heq
      split_ifs at heq with haX hbX hbY haY hbX' hbY'
      · exact DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj (haX.trans hbX.symm))
      · exact (hSpareNe heq).elim
      · exact (oddCycleVert_ne_rightLeaf hisolates _ _ heq).elim
      · exact (hSpareNe heq.symm).elim
      · exact DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj (haY.trans hbY'.symm))
      · exact (oddCycleVert_ne_rightLeaf hisolates _ _ heq).elim
      · exact (oddCycleVert_ne_rightLeaf hisolates _ _ heq.symm).elim
      · exact (oddCycleVert_ne_rightLeaf hisolates _ _ heq.symm).elim
      · exact DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj heq)
    · intro idx lIdx heq
      unfold leftMap at heq
      split_ifs at heq with hlX hlY
      · exact hSpareNotSpine idx (2 * halfSpine) (Or.inl rfl) heq
      · exact hSpareNotSpine idx (2 * halfSpine + 1) (Or.inr rfl) heq
      · unfold spineMap at heq
        split_ifs at heq with hZ hO hT
        · exact oddCycleVert_ne_leftLeaf hisolates _ _ heq
        · exact hlX heq.symm
        · exact hlY heq.symm
        · exact oddCycleVert_ne_leftLeaf hisolates _ _ heq
    · intro idx rIdx heq
      unfold rightMap at heq
      split_ifs at heq with hrX hrY
      · exact hSpareNotSpine idx (2 * halfSpine) (Or.inl rfl) heq
      · exact hSpareNotSpine idx (2 * halfSpine + 1) (Or.inr rfl) heq
      · unfold spineMap at heq
        split_ifs at heq with hZ hO hT
        · exact oddCycleVert_ne_rightLeaf hisolates _ _ heq
        · exact hrX heq.symm
        · exact hrY heq.symm
        · exact oddCycleVert_ne_rightLeaf hisolates _ _ heq
    · intro lIdx rIdx heq
      unfold leftMap rightMap at heq
      split_ifs at heq with hlX hrX hrY hlY hrX' hrY'
      · have h := hlX.trans hrX.symm; cases h
      · exact hSpareNe heq
      · exact oddCycleVert_ne_rightLeaf hisolates _ _ heq
      · exact hSpareNe heq.symm
      · have h := hlY.trans hrY'.symm; cases h
      · exact oddCycleVert_ne_rightLeaf hisolates _ _ heq
      · exact oddCycleVert_ne_leftLeaf hisolates _ _ heq.symm
      · exact oddCycleVert_ne_leftLeaf hisolates _ _ heq.symm
      · cases heq
    · intro idx
      rw [addEdge_adj]
      by_cases hO : idx.val = 1
      · right
        have hA : spineMap idx.castSucc = x := by
          unfold spineMap; simp only [Fin.val_castSucc, hO, Nat.one_ne_zero, ↓reduceDIte]
        have hB : spineMap idx.succ = y := by
          unfold spineMap
          simp only [Fin.val_succ, hO, show 1 + 1 ≠ 0 by omega, show 1 + 1 ≠ 1 by omega, ↓reduceDIte]
        rw [hA, hB]
        exact ⟨rfl, hxy⟩
      · left
        have hne : spineMap idx.castSucc ≠ spineMap idx.succ := fun h => by
          have hv := congrArg Fin.val (hSpineInj h)
          simp at hv
        refine ⟨hne, ?_⟩
        by_cases hZ : idx.val = 0
        · left
          refine ⟨0, ?_⟩
          unfold spineMap; simp only [Fin.val_castSucc, hZ, ↓reduceDIte]
        · right
          unfold spineMap
          split_ifs with hSZ hSO hST
          · simp at hSZ
          · simp only [Fin.val_succ] at hSO; omega
          · simp only [Fin.val_succ] at hST; omega
          · exact ⟨_, rfl⟩
    · intro lIdx
      rw [addEdge_adj]
      left
      have hzero : spineMap ⟨0, Nat.succ_pos _⟩ = oddCycleVert hisolates 0 := by simp [spineMap]
      refine ⟨fun h => ?_, Or.inl ⟨0, hzero⟩⟩
      unfold leftMap at h
      split_ifs at h with hlX hlY
      · exact hSpareNotSpine ⟨0, Nat.succ_pos _⟩ (2 * halfSpine) (Or.inl rfl) h
      · exact hSpareNotSpine ⟨0, Nat.succ_pos _⟩ (2 * halfSpine + 1) (Or.inr rfl) h
      · exact oddCycleVert_ne_leftLeaf hisolates 0 lIdx (hzero.symm.trans h)
    · intro rIdx
      rw [addEdge_adj]
      left
      have hend : spineMap ⟨2 * halfSpine + 1, Nat.lt_succ_self _⟩ =
          oddCycleVert hisolates ((2 * halfSpine - 1 : ℕ) : ZMod (2 * halfSpine + 3)) := by
        unfold spineMap
        simp only [show 2 * halfSpine + 1 ≠ 0 by omega, show 2 * halfSpine + 1 ≠ 1 by omega,
          show 2 * halfSpine + 1 ≠ 2 by omega, ↓reduceDIte]
        congr 2
      refine ⟨fun h => ?_, Or.inl ⟨_, hend⟩⟩
      unfold rightMap at h
      split_ifs at h with hrX hrY
      · exact hSpareNotSpine ⟨2 * halfSpine + 1, Nat.lt_succ_self _⟩ (2 * halfSpine) (Or.inl rfl) h
      · exact hSpareNotSpine ⟨2 * halfSpine + 1, Nat.lt_succ_self _⟩ (2 * halfSpine + 1) (Or.inr rfl) h
      · exact oddCycleVert_ne_rightLeaf hisolates _ rIdx (hend.symm.trans h)
    · left
      refine ⟨⟨1, by omega⟩, ?_⟩
      simp [spineMap]
  exact (((hAttachIsolates.trans hCrossJoin).trans hRotFull).trans hCycleClique).trans hCompleteClique
    |>.weaklySaturated

/-- Every odd-backbone double broom `B(leftLeaves, rightLeaves, 2 * halfSpine + 1)` with
`leftLeaves ≥ 1`, `rightLeaves ≥ 1`, and `halfSpine ≥ 1` is minimum weakly saturated. -/
theorem oddBackbone_isMinimumWeaklySaturated {leftLeaves rightLeaves halfSpine : ℕ}
    (hleft : 1 ≤ leftLeaves) (hright : 1 ≤ rightLeaves) (hhalf : 1 ≤ halfSpine) :
    IsMinimumWeaklySaturated (doubleBroom leftLeaves rightLeaves (2 * halfSpine + 1)) := by
  rw [isMinimumWeaklySaturated_iff_exists_embedWithIsolates (doubleBroom_has_edge (by omega))]
  exact ⟨1, oddBackbone_embedWithIsolates_weaklySaturated hleft hright hhalf le_rfl⟩

end OddBackbonePercolation

section DoubleStarPercolation

/-- Double star with isolates attached to both spine centers. -/
def doubleStarIsolatesAttachedGraph (leftLeaves rightLeaves isolates : ℕ) :
    SimpleGraph (DoubleBroomVertex leftLeaves rightLeaves 1 ⊕ Fin isolates) where
  Adj u v :=
    (embedWithIsolates (doubleBroom leftLeaves rightLeaves 1) isolates).Adj u v ∨
    ((u = Sum.inl (.spine ⟨0, Nat.succ_pos _⟩) ∨ u = Sum.inl (.spine ⟨1, by omega⟩)) ∧
      ∃ z : Fin isolates, v = Sum.inr z) ∨
    ((v = Sum.inl (.spine ⟨0, Nat.succ_pos _⟩) ∨ v = Sum.inl (.spine ⟨1, by omega⟩)) ∧
      ∃ z : Fin isolates, u = Sum.inr z)
  symm := ⟨by
    intro u v h
    rcases h with hinit | hfwd | hrev
    · exact Or.inl hinit.symm
    · exact Or.inr (Or.inr hfwd)
    · exact Or.inr (Or.inl hrev)⟩
  loopless := ⟨by
    intro u h
    rcases h with hinit | ⟨hsp, z, hz⟩ | ⟨hsp, z, hz⟩
    · exact (embedWithIsolates (doubleBroom leftLeaves rightLeaves 1) isolates).loopless.irrefl u hinit
    · rcases hsp with hA | hB
      · rw [hz] at hA; cases hA
      · rw [hz] at hB; cases hB
    · rcases hsp with hA | hB
      · rw [hz] at hA; cases hA
      · rw [hz] at hB; cases hB⟩

/-- Double star with both spine centers universal (adjacent to every other vertex). -/
def doubleStarHubsUniversalGraph (leftLeaves rightLeaves isolates : ℕ) :
    SimpleGraph (DoubleBroomVertex leftLeaves rightLeaves 1 ⊕ Fin isolates) where
  Adj u v :=
    u ≠ v ∧ ((∃ idx : Fin 2, u = Sum.inl (.spine idx)) ∨ (∃ idx : Fin 2, v = Sum.inl (.spine idx)))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Every double star `B(leftLeaves, rightLeaves, 1)` with `1 ≤ leftLeaves ≤ 2` and
`rightLeaves ≥ 1` self-percolates with `isolates = 1` (and in fact any `isolates ≥ 1`). -/
theorem doubleStar_smallLeft_embedWithIsolates_weaklySaturated
    {leftLeaves rightLeaves isolates : ℕ}
    (hleftLo : 1 ≤ leftLeaves) (hleftHi : leftLeaves ≤ 2)
    (hright : 1 ≤ rightLeaves) (hisolates : 1 ≤ isolates) :
    WeaklySaturated (doubleBroom leftLeaves rightLeaves 1)
      (embedWithIsolates (doubleBroom leftLeaves rightLeaves 1) isolates) := by
  let H := doubleBroom leftLeaves rightLeaves 1
  let Ginit := embedWithIsolates H isolates
  let Gattached := doubleStarIsolatesAttachedGraph leftLeaves rightLeaves isolates
  let Guniv := doubleStarHubsUniversalGraph leftLeaves rightLeaves isolates
  let zBase : DoubleBroomVertex leftLeaves rightLeaves 1 ⊕ Fin isolates := Sum.inr ⟨0, hisolates⟩
  -- Attach isolates to both spine centers: Ginit -> Gattached
  have hAttachIsolates : PercolatesTo H Ginit Gattached := by
    refine percolatesTo_of_forall_createsCopy (fun _ _ h => Or.inl h) ?_
    have hattachLeft : ∀ z : Fin isolates,
        CreatesCopy H Ginit (Sum.inl (.spine ⟨0, Nat.succ_pos _⟩)) (Sum.inr z) := by
      intro z
      refine createsCopy_doubleBroom
        (fun idx => Sum.inl (.spine idx))
        (fun lIdx => if lIdx.val = 0 then Sum.inr z else Sum.inl (.leftLeaf lIdx))
        (fun rIdx => Sum.inl (.rightLeaf rIdx))
        (fun _ _ h => DoubleBroomVertex.spine.inj (Sum.inl.inj h))
        ?_
        (fun _ _ h => DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj h))
        ?_
        (fun _ _ h => by cases h)
        ?_
        (fun idx => by rw [addEdge_adj]; left; exact Or.inl rfl)
        ?_
        (fun _ => by rw [addEdge_adj]; left; rfl)
        (Or.inr (Or.inl ⟨⟨0, hleftLo⟩, by simp⟩))
      · intro a b heq
        dsimp only at heq
        by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
          simp only [ha, hb, ↓reduceIte] at heq
        · exact Fin.ext (ha.trans hb.symm)
        · cases heq
        · cases heq
        · exact DoubleBroomVertex.leftLeaf.inj (Sum.inl.inj heq)
      · intro _ _; split_ifs <;> intro h <;> cases h
      · intro _ _; split_ifs <;> intro h <;> cases h
      · intro lIdx
        rw [addEdge_adj]
        split_ifs with hz
        · right; exact ⟨rfl, fun h => by cases h⟩
        · left; rfl
    have hattachRight : ∀ z : Fin isolates,
        CreatesCopy H Ginit (Sum.inl (.spine ⟨1, by omega⟩)) (Sum.inr z) := by
      intro z
      refine createsCopy_doubleBroom
        (fun idx => Sum.inl (.spine idx))
        (fun lIdx => Sum.inl (.leftLeaf lIdx))
        (fun rIdx => if rIdx.val = 0 then Sum.inr z else Sum.inl (.rightLeaf rIdx))
        (fun _ _ h => DoubleBroomVertex.spine.inj (Sum.inl.inj h))
        (fun _ _ h => DoubleBroomVertex.leftLeaf.inj (Sum.inl.inj h))
        ?_
        (fun _ _ h => by cases h)
        ?_ ?_
        (fun idx => by rw [addEdge_adj]; left; exact Or.inl rfl)
        (fun _ => by rw [addEdge_adj]; left; rfl)
        ?_
        (Or.inr (Or.inr ⟨⟨0, hright⟩, by simp⟩))
      · intro a b heq
        dsimp only at heq
        by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
          simp only [ha, hb, ↓reduceIte] at heq
        · exact Fin.ext (ha.trans hb.symm)
        · cases heq
        · cases heq
        · exact DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj heq)
      · intro _ _; split_ifs <;> intro h <;> cases h
      · intro _ _; split_ifs <;> intro h <;> cases h
      · intro rIdx
        rw [addEdge_adj]
        split_ifs with hz
        · right; exact ⟨rfl, fun h => by cases h⟩
        · left; rfl
    intro x y hattached hnot
    rcases hattached with hinit | ⟨hsp, z, rfl⟩ | ⟨hsp, z, rfl⟩
    · exact (hnot hinit).elim
    · rcases hsp with rfl | rfl
      · exact hattachLeft z
      · exact hattachRight z
    · rcases hsp with rfl | rfl
      · exact (hattachLeft z).symm
      · exact (hattachRight z).symm
  -- Make both spine centers universal: Gattached -> Guniv
  have hAttachedLeUniv : Gattached ≤ Guniv := by
    intro u v huv
    refine ⟨Gattached.ne_of_adj huv, ?_⟩
    rcases huv with hinit | ⟨hsp, _, _⟩ | ⟨hsp, _, _⟩
    · cases u with
      | inr _ => exact (embedWithIsolates_adj_inr_left hinit).elim
      | inl a =>
        cases v with
        | inr _ => exact (embedWithIsolates_adj_inr_right hinit).elim
        | inl b =>
          cases a with
          | spine idx => exact Or.inl ⟨idx, rfl⟩
          | leftLeaf _ =>
            cases b with
            | spine idx => exact Or.inr ⟨idx, rfl⟩
            | leftLeaf _ => exact hinit.elim
            | rightLeaf _ => exact hinit.elim
          | rightLeaf _ =>
            cases b with
            | spine idx => exact Or.inr ⟨idx, rfl⟩
            | leftLeaf _ => exact hinit.elim
            | rightLeaf _ => exact hinit.elim
    · rcases hsp with rfl | rfl
      · exact Or.inl ⟨⟨0, Nat.succ_pos _⟩, rfl⟩
      · exact Or.inl ⟨⟨1, by omega⟩, rfl⟩
    · rcases hsp with rfl | rfl
      · exact Or.inr ⟨⟨0, Nat.succ_pos _⟩, rfl⟩
      · exact Or.inr ⟨⟨1, by omega⟩, rfl⟩
  have hMakeHubsUniversal : PercolatesTo H Gattached Guniv := by
    refine percolatesTo_of_forall_createsCopy hAttachedLeUniv ?_
    have hcrossRight : ∀ leafIdx : Fin rightLeaves,
        CreatesCopy H Gattached (Sum.inl (.spine ⟨0, Nat.succ_pos _⟩)) (Sum.inl (.rightLeaf leafIdx)) := by
      intro leafIdx
      refine createsCopy_doubleBroom
        (fun idx => Sum.inl (.spine idx))
        (fun lIdx => if lIdx.val = 0 then Sum.inl (.rightLeaf leafIdx) else Sum.inl (.leftLeaf lIdx))
        (fun rIdx => if rIdx = leafIdx then zBase else Sum.inl (.rightLeaf rIdx))
        (fun _ _ h => DoubleBroomVertex.spine.inj (Sum.inl.inj h))
        ?_ ?_ ?_ ?_ ?_
        (fun idx => by rw [addEdge_adj]; left; left; exact Or.inl rfl)
        ?_ ?_
        (Or.inr (Or.inl ⟨⟨0, hleftLo⟩, by simp⟩))
      · intro a b heq
        dsimp only at heq
        by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
          simp only [ha, hb, ↓reduceIte] at heq
        · exact Fin.ext (ha.trans hb.symm)
        · cases heq
        · cases heq
        · exact DoubleBroomVertex.leftLeaf.inj (Sum.inl.inj heq)
      · intro a b heq
        dsimp only at heq
        by_cases ha : a = leafIdx <;> by_cases hb : b = leafIdx <;>
          simp only [ha, hb, ↓reduceIte] at heq
        · exact ha.trans hb.symm
        · dsimp [zBase] at heq; cases heq
        · dsimp [zBase] at heq; cases heq
        · exact DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj heq)
      · intro _ _; split_ifs <;> intro h <;> cases h
      · intro _ _; split_ifs <;> intro h <;> (try dsimp [zBase] at h) <;> cases h
      · intro lIdx rIdx
        split_ifs with hl hr hr
        · intro h; dsimp [zBase] at h; cases h
        · intro h; exact hr (DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj h)).symm
        · intro h; dsimp [zBase] at h; cases h
        · intro h; cases h
      · intro lIdx
        rw [addEdge_adj]
        split_ifs with hz
        · right; exact ⟨rfl, fun h => by cases h⟩
        · left; left; rfl
      · intro rIdx
        rw [addEdge_adj]
        left
        split_ifs with hr
        · right; left; exact ⟨Or.inr rfl, ⟨0, hisolates⟩, rfl⟩
        · left; rfl
    have hcrossLeft : ∀ leafIdx : Fin leftLeaves,
        CreatesCopy H Gattached (Sum.inl (.spine ⟨1, by omega⟩)) (Sum.inl (.leftLeaf leafIdx)) := by
      intro leafIdx
      refine createsCopy_doubleBroom
        (fun idx => Sum.inl (.spine idx))
        (fun lIdx => if lIdx = leafIdx then zBase else Sum.inl (.leftLeaf lIdx))
        (fun rIdx => if rIdx.val = 0 then Sum.inl (.leftLeaf leafIdx) else Sum.inl (.rightLeaf rIdx))
        (fun _ _ h => DoubleBroomVertex.spine.inj (Sum.inl.inj h))
        ?_ ?_ ?_ ?_ ?_
        (fun idx => by rw [addEdge_adj]; left; left; exact Or.inl rfl)
        ?_ ?_
        (Or.inr (Or.inr ⟨⟨0, hright⟩, by simp⟩))
      · intro a b heq
        dsimp only at heq
        by_cases ha : a = leafIdx <;> by_cases hb : b = leafIdx <;>
          simp only [ha, hb, ↓reduceIte] at heq
        · exact ha.trans hb.symm
        · dsimp [zBase] at heq; cases heq
        · dsimp [zBase] at heq; cases heq
        · exact DoubleBroomVertex.leftLeaf.inj (Sum.inl.inj heq)
      · intro a b heq
        dsimp only at heq
        by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
          simp only [ha, hb, ↓reduceIte] at heq
        · exact Fin.ext (ha.trans hb.symm)
        · cases heq
        · cases heq
        · exact DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj heq)
      · intro _ _; split_ifs <;> intro h <;> (try dsimp [zBase] at h) <;> cases h
      · intro _ _; split_ifs <;> intro h <;> cases h
      · intro lIdx rIdx
        split_ifs with hl hr hr
        · intro h; dsimp [zBase] at h; cases h
        · intro h; dsimp [zBase] at h; cases h
        · intro h; exact hl (DoubleBroomVertex.leftLeaf.inj (Sum.inl.inj h))
        · intro h; cases h
      · intro lIdx
        rw [addEdge_adj]
        left
        split_ifs with hl
        · right; left; exact ⟨Or.inl rfl, ⟨0, hisolates⟩, rfl⟩
        · left; rfl
      · intro rIdx
        rw [addEdge_adj]
        split_ifs with hz
        · right; exact ⟨rfl, fun h => by cases h⟩
        · left; left; rfl
    intro x y huniv hnot
    rcases huniv with ⟨hne, ⟨idx, rfl⟩ | ⟨idx, rfl⟩⟩
    · fin_cases idx
      · cases y with
        | inr z => exact (hnot (Or.inr (Or.inl ⟨Or.inl rfl, z, rfl⟩))).elim
        | inl b =>
          cases b with
          | spine j =>
            fin_cases j
            · exact (hne rfl).elim
            · exact (hnot (Or.inl (Or.inl rfl))).elim
          | leftLeaf _ => exact (hnot (Or.inl rfl)).elim
          | rightLeaf leafIdx => exact hcrossRight leafIdx
      · cases y with
        | inr z => exact (hnot (Or.inr (Or.inl ⟨Or.inr rfl, z, rfl⟩))).elim
        | inl b =>
          cases b with
          | spine j =>
            fin_cases j
            · exact (hnot (Or.inl (Or.inr rfl))).elim
            · exact (hne rfl).elim
          | leftLeaf leafIdx => exact hcrossLeft leafIdx
          | rightLeaf _ => exact (hnot (Or.inl rfl)).elim
    · fin_cases idx
      · cases x with
        | inr z => exact (hnot (Or.inr (Or.inr ⟨Or.inl rfl, z, rfl⟩))).elim
        | inl a =>
          cases a with
          | spine j =>
            fin_cases j
            · exact (hne rfl).elim
            · exact (hnot (Or.inl (Or.inr rfl))).elim
          | leftLeaf _ => exact (hnot (Or.inl rfl)).elim
          | rightLeaf leafIdx => exact (hcrossRight leafIdx).symm
      · cases x with
        | inr z => exact (hnot (Or.inr (Or.inr ⟨Or.inr rfl, z, rfl⟩))).elim
        | inl a =>
          cases a with
          | spine j =>
            fin_cases j
            · exact (hnot (Or.inl (Or.inl rfl))).elim
            · exact (hne rfl).elim
          | leftLeaf leafIdx => exact (hcrossLeft leafIdx).symm
          | rightLeaf _ => exact (hnot (Or.inl rfl)).elim
  -- Infect every remaining edge x — y between non-hubs using leftLeaves ≤ 2: Guniv -> ⊤
  have hCompleteClique : PercolatesTo H Guniv ⊤ := by
    refine percolatesTo_of_forall_createsCopy (fun _ _ h => h.1) ?_
    intro x y hxy hnot
    have hxNotSpine : ∀ idx : Fin 2, x ≠ Sum.inl (.spine idx) := fun idx hx =>
      hnot ⟨hxy, Or.inl ⟨idx, hx⟩⟩
    have hyNotSpine : ∀ idx : Fin 2, y ≠ Sum.inl (.spine idx) := fun idx hy =>
      hnot ⟨hxy, Or.inr ⟨idx, hy⟩⟩
    let leftHub : DoubleBroomVertex leftLeaves rightLeaves 1 ⊕ Fin isolates :=
      Sum.inl (.spine ⟨0, Nat.succ_pos _⟩)
    let rightHub : DoubleBroomVertex leftLeaves rightLeaves 1 ⊕ Fin isolates :=
      Sum.inl (.spine ⟨1, by omega⟩)
    let spineMap : Fin 2 → DoubleBroomVertex leftLeaves rightLeaves 1 ⊕ Fin isolates :=
      fun idx => if idx.val = 0 then x else rightHub
    let leftMap : Fin leftLeaves → DoubleBroomVertex leftLeaves rightLeaves 1 ⊕ Fin isolates :=
      fun lIdx => if lIdx.val = 0 then y else leftHub
    let spareA : DoubleBroomVertex leftLeaves rightLeaves 1 ⊕ Fin isolates :=
      Sum.inl (.leftLeaf ⟨0, hleftLo⟩)
    let spareB : DoubleBroomVertex leftLeaves rightLeaves 1 ⊕ Fin isolates := zBase
    let rightMapClean : Fin rightLeaves → DoubleBroomVertex leftLeaves rightLeaves 1 ⊕ Fin isolates :=
      fun rIdx =>
        if Sum.inl (.rightLeaf rIdx) = x then
          if spareA = y then spareB else spareA
        else if Sum.inl (.rightLeaf rIdx) = y then
          if spareB = x then spareA else spareB
        else Sum.inl (.rightLeaf rIdx)
    have hSpineInj : Function.Injective spineMap := by
      intro a b heq
      unfold spineMap at heq
      split_ifs at heq with ha hb hb
      · exact Fin.ext (ha.trans hb.symm)
      · exact (hxNotSpine ⟨1, by omega⟩ heq).elim
      · exact (hxNotSpine ⟨1, by omega⟩ heq.symm).elim
      · exact Fin.ext (by omega)
    have hLeftInj : Function.Injective leftMap := by
      intro a b heq
      unfold leftMap at heq
      split_ifs at heq with ha hb hb
      · exact Fin.ext (ha.trans hb.symm)
      · exact (hyNotSpine ⟨0, Nat.succ_pos _⟩ heq).elim
      · exact (hyNotSpine ⟨0, Nat.succ_pos _⟩ heq.symm).elim
      · exact Fin.ext (by omega)
    have hRightInj : Function.Injective rightMapClean := by
      intro a b heq
      unfold rightMapClean at heq
      have hyx : y ≠ x := hxy.symm
      by_cases haX : Sum.inl (.rightLeaf a) = x
      · by_cases hbX : Sum.inl (.rightLeaf b) = x
        · exact DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj (haX.trans hbX.symm))
        · by_cases hbY : Sum.inl (.rightLeaf b) = y
          · exfalso
            have hAy : spareA ≠ y := by intro h; rw [← hbY] at h; dsimp [spareA] at h; cases h
            have hBx : spareB ≠ x := by intro h; rw [← haX] at h; dsimp [spareB, zBase] at h; cases h
            simp only [haX, hbY, hyx, hAy, hBx, ↓reduceIte] at heq
            dsimp [spareA, spareB, zBase] at heq
            cases heq
          · exfalso
            simp only [haX, hbX, hbY, ↓reduceIte] at heq
            by_cases hAy : spareA = y
            · simp only [hAy, ↓reduceIte] at heq; dsimp [spareB, zBase] at heq; cases heq
            · simp only [hAy, ↓reduceIte] at heq; dsimp [spareA] at heq; cases heq
      · by_cases haY : Sum.inl (.rightLeaf a) = y
        · by_cases hbX : Sum.inl (.rightLeaf b) = x
          · exfalso
            have hAy : spareA ≠ y := by intro h; rw [← haY] at h; dsimp [spareA] at h; cases h
            have hBx : spareB ≠ x := by intro h; rw [← hbX] at h; dsimp [spareB, zBase] at h; cases h
            simp only [haY, hbX, hyx, hAy, hBx, ↓reduceIte] at heq
            dsimp [spareA, spareB, zBase] at heq
            cases heq
          · by_cases hbY : Sum.inl (.rightLeaf b) = y
            · exact DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj (haY.trans hbY.symm))
            · exfalso
              simp only [haY, hyx, hbX, hbY, ↓reduceIte] at heq
              by_cases hBx : spareB = x
              · simp only [hBx, ↓reduceIte] at heq; dsimp [spareA] at heq; cases heq
              · simp only [hBx, ↓reduceIte] at heq; dsimp [spareB, zBase] at heq; cases heq
        · by_cases hbX : Sum.inl (.rightLeaf b) = x
          · exfalso
            simp only [haX, haY, hbX, ↓reduceIte] at heq
            by_cases hAy : spareA = y
            · simp only [hAy, ↓reduceIte] at heq; dsimp [spareB, zBase] at heq; cases heq
            · simp only [hAy, ↓reduceIte] at heq; dsimp [spareA] at heq; cases heq
          · by_cases hbY : Sum.inl (.rightLeaf b) = y
            · exfalso
              simp only [haX, haY, hbY, hyx, ↓reduceIte] at heq
              by_cases hBx : spareB = x
              · simp only [hBx, ↓reduceIte] at heq; dsimp [spareA] at heq; cases heq
              · simp only [hBx, ↓reduceIte] at heq; dsimp [spareB, zBase] at heq; cases heq
            · simp only [haX, haY, hbX, hbY, ↓reduceIte] at heq
              exact DoubleBroomVertex.rightLeaf.inj (Sum.inl.inj heq)
    have hRightNotSpine : ∀ rIdx (idx : Fin 2), rightMapClean rIdx ≠ Sum.inl (.spine idx) := by
      intro rIdx idx
      unfold rightMapClean
      split_ifs <;> intro h <;> (try dsimp [spareA, spareB, zBase] at h) <;> cases h
    have hRightNeX : ∀ rIdx, rightMapClean rIdx ≠ x := by
      intro rIdx heq
      unfold rightMapClean at heq
      split_ifs at heq with hrX hAy hrY hBx
      · rw [← hrX] at heq; dsimp [spareB, zBase] at heq; cases heq
      · rw [← hrX] at heq; dsimp [spareA] at heq; cases heq
      · rw [← hBx] at heq; dsimp [spareA, spareB, zBase] at heq; cases heq
      · exact hBx heq
      · exact hrX heq
    have hRightNeY : ∀ rIdx, rightMapClean rIdx ≠ y := by
      intro rIdx heq
      unfold rightMapClean at heq
      split_ifs at heq with hrX hAy hrY hBx
      · rw [← hAy] at heq; dsimp [spareA, spareB, zBase] at heq; cases heq
      · exact hAy heq
      · rw [← hrY] at heq; dsimp [spareA] at heq; cases heq
      · rw [← hrY] at heq; dsimp [spareB, zBase] at heq; cases heq
      · exact hrY heq
    refine createsCopy_doubleBroom spineMap leftMap rightMapClean hSpineInj hLeftInj hRightInj
      ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro idx lIdx heq
      unfold spineMap leftMap at heq
      split_ifs at heq with hidx hl hl
      · exact hxy heq
      · exact hxNotSpine ⟨0, Nat.succ_pos _⟩ heq
      · exact hyNotSpine ⟨1, by omega⟩ heq.symm
      · have hv := congrArg Fin.val (DoubleBroomVertex.spine.inj (Sum.inl.inj heq))
        dsimp at hv; omega
    · intro idx rIdx heq
      unfold spineMap at heq
      split_ifs at heq with hidx
      · exact hRightNeX rIdx heq.symm
      · exact hRightNotSpine rIdx ⟨1, by omega⟩ heq.symm
    · intro lIdx rIdx heq
      unfold leftMap at heq
      split_ifs at heq with hl
      · exact hRightNeY rIdx heq.symm
      · exact hRightNotSpine rIdx ⟨0, Nat.succ_pos _⟩ heq.symm
    · intro idx
      rw [addEdge_adj]
      left
      have hZ : idx.val = 0 := by omega
      have hA : spineMap idx.castSucc = x := by
        unfold spineMap; simp only [Fin.val_castSucc, hZ, ↓reduceIte]
      have hB : spineMap idx.succ = rightHub := by
        unfold spineMap; simp only [Fin.val_succ, hZ, zero_add, Nat.one_ne_zero, ↓reduceIte]
      rw [hA, hB]
      exact ⟨hxNotSpine ⟨1, by omega⟩, Or.inr ⟨⟨1, by omega⟩, rfl⟩⟩
    · intro lIdx
      rw [addEdge_adj]
      have hA : spineMap ⟨0, Nat.succ_pos _⟩ = x := by simp [spineMap]
      rw [hA]
      unfold leftMap
      split_ifs with hl
      · right; exact ⟨rfl, hxy⟩
      · left; exact ⟨hxNotSpine ⟨0, Nat.succ_pos _⟩, Or.inr ⟨⟨0, Nat.succ_pos _⟩, rfl⟩⟩
    · intro rIdx
      rw [addEdge_adj]
      left
      have hB : spineMap ⟨1, by omega⟩ = rightHub := by simp [spineMap]
      rw [hB]
      exact ⟨fun h => hRightNotSpine rIdx ⟨1, by omega⟩ h.symm, Or.inl ⟨⟨1, by omega⟩, rfl⟩⟩
    · right; left
      refine ⟨⟨0, hleftLo⟩, ?_⟩
      simp [spineMap, leftMap]
  exact ((hAttachIsolates.trans hMakeHubsUniversal).trans hCompleteClique).weaklySaturated

/-- Every double star `B(leftLeaves, rightLeaves, 1)` with `1 ≤ leftLeaves ≤ 2` and
`rightLeaves ≥ 1` is minimum weakly saturated. -/
theorem doubleStar_smallLeft_isMinimumWeaklySaturated {leftLeaves rightLeaves : ℕ}
    (hleftLo : 1 ≤ leftLeaves) (hleftHi : leftLeaves ≤ 2) (hright : 1 ≤ rightLeaves) :
    IsMinimumWeaklySaturated (doubleBroom leftLeaves rightLeaves 1) := by
  rw [isMinimumWeaklySaturated_iff_exists_embedWithIsolates (doubleBroom_has_edge le_rfl)]
  exact ⟨1, doubleStar_smallLeft_embedWithIsolates_weaklySaturated hleftLo hleftHi hright le_rfl⟩

end DoubleStarPercolation

end TruthMines.Results.DoubleBroomWeakSaturation
