module

public import TruthMines.Results.ShapleyNetworkDesignPoS.RecursiveGraph

/-!
# Bottom-Up Block Induction and Single-Gadget Reduction

Proves Bilò–Caragiannis–Fanelli–Monaco Lemma 1 (`blockInvariant_all`) for the depth-`t` recursive
network design game `posGame t ε` (`t ≥ 1`, `0 < ε ≤ 1`):

1. **Edge-Cut & Series-Chain Classification**: characterizes which players' direct edges touch
   `blockIntV`, `gadgetIntV`, `segIntV`, and `subCellIntV`, and establishes closed-set series
   routing across the `k = 6` floor sub-cells and `k = 6` series gadgets.
2. **Gadget Path Projection**: projects any gadget-confined simple path in `posGraph t` onto a
   combinatorial vertex path in `genVPaths`, transferring sub-path uniqueness (`nash_subpath_eq`)
   to `vpathProper = true`.
3. **Bottom-Up Block Invariant (`blockInvariant_all`)**: by induction from depth `t - 1` up to `0`,
   proves internal player confinement, floor sub-edge non-increasingness, chord non-increasingness,
   vacuum (`h = 0`) direct-chord play, and the strict `> blockScale / h` external crossing lower
   bound (`h ≥ 1`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ShapleyNetworkDesignPoS

open Finset SimpleGraph

/-! ## Section 1: Edge-Region Touching Classification and Pairwise Disjointness -/

/-- Predicate that player `p` is created inside gadget `(addr, q)` (either at `(addr, q)` or in a
child subtree under one of `(addr, q)`'s floor sub-edges). -/
def IsPlayerInGadget {t : Nat} (addr : Addr t) (q : Fin 6) : PosPlayer t → Prop
  | .roof => False
  | .chord a q' _ => (a = addr ∧ q' = q) ∨ ∃ seg sub, IsUnderStep addr (q, seg, sub) a
  | .floor a q' _ _ => (a = addr ∧ q' = q) ∨ ∃ seg sub, IsUnderStep addr (q, seg, sub) a

instance instDecidableIsPlayerInGadget {t : Nat} (addr : Addr t) (q : Fin 6) (p : PosPlayer t) :
    Decidable (IsPlayerInGadget addr q p) := by
  cases p <;> unfold IsPlayerInGadget <;> infer_instance

/-- Predicate that player `p` is created inside subdivided floor segment `(addr, q, seg)`. -/
def IsPlayerInSeg {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7) : PosPlayer t → Prop
  | .roof => False
  | .chord a _ _ => ∃ sub, IsUnderStep addr (q, seg, sub) a
  | .floor a q' seg' _ =>
    (a = addr ∧ q' = q ∧ seg' = seg) ∨ ∃ sub, IsUnderStep addr (q, seg, sub) a

instance instDecidableIsPlayerInSeg {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7)
    (p : PosPlayer t) : Decidable (IsPlayerInSeg addr q seg p) := by
  cases p <;> unfold IsPlayerInSeg <;> infer_instance

lemma chord_has_mainIntV {t : Nat} (a : Addr t) (q : Fin 6) (r : Fin 4) :
    ∃ m : Fin 6,
      playerSrc (.chord a q r) = .mainIntV a q m ∨
      playerDst (.chord a q r) = .mainIntV a q m := by
  fin_cases r
  · exact ⟨3, Or.inr (by simp [playerDst, gadgetVert, gadgetVertAt])⟩
  · exact ⟨0, Or.inl (by simp [playerSrc, gadgetVert, gadgetVertAt])⟩
  · exact ⟨1, Or.inl (by simp [playerSrc, gadgetVert, gadgetVertAt])⟩
  · exact ⟨2, Or.inl (by simp [playerSrc, gadgetVert, gadgetVertAt])⟩

lemma floor_has_subIntV {t : Nat} (a : Addr t) (q : Fin 6) (seg : Fin 7) (sub : Fin 6) :
    ∃ s : Fin 5,
      playerSrc (.floor a q seg sub) = .subIntV a q seg s ∨
      playerDst (.floor a q seg sub) = .subIntV a q seg s := by
  fin_cases sub
  · exact ⟨0, Or.inr (by simp [playerDst, subVert, subVertAt])⟩
  · exact ⟨0, Or.inl (by simp [playerSrc, subVert, subVertAt])⟩
  · exact ⟨1, Or.inl (by simp [playerSrc, subVert, subVertAt])⟩
  · exact ⟨2, Or.inl (by simp [playerSrc, subVert, subVertAt])⟩
  · exact ⟨3, Or.inl (by simp [playerSrc, subVert, subVertAt])⟩
  · exact ⟨4, Or.inl (by simp [playerSrc, subVert, subVertAt])⟩

lemma directEdge_touches_blockIntV_iff {t : Nat} (addr : Addr t) (p : PosPlayer t) :
    edgeTouches (blockIntV addr) (directEdge p) ↔ IsPlayerInBlock addr p := by
  unfold directEdge
  rw [edgeTouches_mk]
  constructor
  · exact isPlayerInBlock_of_endpoint_mem
  · intro hin
    cases p with
    | roof => cases hin
    | chord a q r =>
      obtain ⟨m, hm | hm⟩ := chord_has_mainIntV a q r
      · left; rw [hm, blockIntV, mem_filter]; exact ⟨mem_univ _, hin⟩
      · right; rw [hm, blockIntV, mem_filter]; exact ⟨mem_univ _, hin⟩
    | floor a q seg sub =>
      obtain ⟨s, hs | hs⟩ := floor_has_subIntV a q seg sub
      · left; rw [hs, blockIntV, mem_filter]; exact ⟨mem_univ _, hin⟩
      · right; rw [hs, blockIntV, mem_filter]; exact ⟨mem_univ _, hin⟩

lemma isPlayerInGadget_of_endpoint_mem {t : Nat} {addr : Addr t} {q : Fin 6} {p : PosPlayer t}
    (hmem : playerSrc p ∈ gadgetIntV addr q ∨ playerDst p ∈ gadgetIntV addr q) :
    IsPlayerInGadget addr q p := by
  have hblk : IsPlayerInBlock addr p := by
    rcases hmem with h | h
    · exact isPlayerInBlock_of_endpoint_mem (Or.inl (gadgetIntV_subset_blockIntV addr q h))
    · exact isPlayerInBlock_of_endpoint_mem (Or.inr (gadgetIntV_subset_blockIntV addr q h))
  have hgv_eq : ∀ (q' : Fin 6) (u : Fin 8),
      gadgetVert addr q' u ∈ gadgetIntV addr q → q' = q := by
    intro q' u hu
    rw [gadgetVert_eq_ite] at hu
    split_ifs at hu
    · exact absurd hu (gadgetChain_notMem_gadgetIntV addr q'.castSucc q)
    · exact absurd hu (gadgetChain_notMem_gadgetIntV addr q'.succ q)
    · rw [gadgetIntV, mem_filter] at hu
      rcases hu.2 with ⟨_, hq⟩ | ⟨_, _, hlt, _⟩; exact hq; omega
  have hsv_eq : ∀ (q' : Fin 6) (seg' : Fin 7) (s : Fin 7),
      subVert addr q' seg' s ∈ gadgetIntV addr q → q' = q := by
    intro q' seg' s hs
    rw [subVert_eq_ite] at hs
    split_ifs at hs
    · exact hgv_eq q' _ hs
    · exact hgv_eq q' _ hs
    · rw [gadgetIntV, mem_filter] at hs
      rcases hs.2 with ⟨_, hq⟩ | ⟨_, _, hlt, _⟩; exact hq; omega
  cases p with
  | roof => cases hblk
  | chord a q' r' =>
    rcases (isSubAddr_iff_eq_or_underStep addr a).mp hblk with ha_eq | ⟨⟨q₀, seg₀, sub₀⟩, hu⟩
    · have ha : a = addr := ha_eq.symm; subst a
      left
      refine ⟨rfl, ?_⟩
      rcases hmem with h | h <;> exact hgv_eq q' _ h
    · right
      have hch : addr.1.1 + 1 < t := by rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a.1.2
      have hsub_ch := (isUnderStep_iff_childAddr addr hch (q₀, seg₀, sub₀) a).mp hu
      have hboth := (player_verts_in_block_of_subAddr hsub_ch).1 q'
      rw [blockEndL_child, blockEndR_child] at hboth
      have hq₀ : q₀ = q := by
        by_contra hne
        have h_in_q₀ : ∀ u : Fin 8,
            gadgetVert a q' u ∈ gadgetIntV addr q₀ ∨
              gadgetVert a q' u = gadgetEndL addr q₀ ∨
              gadgetVert a q' u = gadgetEndR addr q₀ := by
          intro u
          rcases hboth u with hc | hL | hR
          · exact Or.inl (segIntV_subset_gadgetIntV addr q₀ seg₀
              (subCellIntV_subset_segIntV addr q₀ seg₀ sub₀ (by simp [subCellIntV, hch, hc])))
          · rw [hL, subVert_eq_ite]; split_ifs
            · rw [gadgetVert_eq_ite]; split_ifs
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · left; rw [gadgetIntV, mem_filter]; exact ⟨mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
            · exfalso; simp only [Fin.val_castSucc] at *; omega
            · left; rw [gadgetIntV, mem_filter]; exact ⟨mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
          · rw [hR, subVert_eq_ite]; split_ifs
            · exfalso; simp only [Fin.val_succ] at *; omega
            · rw [gadgetVert_eq_ite]; split_ifs
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · left; rw [gadgetIntV, mem_filter]; exact ⟨mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
            · left; rw [gadgetIntV, mem_filter]; exact ⟨mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
        have hcheck : ∀ u : Fin 8, gadgetVert a q' u ∉ gadgetIntV addr q := by
          intro u hmem_q
          rcases h_in_q₀ u with h1 | h2 | h3
          · exact Finset.disjoint_left.mp (gadgetIntV_disjoint addr hne) h1 hmem_q
          · rw [h2] at hmem_q; exact gadgetChain_notMem_gadgetIntV addr q₀.castSucc q hmem_q
          · rw [h3] at hmem_q; exact gadgetChain_notMem_gadgetIntV addr q₀.succ q hmem_q
        rcases hmem with h | h
        · exact hcheck _ h
        · exact hcheck _ h
      subst q₀
      exact ⟨seg₀, sub₀, hu⟩
  | floor a q' seg' sub' =>
    rcases (isSubAddr_iff_eq_or_underStep addr a).mp hblk with ha_eq | ⟨⟨q₀, seg₀, sub₀⟩, hu⟩
    · have ha : a = addr := ha_eq.symm; subst a
      left
      refine ⟨rfl, ?_⟩
      rcases hmem with h | h <;> exact hsv_eq q' seg' _ h
    · right
      have hch : addr.1.1 + 1 < t := by rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a.1.2
      have hsub_ch := (isUnderStep_iff_childAddr addr hch (q₀, seg₀, sub₀) a).mp hu
      have hboth := (player_verts_in_block_of_subAddr hsub_ch).2 q' seg'
      rw [blockEndL_child, blockEndR_child] at hboth
      have hq₀ : q₀ = q := by
        by_contra hne
        have hcheck : ∀ s : Fin 7, subVert a q' seg' s ∉ gadgetIntV addr q := by
          intro s hmem_q
          rcases hboth s with hc | hL | hR
          · have h1 : subVert a q' seg' s ∈ gadgetIntV addr q₀ :=
              segIntV_subset_gadgetIntV addr q₀ seg₀
                (subCellIntV_subset_segIntV addr q₀ seg₀ sub₀ (by simp [subCellIntV, hch, hc]))
            exact Finset.disjoint_left.mp (gadgetIntV_disjoint addr hne) h1 hmem_q
          · rw [hL] at hmem_q
            exact hne (hsv_eq q₀ seg₀ sub₀.castSucc hmem_q)
          · rw [hR] at hmem_q
            exact hne (hsv_eq q₀ seg₀ sub₀.succ hmem_q)
        rcases hmem with h | h
        · exact hcheck _ h
        · exact hcheck _ h
      subst q₀
      exact ⟨seg₀, sub₀, hu⟩

lemma directEdge_touches_gadgetIntV_iff {t : Nat} (addr : Addr t) (q : Fin 6) (p : PosPlayer t) :
    edgeTouches (gadgetIntV addr q) (directEdge p) ↔ IsPlayerInGadget addr q p := by
  unfold directEdge
  rw [edgeTouches_mk]
  constructor
  · exact isPlayerInGadget_of_endpoint_mem
  · intro hin
    cases p with
    | roof => cases hin
    | chord a q' r' =>
      obtain ⟨m, hm | hm⟩ := chord_has_mainIntV a q' r'
      · left; rw [hm, gadgetIntV, mem_filter]; exact ⟨mem_univ _, hin⟩
      · right; rw [hm, gadgetIntV, mem_filter]; exact ⟨mem_univ _, hin⟩
    | floor a q' seg' sub' =>
      obtain ⟨s, hs | hs⟩ := floor_has_subIntV a q' seg' sub'
      · left; rw [hs, gadgetIntV, mem_filter]; exact ⟨mem_univ _, hin⟩
      · right; rw [hs, gadgetIntV, mem_filter]; exact ⟨mem_univ _, hin⟩

lemma isPlayerInSeg_of_endpoint_mem {t : Nat} {addr : Addr t} {q : Fin 6} {seg : Fin 7}
    {p : PosPlayer t}
    (hmem : playerSrc p ∈ segIntV addr q seg ∨ playerDst p ∈ segIntV addr q seg) :
    IsPlayerInSeg addr q seg p := by
  have hgad : IsPlayerInGadget addr q p := by
    rcases hmem with h | h
    · exact isPlayerInGadget_of_endpoint_mem (Or.inl (segIntV_subset_gadgetIntV addr q seg h))
    · exact isPlayerInGadget_of_endpoint_mem (Or.inr (segIntV_subset_gadgetIntV addr q seg h))
  have hsv_eq : ∀ (seg' : Fin 7) (s : Fin 7),
      subVert addr q seg' s ∈ segIntV addr q seg → seg' = seg := by
    intro seg' s hs
    rw [subVert_eq_ite] at hs
    split_ifs at hs
    · exact absurd hs (gadgetVert_notMem_segIntV addr q q _ seg)
    · exact absurd hs (gadgetVert_notMem_segIntV addr q q _ seg)
    · rw [segIntV, mem_filter] at hs
      rcases hs.2 with ⟨_, _, hseg⟩ | ⟨_, hlt, _⟩; exact hseg; omega
  cases p with
  | roof => cases hgad
  | chord a q' r' =>
    rcases hgad with ⟨ha, hq⟩ | ⟨seg₀, sub₀, hu⟩
    · subst a; subst q'
      exfalso
      rcases hmem with h | h <;> exact gadgetVert_notMem_segIntV addr q q _ seg h
    · have hch : addr.1.1 + 1 < t := by rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a.1.2
      have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg₀, sub₀) a).mp hu
      have hboth := (player_verts_in_block_of_subAddr hsub_ch).1 q'
      rw [blockEndL_child, blockEndR_child] at hboth
      have hseg₀ : seg₀ = seg := by
        by_contra hne
        have hcheck : ∀ u : Fin 8, gadgetVert a q' u ∉ segIntV addr q seg := by
          intro u hmem_s
          rcases hboth u with hc | hL | hR
          · have h1 : gadgetVert a q' u ∈ segIntV addr q seg₀ :=
              subCellIntV_subset_segIntV addr q seg₀ sub₀ (by simp [subCellIntV, hch, hc])
            exact Finset.disjoint_left.mp (segIntV_disjoint addr q hne) h1 hmem_s
          · rw [hL] at hmem_s; exact hne (hsv_eq seg₀ sub₀.castSucc hmem_s)
          · rw [hR] at hmem_s; exact hne (hsv_eq seg₀ sub₀.succ hmem_s)
        rcases hmem with h | h <;> exact hcheck _ h
      subst seg₀
      exact ⟨sub₀, hu⟩
  | floor a q' seg' sub' =>
    rcases hgad with ⟨ha, hq⟩ | ⟨seg₀, sub₀, hu⟩
    · subst a; subst q'
      left
      refine ⟨rfl, rfl, ?_⟩
      rcases hmem with h | h <;> exact hsv_eq seg' _ h
    · right
      have hch : addr.1.1 + 1 < t := by rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a.1.2
      have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg₀, sub₀) a).mp hu
      have hboth := (player_verts_in_block_of_subAddr hsub_ch).2 q' seg'
      rw [blockEndL_child, blockEndR_child] at hboth
      have hseg₀ : seg₀ = seg := by
        by_contra hne
        have hcheck : ∀ s : Fin 7, subVert a q' seg' s ∉ segIntV addr q seg := by
          intro s hmem_s
          rcases hboth s with hc | hL | hR
          · have h1 : subVert a q' seg' s ∈ segIntV addr q seg₀ :=
              subCellIntV_subset_segIntV addr q seg₀ sub₀ (by simp [subCellIntV, hch, hc])
            exact Finset.disjoint_left.mp (segIntV_disjoint addr q hne) h1 hmem_s
          · rw [hL] at hmem_s; exact hne (hsv_eq seg₀ sub₀.castSucc hmem_s)
          · rw [hR] at hmem_s; exact hne (hsv_eq seg₀ sub₀.succ hmem_s)
        rcases hmem with h | h <;> exact hcheck _ h
      subst seg₀
      exact ⟨sub₀, hu⟩

lemma directEdge_touches_segIntV_iff {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7)
    (p : PosPlayer t) :
    edgeTouches (segIntV addr q seg) (directEdge p) ↔ IsPlayerInSeg addr q seg p := by
  unfold directEdge
  rw [edgeTouches_mk]
  constructor
  · exact isPlayerInSeg_of_endpoint_mem
  · intro hin
    cases p with
    | roof => cases hin
    | chord a q' r' =>
      obtain ⟨m, hm | hm⟩ := chord_has_mainIntV a q' r'
      · left; rw [hm, segIntV, mem_filter]; exact ⟨mem_univ _, hin⟩
      · right; rw [hm, segIntV, mem_filter]; exact ⟨mem_univ _, hin⟩
    | floor a q' seg' sub' =>
      obtain ⟨s, hs | hs⟩ := floor_has_subIntV a q' seg' sub'
      · left; rw [hs, segIntV, mem_filter]; exact ⟨mem_univ _, hin⟩
      · right; rw [hs, segIntV, mem_filter]; exact ⟨mem_univ _, hin⟩

lemma directEdge_touches_subCellIntV_iff {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7)
    (sub : Fin 6) (p : PosPlayer t) :
    edgeTouches (subCellIntV addr q seg sub) (directEdge p) ↔
      ∃ hch : addr.1.1 + 1 < t, IsPlayerInBlock (childAddr addr hch (q, seg, sub)) p := by
  unfold subCellIntV
  split_ifs with hch
  · rw [directEdge_touches_blockIntV_iff]
    exact ⟨fun h ↦ ⟨hch, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · simp [edgeTouches, hch]

lemma edgeTouches_gadgetIntV_disjoint {t : Nat} (addr : Addr t) {q₁ q₂ : Fin 6} (hne : q₁ ≠ q₂)
    {e : Sym2 (PosVertex t)} (hedge : e ∈ (posGraph t).edgeSet)
    (h1 : edgeTouches (gadgetIntV addr q₁) e) :
    ¬ edgeTouches (gadgetIntV addr q₂) e := by
  rw [posGraph, edgeSet_fromEdgeSet] at hedge
  rcases hedge.1 with ⟨p, rfl⟩
  rw [directEdge_touches_gadgetIntV_iff] at h1 ⊢
  intro h2
  cases p with
  | roof => cases h1
  | chord a q' _ | floor a q' _ _ =>
    rcases h1 with ⟨heq1, hq1⟩ | ⟨s1, b1, hu1⟩ <;>
    rcases h2 with ⟨heq2, hq2⟩ | ⟨s2, b2, hu2⟩
    · exact hne (hq1.symm.trans hq2)
    · rcases hu2 with ⟨hlt, _⟩; rw [heq1] at hlt; omega
    · rcases hu1 with ⟨hlt, _⟩; rw [heq2] at hlt; omega
    · exact hne (Prod.mk.inj (isUnderStep_unique hu1 hu2)).1

lemma edgeTouches_segIntV_disjoint {t : Nat} (addr : Addr t) (q : Fin 6) {seg₁ seg₂ : Fin 7}
    (hne : seg₁ ≠ seg₂) {e : Sym2 (PosVertex t)} (hedge : e ∈ (posGraph t).edgeSet)
    (h1 : edgeTouches (segIntV addr q seg₁) e) :
    ¬ edgeTouches (segIntV addr q seg₂) e := by
  rw [posGraph, edgeSet_fromEdgeSet] at hedge
  rcases hedge.1 with ⟨p, rfl⟩
  rw [directEdge_touches_segIntV_iff] at h1 ⊢
  intro h2
  cases p with
  | roof => cases h1
  | chord a _ _ =>
    rcases h1 with ⟨b1, hu1⟩
    rcases h2 with ⟨b2, hu2⟩
    exact hne (Prod.mk.inj (Prod.mk.inj (isUnderStep_unique hu1 hu2)).2).1
  | floor a _ _ _ =>
    rcases h1 with ⟨heq1, _, hs1⟩ | ⟨b1, hu1⟩ <;>
    rcases h2 with ⟨heq2, _, hs2⟩ | ⟨b2, hu2⟩
    · exact hne (hs1.symm.trans hs2)
    · rcases hu2 with ⟨hlt, _⟩; rw [heq1] at hlt; omega
    · rcases hu1 with ⟨hlt, _⟩; rw [heq2] at hlt; omega
    · exact hne (Prod.mk.inj (Prod.mk.inj (isUnderStep_unique hu1 hu2)).2).1

lemma edgeTouches_subCellIntV_disjoint {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7)
    {sub₁ sub₂ : Fin 6} (hne : sub₁ ≠ sub₂) {e : Sym2 (PosVertex t)}
    (hedge : e ∈ (posGraph t).edgeSet)
    (h1 : edgeTouches (subCellIntV addr q seg sub₁) e) :
    ¬ edgeTouches (subCellIntV addr q seg sub₂) e := by
  rw [posGraph, edgeSet_fromEdgeSet] at hedge
  rcases hedge.1 with ⟨p, rfl⟩
  rw [directEdge_touches_subCellIntV_iff] at h1 ⊢
  rintro ⟨hch, h2⟩
  rcases h1 with ⟨_, h1⟩
  cases p with
  | roof => cases h1
  | chord a _ _ | floor a _ _ _ =>
    have hu1 := (isUnderStep_iff_childAddr addr hch (q, seg, sub₁) a).mpr h1
    have hu2 := (isUnderStep_iff_childAddr addr hch (q, seg, sub₂) a).mpr h2
    exact hne (Prod.mk.inj (Prod.mk.inj (isUnderStep_unique hu1 hu2)).2).2

/-! ## Section 2: Closed-Set Series Routing Across Sub-Cells and Gadgets -/

/-- Left half of subdivided floor segment `(addr, q, seg)` cut at sub-cell `sub₀ : Fin 6`. -/
def subCellLeftSet {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7) (sub₀ : Fin 6) :
    Set (PosVertex t) :=
  {v | (∃ s : Fin 7, s.1 ≤ sub₀.1 ∧ v = subVert addr q seg s) ∨
       (∃ sub : Fin 6, sub.1 < sub₀.1 ∧ v ∈ subCellIntV addr q seg sub)}

lemma subVert_mem_subCellLeftSet_iff {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7)
    (sub₀ : Fin 6) (s : Fin 7) :
    subVert addr q seg s ∈ subCellLeftSet addr q seg sub₀ ↔ s.1 ≤ sub₀.1 := by
  unfold subCellLeftSet
  constructor
  · rintro (⟨s', hs', heq⟩ | ⟨sub', _, hmem⟩)
    · have := congrArg Fin.val (subVert_injective addr q seg heq)
      omega
    · exfalso
      unfold subCellIntV at hmem
      split_ifs at hmem with hch
      · have h1 := vertexDepth_ge_of_mem_blockIntV hmem
        have h2 : vertexDepth (subVert addr q seg s) ≤ addr.1.1 + 1 := by
          rw [subVert_eq_ite]
          have hg1 := vertexDepth_gadgetVert_le addr q seg.castSucc
          have hg2 := vertexDepth_gadgetVert_le addr q seg.succ
          split_ifs <;> (try simp only [vertexDepth_subIntV]) <;> omega
        dsimp only [childAddr] at h1
        omega
      · simp at hmem
  · intro hle
    exact Or.inl ⟨s, hle, rfl⟩

/-- Any walk whose edges all touch `segIntV addr q seg`, avoid `directEdge (.floor addr q seg sub₀)`,
and avoid `subCellIntV addr q seg sub₀` cannot cross `subCellLeftSet addr q seg sub₀` in either
direction. -/
lemma subCellLeftSet_step_iff {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7) (sub₀ : Fin 6)
    {x y : PosVertex t} (hadj : (posGraph t).Adj x y)
    (htouch : edgeTouches (segIntV addr q seg) s(x, y))
    (hno_dir : s(x, y) ≠ directEdge (.floor addr q seg sub₀))
    (hno_cell : ¬ edgeTouches (subCellIntV addr q seg sub₀) s(x, y)) :
    x ∈ subCellLeftSet addr q seg sub₀ ↔ y ∈ subCellLeftSet addr q seg sub₀ := by
  obtain ⟨p, hp⟩ := posGraph_adj_iff.mp hadj
  rw [hp] at htouch hno_dir hno_cell
  have hin : IsPlayerInSeg addr q seg p :=
    (directEdge_touches_segIntV_iff addr q seg p).mp htouch
  have hmem_p := Sym2.eq_iff.mp hp
  -- Show that either both endpoints of `p` lie in `subCellLeftSet`, or neither does.
  suffices hboth :
      (playerSrc p ∈ subCellLeftSet addr q seg sub₀ ∧
        playerDst p ∈ subCellLeftSet addr q seg sub₀) ∨
      (playerSrc p ∉ subCellLeftSet addr q seg sub₀ ∧
        playerDst p ∉ subCellLeftSet addr q seg sub₀) by
    rcases hmem_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hboth with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  cases p with
  | roof => cases hin
  | chord a q' r' =>
    rcases hin with ⟨sub', hu⟩
    have hch : addr.1.1 + 1 < t := by rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a.1.2
    have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg, sub') a).mp hu
    have hne_sub : sub' ≠ sub₀ := by
      intro rfl
      exact hno_cell ((directEdge_touches_subCellIntV_iff addr q seg sub' _).mpr ⟨hch, hsub_ch⟩)
    have hverts := (player_verts_in_block_of_subAddr hsub_ch).1 q'
    rw [blockEndL_child, blockEndR_child] at hverts
    have hin_iff : ∀ u : Fin 8,
        gadgetVert a q' u ∈ subCellLeftSet addr q seg sub₀ ↔ sub'.1 < sub₀.1 := by
      intro u
      rcases hverts u with hc | hL | hR
      · have hcell : gadgetVert a q' u ∈ subCellIntV addr q seg sub' := by
          simp [subCellIntV, hch, hc]
        constructor
        · rintro (⟨s, _, heq⟩ | ⟨sub₂, hlt₂, hc₂⟩)
          · exfalso
            have h1 := vertexDepth_ge_of_mem_blockIntV hc
            have h2 : vertexDepth (subVert addr q seg s) ≤ addr.1.1 + 1 := by
              rw [subVert_eq_ite]
              have hg1 := vertexDepth_gadgetVert_le addr q seg.castSucc
              have hg2 := vertexDepth_gadgetVert_le addr q seg.succ
              split_ifs <;> (try simp only [vertexDepth_subIntV]) <;> omega
            rw [← heq] at h2; dsimp only [childAddr] at h1; omega
          · by_cases heq₂ : sub' = sub₂
            · subst heq₂; exact hlt₂
            · exact absurd hc₂ (Finset.disjoint_left.mp
                (subCellIntV_disjoint addr q seg heq₂) hcell)
        · intro hlt
          exact Or.inr ⟨sub', hlt, hcell⟩
      · rw [hL, subVert_mem_subCellLeftSet_iff, Fin.val_castSucc]
        have : sub'.1 ≠ sub₀.1 := fun h ↦ hne_sub (Fin.ext h)
        omega
      · rw [hR, subVert_mem_subCellLeftSet_iff, Fin.val_succ]
        omega
    by_cases hlt : sub'.1 < sub₀.1
    · exact Or.inl ⟨(hin_iff _).mpr hlt, (hin_iff _).mpr hlt⟩
    · exact Or.inr ⟨mt (hin_iff _).mp hlt, mt (hin_iff _).mp hlt⟩
  | floor a q' seg' sub' =>
    rcases hin with ⟨rfl, rfl, rfl⟩ | ⟨sub₁, hu⟩
    · have hne_sub : sub' ≠ sub₀ := fun h ↦ hno_dir (by rw [h])
      dsimp only [playerSrc, playerDst]
      rw [subVert_mem_subCellLeftSet_iff, subVert_mem_subCellLeftSet_iff,
        Fin.val_castSucc, Fin.val_succ]
      have : sub'.1 ≠ sub₀.1 := fun h ↦ hne_sub (Fin.ext h)
      by_cases hlt : sub'.1 < sub₀.1
      · left; omega
      · right; omega
    · have hch : addr.1.1 + 1 < t := by rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a.1.2
      have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg, sub₁) a).mp hu
      have hne_sub : sub₁ ≠ sub₀ := by
        intro rfl
        exact hno_cell ((directEdge_touches_subCellIntV_iff addr q seg sub₁ _).mpr ⟨hch, hsub_ch⟩)
      have hverts := (player_verts_in_block_of_subAddr hsub_ch).2 q' seg'
      rw [blockEndL_child, blockEndR_child] at hverts
      have hin_iff : ∀ s : Fin 7,
          subVert a q' seg' s ∈ subCellLeftSet addr q seg sub₀ ↔ sub₁.1 < sub₀.1 := by
        intro s
        rcases hverts s with hc | hL | hR
        · have hcell : subVert a q' seg' s ∈ subCellIntV addr q seg sub₁ := by
            simp [subCellIntV, hch, hc]
          constructor
          · rintro (⟨s₀, _, heq⟩ | ⟨sub₂, hlt₂, hc₂⟩)
            · exfalso
              have h1 := vertexDepth_ge_of_mem_blockIntV hc
              have h2 : vertexDepth (subVert addr q seg s₀) ≤ addr.1.1 + 1 := by
                rw [subVert_eq_ite]
                have hg1 := vertexDepth_gadgetVert_le addr q seg.castSucc
                have hg2 := vertexDepth_gadgetVert_le addr q seg.succ
                split_ifs <;> (try simp only [vertexDepth_subIntV]) <;> omega
              rw [← heq] at h2; dsimp only [childAddr] at h1; omega
            · by_cases heq₂ : sub₁ = sub₂
              · subst heq₂; exact hlt₂
              · exact absurd hc₂ (Finset.disjoint_left.mp
                  (subCellIntV_disjoint addr q seg heq₂) hcell)
          · intro hlt
            exact Or.inr ⟨sub₁, hlt, hcell⟩
        · rw [hL, subVert_mem_subCellLeftSet_iff, Fin.val_castSucc]
          have : sub₁.1 ≠ sub₀.1 := fun h ↦ hne_sub (Fin.ext h)
          omega
        · rw [hR, subVert_mem_subCellLeftSet_iff, Fin.val_succ]
          omega
      by_cases hlt : sub₁.1 < sub₀.1
      · exact Or.inl ⟨(hin_iff _).mpr hlt, (hin_iff _).mpr hlt⟩
      · exact Or.inr ⟨mt (hin_iff _).mp hlt, mt (hin_iff _).mp hlt⟩

/-- Left half of block `addr` cut at gadget `q₀ : Fin 6`. -/
def gadgetLeftSet {t : Nat} (addr : Addr t) (q₀ : Fin 6) : Set (PosVertex t) :=
  {v | (∃ i : Fin 7, i.1 ≤ q₀.1 ∧ v = gadgetChain addr i) ∨
       (∃ q : Fin 6, q.1 < q₀.1 ∧ v ∈ gadgetIntV addr q)}

lemma gadgetChain_mem_gadgetLeftSet_iff {t : Nat} (addr : Addr t) (q₀ : Fin 6) (i : Fin 7) :
    gadgetChain addr i ∈ gadgetLeftSet addr q₀ ↔ i.1 ≤ q₀.1 := by
  unfold gadgetLeftSet
  constructor
  · rintro (⟨i', hi', heq⟩ | ⟨q', _, hmem⟩)
    · have := congrArg Fin.val (gadgetChain_injective addr heq)
      omega
    · exact absurd hmem (gadgetChain_notMem_gadgetIntV addr i q')
  · intro hle
    exact Or.inl ⟨i, hle, rfl⟩

/-- Any step touching `blockIntV addr` that avoids `gadgetIntV addr q₀` preserves membership in
`gadgetLeftSet addr q₀`. -/
lemma gadgetLeftSet_step_iff {t : Nat} (addr : Addr t) (q₀ : Fin 6)
    {x y : PosVertex t} (hadj : (posGraph t).Adj x y)
    (htouch : edgeTouches (blockIntV addr) s(x, y))
    (hno_gad : ¬ edgeTouches (gadgetIntV addr q₀) s(x, y)) :
    x ∈ gadgetLeftSet addr q₀ ↔ y ∈ gadgetLeftSet addr q₀ := by
  obtain ⟨p, hp⟩ := posGraph_adj_iff.mp hadj
  rw [hp] at htouch hno_gad
  have hin : IsPlayerInBlock addr p :=
    (directEdge_touches_blockIntV_iff addr p).mp htouch
  have hmem_p := Sym2.eq_iff.mp hp
  -- Determine the unique gadget `q₁ ≠ q₀` of `addr` containing `p`.
  have hex_q₁ : ∃ q₁ : Fin 6, q₁ ≠ q₀ ∧ IsPlayerInGadget addr q₁ p := by
    cases p with
    | roof => cases hin
    | chord a q' r' =>
      rcases (isSubAddr_iff_eq_or_underStep addr a).mp hin with ha_eq | ⟨⟨q₁, s₁, b₁⟩, hu⟩
      · have ha : a = addr := ha_eq.symm; subst a
        refine ⟨q', ?_, Or.inl ⟨rfl, rfl⟩⟩
        intro rfl
        exact hno_gad ((directEdge_touches_gadgetIntV_iff addr q' _).mpr (Or.inl ⟨rfl, rfl⟩))
      · refine ⟨q₁, ?_, Or.inr ⟨s₁, b₁, hu⟩⟩
        intro rfl
        exact hno_gad ((directEdge_touches_gadgetIntV_iff addr q₁ _).mpr (Or.inr ⟨s₁, b₁, hu⟩))
    | floor a q' seg' sub' =>
      rcases (isSubAddr_iff_eq_or_underStep addr a).mp hin with ha_eq | ⟨⟨q₁, s₁, b₁⟩, hu⟩
      · have ha : a = addr := ha_eq.symm; subst a
        refine ⟨q', ?_, Or.inl ⟨rfl, rfl⟩⟩
        intro rfl
        exact hno_gad ((directEdge_touches_gadgetIntV_iff addr q' _).mpr (Or.inl ⟨rfl, rfl⟩))
      · refine ⟨q₁, ?_, Or.inr ⟨s₁, b₁, hu⟩⟩
        intro rfl
        exact hno_gad ((directEdge_touches_gadgetIntV_iff addr q₁ _).mpr (Or.inr ⟨s₁, b₁, hu⟩))
  obtain ⟨q₁, hne_q, hin_q₁⟩ := hex_q₁
  -- Every endpoint `z` of `p` lies in `gadgetIntV addr q₁ ∪ {gadgetEndL addr q₁, gadgetEndR addr q₁}`.
  have hends_q₁ :
      (playerSrc p ∈ gadgetIntV addr q₁ ∨
        playerSrc p = gadgetEndL addr q₁ ∨ playerSrc p = gadgetEndR addr q₁) ∧
      (playerDst p ∈ gadgetIntV addr q₁ ∨
        playerDst p = gadgetEndL addr q₁ ∨ playerDst p = gadgetEndR addr q₁) := by
    have htouch_q₁ : edgeTouches (gadgetIntV addr q₁) (directEdge p) :=
      (directEdge_touches_gadgetIntV_iff addr q₁ p).mpr hin_q₁
    have hadj_p := posGraph_adj_directEdge p
    rcases (edgeTouches_mk (gadgetIntV addr q₁) (playerSrc p) (playerDst p)).mp htouch_q₁ with hL | hR
    · exact ⟨Or.inl hL, (isTwoTerminal_gadgetIntV addr q₁).adj_subset hL hadj_p⟩
    · exact ⟨(isTwoTerminal_gadgetIntV addr q₁).adj_subset hR hadj_p.symm, Or.inl hR⟩
  have hvert_iff : ∀ z : PosVertex t,
      (z ∈ gadgetIntV addr q₁ ∨ z = gadgetEndL addr q₁ ∨ z = gadgetEndR addr q₁) →
      (z ∈ gadgetLeftSet addr q₀ ↔ q₁.1 < q₀.1) := by
    intro z hz
    rcases hz with hz_in | rfl | rfl
    · constructor
      · rintro (⟨i, _, rfl⟩ | ⟨q₂, hlt₂, hz₂⟩)
        · exact absurd hz_in (gadgetChain_notMem_gadgetIntV addr i q₁)
        · by_cases heq₂ : q₁ = q₂
          · subst heq₂; exact hlt₂
          · exact absurd hz₂ (Finset.disjoint_left.mp (gadgetIntV_disjoint addr heq₂) hz_in)
      · intro hlt
        exact Or.inr ⟨q₁, hlt, hz_in⟩
    · dsimp only [gadgetEndL]
      rw [gadgetChain_mem_gadgetLeftSet_iff, Fin.val_castSucc]
      have : q₁.1 ≠ q₀.1 := fun h ↦ hne_q (Fin.ext h)
      omega
    · dsimp only [gadgetEndR]
      rw [gadgetChain_mem_gadgetLeftSet_iff, Fin.val_succ]
      omega
  have hS := hvert_iff (playerSrc p) hends_q₁.1
  have hD := hvert_iff (playerDst p) hends_q₁.2
  rcases hmem_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hS.trans hD.symm
  · exact hD.trans hS.symm

/-! ## Section 3: Gadget Path Projection and Properness Bridge -/

/-- Partial inverse of `gadgetVert addr q : Fin 8 → PosVertex t`. -/
def invGadgetVert {t : Nat} (addr : Addr t) (q : Fin 6) (v : PosVertex t) : Option Nat :=
  if gadgetVert addr q 0 = v then some 0
  else if gadgetVert addr q 1 = v then some 1
  else if gadgetVert addr q 2 = v then some 2
  else if gadgetVert addr q 3 = v then some 3
  else if gadgetVert addr q 4 = v then some 4
  else if gadgetVert addr q 5 = v then some 5
  else if gadgetVert addr q 6 = v then some 6
  else if gadgetVert addr q 7 = v then some 7
  else none

lemma invGadgetVert_gadgetVert {t : Nat} (addr : Addr t) (q : Fin 6) (u : Fin 8) :
    invGadgetVert addr q (gadgetVert addr q u) = some u.1 := by
  unfold invGadgetVert
  simp only [(gadgetVert_injective addr q).eq_iff]
  fin_cases u <;> decide

lemma eq_gadgetVert_of_invGadgetVert {t : Nat} {addr : Addr t} {q : Fin 6}
    {v : PosVertex t} {n : Nat} (h : invGadgetVert addr q v = some n) :
    ∃ hn : n < 8, gadgetVert addr q ⟨n, hn⟩ = v := by
  unfold invGadgetVert at h
  split_ifs at h with h0 h1 h2 h3 h4 h5 h6 h7 <;> simp only [Option.some.injEq] at h
  · subst h; exact ⟨by decide, h0⟩
  · subst h; exact ⟨by decide, h1⟩
  · subst h; exact ⟨by decide, h2⟩
  · subst h; exact ⟨by decide, h3⟩
  · subst h; exact ⟨by decide, h4⟩
  · subst h; exact ⟨by decide, h5⟩
  · subst h; exact ⟨by decide, h6⟩
  · subst h; exact ⟨by decide, h7⟩

lemma invGadgetVert_inj {t : Nat} {addr : Addr t} {q : Fin 6} {x y : PosVertex t} {n : Nat}
    (hx : invGadgetVert addr q x = some n) (hy : invGadgetVert addr q y = some n) :
    x = y := by
  obtain ⟨hnx, rx⟩ := eq_gadgetVert_of_invGadgetVert hx
  obtain ⟨_, ry⟩ := eq_gadgetVert_of_invGadgetVert hy
  exact rx.symm.trans ry

lemma invGadgetVert_eq_none_of_mem_segIntV {t : Nat} {addr : Addr t} {q : Fin 6}
    {v : PosVertex t} {seg : Fin 7} (hv : v ∈ segIntV addr q seg) :
    invGadgetVert addr q v = none := by
  cases h : invGadgetVert addr q v with
  | none => rfl
  | some n =>
    obtain ⟨hn, rfl⟩ := eq_gadgetVert_of_invGadgetVert h
    exact absurd hv (gadgetVert_notMem_segIntV addr q q ⟨n, hn⟩ seg)

private lemma filterMap_invGadgetVert_seg_append {t : Nat} (addr : Addr t) (q : Fin 6)
    (seg : Fin 7) {u z b : PosVertex t}
    (q_s : (posGraph t).Walk u z) (w₂ : (posGraph t).Walk z b)
    (hq_path : q_s.IsPath)
    (hq_sup : ∀ v ∈ q_s.support, v ∈ segIntV addr q seg ∨ v = z) :
    (q_s.append w₂).support.filterMap (invGadgetVert addr q) =
      w₂.support.filterMap (invGadgetVert addr q) := by
  revert w₂
  induction q_s with
  | nil => intro _; rfl
  | @cons x y z' hadj tail_s ih =>
    intro w₂
    have hnodup := List.nodup_cons.mp hq_path.support_nodup
    have htail_path : tail_s.IsPath := Walk.IsPath.mk' hnodup.2
    have hxz : x ≠ z' := fun h_eq ↦ hnodup.1 (h_eq ▸ Walk.end_mem_support tail_s)
    have hx_seg : x ∈ segIntV addr q seg :=
      (hq_sup x List.mem_cons_self).resolve_right hxz
    have hx_none : invGadgetVert addr q x = none :=
      invGadgetVert_eq_none_of_mem_segIntV hx_seg
    have hsup : ((Walk.cons hadj tail_s).append w₂).support = x :: (tail_s.append w₂).support := rfl
    rw [hsup, List.filterMap_cons_none hx_none]
    exact ih htail_path (fun v hv ↦ hq_sup v (List.mem_cons_of_mem _ hv)) w₂

private lemma edgeOfVerts_chord_pair (r : Fin 4) :
    edgeOfVerts r.1 (r.1 + 4) = some (7 + r.1) ∧
    edgeOfVerts (r.1 + 4) r.1 = some (7 + r.1) := by
  fin_cases r <;> decide

private lemma edgeOfVerts_seg_pair (seg : Fin 7) :
    edgeOfVerts seg.castSucc.1 seg.succ.1 = some seg.1 ∧
    edgeOfVerts seg.succ.1 seg.castSucc.1 = some seg.1 := by
  fin_cases seg <;> decide

private lemma projectGadgetWalk_aux {t : Nat} (addr : Addr t) (q : Fin 6) :
    ∀ (n : Nat) {u v : PosVertex t} {a b : Fin 8}
      (w : (posGraph t).Walk u v),
      u = gadgetVert addr q a →
      v = gadgetVert addr q b →
      w.length ≤ n →
      w.IsPath →
      (∀ e ∈ w.edges, edgeTouches (gadgetIntV addr q) e) →
      let vp := w.support.filterMap (invGadgetVert addr q)
      IsGadgetChain vp ∧
      vp.head? = some a.1 ∧
      vp.getLast? = some b.1 ∧
      (∀ r : Fin 4, (7 + r.1) ∈ edgesOfVPath vp ↔
        directEdge (.chord addr q r) ∈ w.edges) ∧
      (∀ seg : Fin 7, seg.1 ∈ edgesOfVPath vp ↔
        ∃ e ∈ w.edges, edgeTouches (segIntV addr q seg) e) := by
  intro n
  induction n with
  | zero =>
    intro u v a b w hu hv hlen _ _
    cases w with
    | nil =>
      have hab : a = b := gadgetVert_injective addr q (hu.symm.trans hv)
      subst hab; subst hu
      simp [invGadgetVert_gadgetVert, IsGadgetChain, edgesOfVPath]
    | cons _ _ =>
      simp at hlen
  | succ n ih =>
    intro u v a b w hu hv hlen hw htouch
    cases w with
    | nil =>
      have hab : a = b := gadgetVert_injective addr q (hu.symm.trans hv)
      subst hab; subst hu
      simp [invGadgetVert_gadgetVert, IsGadgetChain, edgesOfVPath]
    | @cons _ y _ hadj rest =>
      subst hu; subst hv
      have hnodup := List.nodup_cons.mp hw.support_nodup
      have hrest_path : rest.IsPath := Walk.IsPath.mk' hnodup.2
      have hxy_touch : edgeTouches (gadgetIntV addr q) s(gadgetVert addr q a, y) :=
        htouch _ List.mem_cons_self
      obtain ⟨p, hp⟩ := posGraph_adj_iff.mp hadj
      have hin_gad : IsPlayerInGadget addr q p :=
        (directEdge_touches_gadgetIntV_iff addr q p).mp (hp ▸ hxy_touch)
      -- Split on whether `p` is one of the 4 direct chords `.chord addr q r₀`, or belongs to a floor segment `seg₀`.
      have hp_cases :
          (∃ r₀ : Fin 4, p = .chord addr q r₀) ∨
          (∃ seg₀ : Fin 7, IsPlayerInSeg addr q seg₀ p) := by
        cases p with
        | roof => cases hin_gad
        | chord a' q' r₀ =>
          rcases hin_gad with ⟨rfl, rfl⟩ | ⟨seg₀, sub₀, hu⟩
          · exact Or.inl ⟨r₀, rfl⟩
          · exact Or.inr ⟨seg₀, sub₀, hu⟩
        | floor a' q' seg₀ sub₀ =>
          rcases hin_gad with ⟨rfl, rfl⟩ | ⟨seg₁, sub₁, hu⟩
          · exact Or.inr ⟨seg₀, Or.inl ⟨rfl, rfl, rfl⟩⟩
          · exact Or.inr ⟨seg₁, Or.inr ⟨sub₁, hu⟩⟩
      rcases hp_cases with ⟨r₀, rfl⟩ | ⟨seg₀, hin_seg⟩
      · -- Case 1: direct chord step `p = .chord addr q r₀`.
        have hends := Sym2.eq_iff.mp hp
        dsimp only [playerSrc, playerDst] at hends
        have ha'_ex : ∃ a' : Fin 8, y = gadgetVert addr q a' ∧
            edgeOfVerts a.1 a'.1 = some (7 + r₀.1) := by
          rcases hends with ⟨ha_eq, hy_eq⟩ | ⟨ha_eq, hy_eq⟩
          · have ha_fin := gadgetVert_injective addr q ha_eq
            subst ha_fin
            exact ⟨⟨r₀.1 + 4, by omega⟩, hy_eq, (edgeOfVerts_chord_pair r₀).1⟩
          · have ha_fin := gadgetVert_injective addr q ha_eq
            subst ha_fin
            exact ⟨⟨r₀.1, by omega⟩, hy_eq, (edgeOfVerts_chord_pair r₀).2⟩
        obtain ⟨a', rfl, hev⟩ := ha'_ex
        have hrest_len : rest.length ≤ n := by
          simp only [Walk.length_cons] at hlen; omega
        have hrest_touch : ∀ e ∈ rest.edges, edgeTouches (gadgetIntV addr q) e :=
          fun e he ↦ htouch e (List.mem_cons_of_mem _ he)
        obtain ⟨hc_r, hhead_r, hlast_r, hch_r, hseg_r⟩ :=
          ih rest rfl rfl hrest_len hrest_path hrest_touch
        set vp_rest := rest.support.filterMap (invGadgetVert addr q)
        have hvp_cons :
            (Walk.cons hadj rest).support.filterMap (invGadgetVert addr q) = a.1 :: vp_rest := by
          simp [Walk.support_cons, invGadgetVert_gadgetVert, vp_rest]
        rw [hvp_cons]
        cases hvp_r : vp_rest with
        | nil => simp [hvp_r] at hhead_r
        | cons u₁ tail_r =>
          rw [hvp_r] at hc_r hhead_r hlast_r hch_r hseg_r
          simp only [List.head?_cons, Option.some.injEq] at hhead_r
          subst hhead_r
          have hed_cons :
              edgesOfVPath (a.1 :: a'.1 :: tail_r) =
                (7 + r₀.1) :: edgesOfVPath (a'.1 :: tail_r) := by
            simp [edgesOfVPath, hev]
          refine ⟨⟨a.2, by simp [hev], hc_r⟩, rfl, ?_, ?_, ?_⟩
          · simpa using hlast_r
          · intro r
            rw [hed_cons, List.mem_cons, Walk.edges_cons, List.mem_cons, hp]
            constructor
            · rintro (heq | hmem_t)
              · have hr : r = r₀ := Fin.ext (by omega)
                exact Or.inl (by rw [hr])
              · exact Or.inr ((hch_r r).mp hmem_t)
            · rintro (heq | hmem_t)
              · have hr : r = r₀ := by
                  have hinj := directEdge_injective heq
                  cases hinj; rfl
                exact Or.inl (by rw [hr])
              · exact Or.inr ((hch_r r).mpr hmem_t)
          · intro seg
            rw [hed_cons, List.mem_cons, Walk.edges_cons]
            have hne_num : seg.1 ≠ 7 + r₀.1 := by omega
            have hnot_xy : ¬ edgeTouches (segIntV addr q seg) (directEdge (.chord addr q r₀)) := by
              rw [directEdge_touches_segIntV_iff]
              rintro ⟨_, hlt, _⟩
              omega
            constructor
            · rintro (heq | hmem_t)
              · exact absurd heq hne_num
              · obtain ⟨e, he, het⟩ := (hseg_r seg).mp hmem_t
                exact ⟨e, List.mem_cons_of_mem _ he, het⟩
            · rintro ⟨e, he_cons, het⟩
              rcases List.mem_cons.mp he_cons with rfl | he_rest
              · rw [hp] at het; exact absurd het hnot_xy
              · exact Or.inr ((hseg_r seg).mpr ⟨e, he_rest, het⟩)
      · -- Case 2: floor segment traversal through `segIntV addr q seg₀`.
        have hxy_seg : edgeTouches (segIntV addr q seg₀) s(gadgetVert addr q a, y) := by
          rw [hp, directEdge_touches_segIntV_iff]
          exact hin_seg
        have ha_not_seg : gadgetVert addr q a ∉ segIntV addr q seg₀ :=
          gadgetVert_notMem_segIntV addr q q a seg₀
        have hb_not_seg : gadgetVert addr q b ∉ segIntV addr q seg₀ :=
          gadgetVert_notMem_segIntV addr q q b seg₀
        have hy_seg : y ∈ segIntV addr q seg₀ :=
          ((edgeTouches_mk _ _ _).mp hxy_seg).resolve_left ha_not_seg
        have ha_bd : a = seg₀.castSucc ∨ a = seg₀.succ := by
          rcases (isTwoTerminal_segIntV addr q seg₀).adj_subset hy_seg hadj.symm with ha_in | hL | hR
          · exact absurd ha_in ha_not_seg
          · exact Or.inl (gadgetVert_injective addr q hL)
          · exact Or.inr (gadgetVert_injective addr q hR)
        obtain ⟨z, hz_bd, q_seg, w₂, hrest_eq, hq_ed, hq_sup⟩ :=
          prefix_exit_of_mem (isTwoTerminal_segIntV addr q seg₀) rest hy_seg hb_not_seg
        have hz_ne_x : z ≠ gadgetVert addr q a := by
          intro h_eq
          subst z
          have hx_in_rest : gadgetVert addr q a ∈ rest.support := by
            rw [hrest_eq, Walk.support_append]
            exact List.mem_append_left _ (Walk.end_mem_support q_seg)
          exact hnodup.1 hx_in_rest
        have ha'_ex : ∃ a' : Fin 8, z = gadgetVert addr q a' ∧
            edgeOfVerts a.1 a'.1 = some seg₀.1 := by
          rcases hz_bd with rfl | rfl <;> rcases ha_bd with rfl | rfl
          · exact absurd rfl hz_ne_x
          · exact ⟨seg₀.castSucc, rfl, (edgeOfVerts_seg_pair seg₀).2⟩
          · exact ⟨seg₀.succ, rfl, (edgeOfVerts_seg_pair seg₀).1⟩
          · exact absurd rfl hz_ne_x
        obtain ⟨a', hza', hev⟩ := ha'_ex
        subst hza'
        have hq_path : q_seg.IsPath := isPath_of_append_left (hrest_eq ▸ hrest_path)
        have hw₂_path : w₂.IsPath := isPath_of_append_right (hrest_eq ▸ hrest_path)
        have hw₂_len : w₂.length ≤ n := by
          have hlen_app : rest.length = q_seg.length + w₂.length := by
            rw [hrest_eq, Walk.length_append]
          simp only [Walk.length_cons] at hlen
          omega
        have hw₂_touch : ∀ e ∈ w₂.edges, edgeTouches (gadgetIntV addr q) e := by
          intro e he
          apply htouch e
          rw [Walk.edges_cons, hrest_eq, Walk.edges_append]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ he)
        obtain ⟨hc_2, hhead_2, hlast_2, hch_2, hseg_2⟩ :=
          ih w₂ rfl rfl hw₂_len hw₂_path hw₂_touch
        set vp_2 := w₂.support.filterMap (invGadgetVert addr q)
        have hvp_eq :
            (Walk.cons hadj rest).support.filterMap (invGadgetVert addr q) = a.1 :: vp_2 := by
          rw [Walk.support_cons, List.filterMap_cons_some (invGadgetVert_gadgetVert addr q a),
            hrest_eq, filterMap_invGadgetVert_seg_append addr q seg₀ q_seg w₂ hq_path hq_sup]
        rw [hvp_eq]
        cases hvp2 : vp_2 with
        | nil => simp [hvp2] at hhead_2
        | cons u₁ tail_2 =>
          rw [hvp2] at hc_2 hhead_2 hlast_2 hch_2 hseg_2
          simp only [List.head?_cons, Option.some.injEq] at hhead_2
          subst hhead_2
          have hed_cons :
              edgesOfVPath (a.1 :: a'.1 :: tail_2) =
                seg₀.1 :: edgesOfVPath (a'.1 :: tail_2) := by
            simp [edgesOfVPath, hev]
          refine ⟨⟨a.2, by simp [hev], hc_2⟩, rfl, ?_, ?_, ?_⟩
          · simpa using hlast_2
          · intro r
            rw [hed_cons, List.mem_cons, Walk.edges_cons, hrest_eq, Walk.edges_append]
            have hne_num : 7 + r.1 ≠ seg₀.1 := by omega
            have hnot_ch_seg :
                ¬ edgeTouches (segIntV addr q seg₀) (directEdge (.chord addr q r)) := by
              rw [directEdge_touches_segIntV_iff]
              rintro ⟨_, hlt, _⟩
              omega
            constructor
            · rintro (heq | hmem_2)
              · exact absurd heq hne_num
              · exact List.mem_cons_of_mem _ (List.mem_append_right _ ((hch_2 r).mp hmem_2))
            · intro hmem_all
              rcases List.mem_cons.mp hmem_all with heq_xy | hmem_app
              · exfalso; rw [← heq_xy] at hxy_seg; exact hnot_ch_seg hxy_seg
              · rcases List.mem_append.mp hmem_app with hmem_q | hmem_2
                · exact absurd (hq_ed _ hmem_q) hnot_ch_seg
                · exact Or.inr ((hch_2 r).mpr hmem_2)
          · intro seg
            rw [hed_cons, List.mem_cons, Walk.edges_cons, hrest_eq, Walk.edges_append]
            constructor
            · rintro (heq | hmem_2)
              · have hseg_eq : seg = seg₀ := Fin.ext heq
                subst hseg_eq
                exact ⟨s(gadgetVert addr q a, y), List.mem_cons_self, hxy_seg⟩
              · obtain ⟨e, he, het⟩ := (hseg_2 seg).mp hmem_2
                exact ⟨e, List.mem_cons_of_mem _ (List.mem_append_right _ he), het⟩
            · rintro ⟨e, he_all, het⟩
              by_cases hseg_eq : seg = seg₀
              · subst hseg_eq; exact Or.inl rfl
              · right
                rcases List.mem_cons.mp he_all with rfl | he_app
                · exfalso
                  exact edgeTouches_segIntV_disjoint addr q (Ne.symm hseg_eq)
                    ((posGraph t).mem_edgeSet.mpr hadj) hxy_seg het
                · rcases List.mem_append.mp he_app with he_q | he_2
                  · exfalso
                    exact edgeTouches_segIntV_disjoint addr q (Ne.symm hseg_eq)
                      (Walk.edges_subset_edgeSet q_seg he_q) (hq_ed e he_q) het
                  · exact (hseg_2 seg).mpr ⟨e, he_2, het⟩

/-- Projection of a gadget-confined simple path `P : (posGraph t).Path (gadgetVert addr q a) (gadgetVert addr q b)`
onto its duplicate-free macro-vertex sequence `vp ∈ genVPaths a.1 b.1`. -/
def projectGadgetPath {t : Nat} (addr : Addr t) (q : Fin 6) {u v : PosVertex t}
    (P : (posGraph t).Path u v) : List Nat :=
  P.1.support.filterMap (invGadgetVert addr q)

theorem projectGadgetPath_spec {t : Nat} (addr : Addr t) (q : Fin 6) {a b : Fin 8}
    (P : (posGraph t).Path (gadgetVert addr q a) (gadgetVert addr q b))
    (htouch : ∀ e ∈ P.1.edges, edgeTouches (gadgetIntV addr q) e) :
    let vp := projectGadgetPath addr q P
    vp ∈ genVPaths a.1 b.1 ∧
    vp.Nodup ∧
    (∀ r : Fin 4, (7 + r.1) ∈ edgesOfVPath vp ↔
      directEdge (.chord addr q r) ∈ P.1.edges) ∧
    (∀ seg : Fin 7, seg.1 ∈ edgesOfVPath vp ↔
      ∃ e ∈ P.1.edges, edgeTouches (segIntV addr q seg) e) := by
  have hnodup : (projectGadgetPath addr q P).Nodup :=
    P.2.support_nodup.filterMap (fun _ _ _ hx hy ↦ invGadgetVert_inj hx hy)
  obtain ⟨hc, hhead, hlast, hch, hseg⟩ :=
    projectGadgetWalk_aux addr q P.1.length P.1 rfl rfl (le_refl _) P.2 htouch
  exact ⟨mem_genVPaths hc hnodup hhead hlast, hnodup, hch, hseg⟩

/-- Any two simple paths `P₁, P₂` supported on edges of equilibrium strategies `σ i₁` and `σ i₂`
project to `vpathProper`-compatible macro-vertex paths. -/
theorem vpathProper_projectGadgetPath {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ)
    (addr : Addr t) (q : Fin 6) {i₁ i₂ : PosPlayer t}
    {u₁ v₁ u₂ v₂ : PosVertex t}
    (P₁ : (posGraph t).Path u₁ v₁) (P₂ : (posGraph t).Path u₂ v₂)
    (hP₁ : ∀ e ∈ P₁.1.edges, e ∈ (σ i₁).1.edges)
    (hP₂ : ∀ e ∈ P₂.1.edges, e ∈ (σ i₂).1.edges) :
    vpathProper (projectGadgetPath addr q P₁) (projectGadgetPath addr q P₂) = true := by
  let G := posGame t ε h0 h1
  apply vpathProper_of_betweenList_eq
  intro u hu1 w hw2 hu2 hw1
  obtain ⟨x₁, hx₁_sup, hx₁_inv⟩ := List.mem_filterMap.mp hu1
  obtain ⟨x₂, hx₂_sup, hx₂_inv⟩ := List.mem_filterMap.mp hu2
  have hx_eq : x₁ = x₂ := invGadgetVert_inj hx₁_inv hx₂_inv
  subst hx_eq
  obtain ⟨y₁, hy₁_sup, hy₁_inv⟩ := List.mem_filterMap.mp hw1
  obtain ⟨y₂, hy₂_sup, hy₂_inv⟩ := List.mem_filterMap.mp hw2
  have hy_eq : y₁ = y₂ := invGadgetVert_inj hy₁_inv hy₂_inv
  subst hy_eq
  obtain ⟨Q₁, hQ₁_ed, hQ₁_sup⟩ := subpath_of_betweenList P₁ hx₁_sup hy₁_sup
  obtain ⟨Q₂, hQ₂_ed, hQ₂_sup⟩ := subpath_of_betweenList P₂ hx₂_sup hy₂_sup
  have hQ_eq : Q₁ = Q₂ := by
    apply G.nash_subpath_eq (posGame_cost_pos h0 h1) hNash Q₁ Q₂
    · intro e he
      apply mem_union_left
      exact (G.mem_pathEdgeFinset _ _).mpr (hP₁ e (hQ₁_ed e ((G.mem_pathEdgeFinset _ _).mp he)))
    · intro e he
      apply mem_union_right
      exact (G.mem_pathEdgeFinset _ _).mpr (hP₂ e (hQ₂_ed e ((G.mem_pathEdgeFinset _ _).mp he)))
  have hsup_eq : betweenList x₁ y₁ P₁.1.support = betweenList x₁ y₁ P₂.1.support := by
    rw [← hQ₁_sup, ← hQ₂_sup, hQ_eq]
  have hmap := congrArg (List.filterMap (invGadgetVert addr q)) hsup_eq
  rw [betweenList_filterMap (invGadgetVert addr q) hx₁_inv hy₁_inv
        (fun z hz ↦ invGadgetVert_inj hz hx₁_inv)
        (fun z hz ↦ invGadgetVert_inj hz hy₁_inv),
      betweenList_filterMap (invGadgetVert addr q) hx₁_inv hy₁_inv
        (fun z hz ↦ invGadgetVert_inj hz hx₁_inv)
        (fun z hz ↦ invGadgetVert_inj hz hy₁_inv)] at hmap
  exact hmap

/-! ## Section 4: Block Invariant and Floor Sub-Edge Non-Increasingness -/

/-- External players crossing `blockIntV addr` under profile `σ`. -/
noncomputable def extPlayers {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (σ : (posGame t ε h0 h1).Profile) (addr : Addr t) : Finset (PosPlayer t) :=
  univ.filter fun p ↦
    ¬ IsPlayerInBlock addr p ∧
    ∃ e ∈ (σ p).1.edges, edgeTouches (blockIntV addr) e

/-- External players crossing `gadgetIntV addr q` under profile `σ`. -/
noncomputable def gadgetExtPlayers {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (σ : (posGame t ε h0 h1).Profile) (addr : Addr t) (q : Fin 6) : Finset (PosPlayer t) :=
  univ.filter fun p ↦
    ¬ IsPlayerInGadget addr q p ∧
    ∃ e ∈ (σ p).1.edges, edgeTouches (gadgetIntV addr q) e

/-- Bottom-up inductive invariant (Bilò–Caragiannis–Fanelli–Monaco Lemma 1) at block `addr`. -/
structure BlockInvariant {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (σ : (posGame t ε h0 h1).Profile) (addr : Addr t) : Prop where
  confined :
    ∀ p : PosPlayer t, IsPlayerInBlock addr p →
      ∀ e ∈ (σ p).1.edges, edgeTouches (blockIntV addr) e
  floor_choice :
    ∀ (q : Fin 6) (seg : Fin 7) (sub : Fin 6),
      let F := PosPlayer.floor addr q seg sub
      directEdge F ∈ (posGame t ε h0 h1).pathEdgeFinset (σ F) ∨
        ∃ hch : addr.1.1 + 1 < t,
          ∀ e ∈ (σ F).1.edges,
            edgeTouches (blockIntV (childAddr addr hch (q, seg, sub))) e
  vacuum_chords :
    extPlayers h0 h1 σ addr = ∅ →
      ∀ (q : Fin 6) (r : Fin 4),
        directEdge (.chord addr q r) ∈
          (posGame t ε h0 h1).pathEdgeFinset (σ (.chord addr q r))
  ext_cost_gt :
    ∀ p ∈ extPlayers h0 h1 σ addr,
      blockScale ε addr / ((extPlayers h0 h1 σ addr).card : ℝ) <
        ∑ e ∈ ((posGame t ε h0 h1).pathEdgeFinset (σ p)).filter
            (edgeTouches (blockIntV addr)),
          (posGame t ε h0 h1).cost e / ((posGame t ε h0 h1).edgeLoad σ e : ℝ)

lemma walk_crosses_subCell {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7) (sub : Fin 6)
    {u v : PosVertex t} (w : (posGraph t).Walk u v)
    (htouch : ∀ e ∈ w.edges, edgeTouches (segIntV addr q seg) e)
    (hu : u ∈ subCellLeftSet addr q seg sub)
    (hv : v ∉ subCellLeftSet addr q seg sub) :
    directEdge (.floor addr q seg sub) ∈ w.edges ∨
      ∃ e ∈ w.edges, edgeTouches (subCellIntV addr q seg sub) e := by
  by_contra hnot
  rcases not_or.mp hnot with ⟨hno_d, hno_c⟩
  have hv_mem : v ∈ subCellLeftSet addr q seg sub := by
    apply walk_closed_mem w _ hu
    intro x y hxy hx
    have hadj : (posGraph t).Adj x y :=
      (posGraph t).mem_edgeSet.mp (Walk.edges_subset_edgeSet w hxy)
    exact (subCellLeftSet_step_iff addr q seg sub hadj (htouch _ hxy)
      (fun hd ↦ hno_d (hd ▸ hxy)) (fun hc ↦ hno_c ⟨s(x, y), hxy, hc⟩)).mp hx
  exact hv hv_mem

lemma walk_crosses_gadget {t : Nat} (addr : Addr t) (q : Fin 6)
    {u v : PosVertex t} (w : (posGraph t).Walk u v)
    (htouch : ∀ e ∈ w.edges, edgeTouches (blockIntV addr) e)
    (hu : u ∈ gadgetLeftSet addr q)
    (hv : v ∉ gadgetLeftSet addr q) :
    ∃ e ∈ w.edges, edgeTouches (gadgetIntV addr q) e := by
  by_contra hnot
  have hv_mem : v ∈ gadgetLeftSet addr q := by
    apply walk_closed_mem w _ hu
    intro x y hxy hx
    have hadj : (posGraph t).Adj x y :=
      (posGraph t).mem_edgeSet.mp (Walk.edges_subset_edgeSet w hxy)
    exact (gadgetLeftSet_step_iff addr q hadj (htouch _ hxy)
      (fun hg ↦ hnot ⟨s(x, y), hxy, hg⟩)).mp hx
  exact hv hv_mem

/-- Helper: any two simple paths with different edge-touching predicates on a non-empty terminal
pair cannot both be sub-paths of equilibrium strategies. -/
lemma nash_disjoint_subpaths_false {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ)
    {i j : PosPlayer t} {L R : PosVertex t} (hne : L ≠ R) (I : Finset (PosVertex t))
    (Q_out Q_in : (posGraph t).Path L R)
    (hout_sub : ∀ e ∈ Q_out.1.edges, e ∈ (σ i).1.edges)
    (hin_sub : ∀ e ∈ Q_in.1.edges, e ∈ (σ j).1.edges)
    (hout_no : ∀ e ∈ Q_out.1.edges, ¬ edgeTouches I e)
    (hin_yes : ∀ e ∈ Q_in.1.edges, edgeTouches I e) :
    False := by
  let G := posGame t ε h0 h1
  have hQ_eq : Q_out = Q_in := by
    apply G.nash_subpath_eq (posGame_cost_pos h0 h1) hNash Q_out Q_in
    · intro e he
      exact mem_union_left _ ((G.mem_pathEdgeFinset _ _).mpr
        (hout_sub e ((G.mem_pathEdgeFinset _ _).mp he)))
    · intro e he
      exact mem_union_right _ ((G.mem_pathEdgeFinset _ _).mpr
        (hin_sub e ((G.mem_pathEdgeFinset _ _).mp he)))
  rcases Q_out with ⟨wq, hpath⟩
  cases wq with
  | nil => exact hne rfl
  | @cons _ v _ _ _ =>
    have hno := hout_no s(L, v) List.mem_cons_self
    have hyes : edgeTouches I s(L, v) := by
      have hm : s(L, v) ∈ Q_in.1.edges := by rw [← hQ_eq]; exact List.mem_cons_self
      exact hin_yes s(L, v) hm
    exact hno hyes

/-- Floor sub-edge non-increasingness at `addr` assuming child `BlockInvariant` holds for all child
blocks under `addr`. -/
theorem floor_choice_step {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    {σ : (posGame t ε h0 h1).Profile} (hNash : (posGame t ε h0 h1).IsPureNash σ)
    (addr : Addr t)
    (hchild : ∀ (q' : Fin 6) (seg' : Fin 7) (sub' : Fin 6) (hch : addr.1.1 + 1 < t),
      BlockInvariant h0 h1 σ (childAddr addr hch (q', seg', sub')))
    (q : Fin 6) (seg : Fin 7) (sub₀ : Fin 6) :
    let F₀ := PosPlayer.floor addr q seg sub₀
    directEdge F₀ ∈ (posGame t ε h0 h1).pathEdgeFinset (σ F₀) ∨
      ∃ hch : addr.1.1 + 1 < t,
        ∀ e ∈ (σ F₀).1.edges,
          edgeTouches (blockIntV (childAddr addr hch (q, seg, sub₀))) e := by
  let G := posGame t ε h0 h1
  set F₀ := PosPlayer.floor addr q seg sub₀
  by_cases hdir₀ : directEdge F₀ ∈ G.pathEdgeFinset (σ F₀)
  · exact Or.inl hdir₀
  by_cases htouch_c₀ : ∃ e ∈ (σ F₀).1.edges, edgeTouches (subCellIntV addr q seg sub₀) e
  · right
    rcases htouch_c₀ with ⟨e₀, he₀, het₀⟩
    unfold subCellIntV at het₀
    split_ifs at het₀ with hch
    · refine ⟨hch, ?_⟩
      set child₀ := childAddr addr hch (q, seg, sub₀)
      have hTT₀ : IsTwoTerminal (posGraph t) (blockIntV child₀) (G.src F₀) (G.dst F₀) := by
        simpa only [G, posGame, F₀, child₀, playerSrc, playerDst,
          blockEndL_child, blockEndR_child] using isTwoTerminal_blockIntV child₀
      obtain ⟨Q₀, hQ₀_ed, _⟩ :=
        hTT₀.extract_crossing (σ F₀) hTT₀.left_notMem hTT₀.right_notMem ⟨e₀, he₀, het₀⟩
      have hF₀_eq : σ F₀ = Q₀ := by
        apply G.nash_subpath_eq (posGame_cost_pos h0 h1) (i := F₀) (j := F₀) hNash (σ F₀) Q₀
        · intro e he; exact mem_union_left _ he
        · intro e he
          exact mem_union_left _ ((G.mem_pathEdgeFinset _ _).mpr
            ((hQ₀_ed e ((G.mem_pathEdgeFinset _ _).mp he)).1))
      intro e he
      rw [hF₀_eq] at he
      exact (hQ₀_ed e he).2
    · simp [edgeTouches] at het₀
  -- Neither `directEdge F₀` nor `subCellIntV addr q seg sub₀` is used by `σ F₀`; derive a contradiction!
  exfalso
  have hno_dir₀ : directEdge F₀ ∉ (σ F₀).1.edges := by
    simpa only [G.mem_pathEdgeFinset] using hdir₀
  have hTT_seg := isTwoTerminal_segIntV addr q seg
  -- `σ F₀` must use at least one edge not touching `segIntV addr q seg`.
  have hex_out : ∃ e ∈ (σ F₀).1.edges, ¬ edgeTouches (segIntV addr q seg) e := by
    by_contra hall_not
    have hall_in : ∀ e ∈ (σ F₀).1.edges, edgeTouches (segIntV addr q seg) e :=
      fun e he ↦ Classical.not_not.mp fun hn ↦ hall_not ⟨e, he, hn⟩
    have hsrc_L : G.src F₀ ∈ subCellLeftSet addr q seg sub₀ := by
      dsimp only [G, posGame, F₀, playerSrc]
      rw [subVert_mem_subCellLeftSet_iff, Fin.val_castSucc]
    have hdst_notL : G.dst F₀ ∉ subCellLeftSet addr q seg sub₀ := by
      dsimp only [G, posGame, F₀, playerDst]
      rw [subVert_mem_subCellLeftSet_iff, Fin.val_succ]
      omega
    rcases walk_crosses_subCell addr q seg sub₀ (σ F₀).1 hall_in hsrc_L hdst_notL with hd | hc
    · exact hno_dir₀ hd
    · exact htouch_c₀ hc
  -- Extract escape path `Q_esc` of `σ F₀` between `subVert 0` and `subVert 6`.
  have hF_in_seg : ∀ sub : Fin 6,
      (G.src (.floor addr q seg sub) ∈ segIntV addr q seg ∨
        G.src (.floor addr q seg sub) = gadgetVert addr q seg.castSucc ∨
        G.src (.floor addr q seg sub) = gadgetVert addr q seg.succ) ∧
      (G.dst (.floor addr q seg sub) ∈ segIntV addr q seg ∨
        G.dst (.floor addr q seg sub) = gadgetVert addr q seg.castSucc ∨
        G.dst (.floor addr q seg sub) = gadgetVert addr q seg.succ) ∧
      (G.src (.floor addr q seg sub) ∈ segIntV addr q seg ∨
        G.dst (.floor addr q seg sub) ∈ segIntV addr q seg) := by
    intro sub
    have h1 : ∀ s : Fin 7,
        subVert addr q seg s ∈ segIntV addr q seg ∨
          subVert addr q seg s = gadgetVert addr q seg.castSucc ∨
          subVert addr q seg s = gadgetVert addr q seg.succ := by
      intro s
      rw [subVert_eq_ite]
      split_ifs
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · left; rw [segIntV, mem_filter]; exact ⟨mem_univ _, Or.inl ⟨rfl, rfl, rfl⟩⟩
    refine ⟨h1 sub.castSucc, h1 sub.succ, ?_⟩
    obtain ⟨s, hs | hs⟩ := floor_has_subIntV addr q seg sub
    · left; dsimp only [G, posGame]; rw [hs, segIntV, mem_filter]
      exact ⟨mem_univ _, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · right; dsimp only [G, posGame]; rw [hs, segIntV, mem_filter]
      exact ⟨mem_univ _, Or.inl ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨Q_esc, hQesc⟩ :=
    hTT_seg.extract_escape (σ F₀) (hF_in_seg sub₀).1 (hF_in_seg sub₀).2.1
      (hF_in_seg sub₀).2.2 hex_out
  -- No player outside `IsPlayerInSeg addr q seg` can touch `segIntV addr q seg`.
  have hno_ext_seg : ∀ p : PosPlayer t,
      (∃ e ∈ (σ p).1.edges, edgeTouches (segIntV addr q seg) e) →
        IsPlayerInSeg addr q seg p := by
    intro p hex_p
    by_contra hnot_p
    have hs_not : G.src p ∉ segIntV addr q seg := fun h ↦
      hnot_p (isPlayerInSeg_of_endpoint_mem (Or.inl h))
    have hd_not : G.dst p ∉ segIntV addr q seg := fun h ↦
      hnot_p (isPlayerInSeg_of_endpoint_mem (Or.inr h))
    obtain ⟨Q_in, hQin_ed, _⟩ := hTT_seg.extract_crossing (σ p) hs_not hd_not hex_p
    exact nash_disjoint_subpaths_false h0 h1 hNash hTT_seg.ne (segIntV addr q seg) Q_esc Q_in
      (fun e he ↦ (hQesc e he).1) (fun e he ↦ (hQin_ed e he).1)
      (fun e he ↦ (hQesc e he).2) (fun e he ↦ (hQin_ed e he).2)
  -- `σ F₀` must cross every other sub-cell `sub₁ ≠ sub₀`.
  have hcross_other : ∀ sub₁ : Fin 6, sub₁ ≠ sub₀ →
      directEdge (.floor addr q seg sub₁) ∈ (σ F₀).1.edges ∨
        ∃ e ∈ (σ F₀).1.edges, edgeTouches (subCellIntV addr q seg sub₁) e := by
    intro sub₁ hne₁
    obtain ⟨e_out, he_out, hnot_out⟩ := hex_out
    have hv_ex : ∃ v_out ∈ (σ F₀).1.support, v_out ∉ segIntV addr q seg := by
      induction e_out using Sym2.ind with
      | _ u₀ v₀ =>
        refine ⟨u₀, Walk.fst_mem_support_of_mem_edges (σ F₀).1 he_out, ?_⟩
        intro hu₀
        exact hnot_out ((edgeTouches_mk _ u₀ v₀).mpr (Or.inl hu₀))
    obtain ⟨v_out, hv_sup, hv_not⟩ := hv_ex
    let w₀ : (posGraph t).Walk (playerSrc F₀) (playerDst F₀) := (σ F₀).1
    let w_pre : (posGraph t).Walk (playerSrc F₀) v_out := w₀.takeUntil v_out hv_sup
    let w_suf : (posGraph t).Walk v_out (playerDst F₀) := w₀.dropUntil v_out hv_sup
    have hw_spec : w_pre.append w_suf = w₀ := Walk.take_spec w₀ hv_sup
    have hpre_sub : ∀ e ∈ w_pre.edges, e ∈ (σ F₀).1.edges := by
      intro e he
      have : e ∈ w₀.edges := by rw [← hw_spec, Walk.edges_append]; exact List.mem_append_left _ he
      exact this
    have hsuf_sub : ∀ e ∈ w_suf.edges, e ∈ (σ F₀).1.edges := by
      intro e he
      have : e ∈ w₀.edges := by rw [← hw_spec, Walk.edges_append]; exact List.mem_append_right _ he
      exact this
    have hne_val : sub₁.1 ≠ sub₀.1 := fun h ↦ hne₁ (Fin.ext h)
    by_cases hlt : sub₁.1 < sub₀.1
    · have hsrc_in : G.src F₀ ∈ segIntV addr q seg := by
        dsimp only [G, posGame, F₀, playerSrc]
        rw [subVert_eq_ite]
        have h1 : sub₀.castSucc.1 ≠ 0 := by simp only [Fin.val_castSucc]; omega
        have h2 : sub₀.castSucc.1 ≠ 6 := by simp only [Fin.val_castSucc]; omega
        simp only [h1, h2, ↓reduceDIte, segIntV, mem_filter, mem_univ, true_and]
        exact Or.inl ⟨rfl, rfl, rfl⟩
      obtain ⟨b_L, hb_L, q_L, _, hpre_eq, hqL_ed, _⟩ :=
        prefix_exit_of_mem hTT_seg w_pre hsrc_in hv_not
      have hqL_in_F₀ : ∀ e ∈ q_L.edges, e ∈ (σ F₀).1.edges := by
        intro e he; apply hpre_sub; rw [hpre_eq, Walk.edges_append]; exact List.mem_append_left _ he
      have hb_eq : b_L = subVert addr q seg 0 := by
        rcases hb_L with rfl | rfl
        · rfl
        · exfalso
          have hL0 : G.src F₀ ∈ subCellLeftSet addr q seg sub₀ := by
            dsimp only [G, posGame, F₀, playerSrc]
            rw [subVert_mem_subCellLeftSet_iff, Fin.val_castSucc]
          have hR0 : gadgetVert addr q seg.succ ∉ subCellLeftSet addr q seg sub₀ := by
            rw [← subVert_six, subVert_mem_subCellLeftSet_iff]; omega
          rcases walk_crosses_subCell addr q seg sub₀ q_L hqL_ed hL0 hR0 with hd | ⟨e, he, hc⟩
          · exact hno_dir₀ (hqL_in_F₀ _ hd)
          · exact htouch_c₀ ⟨e, hqL_in_F₀ _ he, hc⟩
      subst hb_eq
      have h0_L1 : subVert addr q seg 0 ∈ subCellLeftSet addr q seg sub₁ := by
        rw [subVert_mem_subCellLeftSet_iff]; omega
      have hsrc_notL1 : G.src F₀ ∉ subCellLeftSet addr q seg sub₁ := by
        dsimp only [G, posGame, F₀, playerSrc]
        rw [subVert_mem_subCellLeftSet_iff, Fin.val_castSucc]; omega
      have hrev_ed : ∀ e ∈ q_L.reverse.edges, edgeTouches (segIntV addr q seg) e := by
        intro e he; rw [Walk.edges_reverse, List.mem_reverse] at he; exact hqL_ed e he
      rcases walk_crosses_subCell addr q seg sub₁ q_L.reverse hrev_ed h0_L1 hsrc_notL1 with
        hd | ⟨e, he, hc⟩
      · rw [Walk.edges_reverse, List.mem_reverse] at hd
        exact Or.inl (hqL_in_F₀ _ hd)
      · rw [Walk.edges_reverse, List.mem_reverse] at he
        exact Or.inr ⟨e, hqL_in_F₀ _ he, hc⟩
    · have hgt : sub₀.1 < sub₁.1 := by omega
      have hdst_in : G.dst F₀ ∈ segIntV addr q seg := by
        dsimp only [G, posGame, F₀, playerDst]
        rw [subVert_eq_ite]
        have h1 : sub₀.succ.1 ≠ 0 := by simp only [Fin.val_succ]; omega
        have h2 : sub₀.succ.1 ≠ 6 := by simp only [Fin.val_succ]; omega
        simp only [h1, h2, ↓reduceDIte, segIntV, mem_filter, mem_univ, true_and]
        exact Or.inl ⟨rfl, rfl, rfl⟩
      obtain ⟨b_R, hb_R, q_R, _, hsuf_eq, hqR_ed, _⟩ :=
        prefix_exit_of_mem hTT_seg w_suf.reverse hdst_in hv_not
      have hqR_in_F₀ : ∀ e ∈ q_R.edges, e ∈ (σ F₀).1.edges := by
        intro e he
        have he_rev : e ∈ w_suf.reverse.edges := by
          rw [hsuf_eq, Walk.edges_append]; exact List.mem_append_left _ he
        rw [Walk.edges_reverse, List.mem_reverse] at he_rev
        exact hsuf_sub e he_rev
      have hb_eq : b_R = subVert addr q seg 6 := by
        rcases hb_R with rfl | rfl
        · exfalso
          have hL0 : gadgetVert addr q seg.castSucc ∈ subCellLeftSet addr q seg sub₀ := by
            rw [← subVert_zero, subVert_mem_subCellLeftSet_iff]; omega
          have hR0 : G.dst F₀ ∉ subCellLeftSet addr q seg sub₀ := by
            dsimp only [G, posGame, F₀, playerDst]
            rw [subVert_mem_subCellLeftSet_iff, Fin.val_succ]; omega
          have hrev_ed : ∀ e ∈ q_R.reverse.edges, edgeTouches (segIntV addr q seg) e := by
            intro e he; rw [Walk.edges_reverse, List.mem_reverse] at he; exact hqR_ed e he
          rcases walk_crosses_subCell addr q seg sub₀ q_R.reverse hrev_ed hL0 hR0 with
            hd | ⟨e, he, hc⟩
          · rw [Walk.edges_reverse, List.mem_reverse] at hd
            exact hno_dir₀ (hqR_in_F₀ _ hd)
          · rw [Walk.edges_reverse, List.mem_reverse] at he
            exact htouch_c₀ ⟨e, hqR_in_F₀ _ he, hc⟩
        · rfl
      subst hb_eq
      have hdst_L1 : G.dst F₀ ∈ subCellLeftSet addr q seg sub₁ := by
        dsimp only [G, posGame, F₀, playerDst]
        rw [subVert_mem_subCellLeftSet_iff, Fin.val_succ]; omega
      have h6_notL1 : subVert addr q seg 6 ∉ subCellLeftSet addr q seg sub₁ := by
        rw [subVert_mem_subCellLeftSet_iff]; omega
      rcases walk_crosses_subCell addr q seg sub₁ q_R hqR_ed hdst_L1 h6_notL1 with
        hd | ⟨e, he, hc⟩
      · exact Or.inl (hqR_in_F₀ _ hd)
      · exact Or.inr ⟨e, hqR_in_F₀ _ he, hc⟩
  -- By `nash_subpath_eq`, every other floor sub-edge player `F₁` (`sub₁ ≠ sub₀`) is confined to her own cell!
  let inCellEdge (sub₁ : Fin 6) (e : Sym2 (PosVertex t)) : Prop :=
    e = directEdge (.floor addr q seg sub₁) ∨ edgeTouches (subCellIntV addr q seg sub₁) e
  have hdec_cell : ∀ sub₁ e, Decidable (inCellEdge sub₁ e) := fun _ _ ↦ by
    unfold inCellEdge; infer_instance
  let _ := hdec_cell
  have hother_confined : ∀ sub₁ : Fin 6, sub₁ ≠ sub₀ →
      ∀ e ∈ (σ (.floor addr q seg sub₁)).1.edges, inCellEdge sub₁ e := by
    intro sub₁ hne₁
    set F₁ := PosPlayer.floor addr q seg sub₁
    rcases hcross_other sub₁ hne₁ with hd₁ | ⟨e₁, he₁, hc₁⟩
    · have hadj₁ : G.graph.Adj (G.src F₁) (G.dst F₁) := posGraph_adj_directEdge F₁
      let P₁ : G.graph.Path (G.src F₁) (G.dst F₁) := G.singleEdgePath hadj₁
      have hF₁_eq : σ F₁ = P₁ := by
        apply G.nash_subpath_eq (posGame_cost_pos h0 h1) (i := F₁) (j := F₀) hNash (σ F₁) P₁
        · intro e he; exact mem_union_left _ he
        · intro e he
          dsimp only [P₁] at he
          rw [G.pathEdgeFinset_singleEdgePath, mem_singleton] at he
          subst he
          exact mem_union_right _ ((G.mem_pathEdgeFinset _ _).mpr hd₁)
      intro e he
      rw [hF₁_eq] at he
      have hm : e ∈ G.pathEdgeFinset P₁ := (G.mem_pathEdgeFinset _ _).mpr he
      dsimp only [P₁] at hm
      rw [G.pathEdgeFinset_singleEdgePath, mem_singleton] at hm
      exact Or.inl hm
    · unfold subCellIntV at hc₁
      split_ifs at hc₁ with hch
      · set child₁ := childAddr addr hch (q, seg, sub₁)
        have hTT₁ : IsTwoTerminal (posGraph t) (blockIntV child₁) (G.src F₁) (G.dst F₁) := by
          simpa only [G, posGame, F₁, child₁, playerSrc, playerDst,
            blockEndL_child, blockEndR_child] using isTwoTerminal_blockIntV child₁
        have hF₀_src_not : G.src F₀ ∉ blockIntV child₁ := by
          intro hm
          have h1 := vertexDepth_ge_of_mem_blockIntV hm
          have h2 : vertexDepth (G.src F₀) ≤ addr.1.1 + 1 := by
            dsimp only [G, posGame, F₀, playerSrc]; rw [subVert_eq_ite]
            have g1 := vertexDepth_gadgetVert_le addr q seg.castSucc
            have g2 := vertexDepth_gadgetVert_le addr q seg.succ
            split_ifs <;> (try simp only [vertexDepth_subIntV]) <;> omega
          dsimp only [child₁, childAddr] at h1; omega
        have hF₀_dst_not : G.dst F₀ ∉ blockIntV child₁ := by
          intro hm
          have h1 := vertexDepth_ge_of_mem_blockIntV hm
          have h2 : vertexDepth (G.dst F₀) ≤ addr.1.1 + 1 := by
            dsimp only [G, posGame, F₀, playerDst]; rw [subVert_eq_ite]
            have g1 := vertexDepth_gadgetVert_le addr q seg.castSucc
            have g2 := vertexDepth_gadgetVert_le addr q seg.succ
            split_ifs <;> (try simp only [vertexDepth_subIntV]) <;> omega
          dsimp only [child₁, childAddr] at h1; omega
        obtain ⟨P₁, hP₁_ed, _⟩ :=
          hTT₁.extract_crossing (σ F₀) hF₀_src_not hF₀_dst_not ⟨e₁, he₁, hc₁⟩
        have hF₁_eq : σ F₁ = P₁ := by
          apply G.nash_subpath_eq (posGame_cost_pos h0 h1) (i := F₁) (j := F₀) hNash (σ F₁) P₁
          · intro e he; exact mem_union_left _ he
          · intro e he
            exact mem_union_right _ ((G.mem_pathEdgeFinset _ _).mpr
              ((hP₁_ed e ((G.mem_pathEdgeFinset _ _).mp he)).1))
        intro e he
        rw [hF₁_eq] at he
        right
        simp only [subCellIntV, hch, ↓reduceDIte]
        exact (hP₁_ed e he).2
      · simp [edgeTouches] at hc₁
  -- Disjointness of `inCellEdge sub₁` and `inCellEdge sub₂` for `sub₁ ≠ sub₂` on `G.graph.edgeSet`.
  have hcell_disj : ∀ {sub₁ sub₂ : Fin 6}, sub₁ ≠ sub₂ →
      ∀ {e : Sym2 (PosVertex t)}, e ∈ (posGraph t).edgeSet →
        inCellEdge sub₁ e → ¬ inCellEdge sub₂ e := by
    intro sub₁ sub₂ hne e hedge h1 h2
    rcases h1 with rfl | ht1 <;> rcases h2 with heq2 | ht2
    · exact hne (by cases directEdge_injective heq2; rfl)
    · rw [directEdge_touches_subCellIntV_iff] at ht2
      rcases ht2 with ⟨hch, hsub⟩
      rcases hsub with ⟨hle, _⟩; dsimp only [childAddr] at hle; omega
    · rw [heq2, directEdge_touches_subCellIntV_iff] at ht1
      rcases ht1 with ⟨hch, hsub⟩
      rcases hsub with ⟨hle, _⟩; dsimp only [childAddr] at hle; omega
    · exact edgeTouches_subCellIntV_disjoint addr q seg hne hedge ht1 ht2
  -- Payment lower bound `c₀ / 2` on each of the 5 other sub-cells `sub₁ ≠ sub₀`.
  set c₀ : ℝ := playerEdgeCost ε F₀
  have hc₀_pos : 0 < c₀ := playerEdgeCost_pos h0 h1 F₀
  have hcell_cost : ∀ sub₁ ∈ (univ : Finset (Fin 6)).erase sub₀,
      c₀ / 2 ≤
        ∑ e ∈ (G.pathEdgeFinset (σ F₀)).filter (inCellEdge sub₁),
          G.cost e / (G.edgeLoad σ e : ℝ) := by
    intro sub₁ hmem₁
    have hne₁ : sub₁ ≠ sub₀ := ne_of_mem_erase hmem₁
    set F₁ := PosPlayer.floor addr q seg sub₁
    rcases hcross_other sub₁ hne₁ with hd₁ | ⟨e₁, he₁, hc₁⟩
    · -- `F₀` uses `directEdge F₁`; only `F₀` and `F₁` can use `directEdge F₁`!
      have hload_le : G.edgeLoad σ (directEdge F₁) ≤ 2 := by
        unfold ShapleyNetworkGame.edgeLoad
        have hsub_pair :
            univ.filter (fun p : PosPlayer t ↦ directEdge F₁ ∈ G.pathEdgeFinset (σ p)) ⊆
              ({F₀, F₁} : Finset (PosPlayer t)) := by
          intro p hp
          rw [mem_filter] at hp
          have hp_ed : directEdge F₁ ∈ (σ p).1.edges := (G.mem_pathEdgeFinset _ _).mp hp.2
          have hf1_seg : edgeTouches (segIntV addr q seg) (directEdge F₁) :=
            (directEdge_touches_segIntV_iff addr q seg F₁).mpr (Or.inl ⟨rfl, rfl, rfl⟩)
          have hp_in_seg : IsPlayerInSeg addr q seg p :=
            hno_ext_seg p ⟨directEdge F₁, hp_ed, hf1_seg⟩
          cases p with
          | roof => cases hp_in_seg
          | chord a' q_c r_c =>
            rcases hp_in_seg with ⟨sub', hu⟩
            have hch : addr.1.1 + 1 < t := by
              rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a'.1.2
            have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg, sub') a').mp hu
            have hconf := (hchild q seg sub' hch).confined (.chord a' q_c r_c) hsub_ch _ hp_ed
            rw [directEdge_touches_blockIntV_iff] at hconf
            rcases hconf with ⟨hle, _⟩; dsimp only [childAddr] at hle; omega
          | floor a' q' seg' sub' =>
            rcases hp_in_seg with ⟨rfl, rfl, rfl⟩ | ⟨sub'', hu⟩
            · by_cases h0' : sub' = sub₀
              · subst h0'; simp [F₀]
              · by_cases h1' : sub' = sub₁
                · subst h1'; simp [F₁]
                · exfalso
                  exact hcell_disj h1' ((posGraph t).mem_edgeSet.mpr (posGraph_adj_directEdge F₁))
                    (hother_confined sub' h0' _ hp_ed) (Or.inl rfl)
            · exfalso
              have hch : addr.1.1 + 1 < t := by
                rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a'.1.2
              have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg, sub'') a').mp hu
              have hconf := (hchild q seg sub'' hch).confined (.floor a' q' seg' sub') hsub_ch _ hp_ed
              rw [directEdge_touches_blockIntV_iff] at hconf
              rcases hconf with ⟨hle, _⟩; dsimp only [childAddr] at hle; omega
        exact (card_le_card hsub_pair).trans card_le_two
      have hd₁_mem : directEdge F₁ ∈ (G.pathEdgeFinset (σ F₀)).filter (inCellEdge sub₁) :=
        mem_filter.mpr ⟨(G.mem_pathEdgeFinset _ _).mpr hd₁, Or.inl rfl⟩
      have hload_pos : 0 < G.edgeLoad σ (directEdge F₁) :=
        G.edgeLoad_pos_of_mem ((G.mem_pathEdgeFinset _ _).mpr hd₁)
      have hcost_eq : G.cost (directEdge F₁) = c₀ := by
        rw [posGame_cost_directEdge h0 h1 F₁]
        rfl
      calc c₀ / 2
          ≤ G.cost (directEdge F₁) / (G.edgeLoad σ (directEdge F₁) : ℝ) := by
            rw [hcost_eq]
            exact div_le_div_of_nonneg_left hc₀_pos.le
              (Nat.cast_pos.mpr hload_pos) (by exact_mod_cast hload_le)
        _ ≤ ∑ e ∈ (G.pathEdgeFinset (σ F₀)).filter (inCellEdge sub₁),
              G.cost e / (G.edgeLoad σ e : ℝ) :=
            single_le_sum (fun e _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _)) hd₁_mem
    · -- `F₀` crosses child under-block `child₁`; `extPlayers σ child₁ ⊆ {F₀, F₁}`!
      unfold subCellIntV at hc₁
      split_ifs at hc₁ with hch
      · set child₁ := childAddr addr hch (q, seg, sub₁)
        have hF₀_ext : F₀ ∈ extPlayers h0 h1 σ child₁ := by
          rw [extPlayers, mem_filter]
          refine ⟨mem_univ _, ?_, e₁, he₁, hc₁⟩
          rintro ⟨hle, _⟩; dsimp only [child₁, childAddr] at hle; omega
        have hext_le : (extPlayers h0 h1 σ child₁).card ≤ 2 := by
          have hsub_pair : extPlayers h0 h1 σ child₁ ⊆ ({F₀, F₁} : Finset (PosPlayer t)) := by
            intro p hp
            rw [extPlayers, mem_filter] at hp
            obtain ⟨_, hnot_in_c₁, ep, hep_ed, hep_touch⟩ := hp
            have hep_cell : edgeTouches (subCellIntV addr q seg sub₁) ep := by
              simpa only [subCellIntV, hch, ↓reduceDIte] using hep_touch
            have hep_seg : edgeTouches (segIntV addr q seg) ep := by
              rcases hep_touch with ⟨v, hv_c, hv_ep⟩
              exact ⟨v, subCellIntV_subset_segIntV addr q seg sub₁
                (by simpa only [subCellIntV, hch, ↓reduceDIte] using hv_c), hv_ep⟩
            have hp_in_seg : IsPlayerInSeg addr q seg p :=
              hno_ext_seg p ⟨ep, hep_ed, hep_seg⟩
            cases p with
            | roof => cases hp_in_seg
            | chord a' q_c r_c =>
              rcases hp_in_seg with ⟨sub', hu⟩
              have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg, sub') a').mp hu
              by_cases hs_eq : sub' = sub₁
              · subst hs_eq; exact absurd hsub_ch hnot_in_c₁
              · exfalso
                have hconf := (hchild q seg sub' hch).confined (.chord a' q_c r_c) hsub_ch _ hep_ed
                have hconf_cell : edgeTouches (subCellIntV addr q seg sub') ep := by
                  simpa only [subCellIntV, hch, ↓reduceDIte] using hconf
                exact edgeTouches_subCellIntV_disjoint addr q seg hs_eq
                  (Walk.edges_subset_edgeSet (σ _).1 hep_ed) hconf_cell hep_cell
            | floor a' q' seg' sub' =>
              rcases hp_in_seg with ⟨rfl, rfl, rfl⟩ | ⟨sub'', hu⟩
              · by_cases h0' : sub' = sub₀
                · subst h0'; simp [F₀]
                · by_cases h1' : sub' = sub₁
                  · subst h1'; simp [F₁]
                  · exfalso
                    exact hcell_disj h1' (Walk.edges_subset_edgeSet (σ _).1 hep_ed)
                      (hother_confined sub' h0' _ hep_ed) (Or.inr hep_cell)
              · exfalso
                have hsub_ch := (isUnderStep_iff_childAddr addr hch (q, seg, sub'') a').mp hu
                by_cases hs_eq : sub'' = sub₁
                · subst hs_eq; exact hnot_in_c₁ hsub_ch
                · have hconf := (hchild q seg sub'' hch).confined (.floor a' q' seg' sub') hsub_ch _ hep_ed
                  have hconf_cell : edgeTouches (subCellIntV addr q seg sub'') ep := by
                    simpa only [subCellIntV, hch, ↓reduceDIte] using hconf
                  exact edgeTouches_subCellIntV_disjoint addr q seg hs_eq
                    (Walk.edges_subset_edgeSet (σ _).1 hep_ed) hconf_cell hep_cell
          exact (card_le_card hsub_pair).trans card_le_two
        have hext_pos : 0 < (extPlayers h0 h1 σ child₁).card :=
          card_pos.mpr ⟨F₀, hF₀_ext⟩
        have hgt := (hchild q seg sub₁ hch).ext_cost_gt F₀ hF₀_ext
        have hscale_eq : blockScale ε child₁ = c₀ := by
          rw [blockScale_child]
          rfl
        have hfilt_sub :
            (G.pathEdgeFinset (σ F₀)).filter (edgeTouches (blockIntV child₁)) ⊆
              (G.pathEdgeFinset (σ F₀)).filter (inCellEdge sub₁) := by
          intro e he
          rw [mem_filter] at he ⊢
          refine ⟨he.1, Or.inr ?_⟩
          simpa only [subCellIntV, hch, ↓reduceDIte] using he.2
        calc c₀ / 2
            ≤ blockScale ε child₁ / ((extPlayers h0 h1 σ child₁).card : ℝ) := by
              rw [hscale_eq]
              exact div_le_div_of_nonneg_left hc₀_pos.le
                (Nat.cast_pos.mpr hext_pos) (by exact_mod_cast hext_le)
          _ ≤ ∑ e ∈ (G.pathEdgeFinset (σ F₀)).filter (edgeTouches (blockIntV child₁)),
                G.cost e / (G.edgeLoad σ e : ℝ) := hgt.le
          _ ≤ ∑ e ∈ (G.pathEdgeFinset (σ F₀)).filter (inCellEdge sub₁),
                G.cost e / (G.edgeLoad σ e : ℝ) :=
              sum_le_sum_of_subset_of_nonneg hfilt_sub
                (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _))
      · simp [edgeTouches] at hc₁
  -- Combine the 5 disjoint sub-cells `sub₁ ∈ univ.erase sub₀`: `playerCost σ F₀ ≥ (5/2) c₀ > c₀`!
  have hpaiwise_disj :
      Set.PairwiseDisjoint ((univ : Finset (Fin 6)).erase sub₀ : Set (Fin 6))
        (fun sub₁ ↦ (G.pathEdgeFinset (σ F₀)).filter (inCellEdge sub₁)) := by
    intro sub₁ _ sub₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he1 he2
    rw [mem_filter] at he1 he2
    have hedge : e ∈ (posGraph t).edgeSet :=
      Walk.edges_subset_edgeSet (σ F₀).1 ((G.mem_pathEdgeFinset _ _).mp he1.1)
    exact hcell_disj hne hedge he1.2 he2.2
  have hbi_sub :
      ((univ : Finset (Fin 6)).erase sub₀).biUnion
        (fun sub₁ ↦ (G.pathEdgeFinset (σ F₀)).filter (inCellEdge sub₁)) ⊆
        G.pathEdgeFinset (σ F₀) := by
    intro e he
    rw [mem_biUnion] at he
    rcases he with ⟨_, _, hf⟩
    exact (mem_filter.mp hf).1
  have hcard5 : ((univ : Finset (Fin 6)).erase sub₀).card = 5 := by
    rw [card_erase_of_mem (mem_univ sub₀), card_univ, Fintype.card_fin]
  have hcost_ge : (5 : ℝ) * (c₀ / 2) ≤ G.playerCost σ F₀ := by
    calc (5 : ℝ) * (c₀ / 2)
        = ∑ _ ∈ (univ : Finset (Fin 6)).erase sub₀, (c₀ / 2) := by
          rw [sum_const, hcard5, nsmul_eq_mul, Nat.cast_ofNat]
      _ ≤ ∑ sub₁ ∈ (univ : Finset (Fin 6)).erase sub₀,
            ∑ e ∈ (G.pathEdgeFinset (σ F₀)).filter (inCellEdge sub₁),
              G.cost e / (G.edgeLoad σ e : ℝ) :=
          sum_le_sum hcell_cost
      _ = ∑ e ∈ ((univ : Finset (Fin 6)).erase sub₀).biUnion
            (fun sub₁ ↦ (G.pathEdgeFinset (σ F₀)).filter (inCellEdge sub₁)),
            G.cost e / (G.edgeLoad σ e : ℝ) :=
          (sum_biUnion hpaiwise_disj).symm
      _ ≤ G.playerCost σ F₀ :=
          sum_le_sum_of_subset_of_nonneg hbi_sub
            (fun e _ _ ↦ div_nonneg (G.cost_nonneg e) (Nat.cast_nonneg _))
  have hadj_F₀ : G.graph.Adj (G.src F₀) (G.dst F₀) := posGraph_adj_directEdge F₀
  have hdev_le :
      G.playerCost (Function.update σ F₀ (G.singleEdgePath hadj_F₀)) F₀ ≤ c₀ := by
    have hle := G.playerCost_update_singleEdge_le_cost σ F₀ hadj_F₀
    have heq : G.cost s(G.src F₀, G.dst F₀) = c₀ := posGame_cost_directEdge h0 h1 F₀
    linarith
  have hnash_le := hNash F₀ (G.singleEdgePath hadj_F₀)
  linarith

lemma floor_confined_of_choice {t : Nat} {ε : ℝ} {h0 : 0 < ε} {h1 : ε ≤ 1}
    {σ : (posGame t ε h0 h1).Profile} {addr : Addr t} {q : Fin 6} {seg : Fin 7} {sub : Fin 6}
    (hfc :
      let F := PosPlayer.floor addr q seg sub
      directEdge F ∈ (posGame t ε h0 h1).pathEdgeFinset (σ F) ∨
        ∃ hch : addr.1.1 + 1 < t,
          ∀ e ∈ (σ F).1.edges,
            edgeTouches (blockIntV (childAddr addr hch (q, seg, sub))) e) :
    ∀ e ∈ (σ (.floor addr q seg sub)).1.edges, edgeTouches (segIntV addr q seg) e := by
  let G := posGame t ε h0 h1
  set F := PosPlayer.floor addr q seg sub
  rcases hfc with hdir | ⟨hch, hch_ed⟩
  · have hsing := isPath_edges_eq_singleton_of_mem (σ F)
      ((G.mem_pathEdgeFinset (σ F) (directEdge F)).mp hdir)
    intro e he
    rw [hsing, List.mem_singleton] at he
    subst he
    exact (directEdge_touches_segIntV_iff addr q seg F).mpr (Or.inl ⟨rfl, rfl, rfl⟩)
  · intro e he
    rcases hch_ed e he with ⟨v, hv_c, hv_e⟩
    exact ⟨v, subCellIntV_subset_segIntV addr q seg sub (by simp [subCellIntV, hch, hv_c]), hv_e⟩

end TruthMines.Results.ShapleyNetworkDesignPoS
