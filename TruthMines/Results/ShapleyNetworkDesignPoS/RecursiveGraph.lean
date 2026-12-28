module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.FinCases
public import TruthMines.Results.ShapleyNetworkDesignPoS.TwoTerminal

/-!
# Recursive Block Network Design Game (`k = 6`, Depth `t ≥ 1`)

Zero-quotient finite construction of the `t`-level undirected Shapley network design game
`posGame t ε` (`t ≥ 1`, `0 < ε ≤ 1`) built from the certified `p = 4` (`m = 7`) overlapping-chord
gadget with block subdivision parameter `k = 6`:

* `Addr t`: block addresses of depth `d < t`, where depth `0` is the top block under the roof edge
  and each step `(q, seg, sub) ∈ Fin 6 × Fin 7 × Fin 6` descends under floor sub-edge `sub` of
  floor segment `seg` of gadget `q`.
* `PosVertex t` and `PosPlayer t`: finite vertex and player types with a bijection between players
  and graph edges (`directEdge_injective`).
* `IsTwoTerminal` cut characterizations for blocks (`blockIntV`), gadgets (`gadgetIntV`), and
  subdivided floor segments (`segIntV`).
* Exact total edge cost `1 + ∑_{d < t} (1 + ∑_{r < 4} w_r(ε)) α(ε)^(-(d + 1))` and spanning
  bottom-floor upper bound `optSocialCost ≤ (alphaParam ε)⁻¹ ^ t`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ShapleyNetworkDesignPoS

open Finset SimpleGraph

/-- A single descent step from a block into one of its `6 × 7 × 6 = 252` floor sub-edges. -/
abbrev BlockStep : Type := Fin 6 × Fin 7 × Fin 6

/-- Address of a recursive block at depth `d < t`. -/
abbrev Addr (t : Nat) : Type := Σ d : Fin t, (Fin d.1 → BlockStep)

instance instDecidableEqAddr (t : Nat) : DecidableEq (Addr t) := by
  infer_instance

/-- Child block address obtained by appending `step : BlockStep` at depth `d` when `d + 1 < t`. -/
def childAddr {t : Nat} (addr : Addr t) (h : addr.1.1 + 1 < t) (step : BlockStep) : Addr t :=
  ⟨⟨addr.1.1 + 1, h⟩, Fin.snoc addr.2 step⟩

/-- Vertices of the depth-`t` recursive network design game (constructed without quotients). -/
inductive PosVertex (t : Nat) where
  | rootL : PosVertex t
  | rootR : PosVertex t
  | joinV (addr : Addr t) (q : Fin 5) : PosVertex t
  | mainIntV (addr : Addr t) (q : Fin 6) (m : Fin 6) : PosVertex t
  | subIntV (addr : Addr t) (q : Fin 6) (seg : Fin 7) (s : Fin 5) : PosVertex t
  deriving DecidableEq

instance instFintypePosVertex (t : Nat) : Fintype (PosVertex t) :=
  Fintype.ofEquiv
    (Bool ⊕ (Addr t × (Fin 5 ⊕ (Fin 6 × Fin 6) ⊕ (Fin 6 × Fin 7 × Fin 5))))
    { toFun := fun
        | Sum.inl false => .rootL
        | Sum.inl true => .rootR
        | Sum.inr ⟨a, Sum.inl q⟩ => .joinV a q
        | Sum.inr ⟨a, Sum.inr (Sum.inl ⟨q, m⟩)⟩ => .mainIntV a q m
        | Sum.inr ⟨a, Sum.inr (Sum.inr ⟨q, seg, s⟩)⟩ => .subIntV a q seg s
      invFun := fun
        | .rootL => Sum.inl false
        | .rootR => Sum.inl true
        | .joinV a q => Sum.inr ⟨a, Sum.inl q⟩
        | .mainIntV a q m => Sum.inr ⟨a, Sum.inr (Sum.inl ⟨q, m⟩)⟩
        | .subIntV a q seg s => Sum.inr ⟨a, Sum.inr (Sum.inr ⟨q, seg, s⟩)⟩
      left_inv := by
        rintro ((_ | _) | ⟨a, q | ⟨q, m⟩ | ⟨q, seg, s⟩⟩) <;> rfl
      right_inv := by
        rintro (_ | _ | _ | _ | _) <;> rfl }

/-- Creation depth of a vertex (`0` for `rootL`/`rootR`, `addr.depth + 1` for vertices created
inside block `addr`). -/
def vertexDepth {t : Nat} : PosVertex t → Nat
  | .rootL => 0
  | .rootR => 0
  | .joinV addr _ => addr.1.1 + 1
  | .mainIntV addr _ _ => addr.1.1 + 1
  | .subIntV addr _ _ _ => addr.1.1 + 1

@[simp] lemma vertexDepth_rootL {t : Nat} : vertexDepth (.rootL : PosVertex t) = 0 := rfl
@[simp] lemma vertexDepth_rootR {t : Nat} : vertexDepth (.rootR : PosVertex t) = 0 := rfl
@[simp] lemma vertexDepth_joinV {t : Nat} (a : Addr t) (q : Fin 5) :
    vertexDepth (.joinV a q) = a.1.1 + 1 := rfl
@[simp] lemma vertexDepth_mainIntV {t : Nat} (a : Addr t) (q m : Fin 6) :
    vertexDepth (.mainIntV a q m) = a.1.1 + 1 := rfl
@[simp] lemma vertexDepth_subIntV {t : Nat} (a : Addr t) (q : Fin 6) (seg : Fin 7) (s : Fin 5) :
    vertexDepth (.subIntV a q seg s) = a.1.1 + 1 := rfl

/-- Given a block's outer endpoints `(bL, bR)`, returns the 7 series chain boundary vertices
`a_0 = bL, a_1, …, a_5, a_6 = bR` across its `k = 6` gadgets. -/
def gadgetChainAt {t : Nat} (addr : Addr t) (bL bR : PosVertex t) (i : Fin 7) : PosVertex t :=
  if h0 : i.1 = 0 then bL
  else if h6 : i.1 = 6 then bR
  else .joinV addr ⟨i.1 - 1, by omega⟩

/-- Given `(bL, bR)`, returns the 8 main vertices `v_0, …, v_7` of gadget `q : Fin 6`. -/
def gadgetVertAt {t : Nat} (addr : Addr t) (bL bR : PosVertex t) (q : Fin 6) (u : Fin 8) :
    PosVertex t :=
  if h0 : u.1 = 0 then gadgetChainAt addr bL bR q.castSucc
  else if h7 : u.1 = 7 then gadgetChainAt addr bL bR q.succ
  else .mainIntV addr q ⟨u.1 - 1, by omega⟩

/-- Given `(bL, bR)`, returns the 7 subdivision vertices `u_0, …, u_6` of floor segment `seg` in
gadget `q`. -/
def subVertAt {t : Nat} (addr : Addr t) (bL bR : PosVertex t) (q : Fin 6) (seg : Fin 7)
    (s : Fin 7) : PosVertex t :=
  if h0 : s.1 = 0 then gadgetVertAt addr bL bR q seg.castSucc
  else if h6 : s.1 = 6 then gadgetVertAt addr bL bR q seg.succ
  else .subIntV addr q seg ⟨s.1 - 1, by omega⟩

/-- Outer boundary endpoints `(blockEndL, blockEndR)` of block `(d, hd, f)` defined recursively on
depth `d`. -/
def blockEndsAux {t : Nat} :
    (d : Nat) → (hd : d < t) → (Fin d → BlockStep) → PosVertex t × PosVertex t
  | 0, _, _ => (.rootL, .rootR)
  | d + 1, hd, f =>
    let hd' : d < t := Nat.lt_of_succ_lt hd
    let pf : Fin d → BlockStep := Fin.init f
    let pAddr : Addr t := ⟨⟨d, hd'⟩, pf⟩
    let (pL, pR) := blockEndsAux d hd' pf
    let (q, seg, sub) := f (Fin.last d)
    (subVertAt pAddr pL pR q seg sub.castSucc, subVertAt pAddr pL pR q seg sub.succ)

def blockEndL {t : Nat} (addr : Addr t) : PosVertex t :=
  (blockEndsAux addr.1.1 addr.1.2 addr.2).1

def blockEndR {t : Nat} (addr : Addr t) : PosVertex t :=
  (blockEndsAux addr.1.1 addr.1.2 addr.2).2

def gadgetChain {t : Nat} (addr : Addr t) (i : Fin 7) : PosVertex t :=
  gadgetChainAt addr (blockEndL addr) (blockEndR addr) i

def gadgetEndL {t : Nat} (addr : Addr t) (q : Fin 6) : PosVertex t :=
  gadgetChain addr q.castSucc

def gadgetEndR {t : Nat} (addr : Addr t) (q : Fin 6) : PosVertex t :=
  gadgetChain addr q.succ

def gadgetVert {t : Nat} (addr : Addr t) (q : Fin 6) (u : Fin 8) : PosVertex t :=
  gadgetVertAt addr (blockEndL addr) (blockEndR addr) q u

def subVert {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7) (s : Fin 7) : PosVertex t :=
  subVertAt addr (blockEndL addr) (blockEndR addr) q seg s

@[simp] lemma gadgetChain_zero {t : Nat} (addr : Addr t) :
    gadgetChain addr 0 = blockEndL addr := rfl

@[simp] lemma gadgetChain_six {t : Nat} (addr : Addr t) :
    gadgetChain addr 6 = blockEndR addr := rfl

lemma gadgetChain_eq_ite {t : Nat} (addr : Addr t) (i : Fin 7) :
    gadgetChain addr i =
      if h0 : i.1 = 0 then blockEndL addr
      else if h6 : i.1 = 6 then blockEndR addr
      else .joinV addr ⟨i.1 - 1, by omega⟩ := rfl

@[simp] lemma gadgetVert_zero {t : Nat} (addr : Addr t) (q : Fin 6) :
    gadgetVert addr q 0 = gadgetChain addr q.castSucc := rfl

@[simp] lemma gadgetVert_seven {t : Nat} (addr : Addr t) (q : Fin 6) :
    gadgetVert addr q 7 = gadgetChain addr q.succ := rfl

lemma gadgetVert_eq_ite {t : Nat} (addr : Addr t) (q : Fin 6) (u : Fin 8) :
    gadgetVert addr q u =
      if h0 : u.1 = 0 then gadgetChain addr q.castSucc
      else if h7 : u.1 = 7 then gadgetChain addr q.succ
      else .mainIntV addr q ⟨u.1 - 1, by omega⟩ := rfl

@[simp] lemma subVert_zero {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7) :
    subVert addr q seg 0 = gadgetVert addr q seg.castSucc := rfl

@[simp] lemma subVert_six {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7) :
    subVert addr q seg 6 = gadgetVert addr q seg.succ := rfl

lemma subVert_eq_ite {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7) (s : Fin 7) :
    subVert addr q seg s =
      if h0 : s.1 = 0 then gadgetVert addr q seg.castSucc
      else if h6 : s.1 = 6 then gadgetVert addr q seg.succ
      else .subIntV addr q seg ⟨s.1 - 1, by omega⟩ := rfl

lemma blockEndL_child {t : Nat} (addr : Addr t) (h : addr.1.1 + 1 < t)
    (q : Fin 6) (seg : Fin 7) (sub : Fin 6) :
    blockEndL (childAddr addr h (q, seg, sub)) = subVert addr q seg sub.castSucc := by
  simp [blockEndL, blockEndR, childAddr, blockEndsAux, subVert, Fin.init_snoc, Fin.snoc_last]

lemma blockEndR_child {t : Nat} (addr : Addr t) (h : addr.1.1 + 1 < t)
    (q : Fin 6) (seg : Fin 7) (sub : Fin 6) :
    blockEndR (childAddr addr h (q, seg, sub)) = subVert addr q seg sub.succ := by
  simp [blockEndL, blockEndR, childAddr, blockEndsAux, subVert, Fin.init_snoc, Fin.snoc_last]

private lemma vertexDepth_subVertAt_le {t : Nat} (addr : Addr t) (bL bR : PosVertex t)
    (hL : vertexDepth bL ≤ addr.1.1) (hR : vertexDepth bR ≤ addr.1.1)
    (q : Fin 6) (seg : Fin 7) (s : Fin 7) :
    vertexDepth (subVertAt addr bL bR q seg s) ≤ addr.1.1 + 1 := by
  unfold subVertAt gadgetVertAt gadgetChainAt
  split_ifs <;>
    (try simp only [vertexDepth_joinV, vertexDepth_mainIntV, vertexDepth_subIntV]) <;> omega

lemma vertexDepth_blockEnds_le {t : Nat} (addr : Addr t) :
    vertexDepth (blockEndL addr) ≤ addr.1.1 ∧ vertexDepth (blockEndR addr) ≤ addr.1.1 := by
  rcases addr with ⟨⟨d, hd⟩, f⟩
  dsimp only [blockEndL, blockEndR]
  induction d with
  | zero =>
    simp [blockEndsAux]
  | succ d ih =>
    have hd' : d < t := Nat.lt_of_succ_lt hd
    obtain ⟨h1, h2⟩ := ih hd' (Fin.init f)
    dsimp only [blockEndsAux]
    exact ⟨vertexDepth_subVertAt_le ⟨⟨d, hd'⟩, Fin.init f⟩ _ _ h1 h2 _ _ _,
      vertexDepth_subVertAt_le ⟨⟨d, hd'⟩, Fin.init f⟩ _ _ h1 h2 _ _ _⟩

lemma vertexDepth_gadgetChain_le {t : Nat} (addr : Addr t) (i : Fin 7) :
    vertexDepth (gadgetChain addr i) ≤ addr.1.1 + 1 := by
  obtain ⟨hL, hR⟩ := vertexDepth_blockEnds_le addr
  rw [gadgetChain_eq_ite]
  split_ifs <;> (try simp only [vertexDepth_joinV]) <;> omega

lemma vertexDepth_gadgetVert_le {t : Nat} (addr : Addr t) (q : Fin 6) (u : Fin 8) :
    vertexDepth (gadgetVert addr q u) ≤ addr.1.1 + 1 := by
  have hc1 := vertexDepth_gadgetChain_le addr q.castSucc
  have hc2 := vertexDepth_gadgetChain_le addr q.succ
  rw [gadgetVert_eq_ite]
  split_ifs <;> (try simp only [vertexDepth_mainIntV]) <;> omega

lemma gadgetVert_ne_subIntV_ge {t : Nat} (addr addr' : Addr t) (hge : addr.1.1 ≤ addr'.1.1)
    (q q' : Fin 6) (u : Fin 8) (seg' : Fin 7) (s' : Fin 5) :
    gadgetVert addr q u ≠ .subIntV addr' q' seg' s' := by
  obtain ⟨hL, hR⟩ := vertexDepth_blockEnds_le addr
  rw [gadgetVert_eq_ite, gadgetChain_eq_ite, gadgetChain_eq_ite]
  split_ifs
  · intro h; rw [h] at hL; simp at hL; omega
  · intro h; rw [h] at hR; simp at hR; omega
  · intro h; cases h
  · intro h; rw [h] at hL; simp at hL; omega
  · intro h; rw [h] at hR; simp at hR; omega
  · intro h; cases h
  · intro h; cases h

lemma gadgetChain_ne_mainIntV_ge {t : Nat} (addr addr' : Addr t) (hge : addr.1.1 ≤ addr'.1.1)
    (i : Fin 7) (q' : Fin 6) (m' : Fin 6) :
    gadgetChain addr i ≠ .mainIntV addr' q' m' := by
  obtain ⟨hL, hR⟩ := vertexDepth_blockEnds_le addr
  rw [gadgetChain_eq_ite]
  split_ifs
  · intro h; rw [h] at hL; simp at hL; omega
  · intro h; rw [h] at hR; simp at hR; omega
  · intro h; cases h

private lemma gadgetChain_ne_subIntV_ge {t : Nat} (addr addr' : Addr t) (hge : addr.1.1 ≤ addr'.1.1)
    (i : Fin 7) (q' : Fin 6) (seg' : Fin 7) (s' : Fin 5) :
    gadgetChain addr i ≠ .subIntV addr' q' seg' s' := by
  obtain ⟨hL, hR⟩ := vertexDepth_blockEnds_le addr
  rw [gadgetChain_eq_ite]
  split_ifs
  · intro h; rw [h] at hL; simp at hL; omega
  · intro h; rw [h] at hR; simp at hR; omega
  · intro h; cases h

lemma subVert_castSucc_ne_succ {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7) (sub : Fin 6) :
    subVert addr q seg sub.castSucc ≠ subVert addr q seg sub.succ := by
  fin_cases sub
  · exact gadgetVert_ne_subIntV_ge addr addr (le_refl _) q q seg.castSucc seg 0
  all_goals try exact (gadgetVert_ne_subIntV_ge addr addr (le_refl _) q q seg.succ seg 4).symm
  all_goals intro h; simp [subVert, subVertAt] at h

lemma blockEndL_ne_blockEndR {t : Nat} (addr : Addr t) :
    blockEndL addr ≠ blockEndR addr := by
  rcases addr with ⟨⟨d, hd⟩, f⟩
  cases d with
  | zero =>
    simp [blockEndL, blockEndR, blockEndsAux]
  | succ d =>
    let hd' : d < t := Nat.lt_of_succ_lt hd
    let pAddr : Addr t := ⟨⟨d, hd'⟩, Fin.init f⟩
    rcases hstep : f (Fin.last d) with ⟨q, seg, sub⟩
    have hL : blockEndL ⟨⟨d + 1, hd⟩, f⟩ = subVert pAddr q seg sub.castSucc := by
      simp [blockEndL, blockEndsAux, pAddr, subVert, blockEndR, hstep]
    have hR : blockEndR ⟨⟨d + 1, hd⟩, f⟩ = subVert pAddr q seg sub.succ := by
      simp [blockEndR, blockEndsAux, pAddr, subVert, blockEndL, hstep]
    rw [hL, hR]
    exact subVert_castSucc_ne_succ pAddr q seg sub

lemma gadgetChain_injective {t : Nat} (addr : Addr t) :
    Function.Injective (gadgetChain addr) := by
  intro i j hij
  obtain ⟨hL, hR⟩ := vertexDepth_blockEnds_le addr
  have hLR := blockEndL_ne_blockEndR addr
  rw [gadgetChain_eq_ite addr i, gadgetChain_eq_ite addr j] at hij
  split_ifs at hij
  · exact Fin.ext (by omega)
  · exact absurd hij hLR
  · exfalso; rw [hij] at hL; simp at hL
  · exact absurd hij.symm hLR
  · exact Fin.ext (by omega)
  · exfalso; rw [hij] at hR; simp at hR
  · exfalso; rw [← hij] at hL; simp at hL
  · exfalso; rw [← hij] at hR; simp at hR
  · injection hij with _ hq
    have hv := congrArg Fin.val hq
    dsimp only at hv
    exact Fin.ext (by omega)

lemma gadgetEndL_ne_gadgetEndR {t : Nat} (addr : Addr t) (q : Fin 6) :
    gadgetEndL addr q ≠ gadgetEndR addr q := by
  intro h
  have heq := gadgetChain_injective addr h
  exact Nat.ne_of_lt (Nat.lt_succ_self q.1) (congrArg Fin.val heq)

lemma gadgetVert_injective {t : Nat} (addr : Addr t) (q : Fin 6) :
    Function.Injective (gadgetVert addr q) := by
  intro u v huv
  have hLR := gadgetEndL_ne_gadgetEndR addr q
  have hneL : ∀ m : Fin 6, gadgetChain addr q.castSucc ≠ .mainIntV addr q m :=
    gadgetChain_ne_mainIntV_ge addr addr (le_refl _) q.castSucc q
  have hneR : ∀ m : Fin 6, gadgetChain addr q.succ ≠ .mainIntV addr q m :=
    gadgetChain_ne_mainIntV_ge addr addr (le_refl _) q.succ q
  rw [gadgetVert_eq_ite addr q u, gadgetVert_eq_ite addr q v] at huv
  split_ifs at huv
  · exact Fin.ext (by omega)
  · exact absurd huv hLR
  · exact absurd huv (hneL _)
  · exact absurd huv.symm hLR
  · exact Fin.ext (by omega)
  · exact absurd huv (hneR _)
  · exact absurd huv.symm (hneL _)
  · exact absurd huv.symm (hneR _)
  · injection huv with _ _ hm
    have hv := congrArg Fin.val hm
    dsimp only at hv
    exact Fin.ext (by omega)

lemma subVert_injective {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7) :
    Function.Injective (subVert addr q seg) := by
  intro a b hab
  have hLR : gadgetVert addr q seg.castSucc ≠ gadgetVert addr q seg.succ := fun h ↦
    Nat.ne_of_lt (Nat.lt_succ_self seg.1) (congrArg Fin.val (gadgetVert_injective addr q h))
  have hneL : ∀ s : Fin 5, gadgetVert addr q seg.castSucc ≠ .subIntV addr q seg s :=
    gadgetVert_ne_subIntV_ge addr addr (le_refl _) q q seg.castSucc seg
  have hneR : ∀ s : Fin 5, gadgetVert addr q seg.succ ≠ .subIntV addr q seg s :=
    gadgetVert_ne_subIntV_ge addr addr (le_refl _) q q seg.succ seg
  rw [subVert_eq_ite addr q seg a, subVert_eq_ite addr q seg b] at hab
  split_ifs at hab
  · exact Fin.ext (by omega)
  · exact absurd hab hLR
  · exact absurd hab (hneL _)
  · exact absurd hab.symm hLR
  · exact Fin.ext (by omega)
  · exact absurd hab (hneR _)
  · exact absurd hab.symm (hneL _)
  · exact absurd hab.symm (hneR _)
  · injection hab with _ _ _ hs
    have hv := congrArg Fin.val hs
    dsimp only at hv
    exact Fin.ext (by omega)

/-! ## Players, Direct Edges, and Bijection with Graph Edges -/

/-- Players of the depth-`t` network design game: 1 roof player, `6 × 4` chord players per block,
and `6 × 7 × 6` floor sub-edge players per block. -/
inductive PosPlayer (t : Nat) where
  | roof : PosPlayer t
  | chord (addr : Addr t) (q : Fin 6) (r : Fin 4) : PosPlayer t
  | floor (addr : Addr t) (q : Fin 6) (seg : Fin 7) (sub : Fin 6) : PosPlayer t
  deriving DecidableEq

/-- Canonical equivalence decomposing `PosPlayer t` into its three constructors. -/
def posPlayerEquiv (t : Nat) :
    (Unit ⊕ (Addr t × ((Fin 6 × Fin 4) ⊕ (Fin 6 × Fin 7 × Fin 6)))) ≃ PosPlayer t where
  toFun
    | Sum.inl _ => .roof
    | Sum.inr ⟨a, Sum.inl ⟨q, r⟩⟩ => .chord a q r
    | Sum.inr ⟨a, Sum.inr ⟨q, seg, sub⟩⟩ => .floor a q seg sub
  invFun
    | .roof => Sum.inl ()
    | .chord a q r => Sum.inr ⟨a, Sum.inl ⟨q, r⟩⟩
    | .floor a q seg sub => Sum.inr ⟨a, Sum.inr ⟨q, seg, sub⟩⟩
  left_inv := by rintro (_ | ⟨a, ⟨q, r⟩ | ⟨q, seg, sub⟩⟩) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

instance instFintypePosPlayer (t : Nat) : Fintype (PosPlayer t) :=
  Fintype.ofEquiv _ (posPlayerEquiv t)

/-- Source terminal of player `p`. -/
def playerSrc {t : Nat} : PosPlayer t → PosVertex t
  | .roof => .rootL
  | .chord addr q r => gadgetVert addr q ⟨r.1, by omega⟩
  | .floor addr q seg sub => subVert addr q seg sub.castSucc

/-- Destination terminal of player `p`. -/
def playerDst {t : Nat} : PosPlayer t → PosVertex t
  | .roof => .rootR
  | .chord addr q r => gadgetVert addr q ⟨r.1 + 4, by omega⟩
  | .floor addr q seg sub => subVert addr q seg sub.succ

lemma playerSrc_ne_playerDst {t : Nat} (p : PosPlayer t) : playerSrc p ≠ playerDst p := by
  cases p with
  | roof => simp [playerSrc, playerDst]
  | chord addr q r =>
    intro h
    have heq := congrArg Fin.val (gadgetVert_injective addr q h)
    dsimp only at heq
    omega
  | floor addr q seg sub =>
    exact subVert_castSucc_ne_succ addr q seg sub

/-- The direct edge `s(playerSrc p, playerDst p)` associated to player `p`. -/
def directEdge {t : Nat} (p : PosPlayer t) : Sym2 (PosVertex t) :=
  s(playerSrc p, playerDst p)

private def decodeChordIdx (m : Fin 6) : Fin 4 :=
  if m.1 = 3 then 0
  else if m.1 = 0 ∨ m.1 = 4 then 1
  else if m.1 = 1 ∨ m.1 = 5 then 2
  else 3

private def decodePair {t : Nat} (u v : PosVertex t) : Option (PosPlayer t) :=
  let md := max (vertexDepth u) (vertexDepth v)
  if md = 0 then some .roof
  else
    match u, v with
    | .subIntV a₁ q₁ seg₁ s₁, .subIntV a₂ q₂ seg₂ s₂ =>
      if a₁.1.1 + 1 = md ∧ a₂.1.1 + 1 = md then
        some (.floor a₁ q₁ seg₁ ⟨min s₁.1 s₂.1 + 1, by omega⟩)
      else if a₁.1.1 + 1 = md then
        some (.floor a₁ q₁ seg₁ (if s₁.1 = 0 then 0 else 5))
      else
        some (.floor a₂ q₂ seg₂ (if s₂.1 = 0 then 0 else 5))
    | .subIntV a₁ q₁ seg₁ s₁, w =>
      if a₁.1.1 + 1 = md then
        some (.floor a₁ q₁ seg₁ (if s₁.1 = 0 then 0 else 5))
      else
        match w with
        | .mainIntV a₂ q₂ m₂ => some (.chord a₂ q₂ (decodeChordIdx m₂))
        | _ => none
    | w, .subIntV a₂ q₂ seg₂ s₂ =>
      if a₂.1.1 + 1 = md then
        some (.floor a₂ q₂ seg₂ (if s₂.1 = 0 then 0 else 5))
      else
        match w with
        | .mainIntV a₁ q₁ m₁ => some (.chord a₁ q₁ (decodeChordIdx m₁))
        | _ => none
    | .mainIntV a₁ q₁ m₁, .mainIntV a₂ q₂ m₂ =>
      if a₁.1.1 + 1 = md ∧ a₂.1.1 + 1 = md then
        some (.chord a₁ q₁ (decodeChordIdx (if m₁.1 ≤ m₂.1 then m₁ else m₂)))
      else if a₁.1.1 + 1 = md then
        some (.chord a₁ q₁ (decodeChordIdx m₁))
      else
        some (.chord a₂ q₂ (decodeChordIdx m₂))
    | .mainIntV a₁ q₁ m₁, _ =>
      some (.chord a₁ q₁ (decodeChordIdx m₁))
    | _, .mainIntV a₂ q₂ m₂ =>
      some (.chord a₂ q₂ (decodeChordIdx m₂))
    | _, _ => none

private lemma decodePair_chord_left {t : Nat} (addr : Addr t) (q : Fin 6) (i : Fin 7)
    (m : Fin 6) (r : Fin 4) (hidx : decodeChordIdx m = r) :
    decodePair (gadgetChain addr i) (.mainIntV addr q m) = some (.chord addr q r) ∧
    decodePair (.mainIntV addr q m) (gadgetChain addr i) = some (.chord addr q r) := by
  have hdep := vertexDepth_gadgetChain_le addr i
  cases hgc : gadgetChain addr i with
  | rootL | rootR =>
    simp [decodePair, hidx]
  | joinV a' q' =>
    rw [hgc] at hdep; simp at hdep
    have h1 : max (a'.1.1 + 1) (addr.1.1 + 1) = addr.1.1 + 1 := by omega
    have h2 : max (addr.1.1 + 1) (a'.1.1 + 1) = addr.1.1 + 1 := by omega
    simp [decodePair, h1, h2, hidx]
  | mainIntV a' q' m' =>
    rw [hgc] at hdep; simp at hdep
    have hne : a'.1.1 ≠ addr.1.1 := fun heq ↦
      gadgetChain_ne_mainIntV_ge addr a' (by omega) i q' m' hgc
    have h1 : max (a'.1.1 + 1) (addr.1.1 + 1) = addr.1.1 + 1 := by omega
    have h2 : max (addr.1.1 + 1) (a'.1.1 + 1) = addr.1.1 + 1 := by omega
    simp [decodePair, h1, h2, hne, hidx]
  | subIntV a' q' seg' s' =>
    rw [hgc] at hdep; simp at hdep
    have hne : a'.1.1 ≠ addr.1.1 := fun heq ↦
      gadgetChain_ne_subIntV_ge addr a' (by omega) i q' seg' s' hgc
    have h1 : max (a'.1.1 + 1) (addr.1.1 + 1) = addr.1.1 + 1 := by omega
    have h2 : max (addr.1.1 + 1) (a'.1.1 + 1) = addr.1.1 + 1 := by omega
    simp [decodePair, h1, h2, hne, hidx]

private lemma decodePair_floor_end {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7)
    (u : Fin 8) (s : Fin 5) :
    decodePair (gadgetVert addr q u) (.subIntV addr q seg s) =
      some (.floor addr q seg (if s.1 = 0 then 0 else 5)) ∧
    decodePair (.subIntV addr q seg s) (gadgetVert addr q u) =
      some (.floor addr q seg (if s.1 = 0 then 0 else 5)) := by
  have hdep := vertexDepth_gadgetVert_le addr q u
  cases hgv : gadgetVert addr q u with
  | rootL | rootR =>
    simp [decodePair]
  | joinV a' q' | mainIntV a' q' _ =>
    rw [hgv] at hdep; simp at hdep
    have h1 : max (a'.1.1 + 1) (addr.1.1 + 1) = addr.1.1 + 1 := by omega
    have h2 : max (addr.1.1 + 1) (a'.1.1 + 1) = addr.1.1 + 1 := by omega
    simp [decodePair, h1, h2]
  | subIntV a' q' seg' s' =>
    rw [hgv] at hdep; simp at hdep
    have hne : a'.1.1 ≠ addr.1.1 := fun heq ↦
      gadgetVert_ne_subIntV_ge addr a' (by omega) q q' u seg' s' hgv
    have h1 : max (a'.1.1 + 1) (addr.1.1 + 1) = addr.1.1 + 1 := by omega
    have h2 : max (addr.1.1 + 1) (a'.1.1 + 1) = addr.1.1 + 1 := by omega
    simp [decodePair, h1, h2, hne]

private lemma decodePair_player {t : Nat} (p : PosPlayer t) :
    decodePair (playerSrc p) (playerDst p) = some p ∧
    decodePair (playerDst p) (playerSrc p) = some p := by
  cases p with
  | roof => exact ⟨rfl, rfl⟩
  | chord addr q r =>
    fin_cases r
    · exact decodePair_chord_left addr q q.castSucc 3 0 (by decide)
    · exact ⟨by simp [playerSrc, playerDst, gadgetVert, gadgetVertAt, decodePair, decodeChordIdx],
        by simp [playerSrc, playerDst, gadgetVert, gadgetVertAt, decodePair, decodeChordIdx]⟩
    · exact ⟨by simp [playerSrc, playerDst, gadgetVert, gadgetVertAt, decodePair, decodeChordIdx],
        by simp [playerSrc, playerDst, gadgetVert, gadgetVertAt, decodePair, decodeChordIdx]⟩
    · have h := decodePair_chord_left addr q q.succ 2 3 (by decide)
      exact ⟨h.2, h.1⟩
  | floor addr q seg sub =>
    fin_cases sub
    · exact decodePair_floor_end addr q seg seg.castSucc 0
    · exact ⟨by simp [playerSrc, playerDst, subVert, subVertAt, decodePair],
        by simp [playerSrc, playerDst, subVert, subVertAt, decodePair]⟩
    · exact ⟨by simp [playerSrc, playerDst, subVert, subVertAt, decodePair],
        by simp [playerSrc, playerDst, subVert, subVertAt, decodePair]⟩
    · exact ⟨by simp [playerSrc, playerDst, subVert, subVertAt, decodePair],
        by simp [playerSrc, playerDst, subVert, subVertAt, decodePair]⟩
    · exact ⟨by simp [playerSrc, playerDst, subVert, subVertAt, decodePair],
        by simp [playerSrc, playerDst, subVert, subVertAt, decodePair]⟩
    · have h := decodePair_floor_end addr q seg seg.succ 4
      exact ⟨h.2, h.1⟩

/-- Every player has a distinct direct edge in `Sym2 (PosVertex t)`. -/
theorem directEdge_injective {t : Nat} : Function.Injective (directEdge (t := t)) := by
  intro p₁ p₂ h
  unfold directEdge at h
  rcases Sym2.eq_iff.mp h with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · have h1 := (decodePair_player p₁).1
    rw [hs, hd, (decodePair_player p₂).1] at h1
    exact (Option.some.inj h1).symm
  · have h1 := (decodePair_player p₁).1
    rw [hs, hd, (decodePair_player p₂).2] at h1
    exact (Option.some.inj h1).symm

/-! ## Block Scales, Edge Costs, and the `ShapleyNetworkGame` Instance -/

noncomputable def blockScaleAux (ε : ℝ) : (d : Nat) → (Fin d → BlockStep) → ℝ
  | 0, _ => 1
  | d + 1, f =>
    let (_, seg, _) := f (Fin.last d)
    blockScaleAux ε d (Fin.init f) * (xParam ε seg.1 / (alphaParam ε * 36))

noncomputable def blockScale {t : Nat} (ε : ℝ) (addr : Addr t) : ℝ :=
  blockScaleAux ε addr.1.1 addr.2

lemma blockScale_child {t : Nat} (ε : ℝ) (addr : Addr t) (h : addr.1.1 + 1 < t)
    (q : Fin 6) (seg : Fin 7) (sub : Fin 6) :
    blockScale ε (childAddr addr h (q, seg, sub)) =
      blockScale ε addr * (xParam ε seg.1 / (alphaParam ε * 36)) := by
  simp [blockScale, childAddr, blockScaleAux, Fin.init_snoc, Fin.snoc_last]

lemma blockScale_pos {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (addr : Addr t) :
    0 < blockScale ε addr := by
  rcases addr with ⟨⟨d, hd⟩, f⟩
  unfold blockScale
  dsimp only
  induction d with
  | zero =>
    simp [blockScaleAux]
  | succ d ih =>
    have hd' : d < t := Nat.lt_of_succ_lt hd
    have hprev := ih hd' (Fin.init f)
    rcases hlast : f (Fin.last d) with ⟨q, seg, sub⟩
    dsimp only [blockScaleAux]
    rw [hlast]
    have hx : 0 < xParam ε seg.1 := xParam_pos h0 h1 (by omega)
    have ha : 0 < alphaParam ε := alphaParam_pos h0 h1
    positivity

lemma sum_blockScaleAux {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (d : Nat) :
    ∑ f : Fin d → BlockStep, blockScaleAux ε d f = ((alphaParam ε)⁻¹) ^ d := by
  have ha_ne : alphaParam ε ≠ 0 := (alphaParam_pos h0 h1).ne'
  induction d with
  | zero =>
    simp [blockScaleAux]
  | succ d ih =>
    let eqv : (Fin (d + 1) → BlockStep) ≃ (Fin d → BlockStep) × BlockStep :=
      { toFun := fun f ↦ (Fin.init f, f (Fin.last d))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun f ↦ Fin.snoc_init_self f
        right_inv := fun ⟨f, s⟩ ↦ by simp [Fin.init_snoc, Fin.snoc_last] }
    rw [Fintype.sum_equiv eqv _ (fun p ↦ blockScaleAux ε d p.1 *
      (xParam ε p.2.2.1.1 / (alphaParam ε * 36))) (by
        intro f; dsimp only [eqv, blockScaleAux]; rfl)]
    rw [Fintype.sum_prod_type]
    have hstep :
        ∑ s : BlockStep, (xParam ε s.2.1.1 / (alphaParam ε * 36)) = (alphaParam ε)⁻¹ := by
      simp_rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      have hfl : ∑ seg : Fin 7, xParam ε seg.1 = 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun m ↦ xParam ε m) 7]
        exact sum_floor_xParam ε
      have hseg_sum :
          (6 : ℝ) * ∑ seg : Fin 7, (6 : ℝ) * (xParam ε seg.1 / (alphaParam ε * 36)) =
            (36 / (alphaParam ε * 36)) * ∑ seg : Fin 7, xParam ε seg.1 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro seg _; ring
      rw [hseg_sum, hfl]
      field_simp [ha_ne]
    have hpull :
        (∑ x : Fin d → BlockStep,
          ∑ y : BlockStep, blockScaleAux ε d x * (xParam ε y.2.1.1 / (alphaParam ε * 36))) =
        (∑ x : Fin d → BlockStep, blockScaleAux ε d x) *
          ∑ y : BlockStep, (xParam ε y.2.1.1 / (alphaParam ε * 36)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum]
    rw [hpull, ih, hstep, pow_succ]

noncomputable def playerEdgeCost {t : Nat} (ε : ℝ) : PosPlayer t → ℝ
  | .roof => 1
  | .chord addr _ r => blockScale ε addr * (xParam ε (7 + r.1) / (alphaParam ε * 6))
  | .floor addr _ seg _ => blockScale ε addr * (xParam ε seg.1 / (alphaParam ε * 36))

lemma playerEdgeCost_pos {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (p : PosPlayer t) :
    0 < playerEdgeCost ε p := by
  cases p with
  | roof => simp [playerEdgeCost]
  | chord addr q r =>
    dsimp only [playerEdgeCost]
    have hb := blockScale_pos h0 h1 addr
    have hx := xParam_pos h0 h1 (e := 7 + r.1) (by omega)
    have ha := alphaParam_pos h0 h1
    positivity
  | floor addr q seg sub =>
    dsimp only [playerEdgeCost]
    have hb := blockScale_pos h0 h1 addr
    have hx := xParam_pos h0 h1 (e := seg.1) (by omega)
    have ha := alphaParam_pos h0 h1
    positivity

def posGraph (t : Nat) : SimpleGraph (PosVertex t) :=
  SimpleGraph.fromEdgeSet (Set.range (directEdge (t := t)))

lemma posGraph_adj_directEdge {t : Nat} (p : PosPlayer t) :
    (posGraph t).Adj (playerSrc p) (playerDst p) := by
  rw [posGraph, fromEdgeSet_adj]
  exact ⟨⟨p, rfl⟩, playerSrc_ne_playerDst p⟩

lemma posGraph_adj_iff {t : Nat} {u v : PosVertex t} :
    (posGraph t).Adj u v ↔ ∃ p : PosPlayer t, s(u, v) = directEdge p := by
  rw [posGraph, fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨p, hp⟩, _⟩
    exact ⟨p, hp.symm⟩
  · rintro ⟨p, hp⟩
    refine ⟨⟨p, hp.symm⟩, ?_⟩
    intro huv
    subst huv
    unfold directEdge at hp
    rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact playerSrc_ne_playerDst p (h1.symm.trans h2)
    · exact playerSrc_ne_playerDst p (h2.symm.trans h1)

/-- The depth-`t` recursive undirected Shapley network design game at convex parameter `ε ∈ (0, 1]`. -/
noncomputable def posGame (t : Nat) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ShapleyNetworkGame (PosVertex t) (PosPlayer t) where
  graph := posGraph t
  cost := fun e ↦ ∑ p ∈ univ.filter (fun p : PosPlayer t ↦ directEdge p = e), playerEdgeCost ε p
  cost_nonneg := fun _ ↦ sum_nonneg fun p _ ↦ (playerEdgeCost_pos h0 h1 p).le
  src := playerSrc
  dst := playerDst
  reachable := fun p ↦ (posGraph_adj_directEdge p).reachable

@[simp]
lemma posGame_cost_directEdge {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) (p : PosPlayer t) :
    (posGame t ε h0 h1).cost (directEdge p) = playerEdgeCost ε p := by
  dsimp only [posGame]
  have hfilt : univ.filter (fun q : PosPlayer t ↦ directEdge q = directEdge p) = {p} := by
    ext q
    simp [directEdge_injective.eq_iff]
  rw [hfilt, sum_singleton]

lemma posGame_cost_pos {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ∀ e ∈ (posGame t ε h0 h1).graph.edgeSet, 0 < (posGame t ε h0 h1).cost e := by
  intro e he
  dsimp only [posGame] at he
  rw [posGraph, edgeSet_fromEdgeSet] at he
  rcases he.1 with ⟨p, rfl⟩
  rw [posGame_cost_directEdge h0 h1 p]
  exact playerEdgeCost_pos h0 h1 p

/-! ## Subtree Addresses and Two-Terminal Interior Regions -/

def IsSubAddr {t : Nat} (anc desc : Addr t) : Prop :=
  ∃ hle : anc.1.1 ≤ desc.1.1,
    ∀ i : Fin anc.1.1, desc.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩ = anc.2 i

instance instDecidableIsSubAddr {t : Nat} (anc desc : Addr t) :
    Decidable (IsSubAddr anc desc) := by
  unfold IsSubAddr
  infer_instance

def IsUnderStep {t : Nat} (anc : Addr t) (step : BlockStep) (desc : Addr t) : Prop :=
  ∃ hlt : anc.1.1 < desc.1.1,
    (∀ i : Fin anc.1.1, desc.2 ⟨i.1, Nat.lt_trans i.2 hlt⟩ = anc.2 i) ∧
    desc.2 ⟨anc.1.1, hlt⟩ = step

instance instDecidableIsUnderStep {t : Nat} (anc : Addr t) (step : BlockStep) (desc : Addr t) :
    Decidable (IsUnderStep anc step desc) := by
  unfold IsUnderStep
  infer_instance

lemma isSubAddr_refl {t : Nat} (a : Addr t) : IsSubAddr a a :=
  ⟨le_refl _, fun _ ↦ rfl⟩

lemma isSubAddr_trans {t : Nat} {a b c : Addr t} (hab : IsSubAddr a b) (hbc : IsSubAddr b c) :
    IsSubAddr a c := by
  rcases hab with ⟨h1, hf1⟩
  rcases hbc with ⟨h2, hf2⟩
  refine ⟨le_trans h1 h2, fun i ↦ ?_⟩
  exact (hf2 ⟨i.1, Nat.lt_of_lt_of_le i.2 h1⟩).trans (hf1 i)

lemma isSubAddr_iff_eq_or_underStep {t : Nat} (anc desc : Addr t) :
    IsSubAddr anc desc ↔ anc = desc ∨ ∃ step : BlockStep, IsUnderStep anc step desc := by
  constructor
  · rintro ⟨hle, hpre⟩
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · left
      rcases anc with ⟨⟨da, hda⟩, fa⟩
      rcases desc with ⟨⟨dd, hdd⟩, fd⟩
      dsimp only at heq hpre
      subst heq
      congr
      funext i
      exact (hpre i).symm
    · right
      exact ⟨desc.2 ⟨anc.1.1, hlt⟩, hlt, hpre, rfl⟩
  · rintro (rfl | ⟨step, hlt, hpre, _⟩)
    · exact isSubAddr_refl anc
    · exact ⟨Nat.le_of_lt hlt, hpre⟩

lemma isUnderStep_iff_childAddr {t : Nat} (anc : Addr t) (h : anc.1.1 + 1 < t)
    (step : BlockStep) (desc : Addr t) :
    IsUnderStep anc step desc ↔ IsSubAddr (childAddr anc h step) desc := by
  constructor
  · rintro ⟨hlt, hpre, hstep⟩
    refine ⟨hlt, fun i ↦ ?_⟩
    dsimp only [childAddr] at i ⊢
    by_cases hi : i.1 < anc.1.1
    · have hi_eq : i = (⟨i.1, hi⟩ : Fin anc.1.1).castSucc := Fin.ext rfl
      rw [hi_eq, Fin.snoc_castSucc (α := fun _ ↦ BlockStep)]
      exact hpre ⟨i.1, hi⟩
    · have hi_eq : i.1 = anc.1.1 := by omega
      have hfin : i = Fin.last anc.1.1 := Fin.ext hi_eq
      rw [hfin, Fin.snoc_last (α := fun _ ↦ BlockStep)]
      have hidx : (⟨(Fin.last anc.1.1).1, Nat.lt_of_lt_of_le (Fin.last anc.1.1).2 hlt⟩ : Fin desc.1.1) =
          ⟨anc.1.1, hlt⟩ := Fin.ext rfl
      rw [hidx]
      exact hstep
  · rintro ⟨hle, hpre⟩
    dsimp only [childAddr] at hle hpre
    refine ⟨hle, fun i ↦ ?_, ?_⟩
    · have h1 := hpre i.castSucc
      rw [Fin.snoc_castSucc (α := fun _ ↦ BlockStep)] at h1
      exact h1
    · have h2 := hpre (Fin.last anc.1.1)
      rw [Fin.snoc_last (α := fun _ ↦ BlockStep)] at h2
      exact h2

lemma isUnderStep_unique {t : Nat} {anc desc : Addr t} {s₁ s₂ : BlockStep}
    (h1 : IsUnderStep anc s₁ desc) (h2 : IsUnderStep anc s₂ desc) :
    s₁ = s₂ := by
  rcases h1 with ⟨_, _, e1⟩
  rcases h2 with ⟨_, _, e2⟩
  exact e1.symm.trans e2

def inBlockInt {t : Nat} (addr : Addr t) : PosVertex t → Prop
  | .rootL | .rootR => False
  | .joinV a _ | .mainIntV a _ _ | .subIntV a _ _ _ => IsSubAddr addr a

instance instDecidableInBlockInt {t : Nat} (addr : Addr t) (v : PosVertex t) :
    Decidable (inBlockInt addr v) := by
  cases v <;> unfold inBlockInt <;> infer_instance

def inGadgetInt {t : Nat} (addr : Addr t) (q : Fin 6) : PosVertex t → Prop
  | .rootL | .rootR => False
  | .joinV a _ => ∃ seg : Fin 7, ∃ sub : Fin 6, IsUnderStep addr (q, seg, sub) a
  | .mainIntV a q' _ | .subIntV a q' _ _ =>
    (a = addr ∧ q' = q) ∨ ∃ seg : Fin 7, ∃ sub : Fin 6, IsUnderStep addr (q, seg, sub) a

instance instDecidableInGadgetInt {t : Nat} (addr : Addr t) (q : Fin 6) (v : PosVertex t) :
    Decidable (inGadgetInt addr q v) := by
  cases v <;> unfold inGadgetInt <;> infer_instance

def inSegInt {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7) : PosVertex t → Prop
  | .rootL | .rootR => False
  | .joinV a _ | .mainIntV a _ _ => ∃ sub : Fin 6, IsUnderStep addr (q, seg, sub) a
  | .subIntV a q' seg' _ =>
    (a = addr ∧ q' = q ∧ seg' = seg) ∨ ∃ sub : Fin 6, IsUnderStep addr (q, seg, sub) a

instance instDecidableInSegInt {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7)
    (v : PosVertex t) : Decidable (inSegInt addr q seg v) := by
  cases v <;> unfold inSegInt <;> infer_instance

/-- Strictly interior vertices of block `addr`. -/
def blockIntV {t : Nat} (addr : Addr t) : Finset (PosVertex t) :=
  univ.filter (inBlockInt addr)

/-- Strictly interior vertices of gadget `(addr, q)`. -/
def gadgetIntV {t : Nat} (addr : Addr t) (q : Fin 6) : Finset (PosVertex t) :=
  univ.filter (inGadgetInt addr q)

/-- Strictly interior vertices of subdivided floor segment `(addr, q, seg)`. -/
def segIntV {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7) : Finset (PosVertex t) :=
  univ.filter (inSegInt addr q seg)

/-- Strictly interior vertices of the child under-block below floor sub-edge `(addr, q, seg, sub)`
(empty at depth `t - 1`). -/
def subCellIntV {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7) (sub : Fin 6) :
    Finset (PosVertex t) :=
  if h : addr.1.1 + 1 < t then blockIntV (childAddr addr h (q, seg, sub)) else ∅

lemma vertexDepth_ge_of_mem_blockIntV {t : Nat} {addr : Addr t} {v : PosVertex t}
    (hv : v ∈ blockIntV addr) : addr.1.1 + 1 ≤ vertexDepth v := by
  rw [blockIntV, mem_filter] at hv
  cases v with
  | rootL | rootR => exact False.elim hv.2
  | joinV a _ | mainIntV a _ _ | subIntV a _ _ _ =>
    rcases hv.2 with ⟨hle, _⟩
    simp only [vertexDepth]
    omega

lemma blockEndL_notMem_blockIntV {t : Nat} (addr : Addr t) :
    blockEndL addr ∉ blockIntV addr := by
  intro hmem
  have h1 := vertexDepth_ge_of_mem_blockIntV hmem
  have h2 := (vertexDepth_blockEnds_le addr).1
  omega

lemma blockEndR_notMem_blockIntV {t : Nat} (addr : Addr t) :
    blockEndR addr ∉ blockIntV addr := by
  intro hmem
  have h1 := vertexDepth_ge_of_mem_blockIntV hmem
  have h2 := (vertexDepth_blockEnds_le addr).2
  omega

lemma gadgetIntV_subset_blockIntV {t : Nat} (addr : Addr t) (q : Fin 6) :
    gadgetIntV addr q ⊆ blockIntV addr := by
  intro v hv
  rw [gadgetIntV, mem_filter] at hv
  rw [blockIntV, mem_filter]
  refine ⟨mem_univ v, ?_⟩
  cases v with
  | rootL | rootR => exact False.elim hv.2
  | joinV a _ =>
    rcases hv.2 with ⟨seg, sub, hu⟩
    exact (isSubAddr_iff_eq_or_underStep addr a).mpr (Or.inr ⟨(q, seg, sub), hu⟩)
  | mainIntV a _ _ =>
    rcases hv.2 with ⟨rfl, _⟩ | ⟨seg, sub, hu⟩
    · exact isSubAddr_refl a
    · exact (isSubAddr_iff_eq_or_underStep addr a).mpr (Or.inr ⟨(q, seg, sub), hu⟩)
  | subIntV a _ _ _ =>
    rcases hv.2 with ⟨rfl, _⟩ | ⟨seg, sub, hu⟩
    · exact isSubAddr_refl a
    · exact (isSubAddr_iff_eq_or_underStep addr a).mpr (Or.inr ⟨(q, seg, sub), hu⟩)

lemma segIntV_subset_gadgetIntV {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7) :
    segIntV addr q seg ⊆ gadgetIntV addr q := by
  intro v hv
  rw [segIntV, mem_filter] at hv
  rw [gadgetIntV, mem_filter]
  refine ⟨mem_univ v, ?_⟩
  cases v with
  | rootL | rootR => exact False.elim hv.2
  | joinV a _ =>
    rcases hv.2 with ⟨sub, hu⟩; exact ⟨seg, sub, hu⟩
  | mainIntV a _ _ =>
    rcases hv.2 with ⟨sub, hu⟩; exact Or.inr ⟨seg, sub, hu⟩
  | subIntV a _ _ _ =>
    rcases hv.2 with ⟨rfl, rfl, _⟩ | ⟨sub, hu⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨seg, sub, hu⟩

lemma subCellIntV_subset_segIntV {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7)
    (sub : Fin 6) :
    subCellIntV addr q seg sub ⊆ segIntV addr q seg := by
  unfold subCellIntV
  split_ifs with h
  · intro v hv
    rw [blockIntV, mem_filter] at hv
    rw [segIntV, mem_filter]
    refine ⟨mem_univ v, ?_⟩
    cases v with
    | rootL | rootR => exact False.elim hv.2
    | joinV a _ =>
      exact ⟨sub, (isUnderStep_iff_childAddr addr h (q, seg, sub) a).mpr hv.2⟩
    | mainIntV a _ _ =>
      exact ⟨sub, (isUnderStep_iff_childAddr addr h (q, seg, sub) a).mpr hv.2⟩
    | subIntV a _ _ _ =>
      exact Or.inr ⟨sub, (isUnderStep_iff_childAddr addr h (q, seg, sub) a).mpr hv.2⟩
  · exact empty_subset _

lemma gadgetChain_notMem_gadgetIntV {t : Nat} (addr : Addr t) (i : Fin 7) (q : Fin 6) :
    gadgetChain addr i ∉ gadgetIntV addr q := by
  intro hmem
  rw [gadgetChain_eq_ite] at hmem
  split_ifs at hmem
  · exact blockEndL_notMem_blockIntV addr (gadgetIntV_subset_blockIntV addr q hmem)
  · exact blockEndR_notMem_blockIntV addr (gadgetIntV_subset_blockIntV addr q hmem)
  · rw [gadgetIntV, mem_filter] at hmem
    rcases hmem.2 with ⟨_, _, hlt, _⟩
    omega

lemma gadgetVert_notMem_segIntV {t : Nat} (addr : Addr t) (q q' : Fin 6) (u : Fin 8)
    (seg' : Fin 7) :
    gadgetVert addr q u ∉ segIntV addr q' seg' := by
  have hdep := vertexDepth_gadgetVert_le addr q u
  rw [segIntV, mem_filter]
  rintro ⟨_, hmem⟩
  cases hv : gadgetVert addr q u with
  | rootL | rootR =>
    rw [hv] at hmem
    exact hmem
  | joinV a _ | mainIntV a _ _ =>
    rw [hv] at hmem hdep
    rcases hmem with ⟨_, hlt, _⟩
    simp only [vertexDepth] at hdep
    omega
  | subIntV a q'' seg'' s'' =>
    have hge : addr.1.1 ≤ a.1.1 := by
      rw [hv] at hmem
      rcases hmem with ⟨rfl, _⟩ | ⟨_, hlt, _⟩
      · exact le_refl _
      · omega
    exact gadgetVert_ne_subIntV_ge addr a hge q q'' u seg'' s'' hv

lemma gadgetIntV_disjoint {t : Nat} (addr : Addr t) {q₁ q₂ : Fin 6} (hne : q₁ ≠ q₂) :
    Disjoint (gadgetIntV addr q₁) (gadgetIntV addr q₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [gadgetIntV, mem_filter] at hv1 hv2
  cases v with
  | rootL | rootR => exact False.elim hv1.2
  | joinV a _ =>
    rcases hv1.2 with ⟨s1, b1, h1⟩
    rcases hv2.2 with ⟨s2, b2, h2⟩
    exact hne (Prod.mk.inj (isUnderStep_unique h1 h2)).1
  | mainIntV a q' _ =>
    rcases hv1.2 with ⟨heq1, hq1⟩ | ⟨s1, b1, h1⟩ <;>
    rcases hv2.2 with ⟨heq2, hq2⟩ | ⟨s2, b2, h2⟩
    · exact hne (hq1.symm.trans hq2)
    · rcases h2 with ⟨hlt, _⟩; rw [heq1] at hlt; omega
    · rcases h1 with ⟨hlt, _⟩; rw [heq2] at hlt; omega
    · exact hne (Prod.mk.inj (isUnderStep_unique h1 h2)).1
  | subIntV a q' _ _ =>
    rcases hv1.2 with ⟨heq1, hq1⟩ | ⟨s1, b1, h1⟩ <;>
    rcases hv2.2 with ⟨heq2, hq2⟩ | ⟨s2, b2, h2⟩
    · exact hne (hq1.symm.trans hq2)
    · rcases h2 with ⟨hlt, _⟩; rw [heq1] at hlt; omega
    · rcases h1 with ⟨hlt, _⟩; rw [heq2] at hlt; omega
    · exact hne (Prod.mk.inj (isUnderStep_unique h1 h2)).1

lemma segIntV_disjoint {t : Nat} (addr : Addr t) (q : Fin 6) {seg₁ seg₂ : Fin 7}
    (hne : seg₁ ≠ seg₂) :
    Disjoint (segIntV addr q seg₁) (segIntV addr q seg₂) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [segIntV, mem_filter] at hv1 hv2
  cases v with
  | rootL | rootR => exact False.elim hv1.2
  | joinV a _ | mainIntV a _ _ =>
    rcases hv1.2 with ⟨b1, h1⟩; rcases hv2.2 with ⟨b2, h2⟩
    exact hne (Prod.mk.inj (Prod.mk.inj (isUnderStep_unique h1 h2)).2).1
  | subIntV a q' seg' _ =>
    rcases hv1.2 with ⟨heq1, _, hs1⟩ | ⟨b1, h1⟩ <;>
    rcases hv2.2 with ⟨heq2, _, hs2⟩ | ⟨b2, h2⟩
    · exact hne (hs1.symm.trans hs2)
    · rcases h2 with ⟨hlt, _⟩; rw [heq1] at hlt; omega
    · rcases h1 with ⟨hlt, _⟩; rw [heq2] at hlt; omega
    · exact hne (Prod.mk.inj (Prod.mk.inj (isUnderStep_unique h1 h2)).2).1

lemma subCellIntV_disjoint {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7)
    {sub₁ sub₂ : Fin 6} (hne : sub₁ ≠ sub₂) :
    Disjoint (subCellIntV addr q seg sub₁) (subCellIntV addr q seg sub₂) := by
  unfold subCellIntV
  split_ifs with h
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [blockIntV, mem_filter] at hv1 hv2
    cases v with
    | rootL | rootR => exact False.elim hv1.2
    | joinV a _ | mainIntV a _ _ | subIntV a _ _ _ =>
      have hu1 := (isUnderStep_iff_childAddr addr h (q, seg, sub₁) a).mpr hv1.2
      have hu2 := (isUnderStep_iff_childAddr addr h (q, seg, sub₂) a).mpr hv2.2
      exact hne (Prod.mk.inj (Prod.mk.inj (isUnderStep_unique hu1 hu2)).2).2
  · simp

/-- Predicate that player `p` is created inside the subtree of `addr`. -/
def IsPlayerInBlock {t : Nat} (addr : Addr t) : PosPlayer t → Prop
  | .roof => False
  | .chord a _ _ | .floor a _ _ _ => IsSubAddr addr a

instance instDecidableIsPlayerInBlock {t : Nat} (addr : Addr t) (p : PosPlayer t) :
    Decidable (IsPlayerInBlock addr p) := by
  cases p <;> unfold IsPlayerInBlock <;> infer_instance

private lemma subAddr_verts_in_block {t : Nat} {anc desc : Addr t} (hsub : IsSubAddr anc desc) :
    (blockEndL desc ∈ blockIntV anc ∨ blockEndL desc = blockEndL anc ∨
      blockEndL desc = blockEndR anc) ∧
    (blockEndR desc ∈ blockIntV anc ∨ blockEndR desc = blockEndL anc ∨
      blockEndR desc = blockEndR anc) := by
  rcases desc with ⟨⟨dd, hdd⟩, fd⟩
  induction dd with
  | zero =>
    rcases hsub with ⟨hle, _⟩
    have hanc0 : anc = ⟨⟨0, hdd⟩, fd⟩ := by
      rcases anc with ⟨⟨da, hda⟩, fa⟩
      dsimp only at hle
      have hda0 : da = 0 := by omega
      subst hda0
      congr; funext i; exact Fin.elim0 i
    subst hanc0
    exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
  | succ d ih =>
    by_cases heq : anc.1.1 = d + 1
    · have hanc_eq : anc = ⟨⟨d + 1, hdd⟩, fd⟩ := by
        rcases hsub with ⟨_, hpre⟩
        rcases anc with ⟨⟨da, hda⟩, fa⟩
        dsimp only at heq hpre
        subst heq
        congr; funext i; exact (hpre i).symm
      subst hanc_eq
      exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    · rcases hsub with ⟨hle, hpre⟩
      dsimp only at hle
      have hd_lt : d < t := Nat.lt_of_succ_lt hdd
      let pAddr : Addr t := ⟨⟨d, hd_lt⟩, Fin.init fd⟩
      have hp_sub : IsSubAddr anc pAddr := by
        refine ⟨by dsimp only [pAddr]; omega, fun i ↦ ?_⟩
        dsimp only [pAddr, Fin.init]
        exact hpre i
      obtain ⟨hL_p, hR_p⟩ := ih hd_lt (Fin.init fd) hp_sub
      have hgc_in : ∀ i : Fin 7,
          gadgetChain pAddr i ∈ blockIntV anc ∨
            gadgetChain pAddr i = blockEndL anc ∨ gadgetChain pAddr i = blockEndR anc := by
        intro i
        rw [gadgetChain_eq_ite]
        split_ifs
        · exact hL_p
        · exact hR_p
        · left; rw [blockIntV, mem_filter]; exact ⟨mem_univ _, hp_sub⟩
      have hgv_in : ∀ (q : Fin 6) (u : Fin 8),
          gadgetVert pAddr q u ∈ blockIntV anc ∨
            gadgetVert pAddr q u = blockEndL anc ∨ gadgetVert pAddr q u = blockEndR anc := by
        intro q u
        rw [gadgetVert_eq_ite]
        split_ifs
        · exact hgc_in _
        · exact hgc_in _
        · left; rw [blockIntV, mem_filter]; exact ⟨mem_univ _, hp_sub⟩
      have hsubV : ∀ (q : Fin 6) (seg : Fin 7) (s : Fin 7),
          subVert pAddr q seg s ∈ blockIntV anc ∨
            subVert pAddr q seg s = blockEndL anc ∨ subVert pAddr q seg s = blockEndR anc := by
        intro q seg s
        rw [subVert_eq_ite]
        split_ifs
        · exact hgv_in _ _
        · exact hgv_in _ _
        · left; rw [blockIntV, mem_filter]; exact ⟨mem_univ _, hp_sub⟩
      rcases hstep : fd (Fin.last d) with ⟨q, seg, sub⟩
      have hL_eq : blockEndL ⟨⟨d + 1, hdd⟩, fd⟩ = subVert pAddr q seg sub.castSucc := by
        simp [blockEndL, blockEndsAux, pAddr, subVert, blockEndR, hstep]
      have hR_eq : blockEndR ⟨⟨d + 1, hdd⟩, fd⟩ = subVert pAddr q seg sub.succ := by
        simp [blockEndR, blockEndsAux, pAddr, subVert, blockEndL, hstep]
      rw [hL_eq, hR_eq]
      exact ⟨hsubV q seg sub.castSucc, hsubV q seg sub.succ⟩

lemma player_verts_in_block_of_subAddr {t : Nat} {anc a : Addr t} (hsub : IsSubAddr anc a) :
    (∀ (q : Fin 6) (u : Fin 8),
      gadgetVert a q u ∈ blockIntV anc ∨
        gadgetVert a q u = blockEndL anc ∨ gadgetVert a q u = blockEndR anc) ∧
    (∀ (q : Fin 6) (seg : Fin 7) (s : Fin 7),
      subVert a q seg s ∈ blockIntV anc ∨
        subVert a q seg s = blockEndL anc ∨ subVert a q seg s = blockEndR anc) := by
  obtain ⟨hL, hR⟩ := subAddr_verts_in_block hsub
  have hgc : ∀ i : Fin 7,
      gadgetChain a i ∈ blockIntV anc ∨
        gadgetChain a i = blockEndL anc ∨ gadgetChain a i = blockEndR anc := by
    intro i
    rw [gadgetChain_eq_ite]
    split_ifs
    · exact hL
    · exact hR
    · left; rw [blockIntV, mem_filter]; exact ⟨mem_univ _, hsub⟩
  have hgv : ∀ (q : Fin 6) (u : Fin 8),
      gadgetVert a q u ∈ blockIntV anc ∨
        gadgetVert a q u = blockEndL anc ∨ gadgetVert a q u = blockEndR anc := by
    intro q u
    rw [gadgetVert_eq_ite]
    split_ifs
    · exact hgc _
    · exact hgc _
    · left; rw [blockIntV, mem_filter]; exact ⟨mem_univ _, hsub⟩
  refine ⟨hgv, fun q seg s ↦ ?_⟩
  rw [subVert_eq_ite]
  split_ifs
  · exact hgv q seg.castSucc
  · exact hgv q seg.succ
  · left; rw [blockIntV, mem_filter]; exact ⟨mem_univ _, hsub⟩

private lemma isSubAddr_of_blockEnd_mem {t : Nat} (addr : Addr t) :
    ∀ (d : Nat) (a : Addr t), a.1.1 = d →
      (blockEndL a ∈ blockIntV addr → IsSubAddr addr a) ∧
      (blockEndR a ∈ blockIntV addr → IsSubAddr addr a) := by
  intro d
  induction d with
  | zero =>
    intro a hd0
    rcases a with ⟨⟨da, hda⟩, fa⟩
    dsimp only at hd0; subst hd0
    simp [blockEndL, blockEndR, blockEndsAux, blockIntV, inBlockInt]
  | succ d ih =>
    intro a hds
    rcases a with ⟨⟨da, hda⟩, fa⟩
    dsimp only at hds; subst hds
    let hd' : d < t := Nat.lt_of_succ_lt hda
    let pAddr : Addr t := ⟨⟨d, hd'⟩, Fin.init fa⟩
    obtain ⟨ihL, ihR⟩ := ih pAddr rfl
    have hp_sub : IsSubAddr pAddr ⟨⟨d + 1, hda⟩, fa⟩ := by
      refine ⟨by dsimp only [pAddr]; omega, fun i ↦ ?_⟩
      dsimp only [pAddr, Fin.init]; rfl
    have hgc : ∀ i : Fin 7, gadgetChain pAddr i ∈ blockIntV addr → IsSubAddr addr pAddr := by
      intro i hi
      rw [gadgetChain_eq_ite] at hi
      split_ifs at hi
      · exact ihL hi
      · exact ihR hi
      · rw [blockIntV, mem_filter] at hi; exact hi.2
    have hgv : ∀ (q : Fin 6) (u : Fin 8),
        gadgetVert pAddr q u ∈ blockIntV addr → IsSubAddr addr pAddr := by
      intro q u hu
      rw [gadgetVert_eq_ite] at hu
      split_ifs at hu
      · exact hgc _ hu
      · exact hgc _ hu
      · rw [blockIntV, mem_filter] at hu; exact hu.2
    have hsv : ∀ (q : Fin 6) (seg : Fin 7) (s : Fin 7),
        subVert pAddr q seg s ∈ blockIntV addr → IsSubAddr addr pAddr := by
      intro q seg s hs
      rw [subVert_eq_ite] at hs
      split_ifs at hs
      · exact hgv q _ hs
      · exact hgv q _ hs
      · rw [blockIntV, mem_filter] at hs; exact hs.2
    rcases hstep : fa (Fin.last d) with ⟨q, seg, sub⟩
    have hL_eq : blockEndL ⟨⟨d + 1, hda⟩, fa⟩ = subVert pAddr q seg sub.castSucc := by
      simp [blockEndL, blockEndsAux, pAddr, subVert, blockEndR, hstep]
    have hR_eq : blockEndR ⟨⟨d + 1, hda⟩, fa⟩ = subVert pAddr q seg sub.succ := by
      simp [blockEndR, blockEndsAux, pAddr, subVert, blockEndL, hstep]
    rw [hL_eq, hR_eq]
    exact ⟨fun h ↦ isSubAddr_trans (hsv q seg _ h) hp_sub,
      fun h ↦ isSubAddr_trans (hsv q seg _ h) hp_sub⟩

lemma isPlayerInBlock_of_endpoint_mem {t : Nat} {addr : Addr t} {p : PosPlayer t}
    (hmem : playerSrc p ∈ blockIntV addr ∨ playerDst p ∈ blockIntV addr) :
    IsPlayerInBlock addr p := by
  have hgc_chk : ∀ (a : Addr t) (i : Fin 7),
      gadgetChain a i ∈ blockIntV addr → IsSubAddr addr a := by
    intro a i hi
    rw [gadgetChain_eq_ite] at hi
    split_ifs at hi
    · exact (isSubAddr_of_blockEnd_mem addr a.1.1 a rfl).1 hi
    · exact (isSubAddr_of_blockEnd_mem addr a.1.1 a rfl).2 hi
    · rw [blockIntV, mem_filter] at hi; exact hi.2
  have hgv_chk : ∀ (a : Addr t) (q : Fin 6) (u : Fin 8),
      gadgetVert a q u ∈ blockIntV addr → IsSubAddr addr a := by
    intro a q u hu
    rw [gadgetVert_eq_ite] at hu
    split_ifs at hu
    · exact hgc_chk a _ hu
    · exact hgc_chk a _ hu
    · rw [blockIntV, mem_filter] at hu; exact hu.2
  have hsv_chk : ∀ (a : Addr t) (q : Fin 6) (seg : Fin 7) (s : Fin 7),
      subVert a q seg s ∈ blockIntV addr → IsSubAddr addr a := by
    intro a q seg s hs
    rw [subVert_eq_ite] at hs
    split_ifs at hs
    · exact hgv_chk a q _ hs
    · exact hgv_chk a q _ hs
    · rw [blockIntV, mem_filter] at hs; exact hs.2
  cases p with
  | roof =>
    rcases hmem with h | h <;> simp [playerSrc, playerDst, blockIntV, inBlockInt] at h
  | chord a q r =>
    rcases hmem with h | h <;> exact hgv_chk a q _ h
  | floor a q seg sub =>
    rcases hmem with h | h <;> exact hsv_chk a q seg _ h

/-- **Block Two-Terminal Cut Theorem** -/
theorem isTwoTerminal_blockIntV {t : Nat} (addr : Addr t) :
    IsTwoTerminal (posGraph t) (blockIntV addr) (blockEndL addr) (blockEndR addr) where
  ne := blockEndL_ne_blockEndR addr
  left_notMem := blockEndL_notMem_blockIntV addr
  right_notMem := blockEndR_notMem_blockIntV addr
  adj_subset := by
    intro x y hx hadj
    obtain ⟨p, hp⟩ := posGraph_adj_iff.mp hadj
    unfold directEdge at hp
    have hmem_p := Sym2.eq_iff.mp hp
    have hin : IsPlayerInBlock addr p := by
      rcases hmem_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact isPlayerInBlock_of_endpoint_mem (Or.inl hx)
      · exact isPlayerInBlock_of_endpoint_mem (Or.inr hx)
    cases p with
    | roof => cases hin
    | chord a q r =>
      rcases hmem_p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact (player_verts_in_block_of_subAddr hin).1 q _
    | floor a q seg sub =>
      rcases hmem_p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact (player_verts_in_block_of_subAddr hin).2 q seg _

private lemma subVert_in_seg_or_ends {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7)
    (s : Fin 7) :
    subVert addr q seg s ∈ segIntV addr q seg ∨
      subVert addr q seg s = gadgetVert addr q seg.castSucc ∨
      subVert addr q seg s = gadgetVert addr q seg.succ := by
  rw [subVert_eq_ite]
  split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · left; rw [segIntV, mem_filter]; exact ⟨mem_univ _, Or.inl ⟨rfl, rfl, rfl⟩⟩

private lemma gadgetVert_in_gadget_or_ends {t : Nat} (addr : Addr t) (q : Fin 6) (u : Fin 8) :
    gadgetVert addr q u ∈ gadgetIntV addr q ∨
      gadgetVert addr q u = gadgetEndL addr q ∨
      gadgetVert addr q u = gadgetEndR addr q := by
  rw [gadgetVert_eq_ite]
  split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · left; rw [gadgetIntV, mem_filter]; exact ⟨mem_univ _, Or.inl ⟨rfl, rfl⟩⟩

private lemma seg_or_ends_in_gadget_or_ends {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7)
    {v : PosVertex t}
    (hv : v ∈ segIntV addr q seg ∨
      v = gadgetVert addr q seg.castSucc ∨ v = gadgetVert addr q seg.succ) :
    v ∈ gadgetIntV addr q ∨ v = gadgetEndL addr q ∨ v = gadgetEndR addr q := by
  rcases hv with h1 | rfl | rfl
  · exact Or.inl (segIntV_subset_gadgetIntV addr q seg h1)
  · exact gadgetVert_in_gadget_or_ends addr q seg.castSucc
  · exact gadgetVert_in_gadget_or_ends addr q seg.succ

private lemma underStep_vert_in_seg {t : Nat} {addr a : Addr t} {q₀ : Fin 6} {seg₀ : Fin 7}
    {sub₀ : Fin 6} (hu : IsUnderStep addr (q₀, seg₀, sub₀) a) (hch : addr.1.1 + 1 < t)
    {v : PosVertex t}
    (hv : v ∈ blockIntV (childAddr addr hch (q₀, seg₀, sub₀)) ∨
      v = subVert addr q₀ seg₀ sub₀.castSucc ∨ v = subVert addr q₀ seg₀ sub₀.succ) :
    v ∈ segIntV addr q₀ seg₀ ∨
      v = gadgetVert addr q₀ seg₀.castSucc ∨ v = gadgetVert addr q₀ seg₀.succ := by
  have _ := hu
  rcases hv with hv_c | rfl | rfl
  · have h1 : v ∈ subCellIntV addr q₀ seg₀ sub₀ := by simp [subCellIntV, hch, hv_c]
    exact Or.inl (subCellIntV_subset_segIntV addr q₀ seg₀ sub₀ h1)
  · exact subVert_in_seg_or_ends addr q₀ seg₀ sub₀.castSucc
  · exact subVert_in_seg_or_ends addr q₀ seg₀ sub₀.succ

/-- **Gadget Two-Terminal Cut Theorem** -/
theorem isTwoTerminal_gadgetIntV {t : Nat} (addr : Addr t) (q : Fin 6) :
    IsTwoTerminal (posGraph t) (gadgetIntV addr q) (gadgetEndL addr q) (gadgetEndR addr q) where
  ne := gadgetEndL_ne_gadgetEndR addr q
  left_notMem := gadgetChain_notMem_gadgetIntV addr q.castSucc q
  right_notMem := gadgetChain_notMem_gadgetIntV addr q.succ q
  adj_subset := by
    intro x y hx hadj
    obtain ⟨p, hp⟩ := posGraph_adj_iff.mp hadj
    have hx_blk : x ∈ blockIntV addr := gadgetIntV_subset_blockIntV addr q hx
    have hmem_p : (x = playerSrc p ∧ y = playerDst p) ∨ (x = playerDst p ∧ y = playerSrc p) :=
      Sym2.eq_iff.mp hp
    have hin : IsPlayerInBlock addr p := by
      rcases hmem_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact isPlayerInBlock_of_endpoint_mem (Or.inl hx_blk)
      · exact isPlayerInBlock_of_endpoint_mem (Or.inr hx_blk)
    cases p with
    | roof => cases hin
    | chord a q' r' =>
      dsimp only [IsPlayerInBlock] at hin
      rcases (isSubAddr_iff_eq_or_underStep addr a).mp hin with ha_eq | ⟨⟨q₀, seg₀, sub₀⟩, hu⟩
      · have ha : a = addr := ha_eq.symm; subst a
        have hgv_q : ∀ u : Fin 8, gadgetVert addr q' u ∈ gadgetIntV addr q → q' = q := by
          intro u hu_mem
          rw [gadgetVert_eq_ite] at hu_mem
          split_ifs at hu_mem
          · exact absurd hu_mem (gadgetChain_notMem_gadgetIntV addr q'.castSucc q)
          · exact absurd hu_mem (gadgetChain_notMem_gadgetIntV addr q'.succ q)
          · rw [gadgetIntV, mem_filter] at hu_mem
            rcases hu_mem.2 with ⟨_, hq_eq⟩ | ⟨_, _, hlt, _⟩; exact hq_eq; omega
        have hqq' : q' = q := by
          rcases hmem_p with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hgv_q _ hx
        subst q'
        rcases hmem_p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact gadgetVert_in_gadget_or_ends addr q _
      · have hch : addr.1.1 + 1 < t := by
          rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a.1.2
        have hsub_ch := (isUnderStep_iff_childAddr addr hch (q₀, seg₀, sub₀) a).mp hu
        have hboth := (player_verts_in_block_of_subAddr hsub_ch).1 q'
        rw [blockEndL_child, blockEndR_child] at hboth
        have hx_q₀ : x ∈ gadgetIntV addr q₀ ∨ x = gadgetEndL addr q₀ ∨ x = gadgetEndR addr q₀ := by
          rcases hmem_p with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
            exact seg_or_ends_in_gadget_or_ends addr q₀ seg₀ (underStep_vert_in_seg hu hch (hboth _))
        have hq₀ : q₀ = q := by
          by_contra hne
          rcases hx_q₀ with hxq₀ | hL | hR
          · exact Finset.disjoint_left.mp (gadgetIntV_disjoint addr hne) hxq₀ hx
          · rw [hL] at hx; exact gadgetChain_notMem_gadgetIntV addr q₀.castSucc q hx
          · rw [hR] at hx; exact gadgetChain_notMem_gadgetIntV addr q₀.succ q hx
        subst q₀
        rcases hmem_p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact seg_or_ends_in_gadget_or_ends addr q seg₀ (underStep_vert_in_seg hu hch (hboth _))
    | floor a q' seg' sub' =>
      dsimp only [IsPlayerInBlock] at hin
      rcases (isSubAddr_iff_eq_or_underStep addr a).mp hin with ha_eq | ⟨⟨q₀, seg₀, sub₀⟩, hu⟩
      · have ha : a = addr := ha_eq.symm; subst a
        have hgv_q : ∀ u : Fin 8, gadgetVert addr q' u ∈ gadgetIntV addr q → q' = q := by
          intro u hu_mem
          rw [gadgetVert_eq_ite] at hu_mem
          split_ifs at hu_mem
          · exact absurd hu_mem (gadgetChain_notMem_gadgetIntV addr q'.castSucc q)
          · exact absurd hu_mem (gadgetChain_notMem_gadgetIntV addr q'.succ q)
          · rw [gadgetIntV, mem_filter] at hu_mem
            rcases hu_mem.2 with ⟨_, hq_eq⟩ | ⟨_, _, hlt, _⟩; exact hq_eq; omega
        have hsv_q : ∀ s : Fin 7, subVert addr q' seg' s ∈ gadgetIntV addr q → q' = q := by
          intro s hs_mem
          rw [subVert_eq_ite] at hs_mem
          split_ifs at hs_mem
          · exact hgv_q _ hs_mem
          · exact hgv_q _ hs_mem
          · rw [gadgetIntV, mem_filter] at hs_mem
            rcases hs_mem.2 with ⟨_, hq_eq⟩ | ⟨_, _, hlt, _⟩; exact hq_eq; omega
        have hqq' : q' = q := by
          rcases hmem_p with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hsv_q _ hx
        subst q'
        rcases hmem_p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact seg_or_ends_in_gadget_or_ends addr q seg' (subVert_in_seg_or_ends addr q seg' _)
      · have hch : addr.1.1 + 1 < t := by
          rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a.1.2
        have hsub_ch := (isUnderStep_iff_childAddr addr hch (q₀, seg₀, sub₀) a).mp hu
        have hboth := (player_verts_in_block_of_subAddr hsub_ch).2 q' seg'
        rw [blockEndL_child, blockEndR_child] at hboth
        have hx_q₀ : x ∈ gadgetIntV addr q₀ ∨ x = gadgetEndL addr q₀ ∨ x = gadgetEndR addr q₀ := by
          rcases hmem_p with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
            exact seg_or_ends_in_gadget_or_ends addr q₀ seg₀ (underStep_vert_in_seg hu hch (hboth _))
        have hq₀ : q₀ = q := by
          by_contra hne
          rcases hx_q₀ with hxq₀ | hL | hR
          · exact Finset.disjoint_left.mp (gadgetIntV_disjoint addr hne) hxq₀ hx
          · rw [hL] at hx; exact gadgetChain_notMem_gadgetIntV addr q₀.castSucc q hx
          · rw [hR] at hx; exact gadgetChain_notMem_gadgetIntV addr q₀.succ q hx
        subst q₀
        rcases hmem_p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact seg_or_ends_in_gadget_or_ends addr q seg₀ (underStep_vert_in_seg hu hch (hboth _))

/-- **Floor-Segment Two-Terminal Cut Theorem** -/
theorem isTwoTerminal_segIntV {t : Nat} (addr : Addr t) (q : Fin 6) (seg : Fin 7) :
    IsTwoTerminal (posGraph t) (segIntV addr q seg)
      (gadgetVert addr q seg.castSucc) (gadgetVert addr q seg.succ) where
  ne := fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self seg.1)
    (congrArg Fin.val (gadgetVert_injective addr q h))
  left_notMem := gadgetVert_notMem_segIntV addr q q seg.castSucc seg
  right_notMem := gadgetVert_notMem_segIntV addr q q seg.succ seg
  adj_subset := by
    intro x y hx hadj
    obtain ⟨p, hp⟩ := posGraph_adj_iff.mp hadj
    have hx_blk : x ∈ blockIntV addr :=
      gadgetIntV_subset_blockIntV addr q (segIntV_subset_gadgetIntV addr q seg hx)
    have hmem_p : (x = playerSrc p ∧ y = playerDst p) ∨ (x = playerDst p ∧ y = playerSrc p) :=
      Sym2.eq_iff.mp hp
    have hin : IsPlayerInBlock addr p := by
      rcases hmem_p with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact isPlayerInBlock_of_endpoint_mem (Or.inl hx_blk)
      · exact isPlayerInBlock_of_endpoint_mem (Or.inr hx_blk)
    cases p with
    | roof => cases hin
    | chord a q' r' =>
      dsimp only [IsPlayerInBlock] at hin
      rcases (isSubAddr_iff_eq_or_underStep addr a).mp hin with ha_eq | ⟨⟨q₀, seg₀, sub₀⟩, hu⟩
      · have ha : a = addr := ha_eq.symm; subst a
        exfalso
        rcases hmem_p with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          exact gadgetVert_notMem_segIntV addr q' q _ seg hx
      · have hch : addr.1.1 + 1 < t := by
          rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a.1.2
        have hsub_ch := (isUnderStep_iff_childAddr addr hch (q₀, seg₀, sub₀) a).mp hu
        have hboth := (player_verts_in_block_of_subAddr hsub_ch).1 q'
        rw [blockEndL_child, blockEndR_child] at hboth
        have hx_s₀ : x ∈ segIntV addr q₀ seg₀ ∨
            x = gadgetVert addr q₀ seg₀.castSucc ∨ x = gadgetVert addr q₀ seg₀.succ := by
          rcases hmem_p with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
            exact underStep_vert_in_seg hu hch (hboth _)
        have hq₀ : q₀ = q := by
          by_contra hne
          rcases hx_s₀ with hxs | hL | hR
          · exact Finset.disjoint_left.mp (gadgetIntV_disjoint addr hne)
              (segIntV_subset_gadgetIntV addr q₀ seg₀ hxs) (segIntV_subset_gadgetIntV addr q seg hx)
          · rw [hL] at hx; exact gadgetVert_notMem_segIntV addr q₀ q _ seg hx
          · rw [hR] at hx; exact gadgetVert_notMem_segIntV addr q₀ q _ seg hx
        subst q₀
        have hseg₀ : seg₀ = seg := by
          by_contra hne
          rcases hx_s₀ with hxs | hL | hR
          · exact Finset.disjoint_left.mp (segIntV_disjoint addr q hne) hxs hx
          · rw [hL] at hx; exact gadgetVert_notMem_segIntV addr q q _ seg hx
          · rw [hR] at hx; exact gadgetVert_notMem_segIntV addr q q _ seg hx
        subst seg₀
        rcases hmem_p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact underStep_vert_in_seg hu hch (hboth _)
    | floor a q' seg' sub' =>
      dsimp only [IsPlayerInBlock] at hin
      rcases (isSubAddr_iff_eq_or_underStep addr a).mp hin with ha_eq | ⟨⟨q₀, seg₀, sub₀⟩, hu⟩
      · have ha : a = addr := ha_eq.symm; subst a
        have hsv : ∀ s : Fin 7,
            subVert addr q' seg' s ∈ segIntV addr q seg → q' = q ∧ seg' = seg := by
          intro s hs
          rw [subVert_eq_ite] at hs
          split_ifs at hs
          · exact absurd hs (gadgetVert_notMem_segIntV addr q' q _ seg)
          · exact absurd hs (gadgetVert_notMem_segIntV addr q' q _ seg)
          · rw [segIntV, mem_filter] at hs
            rcases hs.2 with ⟨_, hq_eq, hs_eq⟩ | ⟨_, hlt, _⟩
            · exact ⟨hq_eq, hs_eq⟩
            · omega
        have hqs : q' = q ∧ seg' = seg := by
          rcases hmem_p with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hsv _ hx
        rcases hqs with ⟨hq', hseg'⟩
        subst q'; subst seg'
        rcases hmem_p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact subVert_in_seg_or_ends addr q seg _
      · have hch : addr.1.1 + 1 < t := by
          rcases hu with ⟨hlt, _⟩; exact Nat.lt_of_le_of_lt hlt a.1.2
        have hsub_ch := (isUnderStep_iff_childAddr addr hch (q₀, seg₀, sub₀) a).mp hu
        have hboth := (player_verts_in_block_of_subAddr hsub_ch).2 q' seg'
        rw [blockEndL_child, blockEndR_child] at hboth
        have hx_s₀ : x ∈ segIntV addr q₀ seg₀ ∨
            x = gadgetVert addr q₀ seg₀.castSucc ∨ x = gadgetVert addr q₀ seg₀.succ := by
          rcases hmem_p with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
            exact underStep_vert_in_seg hu hch (hboth _)
        have hq₀ : q₀ = q := by
          by_contra hne
          rcases hx_s₀ with hxs | hL | hR
          · exact Finset.disjoint_left.mp (gadgetIntV_disjoint addr hne)
              (segIntV_subset_gadgetIntV addr q₀ seg₀ hxs) (segIntV_subset_gadgetIntV addr q seg hx)
          · rw [hL] at hx; exact gadgetVert_notMem_segIntV addr q₀ q _ seg hx
          · rw [hR] at hx; exact gadgetVert_notMem_segIntV addr q₀ q _ seg hx
        subst q₀
        have hseg₀ : seg₀ = seg := by
          by_contra hne
          rcases hx_s₀ with hxs | hL | hR
          · exact Finset.disjoint_left.mp (segIntV_disjoint addr q hne) hxs hx
          · rw [hL] at hx; exact gadgetVert_notMem_segIntV addr q q _ seg hx
          · rw [hR] at hx; exact gadgetVert_notMem_segIntV addr q q _ seg hx
        subst seg₀
        rcases hmem_p with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact underStep_vert_in_seg hu hch (hboth _)

/-! ## Total Social Cost and Bottom-Floor Spanning Upper Bound -/

theorem posGame_socialCost_of_all_direct {t : Nat} {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1)
    (σ : (posGame t ε h0 h1).Profile)
    (hdir : ∀ p : PosPlayer t, directEdge p ∈ (posGame t ε h0 h1).pathEdgeFinset (σ p)) :
    (posGame t ε h0 h1).socialCost σ =
      1 + ∑ d ∈ Finset.range t,
        (1 + ∑ r ∈ Finset.range 4, xParam ε (7 + r)) * ((alphaParam ε)⁻¹) ^ (d + 1) := by
  classical
  let G := posGame t ε h0 h1
  have ha_ne : alphaParam ε ≠ 0 := (alphaParam_pos h0 h1).ne'
  have hfilt_eq :
      G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e) =
        univ.image (directEdge (t := t)) := by
    ext e
    simp only [mem_filter, mem_edgeFinset, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨he, _⟩
      dsimp only [G, posGame] at he
      rw [posGraph, edgeSet_fromEdgeSet] at he
      rcases he.1 with ⟨p, rfl⟩
      exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(G.graph.mem_edgeSet).mpr (posGraph_adj_directEdge p),
        G.edgeLoad_pos_of_mem (hdir p)⟩
  change ∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ e), G.cost e = _
  rw [hfilt_eq, sum_image (fun p₁ _ p₂ _ h ↦ directEdge_injective h)]
  simp only [G, posGame_cost_directEdge h0 h1]
  rw [← Fintype.sum_equiv (posPlayerEquiv t)
    (fun x ↦ playerEdgeCost ε ((posPlayerEquiv t) x)) (playerEdgeCost ε) (fun _ ↦ rfl)]
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
  have hroof : playerEdgeCost ε ((posPlayerEquiv t) (Sum.inl default)) = 1 := rfl
  rw [hroof]
  congr 1
  have hper_addr :
      ∀ a : Addr t,
        (∑ y : (Fin 6 × Fin 4) ⊕ (Fin 6 × Fin 7 × Fin 6),
          playerEdgeCost ε ((posPlayerEquiv t) (Sum.inr (a, y)))) =
        blockScale ε a * ((1 + ∑ r ∈ Finset.range 4, xParam ε (7 + r)) * (alphaParam ε)⁻¹) := by
    intro a
    rw [Fintype.sum_sum_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [posPlayerEquiv, Equiv.coe_fn_mk, playerEdgeCost, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have hch_sum :
        (6 : ℝ) * ∑ r : Fin 4, blockScale ε a * (xParam ε (7 + r.1) / (alphaParam ε * 6)) =
          blockScale ε a * ((∑ r ∈ Finset.range 4, xParam ε (7 + r)) * (alphaParam ε)⁻¹) := by
      rw [← Fin.sum_univ_eq_sum_range (fun r ↦ xParam ε (7 + r)) 4]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _; field_simp [ha_ne]
    have hfl_sum :
        (6 : ℝ) * ∑ seg : Fin 7, (6 : ℝ) *
            (blockScale ε a * (xParam ε seg.1 / (alphaParam ε * 36))) =
          blockScale ε a * (1 * (alphaParam ε)⁻¹) := by
      rw [← sum_floor_xParam ε, ← Fin.sum_univ_eq_sum_range (fun s ↦ xParam ε s) 7]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro seg _; field_simp [ha_ne]; ring
    rw [hch_sum, hfl_sum]
    ring
  simp_rw [hper_addr]
  rw [Fintype.sum_sigma]
  rw [← Fin.sum_univ_eq_sum_range
    (fun d ↦ (1 + ∑ r ∈ Finset.range 4, xParam ε (7 + r)) * ((alphaParam ε)⁻¹) ^ (d + 1)) t]
  apply Finset.sum_congr rfl
  intro d _
  dsimp only [blockScale]
  rw [← Finset.sum_mul, sum_blockScaleAux h0 h1 d.1, pow_succ]
  ring

theorem posGame_exists_opt_le {t : Nat} (ht : 1 ≤ t) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ∃ σ_opt : (posGame t ε h0 h1).Profile,
      (posGame t ε h0 h1).socialCost σ_opt ≤ ((alphaParam ε)⁻¹) ^ t := by
  classical
  let G := posGame t ε h0 h1
  let botPlayers : Finset (PosPlayer t) :=
    univ.filter fun p ↦
      match p with
      | .floor addr _ _ _ => addr.1.1 = t - 1
      | _ => False
  let botEdges : Finset (Sym2 (PosVertex t)) := botPlayers.image directEdge
  let H : SimpleGraph (PosVertex t) := SimpleGraph.fromEdgeSet (botEdges : Set (Sym2 (PosVertex t)))
  have hH_le : H ≤ G.graph := by
    intro u v hadj
    rw [fromEdgeSet_adj] at hadj
    rcases mem_image.mp (Finset.mem_coe.mp hadj.1) with ⟨p, _, hp⟩
    exact posGraph_adj_iff.mpr ⟨p, hp.symm⟩
  -- Shared block chaining helper: once `H.Reachable (subVert addr q seg sub.castSucc) (subVert addr q seg sub.succ)`
  -- holds for all `q, seg, sub`, `H` connects `blockEndL addr` to `blockEndR addr` and every vertex created at `addr`.
  have hchain_from_sub :
      ∀ (addr : Addr t),
        (∀ (q : Fin 6) (seg : Fin 7) (sub : Fin 6),
          H.Reachable (subVert addr q seg sub.castSucc) (subVert addr q seg sub.succ)) →
        H.Reachable (blockEndL addr) (blockEndR addr) ∧
        (∀ q : Fin 5, H.Reachable (blockEndL addr) (.joinV addr q)) ∧
        (∀ (q : Fin 6) (m : Fin 6), H.Reachable (blockEndL addr) (.mainIntV addr q m)) ∧
        (∀ (q : Fin 6) (seg : Fin 7) (s : Fin 5),
          H.Reachable (blockEndL addr) (.subIntV addr q seg s)) := by
    intro addr hreach_sub
    have hsub_chain : ∀ (q : Fin 6) (seg : Fin 7) (k : Nat) (hk : k < 7),
        H.Reachable (subVert addr q seg 0) (subVert addr q seg ⟨k, hk⟩) := by
      intro q seg k
      induction k with
      | zero => intro _; exact Reachable.refl _
      | succ k ihk =>
        intro hk
        exact (ihk (by omega)).trans (hreach_sub q seg ⟨k, by omega⟩)
    have hseg_step : ∀ (q : Fin 6) (seg : Fin 7),
        H.Reachable (gadgetVert addr q seg.castSucc) (gadgetVert addr q seg.succ) := by
      intro q seg
      have h := hsub_chain q seg 6 (by decide)
      rw [subVert_zero, show (⟨6, by decide⟩ : Fin 7) = 6 from rfl, subVert_six] at h
      exact h
    have hgv_chain : ∀ (q : Fin 6) (k : Nat) (hk : k < 8),
        H.Reachable (gadgetVert addr q 0) (gadgetVert addr q ⟨k, hk⟩) := by
      intro q k
      induction k with
      | zero => intro _; exact Reachable.refl _
      | succ k ihk =>
        intro hk
        exact (ihk (by omega)).trans (hseg_step q ⟨k, by omega⟩)
    have hgad_step : ∀ q : Fin 6,
        H.Reachable (gadgetChain addr q.castSucc) (gadgetChain addr q.succ) := by
      intro q
      have h := hgv_chain q 7 (by decide)
      rw [gadgetVert_zero, show (⟨7, by decide⟩ : Fin 8) = 7 from rfl, gadgetVert_seven] at h
      exact h
    have hgc_chain : ∀ (k : Nat) (hk : k < 7),
        H.Reachable (gadgetChain addr 0) (gadgetChain addr ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => intro _; exact Reachable.refl _
      | succ k ihk =>
        intro hk
        exact (ihk (by omega)).trans (hgad_step ⟨k, by omega⟩)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hgc_chain 6 (by decide)
      rw [gadgetChain_zero, show (⟨6, by decide⟩ : Fin 7) = 6 from rfl, gadgetChain_six] at h
      exact h
    · intro q
      have h := hgc_chain (q.1 + 1) (by omega)
      rw [gadgetChain_zero] at h
      have hq_eq : gadgetChain addr ⟨q.1 + 1, by omega⟩ = .joinV addr q := by
        rw [gadgetChain_eq_ite]
        have h2 : q.1 + 1 ≠ 6 := by omega
        simp [h2]
      rwa [hq_eq] at h
    · intro q m
      have h1 : H.Reachable (blockEndL addr) (gadgetVert addr q 0) := by
        have hc := hgc_chain q.1 (by omega)
        rw [gadgetChain_zero] at hc
        rw [gadgetVert_zero]
        exact hc
      have h2 := hgv_chain q (m.1 + 1) (by omega)
      have hm_eq : gadgetVert addr q ⟨m.1 + 1, by omega⟩ = .mainIntV addr q m := by
        rw [gadgetVert_eq_ite]
        have a2 : m.1 + 1 ≠ 7 := by omega
        simp [a2]
      rw [hm_eq] at h2
      exact h1.trans h2
    · intro q seg s
      have h1 : H.Reachable (blockEndL addr) (gadgetVert addr q 0) := by
        have hc := hgc_chain q.1 (by omega)
        rw [gadgetChain_zero] at hc
        rw [gadgetVert_zero]
        exact hc
      have h2 : H.Reachable (gadgetVert addr q 0) (subVert addr q seg 0) := by
        have hg := hgv_chain q seg.1 (by omega)
        rw [subVert_zero]
        exact hg
      have h3 := hsub_chain q seg (s.1 + 1) (by omega)
      have hs_eq : subVert addr q seg ⟨s.1 + 1, by omega⟩ = .subIntV addr q seg s := by
        rw [subVert_eq_ite]
        have a2 : s.1 + 1 ≠ 6 := by omega
        simp [a2]
      rw [hs_eq] at h3
      exact (h1.trans h2).trans h3
  have hblock_reach :
      ∀ (rem : Nat) (addr : Addr t), t - 1 - addr.1.1 = rem →
        H.Reachable (blockEndL addr) (blockEndR addr) ∧
        (∀ q : Fin 5, H.Reachable (blockEndL addr) (.joinV addr q)) ∧
        (∀ (q : Fin 6) (m : Fin 6), H.Reachable (blockEndL addr) (.mainIntV addr q m)) ∧
        (∀ (q : Fin 6) (seg : Fin 7) (s : Fin 5),
          H.Reachable (blockEndL addr) (.subIntV addr q seg s)) := by
    intro rem
    induction rem with
    | zero =>
      intro addr hrem
      have hbot : addr.1.1 = t - 1 := by
        have := addr.1.2; omega
      apply hchain_from_sub addr
      intro q seg sub
      apply Adj.reachable
      rw [fromEdgeSet_adj]
      refine ⟨mem_coe.mpr (mem_image.mpr ⟨.floor addr q seg sub, ?_, rfl⟩),
        subVert_castSucc_ne_succ addr q seg sub⟩
      rw [mem_filter]
      exact ⟨mem_univ _, hbot⟩
    | succ rem ih =>
      intro addr hrem
      have hch : addr.1.1 + 1 < t := by omega
      apply hchain_from_sub addr
      intro q seg sub
      have hc_rem : t - 1 - (childAddr addr hch (q, seg, sub)).1.1 = rem := by
        dsimp only [childAddr]; omega
      have hc := (ih (childAddr addr hch (q, seg, sub)) hc_rem).1
      rwa [blockEndL_child, blockEndR_child] at hc
  have hroot_to_endL : ∀ (d : Nat) (addr : Addr t), addr.1.1 = d →
      H.Reachable .rootL (blockEndL addr) := by
    intro d
    induction d with
    | zero =>
      intro addr hd0
      rcases addr with ⟨⟨da, hda⟩, fa⟩
      dsimp only at hd0
      subst hd0
      simp [blockEndL, blockEndsAux]
    | succ d ih =>
      intro addr hds
      rcases addr with ⟨⟨da, hda⟩, fa⟩
      dsimp only at hds
      subst hds
      let hd' : d < t := Nat.lt_of_succ_lt hda
      let pAddr : Addr t := ⟨⟨d, hd'⟩, Fin.init fa⟩
      have hp_root := ih pAddr rfl
      have hp_blk := hblock_reach (t - 1 - pAddr.1.1) pAddr rfl
      rcases hstep : fa (Fin.last d) with ⟨q, seg, sub⟩
      have hL_eq : blockEndL ⟨⟨d + 1, hda⟩, fa⟩ = subVert pAddr q seg sub.castSucc := by
        simp [blockEndL, blockEndsAux, pAddr, subVert, blockEndR, hstep]
      rw [hL_eq, subVert_eq_ite]
      split_ifs with hs0 hs6
      · rw [gadgetVert_eq_ite]
        split_ifs with hu0 hu7
        · rw [gadgetChain_eq_ite]
          split_ifs
          · exact hp_root
          · exact hp_root.trans hp_blk.1
          · exact hp_root.trans (hp_blk.2.1 _)
        · exfalso; simp only [Fin.val_castSucc] at hu7; omega
        · exact hp_root.trans (hp_blk.2.2.1 q _)
      · exfalso; simp only [Fin.val_castSucc] at hs6; omega
      · exact hp_root.trans (hp_blk.2.2.2 q seg _)
  have hall_reach : ∀ v : PosVertex t, H.Reachable .rootL v := by
    intro v
    cases v with
    | rootL => exact Reachable.refl _
    | rootR =>
      let topAddr : Addr t := ⟨⟨0, ht⟩, Fin.elim0⟩
      have h := (hblock_reach (t - 1 - 0) topAddr rfl).1
      simpa [topAddr, blockEndL, blockEndR, blockEndsAux] using h
    | joinV a q =>
      exact (hroot_to_endL a.1.1 a rfl).trans ((hblock_reach (t - 1 - a.1.1) a rfl).2.1 q)
    | mainIntV a q m =>
      exact (hroot_to_endL a.1.1 a rfl).trans ((hblock_reach (t - 1 - a.1.1) a rfl).2.2.1 q m)
    | subIntV a q seg s =>
      exact (hroot_to_endL a.1.1 a rfl).trans ((hblock_reach (t - 1 - a.1.1) a rfl).2.2.2 q seg s)
  have hpair_reach : ∀ p : PosPlayer t, H.Reachable (G.src p) (G.dst p) :=
    fun p ↦ (hall_reach (G.src p)).symm.trans (hall_reach (G.dst p))
  let σ_opt : G.Profile := fun p ↦
    let hex := (hpair_reach p).exists_isPath
    ⟨hex.choose.mapLe hH_le, hex.choose_spec.mapLe hH_le⟩
  refine ⟨σ_opt, ?_⟩
  have hused_sub : G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ_opt e) ⊆ botEdges := by
    intro e he
    rw [mem_filter] at he
    obtain ⟨p, hp⟩ := Finset.card_pos.mp he.2
    rw [mem_filter] at hp
    have he_map : e ∈ ((hpair_reach p).exists_isPath.choose.mapLe hH_le).edges :=
      (G.mem_pathEdgeFinset (σ_opt p) e).mp hp.2
    have he_H : e ∈ (hpair_reach p).exists_isPath.choose.edges := by
      simpa using he_map
    exact (edgeSet_fromEdgeSet _ ▸ Walk.edges_subset_edgeSet _ he_H).1
  have hsc_le : G.socialCost σ_opt ≤ ∑ e ∈ botEdges, G.cost e := by
    change ∑ e ∈ G.graph.edgeFinset.filter (fun e ↦ 0 < G.edgeLoad σ_opt e), G.cost e ≤ _
    exact sum_le_sum_of_subset_of_nonneg hused_sub fun e _ _ ↦ G.cost_nonneg e
  have hbot_sum : ∑ e ∈ botEdges, G.cost e = ((alphaParam ε)⁻¹) ^ t := by
    have ha_ne : alphaParam ε ≠ 0 := (alphaParam_pos h0 h1).ne'
    dsimp only [botEdges]
    rw [sum_image (fun p₁ _ p₂ _ h ↦ directEdge_injective h)]
    simp only [G, posGame_cost_directEdge h0 h1]
    have hht : t - 1 < t := by omega
    let eqvBot : ((Fin (t - 1) → BlockStep) × Fin 6 × Fin 7 × Fin 6) ≃
        { p : PosPlayer t // p ∈ botPlayers } :=
      { toFun := fun ⟨f, q, seg, sub⟩ ↦
          ⟨.floor ⟨⟨t - 1, hht⟩, f⟩ q seg sub, by simp [botPlayers]⟩
        invFun := fun ⟨p, hp⟩ ↦
          match p, hp with
          | .roof, hp => by simp [botPlayers] at hp
          | .chord _ _ _, hp => by simp [botPlayers] at hp
          | .floor ⟨⟨d, hd⟩, f⟩ q seg sub, hp =>
            have hd_eq : d = t - 1 := by simpa [botPlayers] using hp
            (hd_eq ▸ f, q, seg, sub)
        left_inv := fun ⟨f, q, seg, sub⟩ ↦ rfl
        right_inv := by
          rintro ⟨p, hp⟩
          cases p with
          | roof => simp [botPlayers] at hp
          | chord _ _ _ => simp [botPlayers] at hp
          | floor a q seg sub =>
            rcases a with ⟨⟨d, hd⟩, f⟩
            have hd_eq : d = t - 1 := by simpa [botPlayers] using hp
            subst hd_eq
            rfl }
    rw [← sum_coe_sort botPlayers]
    rw [← Fintype.sum_equiv eqvBot
      (fun x ↦ playerEdgeCost ε (eqvBot x).1)
      (fun p ↦ playerEdgeCost ε p.1) (fun _ ↦ rfl)]
    simp_rw [Fintype.sum_prod_type]
    simp only [eqvBot, Equiv.coe_fn_mk, playerEdgeCost, blockScale, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have hper_f :
        ∀ f : Fin (t - 1) → BlockStep,
          (6 : ℝ) * ∑ seg : Fin 7, (6 : ℝ) *
              (blockScaleAux ε (t - 1) f * (xParam ε seg.1 / (alphaParam ε * 36))) =
            blockScaleAux ε (t - 1) f * (1 * (alphaParam ε)⁻¹) := by
      intro f
      rw [← sum_floor_xParam ε, ← Fin.sum_univ_eq_sum_range (fun s ↦ xParam ε s) 7]
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro seg _; field_simp [ha_ne]; ring
    simp_rw [hper_f, one_mul]
    rw [← Finset.sum_mul, sum_blockScaleAux h0 h1 (t - 1), ← pow_succ]
    congr 1
    omega
  linarith

end TruthMines.Results.ShapleyNetworkDesignPoS
